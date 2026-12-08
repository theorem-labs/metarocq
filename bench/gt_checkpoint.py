#!/usr/bin/env python3
"""Checkpoint one commit's trees and selected source blobs as an offline shallow sparse checkout."""

from __future__ import annotations

import argparse
import hashlib
import io
import json
import os
import re
import subprocess
import sys
import tarfile
import tempfile
from contextlib import contextmanager
from pathlib import Path, PurePosixPath

_SECONDS = 120
_COMMIT = re.compile(r"[0-9a-f]{40}")
_SHA256 = re.compile(r"[0-9a-f]{64}")
_PATH = re.compile(r"[A-Za-z0-9_.-]+(?:/[A-Za-z0-9_.-]+)*")


class Refused(Exception):
    """The checkpoint cannot be created or restored; the message preserves the cause."""


def _git(*args: str, data: bytes | None = None, objects: Path | None = None, say=lambda line: None) -> bytes:
    env = {key: value for key, value in os.environ.items() if not key.startswith("GIT_")}
    env.update(GIT_CONFIG_NOSYSTEM="1", GIT_CONFIG_GLOBAL=os.devnull, GIT_TERMINAL_PROMPT="0",
               GIT_NO_LAZY_FETCH="1")
    if objects is not None:
        env["GIT_ALTERNATE_OBJECT_DIRECTORIES"] = str(objects)
    argv = ["git", "-c", "core.hooksPath=" + os.devnull, "-c", "core.autocrlf=false",
            "-c", "core.eol=lf", "-c", "protocol.allow=never", *args]
    say("+ " + " ".join(argv))
    try:
        done = subprocess.run(argv, env=env, capture_output=True, input=data,
                              stdin=subprocess.DEVNULL if data is None else None, timeout=_SECONDS)
    except (OSError, subprocess.TimeoutExpired) as error:
        raise Refused(f"git {args[0]}: {error}") from error
    if done.stderr:
        say(done.stderr.decode("utf-8", "replace").rstrip())
    if done.returncode != 0:
        raise Refused(f"git {' '.join(args)} exited {done.returncode}: "
                      + done.stderr.decode("utf-8", "replace").strip())
    return done.stdout


def _paths(paths) -> tuple[str, ...]:
    if not isinstance(paths, (list, tuple)) or not paths:
        raise Refused("checkpoint source paths are absent")
    for path in paths:
        if not isinstance(path, str) or not _PATH.fullmatch(path) or any(
                part in (".", "..", ".git") for part in path.split("/")):
            raise Refused(f"invalid checkpoint source path {path!r}")
    if len(set(paths)) != len(paths):
        raise Refused("checkpoint repeats a source path")
    return tuple(paths)


def _objects(root: Path, revision: str, *, trees_only=False, objects=None, say=lambda line: None) -> set[str]:
    # No size query, history walk, or traversal of unrelated blobs. Missing objects are
    # reported, never fetched. The source reader has no promisor or remote configuration.
    flags = ["--filter=blob:none"] if trees_only else []
    result = _git("-C", str(root), "rev-list", "--objects", "--no-walk", "--no-object-names",
                  "--missing=print", *flags, revision, objects=objects, say=say).decode().splitlines()
    if not result or any(not _COMMIT.fullmatch(oid) for oid in result):
        raise Refused(f"checkpoint {revision}: absent required object(s): "
                      + ", ".join(oid for oid in result if not _COMMIT.fullmatch(oid)))
    return set(result)


def _selected(root: Path, commit: str, paths: tuple[str, ...], *, objects=None, say=lambda line: None) -> set[str]:
    found = set()
    for path in paths:
        oid = _git("-C", str(root), "rev-parse", "--verify", f"{commit}:{path}",
                   objects=objects, say=say).decode().strip()
        kind = _git("-C", str(root), "cat-file", "-t", oid, objects=objects, say=say).strip()
        if kind == b"tree":
            found.update(_objects(root, oid, objects=objects, say=say))
        elif kind == b"blob":
            found.add(oid)
        else:
            raise Refused(f"checkpoint source {path!r} is neither a committed file nor a directory")
    return found


def _with_attributes(root: Path, commit: str, paths: tuple[str, ...], *, objects=None, say=lambda line: None) -> tuple[str, ...]:
    """Include tree-owned attribute files above selected paths; selected subtrees already contain their own."""
    candidates = sorted({str(parent / ".gitattributes")
                         for path in paths for parent in PurePosixPath(path).parents})
    listing = _git("-C", str(root), "ls-tree", "-z", "--full-name", commit, "--", *candidates,
                   objects=objects, say=say)
    attributes = []
    for entry in listing.split(b"\0"):
        if entry:
            fields, name = entry.split(b"\t", 1)
            if fields.split()[1] == b"blob":
                attributes.append(name.decode("utf-8"))
    return tuple(dict.fromkeys((*paths, *attributes)))


@contextmanager
def _reader(source: Path, commit: str):
    if not _COMMIT.fullmatch(commit):
        raise Refused(f"invalid checkpoint commit {commit!r}")
    tmpdir = os.environ.get("TMPDIR")
    if not tmpdir:
        raise Refused("TMPDIR is unset: checkpoint scratch must not use /tmp or home")
    object_dir = Path(_git("-C", str(source), "rev-parse", "--path-format=absolute", "--git-path", "objects").decode().strip())
    with tempfile.TemporaryDirectory(prefix="bet2428-gt-checkpoint-", dir=tmpdir) as tmp:
        root = Path(tmp) / "reader"
        _git("init", "--bare", "--template=", str(root))
        # Read the local object database through a fresh repository: source remotes,
        # partial-clone settings, credentials and config are never used for object reads.
        actual = _git("-C", str(root), "rev-parse", "--verify", commit + "^{commit}", objects=object_dir).decode().strip()
        if actual != commit:
            raise Refused("checkpoint commit differs from the pinned commit")
        yield root, object_dir


def read_files(source: Path, commit: str, paths: tuple[str, ...]) -> dict[str, bytes]:
    """Read only named committed blobs offline, without the source repository's config or lazy fetch."""
    paths = _paths(paths)
    with _reader(source, commit) as (root, objects):
        return {path: _git("-C", str(root), "cat-file", "blob", f"{commit}:{path}", objects=objects)
                for path in paths}


def create(source: Path, commit: str, paths: tuple[str, ...]) -> bytes:
    """Pack the pinned commit, its trees, selected source blobs and their attributes; never fetch missing inputs."""
    paths = _paths(paths)
    with _reader(source, commit) as (root, object_dir):
        selected = _objects(root, commit, trees_only=True, objects=object_dir)
        paths = _with_attributes(root, commit, paths, objects=object_dir)
        selected.update(_selected(root, commit, paths, objects=object_dir))
        pack = _git("-C", str(root), "pack-objects", "--stdout", "--window=0", "--compression=0", "--no-reuse-object",
                    data=("\n".join(sorted(selected)) + "\n").encode(), objects=object_dir)
    metadata = json.dumps({"format": 1, "commit": commit, "paths": paths}, sort_keys=True).encode() + b"\n"
    buffer = io.BytesIO()
    with tarfile.open(fileobj=buffer, mode="w", format=tarfile.GNU_FORMAT) as archive:
        for name, data in (("checkpoint.json", metadata), ("objects.pack", pack)):
            info = tarfile.TarInfo(name)
            info.size, info.mode = len(data), 0o644
            archive.addfile(info, io.BytesIO(data))
    # Plain tar and a non-delta, compression-level-zero pack keep the selected input's size explicit.
    return buffer.getvalue()


def restore(archive: Path, sha256: str, commit: str, out: Path, *, say=print) -> None:
    """Verify the input before parsing, then restore a fresh offline sparse/promisor checkout with real Git objects."""
    if not _COMMIT.fullmatch(commit) or not _SHA256.fullmatch(sha256):
        raise Refused("checkpoint commit or SHA-256 is malformed")
    data = archive.read_bytes()
    actual = hashlib.sha256(data).hexdigest()
    say(f"checkpoint commit={commit} sha256={actual} expected_sha256={sha256}")
    if actual != sha256:
        raise Refused("checkpoint SHA-256 differs from the staged input")
    files = {}
    with tarfile.open(fileobj=io.BytesIO(data), mode="r:") as tar:
        for member in tar:
            if not member.isreg() or member.name in files or member.name not in ("checkpoint.json", "objects.pack"):
                raise Refused(f"unexpected checkpoint member {member.name!r}")
            files[member.name] = tar.extractfile(member).read()
    if set(files) != {"checkpoint.json", "objects.pack"}:
        raise Refused("checkpoint must contain metadata and a Git pack")
    try:
        metadata = json.loads(files["checkpoint.json"])
    except (ValueError, UnicodeError) as error:
        raise Refused(f"checkpoint metadata does not read: {error}") from error
    if (not isinstance(metadata, dict) or set(metadata) != {"format", "commit", "paths"}
            or type(metadata["format"]) is not int or metadata["format"] != 1 or metadata["commit"] != commit):
        raise Refused("checkpoint metadata differs from the pinned format/commit")
    paths = _paths(metadata["paths"])
    out.mkdir(parents=True, exist_ok=False)
    _git("init", "--template=", str(out), say=say)
    # Generated config only. The named promisor has no URL and cannot fetch anything.
    for key, value in (("core.repositoryformatversion", "1"), ("extensions.partialClone", "checkpoint"),
                       ("remote.checkpoint.promisor", "true"), ("remote.checkpoint.partialclonefilter", "blob:none"),
                       ("core.sparseCheckout", "true"), ("core.sparseCheckoutCone", "false")):
        _git("-C", str(out), "config", key, value, say=say)
    _git("-C", str(out), "index-pack", "--stdin", "--promisor", data=files["objects.pack"], say=say)
    git_dir = out / ".git"
    (git_dir / "shallow").write_text(commit + "\n")
    (git_dir / "info").mkdir(exist_ok=True)
    _git("-C", str(out), "update-ref", "--no-deref", "HEAD", commit, say=say)
    if _git("-C", str(out), "rev-parse", "HEAD", say=say).decode().strip() != commit:
        raise Refused("checkpoint HEAD differs from the pinned commit")
    if _git("-C", str(out), "rev-list", "--count", "HEAD", say=say).strip() != b"1":
        raise Refused("checkpoint is not depth one")
    _objects(out, commit, trees_only=True, say=say)
    paths = _with_attributes(out, commit, paths, say=say)
    (git_dir / "info/sparse-checkout").write_text("".join(f"/{path}\n" for path in paths))
    _selected(out, commit, paths, say=say)  # A missing selected blob is never excused as a promised object.
    _git("-C", str(out), "fsck", "--full", "--strict", say=say)
    _git("-C", str(out), "read-tree", "--reset", "-u", commit, say=say)
    say(f"restored {out}: commit={commit} shallow_commits=1 paths={','.join(paths)} sha256={actual}")


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    make = commands.add_parser("create")
    make.add_argument("--source", type=Path, required=True)
    make.add_argument("--commit", required=True)
    make.add_argument("--path", action="append", required=True, dest="paths")
    make.add_argument("--out", type=Path, required=True)
    read = commands.add_parser("restore")
    read.add_argument("--archive", type=Path, required=True)
    read.add_argument("--sha256", required=True)
    read.add_argument("--commit", required=True)
    read.add_argument("--out", type=Path, required=True)
    args = parser.parse_args(argv)
    try:
        if args.command == "create":
            data = create(args.source, args.commit, tuple(args.paths))
            with args.out.open("xb") as dest:
                dest.write(data)
            print(f"{hashlib.sha256(data).hexdigest()}  {args.out}")
        else:
            restore(args.archive, args.sha256, args.commit, args.out)
    except (Refused, OSError, EOFError, tarfile.TarError) as error:
        print(f"refused: {error}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
