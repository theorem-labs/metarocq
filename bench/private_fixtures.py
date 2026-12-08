#!/usr/bin/env python3
"""The private fixture store of BET-2428's bench: the task data its tests and its check Jobs read, kept out of this
public repository.

The push of 2026-12-06 was refused by the repository's leak check on task data: the r188 answer's object entries,
check files, run records and outputs. Those files live in one tarball,
``gs://theorem-build-io/results/BET-2428/bench/private-fixtures/<sha256>.tar.gz``, whose sha256 and object name
``private_fixtures.lock`` pins. The tarball holds regular files only: ``f_rows.json`` (F's 60 rows,
``make_f_rows.py``), ``f-runs/`` (F's run directories), ``f-jobs/`` (their Job records), ``forged/`` (F's reads of the
111 forged cases on H1, ``x4_record.check_forged``'s), ``probe/first-run/`` (T2's first probe run, cut),
``probe/schedule-v3/`` (real typed native conversion and GC captures with commands and provenance),
``probe/preforce-v4/`` (the real format-4 census capture of the H1 build Job, with a ``SOURCES.md`` of its Job,
commit, command and each file's sha256), ``v4-calibration/`` (V4's real same-day F controls and DIAG runs, with their
Jobs, copy commands and sha256 in its ``SOURCES.md``) and ``SOURCES.md``. Historical members keep their original
bytes.

- ``make SOURCE --out TARBALL [--write-lock]`` builds the tarball from a directory, deterministically (members in
  name order, mode 0644, mtime 0, uid and gid 0, no owner names, GNU tar, gzip with mtime 0 and no file name), and
  prints its sha256 and the ``gcloud storage cp --if-generation-match=0`` command that uploads it; it never runs it.
- ``fetch [--tarball FILE]`` reads the pinned object with ``gcloud storage cp`` (``ledger.GcloudBucket``; or a local
  file), checks its sha256 against the lock, checks that ``make`` would write it (its members regular files at
  relative paths, and the tar of what it holds is the tarball's own), and extracts it to ``$BET2428_PRIVATE_FIXTURES``,
  default ``$TMPDIR/bet2428-private-fixtures/<sha256>/``, with a marker naming the store. A directory there of other
  content is refused.
- ``root()`` (the tests and ``render_job.py``): that directory, once its marker names the locked store and its files
  are the store's; else :class:`Refused`, naming the fetch command. A missing store fails a test run: it is never
  skipped.
"""

from __future__ import annotations

import argparse
import gzip
import hashlib
import io
import json
import os
import re
import shutil
import sys
import tarfile
import tempfile
from collections.abc import Mapping
from pathlib import Path
from typing import NamedTuple

BENCH = Path(__file__).resolve().parent
if __name__ == "__main__":  # run as a script: its siblings are in bench/
    sys.path.insert(1, str(BENCH))

LOCK = BENCH / "private_fixtures.lock"
ENV = "BET2428_PRIVATE_FIXTURES"
BUCKET = "theorem-build-io"
PREFIX = "results/BET-2428/bench/private-fixtures/"
#: Written by ``fetch`` into the extracted directory: the store's sha256 and the sha256 of its uncompressed tar.
MARKER = ".private-fixtures.json"
FETCH_COMMAND = "BET2428_GT_E68F=<the grading-tools checkout> python3 bench/private_fixtures.py fetch"
_SHA256 = re.compile(r"[0-9a-f]{64}")


class Refused(Exception):
    """The store is absent, of other content, or a tarball or directory of another form: the message says which."""


class Lock(NamedTuple):
    sha256: str
    object: str


def read_lock(path: Path = LOCK) -> Lock:
    """``private_fixtures.lock``: ``{"object", "sha256"}``, the object ``<PREFIX><sha256>.tar.gz``."""
    try:
        doc = json.loads(path.read_bytes())
    except (OSError, ValueError) as error:
        raise Refused(f"{path} does not read: {error}") from None
    if not isinstance(doc, dict) or set(doc) != {"object", "sha256"} or not isinstance(doc["sha256"], str):
        raise Refused(f"{path} is not {{object, sha256}}")
    if not _SHA256.fullmatch(doc["sha256"]) or doc["object"] != f"{PREFIX}{doc['sha256']}.tar.gz":
        raise Refused(f"{path}: the object is not {PREFIX}<sha256>.tar.gz of its sha256")
    return Lock(doc["sha256"], doc["object"])


def lock_text(sha256: str) -> str:
    return json.dumps({"object": f"{PREFIX}{sha256}.tar.gz", "sha256": sha256}, indent=2, sort_keys=True) + "\n"


def store_dir(sha256: str, environ: Mapping[str, str] | None = None) -> Path:
    """Where the store of ``sha256`` is extracted: ``$BET2428_PRIVATE_FIXTURES``, else
    ``$TMPDIR/bet2428-private-fixtures/<sha256>/``."""
    environ = os.environ if environ is None else environ
    if environ.get(ENV):
        return Path(environ[ENV])
    if not environ.get("TMPDIR"):
        raise Refused(f"neither {ENV} nor TMPDIR is set: the store has no directory")
    return Path(environ["TMPDIR"]) / "bet2428-private-fixtures" / sha256


def _files(source: Path) -> list:
    """The regular files below ``source`` (but the marker), by relative path; anything else is refused."""
    found = []
    for path in source.rglob("*"):
        rel = path.relative_to(source).as_posix()
        if rel == MARKER:
            continue
        if path.is_symlink() or not (path.is_file() or path.is_dir()):
            raise Refused(f"{path} is neither a regular file nor a directory")
        if path.is_file():
            found.append((rel, path))
    if not found:
        raise Refused(f"{source} holds no file")
    return sorted(found)


def tar_bytes(source: Path) -> bytes:
    """The uncompressed tar of ``source``'s files, the same bytes for the same names and contents."""
    buffer = io.BytesIO()
    with tarfile.open(fileobj=buffer, mode="w", format=tarfile.GNU_FORMAT) as tar:
        for rel, path in _files(source):
            data = path.read_bytes()
            info = tarfile.TarInfo(rel)
            info.size, info.mode, info.mtime, info.type = len(data), 0o644, 0, tarfile.REGTYPE
            info.uid = info.gid = 0
            info.uname = info.gname = ""
            tar.addfile(info, io.BytesIO(data))
    return buffer.getvalue()


def tarball_bytes(source: Path) -> bytes:
    """The store's tarball of ``source``: :func:`tar_bytes`, gzipped with mtime 0 and no file name (``gzip -n``)."""
    return gzip.compress(tar_bytes(source), compresslevel=9, mtime=0)


def upload_command(tarball: Path, sha256: str) -> str:
    return f"gcloud storage cp --if-generation-match=0 {tarball} gs://{BUCKET}/{PREFIX}{sha256}.tar.gz"


def make(source: Path, out: Path, *, write_lock: bool = False, say=print) -> str:
    """Write the tarball of ``source`` to ``out`` (create-only; the same bytes there already pass), print its sha256
    and the upload command, and with ``write_lock`` pin it in ``private_fixtures.lock``."""
    data = tarball_bytes(source)
    sha256 = hashlib.sha256(data).hexdigest()
    try:
        with open(out, "xb") as handle:
            handle.write(data)
    except FileExistsError:
        if out.read_bytes() != data:
            raise Refused(f"{out} exists with other bytes; a tarball is never written over") from None
    if write_lock:
        LOCK.write_text(lock_text(sha256))
        say(f"wrote {LOCK}")
    say(f"wrote {out} ({len(data)} bytes): sha256 {sha256}")
    say(f"upload (not run here): {upload_command(out, sha256)}")
    return sha256


def _members(data: bytes) -> tuple[bytes, dict]:
    """The uncompressed tar of a store's tarball and its files by name: each a regular file at a relative path with
    no ``..``, each name once; :class:`Refused` for any other member or a tarball that does not read."""
    try:
        tar = gzip.decompress(data)
        files = {}
        with tarfile.open(fileobj=io.BytesIO(tar), mode="r:") as archive:
            for member in archive.getmembers():
                parts = member.name.split("/")
                if not member.isreg() or member.name.startswith("/") or ".." in parts or "" in parts:
                    raise Refused(f"the tarball's member {member.name!r} is not a regular file at a relative path")
                if member.name in files or member.name == MARKER:
                    raise Refused(f"the tarball names {member.name!r} twice, or names the marker")
                files[member.name] = archive.extractfile(member).read()
    except (OSError, EOFError, tarfile.TarError) as error:
        raise Refused(f"the tarball does not read: {error}") from None
    return tar, files


def _marker(path: Path) -> dict | None:
    try:
        doc = json.loads((path / MARKER).read_bytes())
    except (OSError, ValueError):
        return None
    return doc if isinstance(doc, dict) and set(doc) == {"sha256", "tar_sha256"} else None


def _holds(path: Path, sha256: str, tar_sha256: str | None = None) -> bool:
    """Whether ``path`` holds the store ``sha256``: its marker names it, and the tar of its files is the marker's."""
    marker = _marker(path)
    if marker is None or marker["sha256"] != sha256 or (tar_sha256 is not None and marker["tar_sha256"] != tar_sha256):
        return False
    try:
        return hashlib.sha256(tar_bytes(path)).hexdigest() == marker["tar_sha256"]
    except Refused:
        return False


def fetch(*, tarball: Path | None = None, bucket=None, environ: Mapping[str, str] | None = None,
          lock: Path = LOCK, say=print) -> Path:
    """The locked store extracted (the module docstring): its directory."""
    pinned = read_lock(lock)
    dest = store_dir(pinned.sha256, environ)
    if tarball is not None:
        try:
            data = Path(tarball).read_bytes()
        except OSError as error:
            raise Refused(f"{tarball} cannot be read: {error}") from None
    else:
        import bet1402
        import ledger

        try:
            data = (bucket or ledger.GcloudBucket()).read(pinned.object)
        except (ledger.BucketError, bet1402.Refused) as error:
            raise Refused(f"gs://{BUCKET}/{pinned.object} was not read: {error}") from None
        if data is None:
            raise Refused(f"gs://{BUCKET}/{pinned.object} is absent: upload it first ({upload_command(Path('<tarball>'), pinned.sha256)})")
    got = hashlib.sha256(data).hexdigest()
    if got != pinned.sha256:
        raise Refused(f"the tarball is sha256 {got}, not the locked {pinned.sha256}")
    tar, files = _members(data)
    tar_sha256 = hashlib.sha256(tar).hexdigest()
    if dest.exists() and any(dest.iterdir()):
        if _holds(dest, pinned.sha256, tar_sha256):
            say(f"the store {pinned.sha256} is at {dest} already")
            return dest
        raise Refused(f"{dest} exists and holds other content than the store {pinned.sha256}: move it, or point {ENV} elsewhere")
    dest.parent.mkdir(parents=True, exist_ok=True)
    scratch = Path(tempfile.mkdtemp(prefix=f".{dest.name}.partial-", dir=dest.parent))
    try:
        for name, body in files.items():
            (scratch / name).parent.mkdir(parents=True, exist_ok=True)
            (scratch / name).write_bytes(body)
        if tar_bytes(scratch) != tar:
            raise Refused("the tarball is not one that make writes (its members' order or form differ)")
        (scratch / MARKER).write_text(json.dumps({"sha256": pinned.sha256, "tar_sha256": tar_sha256}, sort_keys=True) + "\n")
        if dest.exists():
            dest.rmdir()
        scratch.rename(dest)
    except BaseException:
        shutil.rmtree(scratch, ignore_errors=True)
        raise
    say(f"extracted the store {pinned.sha256} ({len(files)} files) to {dest}")
    return dest


def root(environ: Mapping[str, str] | None = None, *, lock: Path = LOCK) -> Path:
    """The extracted store (the module docstring), or :class:`Refused` naming the fetch command."""
    pinned = read_lock(lock)
    dest = store_dir(pinned.sha256, environ)
    if not _holds(dest, pinned.sha256):
        raise Refused(f"the private fixture store {pinned.sha256} is not at {dest} (absent, or of other content): "
                      f"fetch it with `{FETCH_COMMAND}` (bench/README.md, \"The private fixture store\")")
    return dest


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(prog="private_fixtures.py", description=__doc__.split("\n\n")[0])
    commands = parser.add_subparsers(dest="command", required=True)
    made = commands.add_parser("make", help="build the store's tarball from a directory; print the upload command")
    made.add_argument("source", type=Path)
    made.add_argument("--out", type=Path, required=True)
    made.add_argument("--write-lock", action="store_true", help=f"pin the tarball in {LOCK.name}")
    fetched = commands.add_parser("fetch", help="download, check and extract the locked store")
    fetched.add_argument("--tarball", type=Path, help="a local copy of the tarball in place of the bucket's")
    commands.add_parser("root", help="print the extracted store's directory")
    args = parser.parse_args(argv)
    try:
        if args.command == "make":
            make(args.source, args.out, write_lock=args.write_lock)
        elif args.command == "fetch":
            fetch(tarball=args.tarball)
        else:
            print(root())
    except Refused as refusal:
        print(f"refused: {refusal}", flush=True)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
