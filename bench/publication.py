"""Immutable attempts plus a final create-only completion reference (bench/README.md's publication table).

The store supplies read(name), exists(name), create(name, bytes) and upload(path, name). A create answers
created, same or other; only the final reference may resolve an existing winner. No object is overwritten.
This module runs in both host readers and Jobs, using only the standard library.
"""

from __future__ import annotations

import argparse
import json
import re
import sys
import tempfile
import uuid
from collections.abc import Mapping
from pathlib import Path

COMPLETE = "complete.json"
MARKERS = ("build.json", "pod-facts.txt", "plugin.json")
_COMMIT = re.compile(r"[0-9a-f]{40}")
_ATTEMPT = re.compile(r"[A-Za-z0-9_-]+")
_KEYS = {"format", "commit", "marker", "attempt", "files"}
REQUIRED = {
    "build.json": {"build.json", "metarocq.tar.gz", "metarocq.tar.gz.sha256", "build.log"},
    "plugin.json": {"plugin.json", "diagnostic-plugin.tar.gz", "diagnostic-plugin.tar.gz.sha256", "build.log"},
    "pod-facts.txt": {"pod-facts.txt", "roots.txt", "print-assumptions.out", "print-assumptions.exit", "job.log"},
}


class Refused(Exception):
    """An output cannot be published or resolved; no incomplete result is usable."""


def _path(name):
    return (isinstance(name, str) and bool(name) and not name.startswith("/")
            and not any(part in ("", ".", "..") for part in name.split("/"))
            and not any(c in name for c in ("\0", "\n", "\\")))


def _marker_commit(raw, marker, commit):
    try:
        if not isinstance(raw, bytes):
            valid = False
        elif marker == "pod-facts.txt":
            commits = [line[7:] for line in raw.decode("utf-8").splitlines() if line.startswith("commit ")]
            valid = commits == [commit]
        else:
            doc = json.loads(raw)
            valid = isinstance(doc, dict) and doc.get("commit") == commit
    except (ValueError, UnicodeDecodeError, TypeError):
        valid = False
    if not valid:
        raise Refused(f"{marker}: completion record is not of commit {commit}")


def check_reference(ref, key: str, marker: str, *, commit: str | None) -> dict:
    """The one form of a final reference, which resolve applies and every reader of a retained copy shares: exactly
    _KEYS, format 1, a 40-hex commit, ``marker`` (one of MARKERS), a safe attempt name and a sorted, duplicate-free
    list of safe names holding REQUIRED[marker]. A supplied ``commit`` must be 40 lower-case hex and the reference's
    own; None compares no commit. Every refusal names the reference ``key``."""
    if commit is not None and not (isinstance(commit, str) and _COMMIT.fullmatch(commit)):
        raise Refused(f"{key}: expected commit {commit!r} is not 40 lower-case hex")
    valid = (isinstance(ref, dict) and set(ref) == _KEYS and type(ref["format"]) is int and ref["format"] == 1
             and isinstance(ref["commit"], str) and _COMMIT.fullmatch(ref["commit"])
             and ref["marker"] == marker and marker in MARKERS
             and isinstance(ref["attempt"], str) and _ATTEMPT.fullmatch(ref["attempt"])
             and isinstance(ref["files"], list) and all(_path(name) for name in ref["files"]))
    if not valid or ref["files"] != sorted(set(ref["files"])) or not REQUIRED[marker].issubset(ref["files"]):
        raise Refused(f"{key}: reference has another form")
    if commit is not None and ref["commit"] != commit:
        raise Refused(f"{key}: reference is of commit {ref['commit']}, not {commit}")
    return ref


def resolve(store, prefix: str, marker: str, *, commit: str | None = None) -> str | None:
    """One complete artifact prefix, the historical direct prefix, or None when not finished.

    A present reference is authoritative: malformed, incomplete or conflicting references never fall back.
    A supplied commit is checked against legacy markers too; other historical validation stays with the consumer.
    """
    prefix = prefix.rstrip("/")
    key = f"{prefix}/{COMPLETE}"
    raw = store.read(key)
    if raw is None:
        legacy = store.read(f"{prefix}/{marker}")
        if legacy is None:
            return None
        if commit is not None:
            _marker_commit(legacy, marker, commit)
        return prefix
    try:
        ref = json.loads(raw)
    except (ValueError, UnicodeDecodeError) as error:
        raise Refused(f"{key}: reference is not JSON: {error}") from None
    check_reference(ref, key, marker, commit=commit)
    folder = f"{prefix}/attempts/{ref['attempt']}"
    for name in ref["files"]:
        if not store.exists(f"{folder}/{name}"):
            raise Refused(f"{key}: incomplete attempt: {folder}/{name} is absent")
    _marker_commit(store.read(f"{folder}/{marker}"), marker, ref["commit"])
    return folder


def publish(store, prefix: str, marker: str, commit: str, files: Mapping[str, Path], *, attempt: str | None = None) -> str:
    """Upload a fresh attempt, its completion record last, then create the final reference.

    A racing reference must resolve a complete same-commit winner. Artifact conflicts and service failures stop.
    """
    attempt = uuid.uuid4().hex if attempt is None else attempt
    if (marker not in MARKERS or not isinstance(commit, str) or not _COMMIT.fullmatch(commit)
            or not isinstance(attempt, str) or not _ATTEMPT.fullmatch(attempt)
            or marker not in files or not all(_path(name) for name in files)
            or not REQUIRED[marker].issubset(files)):
        raise Refused("publication inputs have another form")
    _marker_commit(Path(files[marker]).read_bytes(), marker, commit)
    # Check every local artifact before the first upload, without reading large tarballs into memory.
    for path in files.values():
        if not Path(path).is_file():
            raise Refused(f"publication artifact {path} is not a file")
    prefix = prefix.rstrip("/")
    folder = f"{prefix}/attempts/{attempt}"
    for name in (*[name for name in files if name != marker], marker):
        store.upload(files[name], f"{folder}/{name}")
    ref = {"format": 1, "commit": commit, "marker": marker, "attempt": attempt, "files": sorted(files)}
    data = (json.dumps(ref, sort_keys=True) + "\n").encode("utf-8")
    answer = store.create(f"{prefix}/{COMPLETE}", data)
    if answer == "created":
        return folder
    if answer not in ("same", "other"):
        raise Refused(f"publication create of {prefix}/{COMPLETE} answered {answer!r}")
    try:
        winner = resolve(store, prefix, marker, commit=commit)
        if winner is None:
            raise Refused(f"{prefix}/{COMPLETE} disappeared")
    except Refused as error:
        raise Refused(f"publication conflict: {error}") from None
    return winner


class LocalReader:
    """Read a downloaded guard folder without changing its historical bytes."""

    def read(self, name):
        try:
            return Path(name).read_bytes()
        except FileNotFoundError:
            return None

    def exists(self, name):
        return Path(name).is_file()


def local_folder(folder: Path, marker: str) -> Path:
    """Resolve a downloaded reference, leaving legacy direct-layout validation to the existing reader."""
    reader = LocalReader()
    if reader.read(str(folder / COMPLETE)) is None:
        return folder
    return Path(resolve(reader, str(folder), marker))


class GcsStore:
    """Use the one GCS client composed from build.sh; large artifacts stream from disk."""

    def __init__(self, client):
        self.client = client

    def read(self, name):
        return self.client.read(name)

    def exists(self, name):
        code = self.client.exists(name)
        if code not in (0, 1):
            raise Refused(f"cannot read {name} (rc {code}); refusing")
        return code == 0

    def upload(self, path, name):
        if self.client.put(str(path), name) != 0:
            raise Refused(f"upload of {name} failed")

    def create(self, name, data):
        with tempfile.TemporaryDirectory(prefix="publication-") as folder:
            path = Path(folder) / COMPLETE
            path.write_bytes(data)
            code = self.client.put(str(path), name, conflict=True)
        if code == 3:
            return "other"
        if code != 0:
            raise Refused(f"upload of {name} failed")
        return "created"


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("command", choices=("resolve", "publish"))
    parser.add_argument("prefix")
    parser.add_argument("marker", choices=MARKERS)
    parser.add_argument("commit")
    parser.add_argument("files", nargs="*", help="NAME=PATH of each artifact, in upload order")
    args = parser.parse_args(argv)
    import gcs

    store = GcsStore(gcs)
    try:
        if args.command == "resolve":
            folder = resolve(store, args.prefix, args.marker, commit=args.commit)
            if folder is None:
                return 1
        else:
            files = {}
            for entry in args.files:
                name, sep, path = entry.partition("=")
                if not sep or name in files:
                    raise Refused(f"publication artifact {entry!r} is not a unique NAME=PATH")
                files[name] = Path(path)
            folder = publish(store, args.prefix, args.marker, args.commit, files)
        print(folder)
        return 0
    except (Refused, OSError, RuntimeError) as error:
        print(str(error), file=sys.stderr, flush=True)
        return 2


if __name__ == "__main__":
    sys.exit(main())
