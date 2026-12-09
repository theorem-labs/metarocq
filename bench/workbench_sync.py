"""The workbench's helper, imported by the host and staged unchanged for python3 in the Job. Commands:

  init --state STATE                     the state of a tree no request changed: no path
  sync --request DIR --tree TREE --pristine PRISTINE --state STATE
  outputs --request DIR --tree TREE --out TARBALL
  exists GCS_PY URL                      gcs.py's exists: 0 there, 3 absent (gcs.py's 1), 2 failed, as is any exception
  base-record --exit RC --seconds S --commit C --out PATH
  request-record --n N --exit RC --seconds S --tarball-sha256 SHA --request DIR --out PATH
  disk --when before|after --limit BYTES --root NAME=PATH [--root NAME=PATH]...

Exit 0: done; 1: refused, nothing written (the reason printed); 2: a failure of the disk (for sync, after its writes
began: the state then names every path of this request and the one before, so the next request puts each in place).
disk, the workbench's disk guard, prints one line ``disk <when>: <JSON>`` and exits 0 when the total is known and at
most BYTES, 3 when it is above BYTES, 2 when it is unknown (python3's own 1, an uncaught error, is no answer either).
"""
import argparse
import io
import json
import os
import re
import runpy
import shutil
import stat
import subprocess
import sys
import tarfile
import time

MEMBERS = ("cmd", "files", "deleted", "outputs")
MISSING = "missing"
SHA256 = re.compile(r"[0-9a-f]{64}")
COMMIT = re.compile(r"[0-9a-f]{40}")
#: The seconds one ``du`` of the disk guard has: a du that takes longer is a measurement that failed.
DU_SECONDS = 600
#: The disk guard's exits: the total known and at most the limit, above it, unknown.
DISK_OK, DISK_ABOVE, DISK_UNKNOWN = 0, 3, 2
#: What the disk guard's du must not read: a root that holds one of these (``/`` holds both) leaves the total unknown.
PSEUDO = ("/proc", "/sys")


class Refused(Exception):
    pass


def path_refusal(path):
    """Why ``path`` is not a path a request may name (relative to the repository, in canonical form), or None."""
    if not isinstance(path, str) or not path:
        return "is empty"
    if "\0" in path or "\n" in path:
        return "holds a NUL or a newline"
    if path.startswith("/"):
        return "is absolute"
    parts = path.split("/")
    if ".." in parts:
        return "holds a '..' segment"
    if parts[0] == ".git":
        return "is below .git/"
    if "" in parts or "." in parts:
        return "holds an empty or '.' segment"
    return None


def check_path(path, what):
    why = path_refusal(path)
    if why is not None:
        raise Refused(f"{what} {path!r} {why}")


def _lstat(path):
    try:
        return os.lstat(path)
    except FileNotFoundError:
        return None


def entry(root, path, what):
    """('file', None) for a regular file at ``root``/``path``, ('absent', None), or ('blocked', prefix) where a parent
    of it is a file; Refused for a symbolic link on the way, or a directory or another kind at the end."""
    parts = path.split("/")
    for i in range(1, len(parts)):
        prefix = "/".join(parts[:i])
        st = _lstat(os.path.join(root, prefix))
        if st is None:
            return "absent", None
        if stat.S_ISLNK(st.st_mode):
            raise Refused(f"{what} {path!r}: {prefix} is a symbolic link")
        if not stat.S_ISDIR(st.st_mode):
            return "blocked", prefix
    st = _lstat(os.path.join(root, path))
    if st is None:
        return "absent", None
    if not stat.S_ISREG(st.st_mode):
        raise Refused(f"{what} {path!r} is not a regular file")
    return "file", None


def _read(path):
    with open(path, "rb") as handle:
        return handle.read()


def _text(path, what):
    try:
        return _read(path).decode("utf-8")
    except UnicodeDecodeError:
        raise Refused(f"{what} is not UTF-8") from None


def _lines(request, name):
    """The paths of the request's list ``name`` (deleted, outputs), or None when it has none."""
    path = os.path.join(request, name)
    st = _lstat(path)
    if st is None:
        return None
    what = f"the request's {name}"
    if not stat.S_ISREG(st.st_mode):
        raise Refused(f"{what} is not a regular file")
    text = _text(path, what)
    if not text:
        raise Refused(f"{what} is empty (a request without {name} leaves it out)")
    if not text.endswith("\n"):
        raise Refused(f"{what} does not end with a newline")
    paths = text[:-1].split("\n")
    seen = set()
    for item in paths:
        check_path(item, f"{what} line")
        if item in seen:
            raise Refused(f"{what} lists {item!r} twice")
        seen.add(item)
    return paths


def _raise(error):
    raise error


def _request_files(request):
    """The request's files by path: each regular file below files/, by its path there."""
    top = os.path.join(request, "files")
    st = _lstat(top)
    if st is None:
        return {}
    if not stat.S_ISDIR(st.st_mode):
        raise Refused("the request's files is not a directory")
    found = {}
    for directory, dirs, names in os.walk(top, onerror=_raise):
        for name in sorted(dirs + names):
            full = os.path.join(directory, name)
            rel = os.path.relpath(full, top).replace(os.sep, "/")
            mode = os.lstat(full).st_mode
            if stat.S_ISDIR(mode):
                continue
            if not stat.S_ISREG(mode):
                raise Refused(f"the request's files/{rel} is not a regular file")
            check_path(rel, "the request's file")
            found[rel] = full
    return found


class Request:
    def __init__(self, cmd, files, deleted, outputs):
        self.cmd, self.files, self.deleted, self.outputs = cmd, files, deleted, outputs


def read_request(request):
    st = _lstat(request)
    if st is None or not stat.S_ISDIR(st.st_mode):
        raise Refused(f"the request {request} is not a directory")
    others = sorted(set(os.listdir(request)) - set(MEMBERS))
    if others:
        raise Refused(f"the request holds {', '.join(others)}: a request holds only cmd, files/, deleted and outputs")
    st = _lstat(os.path.join(request, "cmd"))
    if st is None:
        raise Refused("the request has no cmd")
    if not stat.S_ISREG(st.st_mode):
        raise Refused("the request's cmd is not a regular file")
    cmd = _text(os.path.join(request, "cmd"), "the request's cmd")
    if not cmd.strip():
        raise Refused("the request's cmd is empty")
    files = _request_files(request)
    deleted = _lines(request, "deleted") or []
    outputs = _lines(request, "outputs")
    if outputs is not None and MISSING in outputs:
        raise Refused(f"the request's outputs line {MISSING!r} is the name of the member that lists the missing outputs")
    both = sorted(set(files) & set(deleted))
    if both:
        raise Refused(f"the request both gives and deletes {', '.join(both)}")
    return Request(cmd, files, deleted, outputs)


def read_state(state):
    st = _lstat(state)
    if st is None:
        raise Refused(f"{state} is absent: the workbench writes it before the first request")
    try:
        doc = json.loads(_read(state))
    except ValueError as error:
        raise Refused(f"{state} is not JSON: {error}") from None
    paths = doc.get("paths") if isinstance(doc, dict) and set(doc) == {"paths"} else None
    if not isinstance(paths, list) or paths != sorted(set(paths)) or not all(isinstance(p, str) for p in paths):
        raise Refused(f"{state} is not {{\"paths\": [sorted paths]}}")
    for item in paths:
        check_path(item, f"{state} names")
    return set(paths)


def write_state(state, paths):
    tmp = state + ".tmp"
    with open(tmp, "w", encoding="utf-8") as handle:
        handle.write(json.dumps({"paths": sorted(paths)}) + "\n")
    os.replace(tmp, state)


def sync(args):
    try:
        request = read_request(args.request)
        previous = read_state(args.state)
        paths = sorted(previous | set(request.files) | set(request.deleted))
        plan, unchanged = [], 0
        for path in paths:
            source = desired = None
            if path in request.files:
                source = request.files[path]
            elif path not in request.deleted and entry(args.pristine, path, "the pristine tree's")[0] == "file":
                source = os.path.join(args.pristine, path)
            if source is not None:
                desired = _read(source)
            kind, where = entry(args.tree, path, "the tree's")
            if kind == "blocked" and desired is not None:
                raise Refused(f"{path!r} cannot be written: {where} is a file in the tree")
            current = _read(os.path.join(args.tree, path)) if kind == "file" else None
            if current == desired:
                unchanged += 1
            else:
                plan.append((path, source, desired))
    except OSError as error:
        raise Refused(f"a read failed: {error}") from None
    written = removed = 0
    try:
        write_state(args.state, paths)
        for path, source, desired in plan:
            target = os.path.join(args.tree, path)
            if desired is None:
                os.unlink(target)
                removed += 1
                print(f"sync: removed {path}", flush=True)
                continue
            created = not os.path.lexists(target)
            os.makedirs(os.path.dirname(target), exist_ok=True)
            with open(target, "wb") as handle:
                handle.write(desired)
            if created:
                shutil.copymode(source, target)
            written += 1
            print(f"sync: wrote {path}", flush=True)
        write_state(args.state, set(request.files) | set(request.deleted))
    except OSError as error:
        print(f"sync: failed after its writes began: {error}", flush=True)
        return 2
    print(f"sync: {written} written, {removed} removed, {unchanged} unchanged of {len(paths)} paths", flush=True)
    return 0


def outputs(args):
    try:
        request = read_request(args.request)
    except OSError as error:
        raise Refused(f"a read failed: {error}") from None
    if request.outputs is None:
        raise Refused("the request lists no outputs")
    missing = []
    try:
        with tarfile.open(args.out, "x:gz") as tar:
            for path in request.outputs:
                full = os.path.join(args.tree, path)
                if os.path.lexists(full):
                    tar.add(full, arcname=path)
                else:
                    missing.append(path)
            data = "".join(item + "\n" for item in missing).encode("utf-8")
            info = tarfile.TarInfo(MISSING)
            info.size, info.mode, info.mtime = len(data), 0o644, int(time.time())
            tar.addfile(info, io.BytesIO(data))
    except OSError as error:
        print(f"outputs: {args.out} was not made: {error}", flush=True)
        return 2
    print(f"outputs: {len(request.outputs) - len(missing)} of {len(request.outputs)} in {args.out}; missing: "
          f"{', '.join(missing) or 'none'}", flush=True)
    return 0


def exists(args):
    saved = sys.argv
    sys.argv = [args.gcs, "exists", args.url]
    try:
        runpy.run_path(args.gcs, run_name="__main__")
    except SystemExit as stop:
        # 3, not gcs.py's 1, for an absent object: python3 itself exits 1 on an uncaught error, which is no answer.
        return {0: 0, 1: 3}.get(stop.code, 2) if not isinstance(stop.code, bool) else 2
    except Exception as error:  # a failed token or connection: a failed read, never an absent object
        print(f"gcs exists {args.url}: {type(error).__name__}: {error}", file=sys.stderr, flush=True)
        return 2
    finally:
        sys.argv = saved
    print(f"gcs exists {args.url}: {args.gcs} ended without an exit code", file=sys.stderr, flush=True)
    return 2


def _write_json(path, doc):
    try:
        with open(path, "x", encoding="utf-8") as handle:
            handle.write(json.dumps(doc, indent=2) + "\n")
    except OSError as error:
        print(f"{path} was not written: {error}", flush=True)
        return 2
    return 0


def init(args):
    try:
        if os.path.lexists(args.state):
            raise Refused(f"{args.state} exists already")
        write_state(args.state, set())
    except OSError as error:
        print(f"{args.state} was not written: {error}", flush=True)
        return 2
    return 0


def base_record(args):
    if not COMMIT.fullmatch(args.commit):
        raise Refused(f"--commit {args.commit!r} is not 40 lower-case hex")
    return _write_json(args.out, {"exit": args.exit, "seconds": args.seconds, "commit": args.commit})


def request_record(args):
    if not SHA256.fullmatch(args.tarball_sha256):
        raise Refused(f"--tarball-sha256 {args.tarball_sha256!r} is not 64 lower-case hex")
    path, cmd = os.path.join(args.request, "cmd"), None
    st = _lstat(path)
    if st is not None and stat.S_ISREG(st.st_mode):
        try:
            cmd = _read(path).decode("utf-8")
        except (OSError, UnicodeDecodeError):
            cmd = None
    doc = {"n": args.n, "exit": args.exit, "seconds": args.seconds, "tarball_sha256": args.tarball_sha256, "cmd": cmd}
    return _write_json(args.out, doc)


def _named_root(text):
    name, sep, path = text.partition("=")
    if not sep or not name:
        raise argparse.ArgumentTypeError(f"{text!r} is not NAME=PATH")
    return name, path


def _bytes(text):
    value = int(text)
    if value < 0:
        raise argparse.ArgumentTypeError(f"{text} is not a number of bytes")
    return value


def _directory(name, given):
    """The real path of the root ``name``, the directory ``given``; Refused for anything else, and for a directory
    that holds /proc or /sys."""
    if not given:
        raise Refused(f"{name} names no directory")
    path = os.path.realpath(given)
    try:
        st = os.stat(path)
    except OSError as error:
        raise Refused(f"{name} {given}: {error.strerror or error}") from None
    if not stat.S_ISDIR(st.st_mode):
        raise Refused(f"{name} {given} is not a directory")
    held = [pseudo for pseudo in PSEUDO if _counts(path, pseudo)]
    if held:
        raise Refused(f"{name} {given} holds {' and '.join(held)}: du of it would read them")
    return path


def _counts(outer, inner):
    """Whether ``du -sb`` of ``outer`` counts ``inner`` (each a real path): ``inner`` is ``outer`` or below it, on any
    file system (du without -x goes into each)."""
    return inner == outer or inner.startswith(outer.rstrip("/") + "/")


def _du(path):
    """The bytes ``du -sb`` gives ``path`` (apparent sizes, every file system below it); Refused for an exit other than
    0, any message, or an output other than its one line of the bytes, a tab and the path."""
    argv = ["du", "-sb", "--", path]
    what = " ".join(argv)
    try:
        done = subprocess.run(argv, capture_output=True, timeout=DU_SECONDS, stdin=subprocess.DEVNULL)
    except (OSError, subprocess.TimeoutExpired) as error:
        raise Refused(f"{what} did not finish: {error}") from None
    message = done.stderr.decode("utf-8", "replace").strip()
    if done.returncode != 0 or message:
        raise Refused(f"{what} exited {done.returncode}: {message.splitlines()[-1] if message else 'no message'}")
    match = re.fullmatch(rb"([0-9]+)\t(.*)\n", done.stdout, re.S)
    if match is None or match.group(2) != os.fsencode(path):
        raise Refused(f"{what} printed {done.stdout[:200]!r}, not one line of the bytes, a tab and {path}")
    return int(match.group(1))


def disk(args):
    """The disk guard: ``du -sb`` of each root no other root counts (a root that another counts, the same directory
    or one below it, names that one instead), and their total against ``--limit``."""
    roots, total, error = [], None, None
    try:
        found = [(name, _directory(name, given)) for name, given in args.root]
        measured, within = [], {}
        for i in sorted(range(len(found)), key=lambda i: len(found[i][1])):
            by = next((j for j in measured if _counts(found[j][1], found[i][1])), None)
            if by is None:
                measured.append(i)
            else:
                within[i] = found[by][0]
        roots = [{"name": name, "path": path, **({"within": within[i]} if i in within else {})}
                 for i, (name, path) in enumerate(found)]
        for root in roots:
            if "within" not in root:
                root["bytes"] = _du(root["path"])
        total = sum(root.get("bytes", 0) for root in roots)
    except Refused as refusal:
        error = str(refusal)
    except OSError as failure:
        error = f"a read failed: {failure}"
    doc = {"limit": args.limit, "total": total, "roots": roots, "error": error}
    print(f"disk {args.when}: {json.dumps(doc)}", flush=True)
    if error is not None:
        return DISK_UNKNOWN
    return DISK_ABOVE if total > args.limit else DISK_OK


def parser():
    top = argparse.ArgumentParser(prog="wb-helper.py")
    commands = top.add_subparsers(dest="command", required=True)
    for name, run, flags in (
        ("init", init, ("state",)),
        ("sync", sync, ("request", "tree", "pristine", "state")),
        ("outputs", outputs, ("request", "tree", "out")),
        ("base-record", base_record, ("commit", "out")),
        ("request-record", request_record, ("tarball-sha256", "request", "out")),
    ):
        command = commands.add_parser(name)
        command.set_defaults(run=run)
        for flag in flags:
            command.add_argument(f"--{flag}", required=True)
        if name.endswith("-record"):
            for flag in (("n", "exit", "seconds") if name == "request-record" else ("exit", "seconds")):
                command.add_argument(f"--{flag}", type=int, required=True)
    command = commands.add_parser("exists")
    command.set_defaults(run=exists)
    command.add_argument("gcs")
    command.add_argument("url")
    command = commands.add_parser("disk")
    command.set_defaults(run=disk)
    command.add_argument("--when", choices=("before", "after"), required=True)
    command.add_argument("--limit", type=_bytes, required=True)
    command.add_argument("--root", type=_named_root, action="append", required=True)
    return top


def main(argv=None):
    args = parser().parse_args(argv)
    try:
        return args.run(args)
    except Refused as refusal:
        print(f"{args.command}: refused: {refusal}", flush=True)
        return 1


if __name__ == "__main__":
    sys.exit(main())