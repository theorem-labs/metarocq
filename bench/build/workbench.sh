# BET-2428's workbench Job (plan.md v23, G1, development tooling for T5 and T6): one builds-bet pod on H1's image that
# builds a MetaRocq tree once and then compiles, one at a time, the file sets a proof worker sends it with
# bench/workbench.py, and returns each log. render_build.py --workbench renders it: reports.sh, then this file with its
# GCS marker line (below `umask`) replaced by build.sh's block that writes /scratch/gcs.py. It runs only in its Job.
#
# Inputs (the Job's env): HOST, CHECKER, COMMIT (the tree built), IMAGE_DIGEST, INPUTS, JOBS, NODE_NAME and IN as
# build.sh's; WB_IN (gs://theorem-build-io/in/bet/bet2428/workbench) and WB_OUT
# (gs://theorem-build-io/results/BET-2428/bench/workbench); WB_SECONDS, the loop's own stop in seconds after the
# script starts (900 s before the Job's deadline), and WB_POLL, the seconds between two polls of WB_IN; BET2428_INTENT,
# the Job's intent id, names this Job's folders. An input absent, or WB_SECONDS or WB_POLL not a positive whole
# number, stops the script before any work (exit 2).
#
# The work (run by reports_run, as build.sh's):
# 1. prepare: build.sh's phases start, inputs, env, deps-check, extlib, equations and configure, with the same
#    commands and exit codes (TIMED=1 needs GNU time, so its check is not tied to a test-suite build here); the
#    extracted tree is copied to /scratch/pristine (`cp -a`) before configure.
# 2. base: `make -j"$JOBS" $TARGETS TIMED=1` in the tree (build.sh's seven TARGETS: at F the root `all` fails in
#    erasure/, which no target of the checker needs: workbench da8f74685bed's base log), its output
#    to the pod log and to base/log.txt; then base/exit.json
#    {exit, seconds, commit} and the line `workbench base exit <rc> seconds <s>`. A failed base build ends the work
#    with exit 33.
# 3. the loop, n = 1, 2, ...: WB_IN/<intent>/stop there: `workbench stop`, exit 0. Past WB_SECONDS: `workbench out of
#    time`, exit 0 (a request is not started then: its command would have no time left). WB_IN/<intent>/<n>.tar.gz
#    there: request n is processed (4.), then n + 1. Else `workbench idle <UTC time>` at most once a minute, and
#    WB_POLL seconds of sleep. Three polls in a row with a failed bucket read (an existence check, or the download of
#    a request) end the work with exit 70.
# 4. request n: the download (its sha256 printed), extracted to /scratch/wb/<n>/, the sync (5.), then its cmd run in
#    the tree with `timeout <L> bash -c "$(cat cmd)"`, L = 10,800 s or the seconds left before WB_SECONDS when fewer;
#    the output of the three to the pod log and to the request's log. Then, each create-only: <n>/log.txt,
#    <n>/outputs.tar.gz (when the request lists outputs and its cmd ran), <n>/exit.json last
#    {n, exit, seconds, tarball_sha256, cmd}; then the line `workbench <n> exit <rc> seconds <s>`. <rc> is the cmd's
#    exit (124: its time ran out), or, when it did not run, tar's exit for a tarball that does not extract or the sync's
#    (1: the request refused, the reason in the log).
# 5. the sync (/scratch/wb-helper.py, written below from the heredoc WBPY: bench/test_workbench.py runs it, and
#    bench/workbench.py takes its path rule from it): for each path of the previous request, or given or deleted by
#    this one, the tree gets the request's file, else nothing when the request deletes it, else the pristine tree's
#    file, else nothing. A file is written only where its bytes differ (an unchanged file keeps its mtime, so make
#    rebuilds only what changed), each written or removed path is printed, and /scratch/wb/state.json keeps the
#    request's paths for the next one.
#
# Objects. Read, below WB_IN/<intent>/: <n>.tar.gz and stop (bench/workbench.py writes them). Written, below
# WB_OUT/<intent>/: base/log.txt, base/exit.json, <n>/log.txt, <n>/outputs.tar.gz, <n>/exit.json.
# A request tarball holds: cmd (bash text, required); files/<path> (the whole content of each file that differs from
# COMMIT, the path relative to the repository); deleted (optional: one path a line, the files absent in the request);
# outputs (optional: one path a line, the files or directories to return: outputs.tar.gz holds those there, by their
# path, a directory with its tree, and a member missing that names the others, one a line). The sync refuses (exit 1,
# writing nothing) a path that is empty, absolute, holds a '..', '.' or empty segment, or is below .git/, a path both
# given and deleted, an outputs line `missing`, a member other than these four, a cmd absent or empty, and a list file
# that is empty, not UTF-8, or does not end with a newline.
#
# Exit codes of the work: 0 stop, or out of time; build.sh's 10 (a download failed), 11 (an input of another sha256),
# 12 (the source tarball does not extract), 13 (opam env failed), 20 to 23 (ExtLib or Equations), 30 (no tree),
# 32 (configure failed), 35 (no GNU time); 14 (the copy to /scratch/pristine failed); 33 (the base build failed);
# 4 (an upload failed); 5 (a step on the pod's own disk failed); 70 (three polls in a row with a failed read).
set -uo pipefail
umask 022
# BET2428-GCS-BLOCK
for v in HOST CHECKER COMMIT IMAGE_DIGEST INPUTS JOBS IN WB_IN WB_OUT WB_SECONDS WB_POLL BET2428_INTENT; do
  [ -n "${!v:-}" ] || { echo "$v is not set; refusing"; exit 2; }
done
for v in WB_SECONDS WB_POLL; do
  case ${!v} in
    *[!0-9]* | 0*) echo "$v is '${!v}', not a positive whole number of seconds; refusing"; exit 2 ;;
  esac
done
OUT=/scratch/out SRC=/scratch/src PRISTINE=/scratch/pristine WB_DIR=/scratch/wb
WB_GCS=/scratch/gcs.py WB_HELPER=/scratch/wb-helper.py WB_CMD_SECONDS=10800 WB_T0=$(date +%s)
mkdir -p "$OUT" "$SRC" "$WB_DIR" /scratch/in /scratch/cache
export XDG_CACHE_HOME=/scratch/cache DUNE_CACHE=disabled

cat > /scratch/wb-helper.py <<'WBPY'
"""The workbench's helper, run by python3 in the Job (workbench.sh writes it from its heredoc). Commands:

  init --state STATE                     the state of a tree no request changed: no path
  sync --request DIR --tree TREE --pristine PRISTINE --state STATE
  outputs --request DIR --tree TREE --out TARBALL
  exists GCS_PY URL                      gcs.py's exists: 0 there, 3 absent (gcs.py's 1), 2 failed, as is any exception
  base-record --exit RC --seconds S --commit C --out PATH
  request-record --n N --exit RC --seconds S --tarball-sha256 SHA --request DIR --out PATH

Exit 0: done; 1: refused, nothing written (the reason printed); 2: a failure of the disk (for sync, after its writes
began: the state then names every path of this request and the one before, so the next request puts each in place).
"""
import argparse
import io
import json
import os
import re
import runpy
import shutil
import stat
import sys
import tarfile
import time

MEMBERS = ("cmd", "files", "deleted", "outputs")
MISSING = "missing"
SHA256 = re.compile(r"[0-9a-f]{64}")
COMMIT = re.compile(r"[0-9a-f]{40}")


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
WBPY

phase() { echo "phase $1 $(date -u +%FT%TZ)"; }

put() { python3 "$WB_GCS" put "$1" "$2"; }

# wb_exists URL: 0 there, 3 absent; any other status is a failed read (python3 exits 1 on an error of its own).
wb_exists() { python3 "$WB_HELPER" exists "$WB_GCS" "$1"; }

# build.sh's main up to configure, with its commands and exit codes; the tree is copied to $PRISTINE before configure.
prepare() {
  phase start
  echo "pod=$HOSTNAME node=${NODE_NAME:-unknown} host=$HOST checker=$CHECKER commit=$COMMIT image_digest=$IMAGE_DIGEST jobs=$JOBS"
  ulimit -s unlimited || echo "ulimit -s unlimited refused"
  echo "stack soft=$(ulimit -Ss) hard=$(ulimit -Hs)"
  echo "cgroup memory.max=$(cat /sys/fs/cgroup/memory.max 2>/dev/null) cpu.max=$(cat /sys/fs/cgroup/cpu.max 2>/dev/null) nproc=$(nproc)"

  phase inputs
  while read -r sha name; do
    [ -n "$name" ] || continue
    python3 /scratch/gcs.py get "$IN/$name" "/scratch/in/$name" || { echo "download $name failed"; return 10; }
    echo "$sha  /scratch/in/$name" | sha256sum -c - || return 11
  done <<< "$INPUTS"
  tar -xzf "/scratch/in/metarocq-$COMMIT.tar.gz" -C "$SRC" || return 12
  cp -a "$SRC/metarocq" "$PRISTINE" || { echo "the copy of $SRC/metarocq to $PRISTINE failed"; return 14; }

  phase env
  export OPAMROOT=/opt/opam-root
  eval "$(opam env --root=/opt/opam-root --switch=harness --set-switch)" || return 13
  export COQBIN=/opt/opam-root/harness/bin/ PATH=/opt/opam-root/harness/bin:$PATH COQEXTRAFLAGS='-native-compiler no'
  {
    echo "rocq --version:"; rocq --version
    echo "rocq c -where: $(rocq c -where)"
    echo "ocamlfind ocamlopt -version: $(ocamlfind ocamlopt -version)"
    echo "dune: $(command -v dune) $(dune --version 2>&1)"
    echo "git: $(git --version 2>&1)"
    echo "python3: $(python3 --version 2>&1)"
    echo "/etc/bet-toolchain-fingerprint.json:"; cat /etc/bet-toolchain-fingerprint.json 2>&1
  } 2>&1 | tee "$OUT/host-facts.txt"
  COQLIB=$(rocq c -where)
  if ! command time -f '' true > /dev/null 2>&1; then
    echo "TIMED=1 needs GNU time: rocq makefile times each file with 'command time -f'"; return 35
  fi

  phase deps-check
  find /opt/opam-root -name 'Equations*' -o -name 'ExtLib*' > "$OUT/deps-find.txt" 2>&1
  echo "find /opt/opam-root -name 'Equations*' -o -name 'ExtLib*': $(wc -l < "$OUT/deps-find.txt") paths"
  head -40 "$OUT/deps-find.txt"
  need_extlib=1; grep -q '/user-contrib/ExtLib$' "$OUT/deps-find.txt" && need_extlib=0
  need_eq=1; grep -q '/user-contrib/Equations$' "$OUT/deps-find.txt" && need_eq=0
  echo "need_extlib=$need_extlib need_equations=$need_eq (COQLIB $COQLIB)"

  if [ "$need_extlib" = 1 ]; then
    phase extlib
    tar -xzf /scratch/in/ext-lib-*.tar.gz -C "$SRC" || return 20
    ( cd "$SRC/extlib" && make -j"$JOBS" theories && make install ) || return 21
  fi
  if [ "$need_eq" = 1 ]; then
    phase equations
    tar -xzf /scratch/in/equations-*.tar.gz -C "$SRC" || return 22
    ( cd "$SRC/equations" && ./configure.sh && make -j"$JOBS" && dune install rocq-equations --prefix=/opt/opam-root/harness ) || return 23
  fi

  phase configure
  cd "$SRC/metarocq" || return 30
  ./configure.sh local || return 32
}

# build.sh's TARGETS: the checker and its plugin, without erasure/ (it does not build at F on H1).
TARGETS="utils common template-rocq pcuic safechecker template-pcuic safechecker-plugin"

base() {
  local start rc seconds
  phase base
  start=$(date +%s)
  ( cd "$SRC/metarocq" && make -j"$JOBS" $TARGETS TIMED=1 ) 2>&1 | tee "$OUT/base.log"; rc=${PIPESTATUS[0]}
  seconds=$(( $(date +%s) - start ))
  put "$OUT/base.log" "$WB_OUT/$BET2428_INTENT/base/log.txt" || return 4
  python3 "$WB_HELPER" base-record --exit "$rc" --seconds "$seconds" --commit "$COMMIT" --out "$OUT/base-exit.json" || return 5
  put "$OUT/base-exit.json" "$WB_OUT/$BET2428_INTENT/base/exit.json" || return 4
  echo "workbench base exit $rc seconds $seconds"
  [ "$rc" = 0 ] || return 33
}

# request N LIMIT: request N, its cmd bounded by LIMIT seconds. 0: done, its exit.json written; 10: the download
# failed, nothing else done; 4: an upload failed; 5: a step on the pod's disk failed.
request() {
  local n=$1 limit=$2 dir=$WB_DIR/$1 tarball=$WB_DIR/$1.tar.gz log=$WB_DIR/$1.log dest=$WB_OUT/$BET2428_INTENT/$1
  local start rc sha seconds ran=0
  start=$(date +%s)
  python3 "$WB_GCS" get "$WB_IN/$BET2428_INTENT/$n.tar.gz" "$tarball" || { echo "workbench $n: the download failed"; return 10; }
  sha=$(sha256sum "$tarball") || return 5
  sha=${sha%% *}
  echo "workbench $n tarball sha256 $sha"
  mkdir "$dir" && : > "$log" || return 5
  tar -xzf "$tarball" -C "$dir" --no-same-owner 2>&1 | tee -a "$log"; rc=${PIPESTATUS[0]}
  if [ "$rc" != 0 ]; then
    echo "workbench $n: the tarball does not extract (tar exit $rc)" | tee -a "$log"
  else
    python3 "$WB_HELPER" sync --request "$dir" --tree "$SRC/metarocq" --pristine "$PRISTINE" --state "$WB_DIR/state.json" 2>&1 | tee -a "$log"; rc=${PIPESTATUS[0]}
  fi
  if [ "$rc" = 0 ]; then
    ran=1
    echo "workbench $n cmd, at most $limit s" | tee -a "$log"
    ( cd "$SRC/metarocq" && timeout "$limit" bash -c "$(cat "$dir/cmd")" < /dev/null ) 2>&1 | tee -a "$log"; rc=${PIPESTATUS[0]}
  fi
  seconds=$(( $(date +%s) - start ))
  put "$log" "$dest/log.txt" || return 4
  if [ "$ran" = 1 ] && [ -e "$dir/outputs" ]; then
    python3 "$WB_HELPER" outputs --request "$dir" --tree "$SRC/metarocq" --out "$WB_DIR/$n.outputs.tar.gz" || return 5
    put "$WB_DIR/$n.outputs.tar.gz" "$dest/outputs.tar.gz" || return 4
  fi
  python3 "$WB_HELPER" request-record --n "$n" --exit "$rc" --seconds "$seconds" --tarball-sha256 "$sha" \
    --request "$dir" --out "$WB_DIR/$n.exit.json" || return 5
  put "$WB_DIR/$n.exit.json" "$dest/exit.json" || return 4
  echo "workbench $n exit $rc seconds $seconds"
}

loop() {
  local n=1 failed=0 idle_at=0 rc now left
  while :; do
    wb_exists "$WB_IN/$BET2428_INTENT/stop"; rc=$?
    if [ "$rc" = 0 ]; then echo "workbench stop"; return 0; fi
    now=$(date +%s); left=$(( WB_SECONDS - (now - WB_T0) ))
    if [ "$rc" = 3 ]; then
      if [ "$left" -le 0 ]; then echo "workbench out of time"; return 0; fi
      wb_exists "$WB_IN/$BET2428_INTENT/$n.tar.gz"; rc=$?
    fi
    case $rc in
      0)
        request "$n" $(( left < WB_CMD_SECONDS ? left : WB_CMD_SECONDS )); rc=$?
        case $rc in
          0) n=$((n + 1)); failed=0 ;;
          10) failed=$((failed + 1)) ;;
          *) return "$rc" ;;
        esac ;;
      3)
        failed=0
        if (( now - idle_at >= 60 )); then echo "workbench idle $(date -u +%FT%TZ)"; idle_at=$now; fi ;;
      *) failed=$((failed + 1)) ;;
    esac
    if [ "$failed" -ge 3 ]; then
      echo "workbench: three polls in a row with a failed bucket read (request $n): stopping"; return 70
    fi
    [ "$rc" = 0 ] && [ "$failed" = 0 ] || sleep "$WB_POLL"
  done
}

# The pod's work, which reports_run runs in the background beside the beat loop.
work() {
  prepare || exit
  base || exit
  python3 "$WB_HELPER" init --state "$WB_DIR/state.json" || exit 5
  loop
  exit
}

reports_begin
reports_run work
