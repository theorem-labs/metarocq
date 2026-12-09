"""Tests of ``workbench.py`` and of ``build/workbench.sh``'s helper, request and loop (plan.md v23, G1).

Inputs as production makes them: the helper is the staged workbench_sync.py module,
written out and run with ``python3`` on temporary trees, as the Job runs it; each request is the tarball that
``workbench.request_tarball`` (send's writer) makes, extracted with GNU tar as the Job extracts it. send's and wait's
jj, gcloud and kubectl are fakes that answer in the shapes those tools print: jj 0.46's ``diff --name-only`` and
``--summary`` (measured on a scratch repository, 2026-12-06), gcloud 594's wording for an absent object and a failed
precondition, and the builds-bet pod list of ``fixtures/nodes/pods-builds-bet.json``. A wait test that needs exact
seconds gives wait a fake clock. A wait test that reads the log again gives wait a sleep that records each pause: no
test sleeps. workbench.sh's ``request`` and ``loop`` run in bash with a local folder as the bucket
(a stand-in for gcs.py with its command line and exit codes) and stand-ins for ``timeout``, ``sleep``, ``date`` and
``opam var root``: no test reaches gs:// or a cluster, makes a process group or sends a signal. The disk guard measures
small folders each test makes (its emptyDir, HOME, TMPDIR and opam root) and ``/usr/bin``, a directory of the image; a
fake ``du`` prints the shapes it refuses and stands in where a root of ``/`` is refused, so no test reads ``/``. The
core-file test reads ``ulimit`` in a child that exits normally: no test aborts a process.
"""

from __future__ import annotations

import hashlib
import io
import json
import os
import re
import shutil
import stat
import subprocess
import tarfile
from pathlib import Path

import pytest

import workbench as wb
import workbench_sync

BENCH = Path(__file__).resolve().parent
SCRIPT = BENCH / "build" / "workbench.sh"
#: The intent of the builds-bet pod in fixtures/nodes/pods-builds-bet.json.
INTENT = "4139180d3aa1"
POD = "bet2428-bench-build-cd5d0867a126-lcw62-7lh9c"
F = "66799c56d6f73adcaef876c1328b96e2180c5837"
IN = f"gs://theorem-build-io/in/bet/bet2428/workbench/{INTENT}/"
OUT = f"gs://theorem-build-io/results/BET-2428/bench/workbench/{INTENT}/"
OLD = 1_000_000_000
PRISTINE = {
    "README.md": "readme\n",
    "configure.sh": "#!/bin/sh\necho configured\n",
    "pcuic/theories/A.v": "Definition a := 1.\n",
    "pcuic/theories/B.v": "Definition b := 2.\n",
}
A, B = "pcuic/theories/A.v", "pcuic/theories/B.v"
#: gcloud's own wording (gcloud 594: command_lib/storage/list_util.py, name_expansion.py; grade_stage's write tests).
LS_NONE = b"ERROR: (gcloud.storage.ls) One or more URLs matched no objects.\n"
PRECONDITION = (b"ERROR: (gcloud.storage.cp) HTTPError 412: At least one of the pre-conditions you specified did not "
                b"hold.\n")


def cat_none(url: str) -> bytes:
    return f"ERROR: (gcloud.storage.cat) The following URLs matched no objects or files:\n-{url}\n".encode()


def write_tree(root: Path, files: dict) -> None:
    for path, text in files.items():
        (root / path).parent.mkdir(parents=True, exist_ok=True)
        (root / path).write_text(text)


def snapshot(root: Path) -> dict:
    """Each file below ``root`` by path: its bytes, mode and mtime."""
    found = {}
    for path in sorted(root.rglob("*")):
        if path.is_file():
            st = path.stat()
            found[path.relative_to(root).as_posix()] = (path.read_bytes(), st.st_mode, st.st_mtime_ns)
    return found


@pytest.fixture
def helper(tmp_path) -> Path:
    """The exact module bytes staged for the Job."""
    path = tmp_path / "wb-helper.py"
    path.write_bytes(Path(workbench_sync.__file__).read_bytes())
    return path


def run_helper(helper: Path, *args) -> subprocess.CompletedProcess:
    return subprocess.run(["python3", str(helper), *map(str, args)], capture_output=True, text=True, timeout=60,
                          stdin=subprocess.DEVNULL)


class Trees:
    """The pristine tree, the workbench's tree (a copy, every file's mtime set to ``OLD``) and the sync's state."""

    def __init__(self, tmp_path: Path, helper: Path):
        self.tmp, self.helper = tmp_path, helper
        self.pristine, self.tree, self.state = tmp_path / "pristine", tmp_path / "tree", tmp_path / "state.json"
        write_tree(self.pristine, PRISTINE)
        (self.pristine / "configure.sh").chmod(0o755)
        shutil.copytree(self.pristine, self.tree)
        for path in self.tree.rglob("*"):
            if path.is_file():
                os.utime(path, (OLD, OLD))
        done = run_helper(helper, "init", "--state", self.state)
        assert (done.returncode, done.stdout, done.stderr) == (0, "", "")
        self.count = 0

    def request(self, *, files=None, deleted=(), outputs=(), cmd: str | None = "make\n") -> Path:
        """A request as the Job meets it: send's tarball of a working copy holding ``files``, extracted by tar."""
        self.count += 1
        work = self.tmp / f"work{self.count}"
        work.mkdir()
        write_tree(work, files or {})
        split = wb.Split(sorted(files or {}), list(deleted), [])
        data = wb.request_tarball(cmd or "unused\n", work, split, list(outputs))
        tarball = self.tmp / f"{self.count}.tar.gz"
        tarball.write_bytes(data)
        folder = self.tmp / f"wb{self.count}"
        folder.mkdir()
        subprocess.run(["tar", "-xzf", str(tarball), "-C", str(folder), "--no-same-owner"], check=True, timeout=60,
                       stdin=subprocess.DEVNULL)
        if cmd is None:
            (folder / "cmd").unlink()
        return folder

    def sync(self, folder: Path) -> subprocess.CompletedProcess:
        return run_helper(self.helper, "sync", "--request", folder, "--tree", self.tree, "--pristine", self.pristine,
                          "--state", self.state)

    def paths(self) -> list:
        return json.loads(self.state.read_text())["paths"]


@pytest.fixture
def trees(tmp_path, helper) -> Trees:
    return Trees(tmp_path, helper)


# --- the sync, one test a row -----------------------------------------------------------------------------------------


def test_sync_writes_a_file_that_differs(trees):
    done = trees.sync(trees.request(files={A: "Definition a := 10.\n"}))
    assert (done.returncode, done.stderr) == (0, "")
    assert done.stdout.splitlines() == [f"sync: wrote {A}", "sync: 1 written, 0 removed, 0 unchanged of 1 paths"]
    assert (trees.tree / A).read_text() == "Definition a := 10.\n"
    assert (trees.tree / A).stat().st_mtime > OLD
    assert trees.paths() == [A]


def test_sync_keeps_an_unchanged_file_and_its_mtime(trees):
    before = snapshot(trees.tree)
    done = trees.sync(trees.request(files={A: PRISTINE[A], "README.md": "readme, changed\n"}))
    assert (done.returncode, done.stderr) == (0, "")
    assert done.stdout.splitlines() == ["sync: wrote README.md", "sync: 1 written, 0 removed, 1 unchanged of 2 paths"]
    after = snapshot(trees.tree)
    assert after[A] == before[A] and after[A][2] == OLD * 10**9
    assert trees.paths() == ["README.md", A]


def test_sync_restores_a_path_the_next_request_drops(trees):
    assert trees.sync(trees.request(files={A: "Definition a := 10.\n"})).returncode == 0
    done = trees.sync(trees.request(files={B: "Definition b := 20.\n"}))
    assert (done.returncode, done.stderr) == (0, "")
    assert done.stdout.splitlines() == [f"sync: wrote {A}", f"sync: wrote {B}",
                                        "sync: 2 written, 0 removed, 0 unchanged of 2 paths"]
    assert (trees.tree / A).read_text() == PRISTINE[A]
    assert (trees.tree / A).stat().st_mtime > OLD  # restored is changed again: make rebuilds it
    assert trees.paths() == [B]


def test_sync_removes_a_deleted_file(trees):
    done = trees.sync(trees.request(deleted=["README.md"]))
    assert (done.returncode, done.stderr) == (0, "")
    assert done.stdout.splitlines() == ["sync: removed README.md", "sync: 0 written, 1 removed, 0 unchanged of 1 paths"]
    assert not (trees.tree / "README.md").exists()
    assert trees.paths() == ["README.md"]
    done = trees.sync(trees.request())  # dropped by the next request: back to the pristine file, with its mode
    assert done.stdout.splitlines() == ["sync: wrote README.md", "sync: 1 written, 0 removed, 0 unchanged of 1 paths"]
    assert snapshot(trees.tree)["README.md"][:2] == snapshot(trees.pristine)["README.md"][:2]


def test_sync_removes_a_dropped_path_the_pristine_tree_lacks(trees):
    assert trees.sync(trees.request(files={"pcuic/theories/C.v": "Definition c := 3.\n"})).returncode == 0
    assert (trees.tree / "pcuic/theories/C.v").exists()
    done = trees.sync(trees.request())
    assert (done.returncode, done.stderr) == (0, "")
    assert done.stdout.splitlines() == ["sync: removed pcuic/theories/C.v",
                                        "sync: 0 written, 1 removed, 0 unchanged of 1 paths"]
    assert not (trees.tree / "pcuic/theories/C.v").exists()
    assert snapshot(trees.tree).keys() == snapshot(trees.pristine).keys()
    assert trees.paths() == []


@pytest.mark.parametrize(
    "case, request_args, reason",
    [
        ("absolute", dict(deleted=["/etc/hosts"]), "the request's deleted line '/etc/hosts' is absolute"),
        ("a '..' segment", dict(deleted=["pcuic/../README.md"]),
         "the request's deleted line 'pcuic/../README.md' holds a '..' segment"),
        ("below .git/", dict(files={".git/config": "[core]\n"}), "the request's file '.git/config' is below .git/"),
        ("given and deleted", dict(files={A: "Definition a := 10.\n"}, deleted=[A]),
         f"the request both gives and deletes {A}"),
        ("no cmd", dict(files={A: "Definition a := 10.\n"}, cmd=None), "the request has no cmd"),
        ("an empty cmd", dict(cmd=" \n"), "the request's cmd is empty"),
        ("a '.' segment", dict(outputs=["./out"]), "the request's outputs line './out' holds an empty or '.' segment"),
    ],
)
def test_sync_refuses_and_writes_nothing(trees, case, request_args, reason):
    assert trees.sync(trees.request(files={B: "Definition b := 20.\n"})).returncode == 0
    tree, state = snapshot(trees.tree), trees.state.read_bytes()
    done = trees.sync(trees.request(**request_args))
    assert (done.returncode, done.stdout, done.stderr) == (1, f"sync: refused: {reason}\n", "")
    assert (snapshot(trees.tree), trees.state.read_bytes()) == (tree, state)


def test_sync_refuses_without_its_state(trees):
    trees.state.unlink()
    done = trees.sync(trees.request(files={A: "Definition a := 10.\n"}))
    assert (done.returncode, done.stdout) == (1, f"sync: refused: {trees.state} is absent: the workbench writes it "
                                                 "before the first request\n")
    assert (trees.tree / A).read_text() == PRISTINE[A]


def test_outputs_holds_files_a_directory_tree_and_missing(trees, tmp_path):
    folder = trees.request(outputs=["README.md", "pcuic/theories", "absent.v"])
    out = tmp_path / "outputs.tar.gz"
    done = run_helper(trees.helper, "outputs", "--request", folder, "--tree", trees.tree, "--out", out)
    assert (done.returncode, done.stderr) == (0, "")
    assert done.stdout == f"outputs: 2 of 3 in {out}; missing: absent.v\n"
    with tarfile.open(out) as tar:
        assert tar.getnames() == ["README.md", "pcuic/theories", A, B, "missing"]
        assert tar.extractfile(A).read() == PRISTINE[A].encode()
        assert tar.extractfile("missing").read() == b"absent.v\n"


@pytest.mark.parametrize(
    "body, code",
    [("sys.exit(0)", 0), ("sys.exit(1)", 3), ("sys.exit(2)", 2),
     ("raise OSError('[Errno -3] Temporary failure in name resolution')", 2)],
)
def test_exists_reads_an_error_as_a_failed_read(helper, tmp_path, body, code):
    """gcs.py's 1 (404) is the helper's 3, so that python3's own 1 (an uncaught error) is never read as absent."""
    gcs = tmp_path / "gcs.py"
    gcs.write_text(f"import sys\n{body}\n")
    done = run_helper(helper, "exists", gcs, IN + "stop")
    assert done.returncode == code
    if code == 2 and "OSError" in body:
        assert done.stderr == f"gcs exists {IN}stop: OSError: [Errno -3] Temporary failure in name resolution\n"


# --- workbench.sh's request and loop, in bash ---------------------------------------------------------------------

#: gcs.py's command line (exists, get, put) and exit codes over a local folder ($FAKE_BUCKET) as the bucket; each put
#: is create-only and is logged in $FAKE_BUCKET.puts.
FAKE_GCS = r'''import os, shutil, sys
root = os.environ["FAKE_BUCKET"]
def local(url):
    assert url.startswith("gs://"), url
    return os.path.join(root, url[5:])
cmd = sys.argv[1]
if cmd == "exists":
    if os.environ.get("FAKE_FAIL"):
        raise OSError("[Errno -3] Temporary failure in name resolution")
    sys.exit(0 if os.path.exists(local(sys.argv[2])) else 1)
if cmd == "get":
    if not os.path.exists(local(sys.argv[2])):
        print(f"gcs get {sys.argv[2]}: HTTP 404", file=sys.stderr)
        sys.exit(1)
    shutil.copyfile(local(sys.argv[2]), sys.argv[3])
    print(f"downloaded {sys.argv[2]}")
    sys.exit(0)
if cmd == "put":
    if os.path.exists(local(sys.argv[3])):
        print(f"gcs put {sys.argv[3]}: HTTP 412", file=sys.stderr)
        sys.exit(1)
    os.makedirs(os.path.dirname(local(sys.argv[3])), exist_ok=True)
    shutil.copyfile(sys.argv[2], local(sys.argv[3]))
    with open(root + ".puts", "a") as log:
        log.write(sys.argv[3] + "\n")
    print(f"uploaded {sys.argv[3]}")
    sys.exit(0)
sys.exit(9)
'''


def functions(*names: str) -> str:
    """The definitions of workbench.sh's shell functions ``names``, as written there."""
    text = SCRIPT.read_text(encoding="utf-8")
    found = []
    for name in names:
        match = re.search(rf"^{name}\(\) \{{ [^\n]* \}}$", text, re.M) or re.search(
            rf"^{name}\(\) \{{\n.*?^\}}$", text, re.M | re.S)
        assert match, name
        found.append(match.group(0))
    return "\n".join(found) + "\n"


#: workbench.sh's request functions with the disk guard's and the removal's.
REQUEST = ("put", "wb_exists", "core_limit", "disk_use", "cleanup", "request", "loop")
#: workbench.sh's WB_DISK_LIMIT: 32 GiB.
LIMIT = 34_359_738_368


class Bench:
    """workbench.sh's request folder layout over a local bucket: its emptyDir (``scratch``: the request folders, the
    tree and the pristine copy), its HOME, TMPDIR and opam root, each a small folder of its own, and its helper."""

    def __init__(self, tmp_path: Path, helper: Path):
        self.tmp, self.helper = tmp_path, helper
        self.bucket, self.scratch = tmp_path / "bucket", tmp_path / "scratch"
        self.wb, self.src = self.scratch / "wb", self.scratch / "src"
        self.pristine, self.tree = self.scratch / "pristine", self.scratch / "src" / "metarocq"
        self.home, self.tmpdir, self.opam = tmp_path / "home", tmp_path / "tmp", tmp_path / "opam-root"
        for folder in (self.bucket, self.wb, self.home, self.tmpdir, self.opam):
            folder.mkdir(parents=True)
        write_tree(self.pristine, PRISTINE)
        shutil.copytree(self.pristine, self.tree)
        (tmp_path / "gcs.py").write_text(FAKE_GCS)
        assert run_helper(helper, "init", "--state", self.wb / "state.json").returncode == 0

    def roots(self) -> dict:
        """The disk guard's roots, by name, as workbench.sh gives them."""
        return {"scratch": self.scratch, "HOME": self.home, "TMPDIR": self.tmpdir, "opam-root": self.opam}

    def object(self, url: str) -> Path:
        return self.bucket / url[len("gs://"):]

    def put_request(self, n: int, *, cmd: str, files=None, deleted=(), outputs=()) -> bytes:
        """Request ``n`` in the bucket: send's tarball of a working copy holding ``files``."""
        work = self.tmp / f"work{n}"
        work.mkdir()
        write_tree(work, files or {})
        data = wb.request_tarball(cmd, work, wb.Split(sorted(files or {}), list(deleted), []), list(outputs))
        target = self.object(f"{IN}{n}.tar.gz")
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(data)
        return data

    def run(self, body: str, *, names=REQUEST, env=None, core=True) -> subprocess.CompletedProcess:
        program = (
            "set -uo pipefail\n"
            f"WB_GCS={self.tmp}/gcs.py WB_HELPER={self.helper} WB_DIR={self.wb} SRC={self.src} PRISTINE={self.pristine}\n"
            "WB_IN=gs://theorem-build-io/in/bet/bet2428/workbench "
            "WB_OUT=gs://theorem-build-io/results/BET-2428/bench/workbench\n"
            f"BET2428_INTENT={INTENT} WB_SECONDS=13500 WB_POLL=15 WB_CMD_SECONDS=10800 NOW=1000000 WB_T0=1000000\n"
            f"WB_SCRATCH={self.scratch} WB_DISK_LIMIT={LIMIT} HOME={self.home} TMPDIR={self.tmpdir}\n"
            "date() { if [ \"${1:-}\" = +%s ]; then echo \"$NOW\"; else echo 2026-12-06T12:00:00Z; fi; }\n"
            # The Job's timeout, run here without it: no test makes a process group.
            "timeout() { echo \"timeout $1 s\"; shift; \"$@\"; }\n"
            # opam's answer to `opam var root`, the Job's opam root, here a small folder of the test's.
            f"opam() {{ if [ \"$*\" = 'var root' ]; then echo {self.opam}; else return 9; fi; }}\n"
            # work()'s core_zero, which runs before any request.
            + ("ulimit -c 0\n" if core else "")
            + f"{functions(*names)}{body}\n"
        )
        environ = {**os.environ, "FAKE_BUCKET": str(self.bucket), **(env or {})}
        return subprocess.run(["bash", "-c", program], capture_output=True, text=True, timeout=120,
                              stdin=subprocess.DEVNULL, env=environ)

    def puts(self) -> list:
        log = Path(str(self.bucket) + ".puts")
        return log.read_text().splitlines() if log.exists() else []


@pytest.fixture
def bench(tmp_path, helper) -> Bench:
    return Bench(tmp_path, helper)


CMD = "cat pcuic/theories/A.v\nmkdir -p out/sub && echo built > out/sub/result.txt\nexit 3\n"
_DISK = re.compile(r"disk (before|after): (\{.*\})")
_CORE = re.compile(r"workbench (?:[1-9][0-9]* )?core-file limit of a child: soft (\S+) hard (\S+)")


def read_log(text: str) -> tuple[dict, list, list]:
    """A request's log: its disk records by when (in their order), the core-file limits a child read, its other
    lines."""
    records, cores, rest = {}, [], []
    for line in text.splitlines():
        if match := _DISK.fullmatch(line):
            assert match.group(1) not in records, line
            records[match.group(1)] = json.loads(match.group(2))
        elif match := _CORE.fullmatch(line):
            cores.append(match.groups())
        else:
            rest.append(line)
    return records, cores, rest


def apparent(root: Path) -> int:
    """``du -sb`` of ``root``, worked out here: the apparent sizes of the regular files and symbolic links below it,
    none followed (with --apparent-size du counts a directory as 0: coreutils du.c's usable_st_size)."""
    total = 0
    for directory, dirs, names in os.walk(root):
        for name in dirs + names:
            st = os.lstat(os.path.join(directory, name))
            if stat.S_ISREG(st.st_mode) or stat.S_ISLNK(st.st_mode):
                total += st.st_size
    return total


def test_request_runs_its_cmd_and_uploads_log_outputs_and_exit_json_last(bench):
    data = bench.put_request(1, files={A: "Definition a := 10.\n"}, cmd=CMD, outputs=["out", "absent.v"])
    sha = hashlib.sha256(data).hexdigest()
    done = bench.run('request 1 10800; echo "request rc $?"')
    assert done.returncode == 0, done.stderr
    records, cores, rest = read_log(bench.object(f"{OUT}1/log.txt").read_text())
    assert rest == [f"sync: wrote {A}", "sync: 1 written, 0 removed, 0 unchanged of 1 paths",
                    "workbench 1 cmd, at most 10800 s", "timeout 10800 s", "Definition a := 10."]
    assert list(records) == ["before", "after"] and cores == [("0", "0")]
    assert json.loads(bench.object(f"{OUT}1/exit.json").read_bytes()) == {
        "n": 1, "exit": 3, "seconds": 0, "tarball_sha256": sha, "cmd": CMD}
    with tarfile.open(bench.object(f"{OUT}1/outputs.tar.gz")) as tar:
        assert tar.getnames() == ["out", "out/sub", "out/sub/result.txt", "missing"]
        assert tar.extractfile("missing").read() == b"absent.v\n"
    assert bench.puts() == [f"{OUT}1/log.txt", f"{OUT}1/outputs.tar.gz", f"{OUT}1/exit.json"]
    lines = done.stdout.splitlines()
    assert lines[:2] == [f"downloaded {IN}1.tar.gz", f"workbench 1 tarball sha256 {sha}"]
    assert lines[-2:] == ["workbench 1 exit 3 seconds 0", "request rc 0"]
    # The client stops at the line the pod prints, and at no other.
    assert wb.read_until(io.StringIO(done.stdout), 1) == (wb.End(1, 3, 0), "workbench 1 exit 3 seconds 0")
    assert wb.read_until(io.StringIO(done.stdout), 2) == (None, "request rc 0")


def test_request_refused_by_the_sync_runs_no_cmd_and_returns_no_outputs(bench):
    data = bench.put_request(1, files={A: "Definition a := 10.\n"}, deleted=[A], cmd="touch ran\n", outputs=["ran"])
    done = bench.run('request 1 10800; echo "request rc $?"')
    assert done.returncode == 0, done.stderr
    records, cores, rest = read_log(bench.object(f"{OUT}1/log.txt").read_text())
    assert rest == [f"sync: refused: the request both gives and deletes {A}"]
    assert list(records) == ["before", "after"] and cores == [("0", "0")]
    assert json.loads(bench.object(f"{OUT}1/exit.json").read_bytes()) == {
        "n": 1, "exit": 1, "seconds": 0, "tarball_sha256": hashlib.sha256(data).hexdigest(), "cmd": "touch ran\n"}
    assert bench.puts() == [f"{OUT}1/log.txt", f"{OUT}1/exit.json"]
    assert not (bench.tree / "ran").exists() and (bench.tree / A).read_text() == PRISTINE[A]
    assert done.stdout.splitlines()[-2:] == ["workbench 1 exit 1 seconds 0", "request rc 0"]


def test_request_whose_download_fails_does_nothing_else(bench):
    done = bench.run('request 1 10800; echo "request rc $?"')
    assert done.stdout.splitlines() == ["workbench 1: the download failed", "request rc 10"]
    assert bench.puts() == [] and list(bench.wb.iterdir()) == [bench.wb / "state.json"]


def test_request_whose_tarball_does_not_extract_still_measures_the_disk(bench):
    target = bench.object(f"{IN}1.tar.gz")
    target.parent.mkdir(parents=True)
    target.write_bytes(b"not a tarball\n")
    done = bench.run('request 1 10800; echo "request rc $?"')
    assert done.returncode == 0, done.stderr
    doc = json.loads(bench.object(f"{OUT}1/exit.json").read_bytes())
    assert (doc["exit"], doc["cmd"]) == (2, None)
    records, cores, rest = read_log(bench.object(f"{OUT}1/log.txt").read_text())
    assert list(records) == ["before", "after"] and cores == [] and records["before"]["error"] is None
    assert rest[-1] == "workbench 1: the tarball does not extract (tar exit 2)"
    assert bench.puts() == [f"{OUT}1/log.txt", f"{OUT}1/exit.json"]


# --- the disk guard, the core-file limit and the removal of a request's files ----------------------------------------


def measure(helper: Path, roots, *, limit: int, env=None) -> tuple[int, dict]:
    """The helper's disk of ``roots`` (name and path pairs) against ``limit``: its exit and its one record."""
    argv = ["python3", str(helper), "disk", "--when", "before", "--limit", str(limit)]
    for name, path in roots:
        argv += ["--root", f"{name}={path}"]
    done = subprocess.run(argv, capture_output=True, text=True, timeout=60, stdin=subprocess.DEVNULL, env=env)
    assert done.stderr == ""
    records, cores, rest = read_log(done.stdout)
    assert (list(records), cores, rest) == (["before"], [], []), done.stdout
    return done.returncode, records["before"]


@pytest.fixture
def roots(tmp_path) -> dict:
    """Four small folders apart, as the Job's emptyDir, HOME, TMPDIR and opam root, by workbench.sh's names."""
    found = {}
    for name, files in (("scratch", {"wb/1.log": "x" * 1000, "src/metarocq/A.vo": "y" * 2345}),
                        ("HOME", {".profile": "z" * 10}), ("TMPDIR", {}),
                        ("opam-root", {"harness/lib/m.cma": "w" * 777})):
        root = tmp_path / "roots" / name
        root.mkdir(parents=True)
        write_tree(root, files)
        found[name] = root
    return found


def test_disk_gives_each_root_its_bytes_and_their_sum(helper, roots):
    code, doc = measure(helper, roots.items(), limit=LIMIT)
    assert (code, doc["error"], doc["limit"]) == (0, None, LIMIT)
    assert doc["roots"] == [{"name": name, "path": os.path.realpath(path), "bytes": apparent(path)}
                            for name, path in roots.items()]
    assert doc["total"] == sum(apparent(path) for path in roots.values())


def test_disk_counts_a_root_inside_another_or_the_same_once(helper, roots, tmp_path):
    """A root below another, the same folder by a symbolic link, and the same path twice: each counted in the one
    root that holds it, whatever the order of the roots."""
    scratch = roots["scratch"]
    link = tmp_path / "scratch-link"
    link.symlink_to(scratch)
    given = [("HOME", scratch / "src"), ("scratch", scratch), ("TMPDIR", link), ("opam-root", scratch / "wb"),
             ("again", scratch)]
    code, doc = measure(helper, given, limit=LIMIT)
    assert (code, doc["error"]) == (0, None)
    real = os.path.realpath
    assert doc["roots"] == [
        {"name": "HOME", "path": real(scratch / "src"), "within": "scratch"},
        {"name": "scratch", "path": real(scratch), "bytes": apparent(scratch)},
        {"name": "TMPDIR", "path": real(scratch), "within": "scratch"},
        {"name": "opam-root", "path": real(scratch / "wb"), "within": "scratch"},
        {"name": "again", "path": real(scratch), "within": "scratch"},
    ]
    assert doc["total"] == apparent(scratch)


def test_disk_counts_a_root_on_another_file_system_within_the_root_above_it(roots, monkeypatch, capsys):
    """du without -x goes into each file system below its root, so a root below another is counted there even on
    another device (a mount point: here an ``os.stat`` that gives the inner root and below it another st_dev)."""
    scratch, inner = os.path.realpath(roots["scratch"]), os.path.realpath(roots["scratch"] / "src")
    real_stat = os.stat

    def other_device(path, *args, **kwargs):
        st = real_stat(path, *args, **kwargs)
        if not isinstance(path, str) or not (path + "/").startswith(inner + "/"):
            return st
        fields = list(st)
        fields[stat.ST_DEV] += 1
        return os.stat_result(fields)

    argv = ["disk", "--when", "before", "--limit", str(LIMIT), "--root", f"scratch={scratch}",
            "--root", f"opam-root={inner}"]
    with monkeypatch.context() as patch:
        patch.setattr(os, "stat", other_device)
        assert os.stat(inner).st_dev != os.stat(scratch).st_dev
        code = workbench_sync.main(argv)
    records, cores, rest = read_log(capsys.readouterr().out)
    assert (code, list(records), cores, rest) == (0, ["before"], [], [])
    assert records["before"]["roots"] == [{"name": "scratch", "path": scratch, "bytes": apparent(scratch)},
                                          {"name": "opam-root", "path": inner, "within": "scratch"}]
    assert (records["before"]["total"], records["before"]["error"]) == (apparent(scratch), None)


def test_disk_gives_a_non_empty_image_directory_its_bytes(helper):
    """The real du of ``/usr/bin``, a directory of the image that any user reads (``/etc`` holds directories only root
    reads): under gVisor's overlay root a file's st_dev is not its directory's, so ``du -sbx`` gave it 0 bytes."""
    assert os.listdir("/usr/bin")
    code, doc = measure(helper, [("IMAGE", "/usr/bin")], limit=LIMIT)
    assert (code, doc["error"]) == (0, None)
    assert doc["roots"][0]["bytes"] > 0 and doc["total"] == doc["roots"][0]["bytes"]


@pytest.mark.parametrize("offset, code", [(1, 0), (0, 0), (-1, 3)], ids=["below", "at", "above"])
def test_disk_refuses_only_a_total_above_its_limit(helper, roots, offset, code):
    total = sum(apparent(path) for path in roots.values())
    found, doc = measure(helper, roots.items(), limit=total + offset)
    assert (found, doc["total"], doc["limit"], doc["error"]) == (code, total, total + offset, None)


def fake_du(tmp_path: Path, body: str) -> dict:
    """An environment whose PATH finds first a du of the /bin/sh ``body`` (its path is $3, after -sb and --)."""
    fake = tmp_path / "bin"
    fake.mkdir()
    (fake / "du").write_text(f"#!/bin/sh\n{body}\n")
    (fake / "du").chmod(0o755)
    return {**os.environ, "PATH": f"{fake}:{os.environ['PATH']}"}


#: A fake du's /bin/sh body for each output the disk guard does not read as bytes.
FAKE_DU = {
    "du fails": "echo \"du: cannot read directory '$3/x': Permission denied\" >&2; exit 1",
    "du prints another shape": "printf '12 %s\\n' \"$3\"",
    "du prints a message": "printf '12\\t%s\\n' \"$3\"; echo 'du: warning' >&2",
}


@pytest.mark.parametrize("case", ["absent", "empty", "a file", *FAKE_DU])
def test_disk_leaves_a_total_it_cannot_measure_unknown(helper, roots, tmp_path, case):
    given, env = dict(roots), None
    if case in FAKE_DU:
        env = fake_du(tmp_path, FAKE_DU[case])
    else:
        given["HOME"] = {"absent": tmp_path / "no-home", "empty": "", "a file": roots["HOME"] / ".profile"}[case]
    code, doc = measure(helper, given.items(), limit=LIMIT, env=env)
    assert (code, doc["total"]) == (2, None)
    assert ("du -sb --" if case in FAKE_DU else "HOME") in doc["error"]


@pytest.mark.parametrize("link", [False, True], ids=["/", "a link to /"])
def test_disk_leaves_the_total_of_a_root_of_slash_unknown(helper, roots, tmp_path, link):
    """du of / would read /proc and /sys: a root whose real path is / is refused before any du. A du that gives any
    path 12 bytes stands in, so this test never reads / whatever the guard does."""
    home = tmp_path / "slash" if link else Path("/")
    if link:
        home.symlink_to("/")
    env = fake_du(tmp_path, "printf '12\\t%s\\n' \"$3\"")
    code, doc = measure(helper, {**roots, "HOME": home}.items(), limit=LIMIT, env=env)
    assert (code, doc["total"], doc["roots"]) == (2, None, [])
    assert doc["error"] == f"HOME {home} holds /proc and /sys: du of it would read them"


def test_request_records_the_disk_before_its_sync_and_after_its_cmd(bench):
    bench.put_request(1, files={A: "Definition a := 10.\n"}, cmd="head -c 50000 /dev/zero > big.bin\n")
    done = bench.run('request 1 10800; echo "request rc $?"')
    assert done.returncode == 0, done.stderr
    assert json.loads(bench.object(f"{OUT}1/exit.json").read_bytes())["exit"] == 0
    text = bench.object(f"{OUT}1/log.txt").read_text()
    records, _, rest = read_log(text)
    assert text.splitlines()[0].startswith("disk before: ") and text.splitlines()[-1].startswith("disk after: ")
    assert rest[0] == f"sync: wrote {A}"
    roots, bytes_ = bench.roots(), {}
    for when, doc in records.items():
        assert (doc["error"], doc["limit"]) == (None, LIMIT)
        assert [(root["name"], root["path"]) for root in doc["roots"]] == [
            (name, os.path.realpath(path)) for name, path in roots.items()]
        assert doc["total"] == sum(root["bytes"] for root in doc["roots"])
        bytes_[when] = {root["name"]: root["bytes"] for root in doc["roots"]}
    before, after = bytes_["before"], bytes_["after"]
    assert after["scratch"] >= before["scratch"] + 50000
    others = ("HOME", "TMPDIR", "opam-root")
    assert [after[name] for name in others] == [before[name] for name in others] == [
        apparent(roots[name]) for name in others]


@pytest.mark.parametrize("case", ["above", "unknown"])
def test_request_the_disk_guard_refuses_runs_no_sync_and_no_cmd(bench, case):
    data = bench.put_request(1, files={A: "Definition a := 10.\n"}, cmd="touch ran\n", outputs=["ran"])
    tree, state = snapshot(bench.tree), (bench.wb / "state.json").read_bytes()
    # Above: a limit of 1 byte. Unknown: `opam var root` fails, so the opam root names no directory.
    setup = {"above": "WB_DISK_LIMIT=1", "unknown": "opam() { return 1; }"}[case]
    done = bench.run(f'{setup}\nrequest 1 10800; echo "request rc $?"')
    assert done.returncode == 0, done.stderr
    assert json.loads(bench.object(f"{OUT}1/exit.json").read_bytes()) == {
        "n": 1, "exit": 1, "seconds": 0, "tarball_sha256": hashlib.sha256(data).hexdigest(), "cmd": "touch ran\n"}
    assert bench.puts() == [f"{OUT}1/log.txt", f"{OUT}1/exit.json"]
    assert (snapshot(bench.tree), (bench.wb / "state.json").read_bytes()) == (tree, state)
    records, cores, rest = read_log(bench.object(f"{OUT}1/log.txt").read_text())
    if case == "above":
        assert records["before"]["error"] is None and records["before"]["total"] > records["before"]["limit"] == 1
    else:
        assert records["before"]["total"] is None and "opam-root" in records["before"]["error"]
    # The reason alone, and the disk measured again: no core-file check, no sync, no cmd.
    assert list(records) == ["before", "after"] and cores == []
    assert len(rest) == 1 and rest[0].startswith("workbench 1: refused: ")
    assert done.stdout.splitlines()[-2:] == ["workbench 1 exit 1 seconds 0", "request rc 0"]


def test_core_zero_sets_the_core_file_limit_a_request_s_cmd_inherits(bench):
    """work()'s core_zero, then a request whose cmd reads its own limit: a child that exits normally, no abort."""
    bench.put_request(1, cmd='echo "cmd soft $(ulimit -Sc) hard $(ulimit -Hc)"\n')
    done = bench.run('core_zero; echo "core_zero rc $?"; request 1 10800; echo "request rc $?"',
                     names=("core_zero", *REQUEST), core=False)
    assert done.returncode == 0, done.stderr
    lines = done.stdout.splitlines()
    assert _CORE.fullmatch(lines[0]).groups() == ("0", "0") and lines[1] == "core_zero rc 0"
    assert json.loads(bench.object(f"{OUT}1/exit.json").read_bytes())["exit"] == 0
    _, cores, rest = read_log(bench.object(f"{OUT}1/log.txt").read_text())
    assert cores == [("0", "0")] and "cmd soft 0 hard 0" in rest


def test_request_removes_only_its_own_files_once_its_archive_is_uploaded(bench):
    (bench.wb / "7").mkdir()
    (bench.wb / "7" / "cmd").write_text("true\n")
    for name in ("7.tar.gz", "7.log"):
        (bench.wb / name).write_text(f"request 7's {name}\n")
    pristine = snapshot(bench.pristine)
    data = bench.put_request(1, files={A: "Definition a := 10.\n"}, cmd=CMD, outputs=["out"])
    done = bench.run('request 1 10800; echo "request rc $?"')
    assert done.returncode == 0, done.stderr
    assert done.stdout.splitlines()[-2:] == ["workbench 1 exit 3 seconds 0", "request rc 0"]
    # The archive is whole...
    assert bench.puts() == [f"{OUT}1/log.txt", f"{OUT}1/outputs.tar.gz", f"{OUT}1/exit.json"]
    assert json.loads(bench.object(f"{OUT}1/exit.json").read_bytes()) == {
        "n": 1, "exit": 3, "seconds": 0, "tarball_sha256": hashlib.sha256(data).hexdigest(), "cmd": CMD}
    with tarfile.open(bench.object(f"{OUT}1/outputs.tar.gz")) as tar:
        assert tar.getnames() == ["out", "out/sub", "out/sub/result.txt", "missing"]
        assert tar.extractfile("out/sub/result.txt").read() == b"built\n"
    records, _, rest = read_log(bench.object(f"{OUT}1/log.txt").read_text())
    assert list(records) == ["before", "after"] and "Definition a := 10." in rest
    # ...and request 1's own files are gone; the state, the tree, the pristine copy and request 7's files stay.
    assert sorted(path.name for path in bench.wb.iterdir()) == ["7", "7.log", "7.tar.gz", "state.json"]
    assert [(bench.wb / name).read_text() for name in ("7/cmd", "7.tar.gz", "7.log")] == [
        "true\n", "request 7's 7.tar.gz\n", "request 7's 7.log\n"]
    assert json.loads((bench.wb / "state.json").read_text()) == {"paths": [A]}
    assert snapshot(bench.pristine) == pristine
    assert [(bench.tree / path).read_text() for path in (A, "out/sub/result.txt")] == ["Definition a := 10.\n", "built\n"]


@pytest.mark.parametrize("failed", ["log.txt", "outputs.tar.gz", "exit.json"])
def test_request_whose_upload_fails_keeps_its_files(bench, failed):
    bench.put_request(1, files={A: "Definition a := 10.\n"}, cmd=CMD, outputs=["out"])
    there = bench.object(f"{OUT}1/{failed}")  # an object there already: the create-only upload fails
    there.parent.mkdir(parents=True)
    there.write_bytes(b"there\n")
    done = bench.run('request 1 10800; echo "request rc $?"')
    assert done.returncode == 0, done.stderr
    assert done.stdout.splitlines()[-1] == "request rc 4" and wb.read_until(io.StringIO(done.stdout), 1)[0] is None
    order = ["log.txt", "outputs.tar.gz", "exit.json"]
    made = order[:order.index(failed) + 1]
    assert bench.puts() == [f"{OUT}1/{name}" for name in made[:-1]]
    local = {"log.txt": "1.log", "outputs.tar.gz": "1.outputs.tar.gz", "exit.json": "1.exit.json"}
    assert sorted(path.name for path in bench.wb.iterdir()) == sorted(
        ["1", "1.tar.gz", "state.json", *(local[name] for name in made)])
    assert (bench.wb / "1" / "cmd").read_text() == CMD
    records, _, rest = read_log((bench.wb / "1.log").read_text())
    assert list(records) == ["before", "after"] and "Definition a := 10." in rest


def test_loop_runs_each_request_in_order_until_stop(bench):
    stop = bench.object(f"{IN}stop")
    for n in (1, 2):
        bench.put_request(n, cmd="true\n")
    body = (f'request() {{ echo "request $1 limit $2"; [ "$1" = 2 ] && touch {stop}; return 0; }}\n'
            'sleep() { echo "sleep $1"; }\nloop; echo "loop rc $?"')
    done = bench.run(body, names=("wb_exists", "loop"))
    assert done.stdout.splitlines() == ["request 1 limit 10800", "request 2 limit 10800", "workbench stop", "loop rc 0"]


def test_loop_bounds_a_request_by_the_time_left_and_ends_out_of_time(bench):
    bench.put_request(1, cmd="true\n")
    body = ('request() { echo "request $1 limit $2"; NOW=$((NOW + 600)); return 0; }\n'
            'sleep() { echo "sleep $1"; }\nWB_T0=$((NOW - 13000)); loop; echo "loop rc $?"')
    done = bench.run(body, names=("wb_exists", "loop"))
    assert done.stdout.splitlines() == ["request 1 limit 500", "workbench out of time", "loop rc 0"]


def test_loop_idles_once_a_minute(bench):
    stop = bench.object(f"{IN}stop")
    body = (f'request() {{ echo "request $1"; }}\nsleep() {{ echo "sleep $1"; NOW=$((NOW + $1)); '
            f'[ "$NOW" -ge 1000075 ] && mkdir -p {stop.parent} && touch {stop}; }}\nloop; echo "loop rc $?"')
    done = bench.run(body, names=("wb_exists", "loop"))
    assert done.stdout.splitlines() == ["workbench idle 2026-12-06T12:00:00Z", "sleep 15", "sleep 15", "sleep 15",
                                        "sleep 15", "workbench idle 2026-12-06T12:00:00Z", "sleep 15", "workbench stop",
                                        "loop rc 0"]


def test_loop_ends_after_three_polls_with_a_failed_read(bench):
    body = 'request() { echo "request $1"; }\nsleep() { echo "sleep $1"; }\nloop; echo "loop rc $?"'
    done = bench.run(body, names=("wb_exists", "loop"), env={"FAKE_FAIL": "1"})
    assert done.stdout.splitlines() == [
        "sleep 15", "sleep 15", "workbench: three polls in a row with a failed bucket read (request 1): stopping",
        "loop rc 70"]
    assert done.stderr.count("OSError: [Errno -3] Temporary failure in name resolution") == 3


def test_loop_reads_a_crash_of_python3_as_a_failed_read(bench, tmp_path):
    """python3 exits 1 on an uncaught error: the loop never reads that as an absent stop or request."""
    broken = tmp_path / "broken-helper.py"
    broken.write_text("raise RuntimeError('the helper is broken')\n")
    # The fourth sleep ends the script, so a loop that idled on the crash would end here, not hang.
    body = (f'WB_HELPER={broken}\nrequest() {{ echo "request $1"; }}\n'
            'sleep() { echo "sleep $1"; slept=$((${slept:-0} + 1)); [ "$slept" -lt 4 ] || exit 9; }\n'
            'loop; echo "loop rc $?"')
    done = bench.run(body, names=("wb_exists", "loop"))
    assert done.stdout.splitlines() == [
        "sleep 15", "sleep 15", "workbench: three polls in a row with a failed bucket read (request 1): stopping",
        "loop rc 70"]


def test_loop_counts_a_failed_download_as_a_failed_read(bench):
    bench.put_request(1, cmd="true\n")
    body = 'request() { echo "request $1"; return 10; }\nsleep() { echo "sleep $1"; }\nloop; echo "loop rc $?"'
    done = bench.run(body, names=("wb_exists", "loop"))
    assert done.stdout.splitlines() == [
        "request 1", "sleep 15", "request 1", "sleep 15", "request 1",
        "workbench: three polls in a row with a failed bucket read (request 1): stopping", "loop rc 70"]


@pytest.mark.parametrize("code", [4, 5])
def test_loop_ends_on_a_failed_upload_or_disk_step(bench, code):
    bench.put_request(1, cmd="true\n")
    body = f'request() {{ echo "request $1"; return {code}; }}\nloop; echo "loop rc $?"'
    done = bench.run(body, names=("wb_exists", "loop"))
    assert done.stdout.splitlines() == ["request 1", f"loop rc {code}"]


# --- send ------------------------------------------------------------------------------------------------------------


def answer(code: int = 0, out: bytes = b"", err: bytes = b"") -> subprocess.CompletedProcess:
    return subprocess.CompletedProcess([], code, out, err)


class Fakes:
    """``subprocess.run`` for workbench.py: one answer for each kind of call, each call recorded, and each create-only
    upload kept by its URL."""

    def __init__(self, **answers):
        self.answers, self.calls, self.uploaded = answers, [], {}

    @staticmethod
    def key(argv: list) -> str:
        if argv[0] == "jj":
            return "names" if "--name-only" in argv else "summary"
        if argv[:3] == ["gcloud", "storage", "cat"]:
            return f"cat {argv[3]}"
        if argv[:2] == ["gcloud", "storage"]:
            return argv[2]
        return argv[0]

    def run(self, argv, **kwargs):
        assert kwargs["capture_output"] and kwargs["timeout"] > 0 and kwargs["stdin"] == subprocess.DEVNULL
        self.calls.append((argv, kwargs.get("cwd")))
        key = self.key(argv)
        done = self.answers[key]
        if key == "cp" and done.returncode == 0:
            self.uploaded[argv[-1]] = Path(argv[-2]).read_bytes()
        return done


#: jj 0.46's answers for a working copy (measured: one path a line, each relative to the workspace root, the summary's
#: lines in the list's order, a copy as `C dir/{old => new}` and listed by its new path alone).
NAMES = ("README.md\nbench/x.py\npcuic/__pycache__/m.cpython-313.pyc\npcuic/theories/A.v\npcuic/theories/C.v\n"
         "safechecker/theories/Copy.v\n")
SUMMARY = ("D README.md\nA bench/x.py\nA pcuic/__pycache__/m.cpython-313.pyc\nM pcuic/theories/A.v\n"
           "A pcuic/theories/C.v\nC safechecker/theories/{Orig.v => Copy.v}\n")
WORK = {"bench/x.py": "x = 1\n", "pcuic/__pycache__/m.cpython-313.pyc": "pyc", A: "Definition a := 10.\n",
        "pcuic/theories/C.v": "Definition c := 3.\n", "safechecker/theories/Copy.v": "Definition d := 4.\n"}


@pytest.fixture
def work(tmp_path) -> Path:
    root = tmp_path / "work"
    write_tree(root, WORK)
    return root.resolve()


def send(tmp_path, work: Path, fakes: Fakes, *extra):
    out = io.StringIO()
    argv = ["send", "--intent", INTENT, "--repo", str(work), "--base", F, "--cmd", "make -C test-suite\n", *extra]
    code = wb.main(argv, run=fakes.run, environ={"TMPDIR": str(tmp_path)}, out=out)
    return code, out.getvalue().splitlines()


def members(data: bytes) -> dict:
    with tarfile.open(fileobj=io.BytesIO(data)) as tar:
        return {info.name: tar.extractfile(info).read() for info in tar.getmembers()}


def test_send_splits_the_paths_and_uploads_request_1(tmp_path, work):
    fakes = Fakes(names=answer(out=NAMES.encode()), summary=answer(out=SUMMARY.encode()),
                  ls=answer(1, err=LS_NONE), cp=answer())
    code, lines = send(tmp_path, work, fakes, "--output", "safechecker-plugin/src")
    assert code == 0, lines
    url = f"{IN}1.tar.gz"
    data = fakes.uploaded[url]
    assert members(data) == {
        "cmd": b"make -C test-suite\n",
        f"files/{A}": b"Definition a := 10.\n",
        "files/pcuic/theories/C.v": b"Definition c := 3.\n",
        "files/safechecker/theories/Copy.v": b"Definition d := 4.\n",
        "deleted": b"README.md\n",
        "outputs": b"safechecker-plugin/src\n",
    }
    assert [argv for argv, _ in fakes.calls] == [
        ["jj", "--no-pager", "--color=never", "-R", str(work), "diff", "--from", F, "--name-only"],
        ["jj", "--no-pager", "--color=never", "-R", str(work), "--ignore-working-copy", "diff", "--from", F, "--summary"],
        ["gcloud", "storage", "ls", IN],
        ["gcloud", "storage", "cp", "--if-generation-match=0", fakes.calls[3][0][4], url],
    ]
    assert [cwd for _, cwd in fakes.calls[:2]] == [work, work]
    assert lines == [
        f"request 1: {url} ({len(data)} bytes), sha256 {hashlib.sha256(data).hexdigest()}",
        "files (3): pcuic/theories/A.v, pcuic/theories/C.v, safechecker/theories/Copy.v",
        "deleted (1): README.md",
        "outputs (1): safechecker-plugin/src",
        "left out (2): bench/x.py, pcuic/__pycache__/m.cpython-313.pyc",
        f"wait: python3 {BENCH / 'workbench.py'} wait --intent {INTENT} --n 1",
    ]
    assert not Path(fakes.calls[3][0][4]).exists()  # the scratch tarball below $TMPDIR is gone


def _ls(*names: str) -> subprocess.CompletedProcess:
    return answer(out="".join(f"{IN}{name}\n" for name in names).encode())


@pytest.mark.parametrize(
    "listing, result",
    [
        (answer(1, err=LS_NONE), 1),
        (_ls("1.tar.gz", "2.tar.gz"), 3),
        (_ls("1.tar.gz", "10.tar.gz", *(f"{n}.tar.gz" for n in range(2, 10))), 11),
        (_ls("1.tar.gz", "3.tar.gz"), f"{IN} lacks request 2 below 3: the workbench reads them in order and would never "
                                      "reach 4"),
        (_ls("1.tar.gz", "stop"), f"{IN}stop is there: this workbench was told to stop, and reads no more requests"),
        (_ls("01.tar.gz"), f"{IN}01.tar.gz is neither <n>.tar.gz nor stop"),
        (_ls("1.tar.gz", "x/"), f"{IN}x/ is neither <n>.tar.gz nor stop"),
        (answer(1, err=b"ERROR: (gcloud.storage.ls) HTTPError 403: denied\n"),
         f"gcloud storage ls {IN} exited 1: ERROR: (gcloud.storage.ls) HTTPError 403: denied"),
    ],
)
def test_send_picks_n(tmp_path, work, listing, result):
    fakes = Fakes(names=answer(out=NAMES.encode()), summary=answer(out=SUMMARY.encode()), ls=listing, cp=answer())
    code, lines = send(tmp_path, work, fakes)
    if isinstance(result, int):
        assert (code, list(fakes.uploaded)) == (0, [f"{IN}{result}.tar.gz"]), lines
    else:
        assert (code, lines, fakes.uploaded) == (1, [f"refused: {result}"], {})


def test_send_refuses_a_race_for_n(tmp_path, work):
    fakes = Fakes(names=answer(out=NAMES.encode()), summary=answer(out=SUMMARY.encode()), ls=_ls("1.tar.gz"),
                  cp=answer(1, err=PRECONDITION))
    code, lines = send(tmp_path, work, fakes)
    assert (code, lines) == (1, [f"refused: {IN}2.tar.gz is there already: another send wrote request 2 first; send "
                                 "again for request 3 (ERROR: (gcloud.storage.cp) HTTPError 412: At least one of the "
                                 "pre-conditions you specified did not hold.)"])


@pytest.mark.parametrize(
    "names, summary, reason",
    [
        ("pcuic/theories/New.v\n", "R pcuic/theories/{Old.v => New.v}\n",
         "jj shows a rename, 'R pcuic/theories/{Old.v => New.v}': --name-only lists only its new path, and the old one "
         "would stay in the workbench's tree"),
        (f"{A}\n", f"D {A}\n", "pcuic/theories/A.v is on disk in {work}, while jj shows 'D pcuic/theories/A.v'"),
        ("README.md\n", "M README.md\n", "README.md is absent from {work}, while jj shows 'M README.md'"),
        (f"{A}\nREADME.md\n", f"M {A}\n", "jj diff --summary shows 1 changes and --name-only 2 paths"),
        (f"{A}\n", "M pcuic/theories/B.v\n",
         f"jj diff --summary line 'M pcuic/theories/B.v' is not of '{A}', the path --name-only lists there"),
        (f"{A}\n", f"T {A}\n", f"jj diff --summary printed 'T {A}', not M, A, D or C and a path"),
        ("pcuic\n", "A pcuic\n", "pcuic in {work} is not a regular file: a symbolic link or a directory is never sent"),
        (f"{A}", f"M {A}", f"jj diff --name-only printed a last line with no newline: '{A}'"),
    ],
)
def test_send_refuses_what_jj_and_the_disk_disagree_on(tmp_path, work, names, summary, reason):
    fakes = Fakes(names=answer(out=names.encode()), summary=answer(out=summary.encode()), ls=answer(1, err=LS_NONE),
                  cp=answer())
    code, lines = send(tmp_path, work, fakes)
    assert (code, lines, fakes.uploaded) == (1, [f"refused: {reason.replace('{work}', str(work))}"], {})


@pytest.mark.parametrize(
    "argv, reason",
    [
        (["--intent", "BET-2428"], "'BET-2428' is not an intent id (12 lower-case hex digits)"),
        (["--base", F[:12]], f"--base '{F[:12]}' is not 40 lower-case hex: the commit the workbench built"),
        (["--cmd", "  \n"], "--cmd is empty: a request runs a command"),
        (["--output", "/abs"], "--output '/abs' is absolute"),
        (["--output", "a/../b"], "--output 'a/../b' holds a '..' segment"),
        (["--output", "missing"], "--output 'missing' is the name of the member that lists the missing outputs"),
    ],
)
def test_send_refuses_its_arguments(tmp_path, work, argv, reason):
    fakes = Fakes()
    base = {"--intent": INTENT, "--repo": str(work), "--base": F, "--cmd": "make\n"}
    flags = dict(zip(argv[::2], argv[1::2]))
    extra = ["--output", flags.pop("--output")] if "--output" in flags else []
    full = [word for flag, value in {**base, **flags}.items() for word in (flag, value)] + extra
    out = io.StringIO()
    code = wb.main(["send", *full], run=fakes.run, environ={"TMPDIR": str(tmp_path)}, out=out)
    assert (code, out.getvalue(), fakes.calls) == (1, f"refused: {reason}\n", [])


def test_jj_failure_is_a_refusal(tmp_path, work):
    fakes = Fakes(names=answer(1, err=b"Error: Revision `0000` doesn't exist\n"))
    code, lines = send(tmp_path, work, fakes)
    assert (code, lines) == (1, [f"refused: jj diff --from {F} --name-only in {work} exited 1: Error: Revision `0000` "
                                 "doesn't exist"])


def test_send_and_the_sync_share_one_path_rule(helper):
    """send and the staged pod module check paths with the same rule."""
    paths = ["", "/a", "a/../b", ".git", ".git/x", "a//b", "./a", "a/", "a\nb", "ok/path.v"]
    program = (f"import json, runpy; rule = runpy.run_path({str(helper)!r})['path_refusal']; "
               f"print(json.dumps([rule(p) for p in {paths!r}]))")
    done = subprocess.run(["python3", "-c", program], capture_output=True, text=True, timeout=60, stdin=subprocess.DEVNULL)
    pod = json.loads(done.stdout)
    assert pod == [workbench_sync.path_refusal(path) for path in paths]
    assert pod == ["is empty", "is absolute", "holds a '..' segment", "is below .git/", "is below .git/",
                   "holds an empty or '.' segment", "holds an empty or '.' segment", "holds an empty or '.' segment",
                   "holds a NUL or a newline", None]


# --- wait ------------------------------------------------------------------------------------------------------------


class Stream:
    """A ``subprocess.Popen`` of ``timeout --foreground ... kubectl logs -f``: its lines, then its exit. It has no
    ``terminate``, ``kill`` or ``send_signal``: a call of one fails the test."""

    def __init__(self, text: str, code: int):
        self.stdout, self.code, self.pid, self.waited = io.StringIO(text), code, 4242, []

    def wait(self, timeout=None):
        assert self.stdout.closed, "wait before the pipe was closed"
        self.waited.append(timeout)
        return self.code


class Popen:
    """``subprocess.Popen`` for ``follow``: one of its streams a call, in their order (a call past the last fails)."""

    def __init__(self, *streams: Stream):
        self.streams, self.calls = list(streams), []

    def __call__(self, argv, **kwargs):
        self.calls.append((argv, kwargs))
        return self.streams.pop(0)


class Clock:
    """``time.monotonic`` for wait: its readings, one a call, in their order (a call past the last fails)."""

    def __init__(self, *readings: float):
        self.readings = list(readings)

    def __call__(self) -> float:
        return self.readings.pop(0)


PODS = (BENCH / "fixtures" / "nodes" / "pods-builds-bet.json").read_bytes()
#: workbench.sh's lines around two requests (its echo formats).
LOG = ("phase base 2026-12-06T12:00:00Z\nworkbench base exit 0 seconds 2100\nworkbench 1 tarball sha256 " + "a" * 64
       + "\nworkbench 1 exit 0 seconds 40\nworkbench idle 2026-12-06T12:40:00Z\nworkbench 12 tarball sha256 "
       + "b" * 64 + "\nsync: wrote pcuic/theories/A.v\nworkbench 12 exit 2 seconds 33\nworkbench idle "
       "2026-12-06T12:42:00Z\n")


def exit_json(helper: Path, tmp_path: Path, n: int, rc: int, seconds: int) -> bytes:
    """``<n>/exit.json`` as the Job writes it (the helper's request-record)."""
    request = tmp_path / f"req{n}"
    request.mkdir()
    (request / "cmd").write_text("make\n")
    out = tmp_path / f"{n}.exit.json"
    done = run_helper(helper, "request-record", "--n", n, "--exit", rc, "--seconds", seconds, "--tarball-sha256",
                      "b" * 64, "--request", request, "--out", out)
    assert done.returncode == 0, done.stdout
    return out.read_bytes()


def wait_main(tmp_path, fakes: Fakes, popen: Popen, *extra, **injected):
    out = io.StringIO()
    code = wb.main(["wait", "--intent", INTENT, "--n", "12", *extra], run=fakes.run, popen=popen,
                   environ={"TMPDIR": str(tmp_path)}, out=out, **injected)
    return code, out.getvalue().splitlines()


def test_wait_stops_at_its_end_line_and_exits_with_the_request_s_code(tmp_path, helper):
    log = "".join(f"line {i}\n" for i in range(200)).encode()
    fakes = Fakes(kubectl=answer(out=PODS), **{f"cat {OUT}12/exit.json": answer(out=exit_json(helper, tmp_path, 12, 2, 33)),
                                               f"cat {OUT}12/log.txt": answer(out=log)})
    stream = Stream(LOG, 141)
    popen = Popen(stream)
    code, lines = wait_main(tmp_path, fakes, popen)
    assert code == 2, lines
    kube = ["--kubeconfig", f"{tmp_path}/central-kubeconfig", "--context",
            "gke_theorem-agent-infra_us-central1_theorem-us-central1", "-n", "builds-bet"]
    assert [argv for argv, _ in fakes.calls] == [
        ["kubectl", *kube, "get", "pods", "-l", f"theorem.dev/bench-intent={INTENT}", "-o", "json"],
        ["gcloud", "storage", "cat", f"{OUT}12/exit.json"],
        ["gcloud", "storage", "cat", f"{OUT}12/log.txt"],
    ]
    assert [argv for argv, _ in popen.calls] == [["timeout", "--foreground", "10800", "kubectl", *kube, "logs", "-f",
                                                  "--tail=-1", POD]]
    # Read up to the line and no further; the pipe closed, then one bounded wait, and no signal.
    assert stream.stdout.closed and stream.waited == [wb.END_SECONDS]
    path = tmp_path / "bet2428-impl" / "wb-logs" / f"{INTENT}-12.log"
    assert path.read_bytes() == log
    assert lines == [f"line {i}" for i in range(50, 200)] + [
        f"workbench 12 exit 2 seconds 33 (tarball sha256 {'b' * 64}); log {path} ({len(log)} bytes)"]


def test_wait_without_its_end_line_refuses_and_reads_exit_json_once(tmp_path):
    text = LOG.replace("workbench 12 exit 2 seconds 33\n", "") + "rpc error: code = Unknown desc = pod is gone\n"
    fakes = Fakes(kubectl=answer(out=PODS), **{f"cat {OUT}12/exit.json": answer(1, err=cat_none(f"{OUT}12/exit.json"))})
    stream = Stream(text, 1)
    code, lines = wait_main(tmp_path, fakes, Popen(stream))
    assert code == 1
    assert lines == [
        f"refused: the log of pod {POD} ended without the line 'workbench 12 exit <rc> seconds <s>' (timeout "
        "--foreground 10800 kubectl logs ended with 1; 124: the timeout passed); its last line: 'rpc error: code = "
        "Unknown desc = pod is gone'",
        f"{OUT}12/exit.json: absent",
    ]
    assert [argv[-1] for argv, _ in fakes.calls] == ["json", f"{OUT}12/exit.json"]
    assert not (tmp_path / "bet2428-impl").exists()


def test_wait_does_not_stop_at_another_request_s_line(tmp_path):
    """Request 1's end line is in the log before request 12's; ``workbench 1`` is no prefix match of ``workbench 12``."""
    assert wb.read_until(io.StringIO(LOG), 1) == (wb.End(1, 0, 40), "workbench 1 exit 0 seconds 40")
    assert wb.read_until(io.StringIO(LOG), 12) == (wb.End(12, 2, 33), "workbench 12 exit 2 seconds 33")
    assert wb.read_until(io.StringIO(LOG), 2) == (None, "workbench idle 2026-12-06T12:42:00Z")
    assert wb.end_line("workbench 12 exit 2 seconds 33 ", 12) is None
    assert wb.end_line("+ echo workbench 12 exit 2 seconds 33", 12) is None


def test_the_end_line_is_the_one_workbench_sh_prints():
    assert SCRIPT.read_text().count('echo "workbench $n exit $rc seconds $seconds"') == 1


def test_wait_refuses_an_exit_json_that_disagrees_with_the_line(tmp_path, helper):
    fakes = Fakes(kubectl=answer(out=PODS), **{f"cat {OUT}12/exit.json": answer(out=exit_json(helper, tmp_path, 12, 0, 33))})
    code, lines = wait_main(tmp_path, fakes, Popen(Stream(LOG, 141)))
    assert (code, lines) == (1, [f"refused: {OUT}12/exit.json gives n 12, exit 0, seconds 33, not the pod's line "
                                 "'workbench 12 exit 2 seconds 33'"])
    assert not (tmp_path / "bet2428-impl").exists()


def test_wait_with_no_pod_refuses_and_reads_exit_json_once(tmp_path, helper):
    empty = (BENCH / "fixtures" / "ledger" / "manager-builds-bet-empty.json").read_bytes()
    raw = exit_json(helper, tmp_path, 12, 0, 33)
    fakes = Fakes(kubectl=answer(out=empty), **{f"cat {OUT}12/exit.json": answer(out=raw)})
    popen = Popen(Stream("", 0))
    code, lines = wait_main(tmp_path, fakes, popen)
    assert code == 1 and popen.calls == []
    assert lines == [
        f"refused: kubectl get pods -l theorem.dev/bench-intent={INTENT} "
        "(gke_theorem-agent-infra_us-central1_theorem-us-central1, namespace builds-bet) shows 0 pods (none), not the "
        "workbench's one",
        f"{OUT}12/exit.json: {' '.join(raw.decode().split())}",
    ]


def test_wait_refuses_two_pods_and_a_failed_pod_read(tmp_path):
    doc = json.loads(PODS)
    second = json.loads(json.dumps(doc["items"][0]))
    second["metadata"]["name"] = POD[:-5] + "zzzzz"
    doc["items"].append(second)
    selector = (f"kubectl get pods -l theorem.dev/bench-intent={INTENT} "
                "(gke_theorem-agent-infra_us-central1_theorem-us-central1, namespace builds-bet)")
    missing = (BENCH / "fixtures" / "nodes" / "node-missing.stderr").read_bytes()
    for listing, reason in (
        (answer(out=json.dumps(doc).encode()), f"{selector} shows 2 pods ({POD}, {second['metadata']['name']}), not the "
                                               "workbench's one"),
        (answer(1, err=missing), f"{selector} exited 1: {missing.decode().strip()}"),
    ):
        fakes = Fakes(kubectl=listing, **{f"cat {OUT}12/exit.json": answer(1, err=cat_none(f"{OUT}12/exit.json"))})
        popen = Popen(Stream(LOG, 141))
        code, lines = wait_main(tmp_path, fakes, popen)
        assert (code, lines, popen.calls) == (1, [f"refused: {reason}", f"{OUT}12/exit.json: absent"], [])


def test_wait_goes_on_when_kubectl_still_runs_after_the_line(tmp_path, helper):
    class Running(Stream):
        def wait(self, timeout=None):
            super().wait(timeout)
            raise subprocess.TimeoutExpired(["timeout"], timeout)

    fakes = Fakes(kubectl=answer(out=PODS), **{f"cat {OUT}12/exit.json": answer(out=exit_json(helper, tmp_path, 12, 0, 33)),
                                               f"cat {OUT}12/log.txt": answer(out=b"ok\n")})
    code, lines = wait_main(tmp_path, fakes, Popen(Running(LOG.replace("exit 2 seconds 33", "exit 0 seconds 33"), 0)))
    assert code == 0, lines
    assert lines[0] == (f"kubectl logs (pid 4242) still runs {wb.END_SECONDS} s after its pipe was closed: it ends at "
                        "its next write, or after 10800 s")
    assert lines[1:3] == ["ok", f"workbench 12 exit 0 seconds 33 (tarball sha256 {'b' * 64}); log "
                                f"{tmp_path / 'bet2428-impl' / 'wb-logs' / (INTENT + '-12.log')} (3 bytes)"]


def test_wait_never_writes_over_a_log(tmp_path):
    path = tmp_path / "kept.log"
    path.write_text("kept\n")
    fakes = Fakes()
    code, lines = wait_main(tmp_path, fakes, Popen(Stream("", 0)), "--log-out", str(path))
    assert (code, lines, fakes.calls) == (1, [f"refused: --log-out {path} exists: a log is never written over a file"], [])


# --- wait after a read that ends with exit 0 before the end line -----------------------------------------------------

#: Request 12's log as a read gave it that ended with exit 0 after the command's output, before the end line (as
#: kubectl did for request 23 of workbench 25932694c07f while its pod still ran).
PARTIAL = LOG.split("workbench 12 exit 2 seconds 33\n")[0]
LINE = "'workbench 12 exit <rc> seconds <s>'"
DENIED = b"ERROR: (gcloud.storage.cat) HTTPError 403: denied\n"
#: How wait's line starts when a read ended with exit 0 before request 12's end line and wait reads the log again.
AGAIN = f"the log of pod {POD} ended with exit 0 before the line {LINE}"


def logs_argv(tmp_path: Path, seconds: float | str) -> list:
    """follow's command line for the fixture's pod, with wait's default kubeconfig and context."""
    return ["timeout", "--foreground", str(seconds), "kubectl", "--kubeconfig", f"{tmp_path}/central-kubeconfig",
            "--context", "gke_theorem-agent-infra_us-central1_theorem-us-central1", "-n", "builds-bet", "logs", "-f",
            "--tail=-1", POD]


def read_seconds(tmp_path: Path, popen: Popen) -> list:
    """The seconds of each read of the log, in their order; each read must be follow's command line for the pod."""
    assert [argv for argv, _ in popen.calls] == [logs_argv(tmp_path, argv[2]) for argv, _ in popen.calls]
    return [float(argv[2]) for argv, _ in popen.calls]


def test_wait_reads_the_log_again_when_kubectl_ends_with_0_before_the_line(tmp_path, helper):
    """No refusal and no local log at the read that ended with exit 0: the second read finds the end line, and wait
    ends as for any completed request."""
    log = b"native capture done\n"
    fakes = Fakes(kubectl=answer(out=PODS), **{f"cat {OUT}12/exit.json": answer(out=exit_json(helper, tmp_path, 12, 2, 33)),
                                               f"cat {OUT}12/log.txt": answer(out=log)})
    first, second = Stream(PARTIAL, 0), Stream(LOG, 141)
    popen = Popen(first, second)
    code, lines = wait_main(tmp_path, fakes, popen, sleep=[].append)
    assert code == 2, lines
    path = tmp_path / "bet2428-impl" / "wb-logs" / f"{INTENT}-12.log"
    assert path.read_bytes() == log
    assert lines[0].startswith(AGAIN) and lines[1:] == [
        "native capture done",
        f"workbench 12 exit 2 seconds 33 (tarball sha256 {'b' * 64}); log {path} ({len(log)} bytes)"]
    # exit.json and log.txt are read once each, after the end line; no stop object is written.
    assert [argv for argv, _ in fakes.calls][1:] == [["gcloud", "storage", "cat", f"{OUT}12/exit.json"],
                                                    ["gcloud", "storage", "cat", f"{OUT}12/log.txt"]]
    (argv1, _), (argv2, _) = popen.calls
    assert argv1 == logs_argv(tmp_path, 10800)
    # The second read has the seconds left of the one --timeout, no more.
    assert argv2[:2] + argv2[3:] == argv1[:2] + argv1[3:] and 0 < float(argv2[2]) <= 10800
    assert first.stdout.closed and second.stdout.closed and first.waited == second.waited == [wb.END_SECONDS]


def test_wait_reads_on_after_six_reads_that_end_with_0_before_the_line(tmp_path, helper):
    """Six reads end with exit 0 before the line and the seventh finds it, all within the one --timeout: wait ends as
    for any completed request. Each read has all the seconds left, and a pause within them comes before it."""
    log = b"native capture done\n"
    fakes = Fakes(kubectl=answer(out=PODS), **{f"cat {OUT}12/exit.json": answer(out=exit_json(helper, tmp_path, 12, 2, 33)),
                                               f"cat {OUT}12/log.txt": answer(out=log)})
    popen = Popen(*(Stream(PARTIAL, 0) for _ in range(6)), Stream(LOG, 141))
    # The clock: read k (from 1) ends at 1000 + 11k - 10 s, and the pause after it ends 10 s later.
    ends = [1000.0 + 11 * k - 10 for k in range(1, 7)]
    slept = []
    code, lines = wait_main(tmp_path, fakes, popen, "--timeout", "600",
                            clock=Clock(1000.0, *(t for end in ends for t in (end, end + 10))), sleep=slept.append)
    assert code == 2, lines
    path = tmp_path / "bet2428-impl" / "wb-logs" / f"{INTENT}-12.log"
    assert path.read_bytes() == log
    assert all(line.startswith(AGAIN) for line in lines[:6]) and lines[6:] == [
        "native capture done",
        f"workbench 12 exit 2 seconds 33 (tarball sha256 {'b' * 64}); log {path} ({len(log)} bytes)"]
    assert [argv for argv, _ in fakes.calls][1:] == [["gcloud", "storage", "cat", f"{OUT}12/exit.json"],
                                                    ["gcloud", "storage", "cat", f"{OUT}12/log.txt"]]
    assert read_seconds(tmp_path, popen) == [600, 589, 578, 567, 556, 545, 534]
    # A pause before each read made again: none at once (no tight loop of reads), each within the seconds left.
    assert len(slept) == 6 and all(1 <= pause < 1600.0 - end for pause, end in zip(slept, ends))


def test_wait_reads_in_the_last_fraction_of_a_second_of_its_timeout(tmp_path, helper):
    """0.5 s of --timeout is left after a read that ends with exit 0 before the line: the timeout has not passed. The
    pause takes part of that half second, and the read in the rest finds the line."""
    log = b"ok\n"
    fakes = Fakes(kubectl=answer(out=PODS), **{f"cat {OUT}12/exit.json": answer(out=exit_json(helper, tmp_path, 12, 2, 33)),
                                               f"cat {OUT}12/log.txt": answer(out=log)})
    popen = Popen(Stream(PARTIAL, 0), Stream(LOG, 141))
    slept = []
    code, lines = wait_main(tmp_path, fakes, popen, "--timeout", "600", clock=Clock(1000.0, 1599.5, 1599.75),
                            sleep=slept.append)
    assert code == 2, lines
    path = tmp_path / "bet2428-impl" / "wb-logs" / f"{INTENT}-12.log"
    assert path.read_bytes() == log
    assert lines[0].startswith(AGAIN) and lines[1:] == [
        "ok", f"workbench 12 exit 2 seconds 33 (tarball sha256 {'b' * 64}); log {path} ({len(log)} bytes)"]
    assert read_seconds(tmp_path, popen) == [600, 0.25] and len(slept) == 1 and 0 < slept[0] < 0.5


@pytest.mark.parametrize("readings", [(1600.0,), (1601.5,), (1599.5, 1600.0)],
                         ids=["at-the-end", "after-the-end", "at-the-end-after-a-pause"])
def test_wait_refuses_at_and_after_the_end_of_its_timeout_without_the_line(tmp_path, readings):
    """The clock reads the end of --timeout or later after a read that ends with exit 0 before the line, or after the
    pause that follows it: a refusal that names the timeout, and no read after it. exit.json is read once, no local
    log is written, and the workbench Job runs on (no stop object)."""
    fakes = Fakes(kubectl=answer(out=PODS), **{f"cat {OUT}12/exit.json": answer(1, err=cat_none(f"{OUT}12/exit.json"))})
    popen = Popen(Stream(PARTIAL, 0))
    slept = []
    code, lines = wait_main(tmp_path, fakes, popen, "--timeout", "600", clock=Clock(1000.0, *readings),
                            sleep=slept.append)
    assert code == 1
    assert lines[-2:] == [
        f"refused: --timeout 600 s passed: the log of pod {POD} ended with exit 0 before the line {LINE}; its last "
        "line: 'sync: wrote pcuic/theories/A.v'",
        f"{OUT}12/exit.json: absent",
    ]
    assert read_seconds(tmp_path, popen) == [600]
    # A pause only while seconds are left, and within them.
    left = 1600.0 - readings[0]
    assert len(slept) == (1 if left > 0 else 0) and all(0 < pause < left for pause in slept)
    assert len(lines) == 2 + len(slept) and all(line.startswith(AGAIN) for line in lines[:-2])
    assert [argv[:3] for argv, _ in fakes.calls] == [["kubectl", "--kubeconfig", f"{tmp_path}/central-kubeconfig"],
                                                     ["gcloud", "storage", "cat"]]
    assert not (tmp_path / "bet2428-impl").exists()


@pytest.mark.parametrize("code, last", [(124, "workbench idle 2026-12-06T12:42:00Z"),
                                        (1, "rpc error: code = Unknown desc = pod is gone")])
def test_wait_names_the_exit_of_a_second_read_that_ends_otherwise(tmp_path, code, last):
    fakes = Fakes(kubectl=answer(out=PODS), **{f"cat {OUT}12/exit.json": answer(1, err=cat_none(f"{OUT}12/exit.json"))})
    popen = Popen(Stream(PARTIAL, 0), Stream(PARTIAL + last + "\n", code))
    found, lines = wait_main(tmp_path, fakes, popen, "--timeout", "600", clock=Clock(1000.0, 1007.5, 1017.5),
                             sleep=[].append)
    assert found == 1 and lines[0].startswith(AGAIN)
    assert lines[1:] == [
        f"refused: the log of pod {POD} ended without the line {LINE} (timeout --foreground 582.5 kubectl logs ended "
        f"with {code}; 124: the timeout passed); its last line: {last!r}",
        f"{OUT}12/exit.json: absent",
    ]
    assert not (tmp_path / "bet2428-impl").exists()


@pytest.mark.parametrize("case", ["exit-absent", "exit-empty", "exit-keys", "exit-other", "exit-unread", "log-absent",
                                  "log-unread"])
def test_wait_after_a_second_read_refuses_a_bad_completion(tmp_path, helper, case):
    """The completion that a second read finds gets the checks of any completion, with the same refusals."""
    exit_url, log_url = f"{OUT}12/exit.json", f"{OUT}12/log.txt"
    raw = exit_json(helper, tmp_path, 12, 2, 33)
    other = json.loads(raw)
    other["exit"] = 0
    answers, reason = {
        "exit-absent": ({f"cat {exit_url}": answer(1, err=cat_none(exit_url))},
                        f"{exit_url} is absent, though the pod printed 'workbench 12 exit 2' after its upload"),
        "exit-empty": ({f"cat {exit_url}": answer(out=b"")},
                       f"{exit_url} is not JSON: Expecting value: line 1 column 1 (char 0)"),
        "exit-keys": ({f"cat {exit_url}": answer(out=b'{"n": 12, "exit": 2, "seconds": 33}\n')},
                      f"{exit_url} is not an object of the keys ['cmd', 'exit', 'n', 'seconds', 'tarball_sha256']"),
        "exit-other": ({f"cat {exit_url}": answer(out=json.dumps(other).encode())},
                       f"{exit_url} gives n 12, exit 0, seconds 33, not the pod's line 'workbench 12 exit 2 seconds 33'"),
        "exit-unread": ({f"cat {exit_url}": answer(1, err=DENIED)},
                        f"gcloud storage cat {exit_url} exited 1: {DENIED.decode().strip()}"),
        "log-absent": ({f"cat {exit_url}": answer(out=raw), f"cat {log_url}": answer(1, err=cat_none(log_url))},
                       f"{OUT}12/log.txt is absent, though the pod printed its end line after its upload"),
        "log-unread": ({f"cat {exit_url}": answer(out=raw), f"cat {log_url}": answer(1, err=DENIED)},
                       f"gcloud storage cat {log_url} exited 1: {DENIED.decode().strip()}"),
    }[case]
    fakes = Fakes(kubectl=answer(out=PODS), **answers)
    code, lines = wait_main(tmp_path, fakes, Popen(Stream(PARTIAL, 0), Stream(LOG, 141)), sleep=[].append)
    assert (code, lines[1:]) == (1, [f"refused: {reason}"]) and lines[0].startswith(AGAIN)
    assert not (tmp_path / "bet2428-impl").exists()


def test_wait_after_a_second_read_never_writes_over_a_log_made_meanwhile(tmp_path, helper):
    path = tmp_path / "kept.log"

    class Making(Stream):
        def wait(self, timeout=None):
            path.write_text("kept\n")
            return super().wait(timeout)

    fakes = Fakes(kubectl=answer(out=PODS), **{f"cat {OUT}12/exit.json": answer(out=exit_json(helper, tmp_path, 12, 2, 33)),
                                               f"cat {OUT}12/log.txt": answer(out=b"new\n")})
    code, lines = wait_main(tmp_path, fakes, Popen(Making(PARTIAL, 0), Stream(LOG, 141)), "--log-out", str(path),
                            sleep=[].append)
    assert (code, lines[1:]) == (1, [f"refused: --log-out {path} exists: a log is never written over a file"])
    assert lines[0].startswith(AGAIN)
    assert path.read_text() == "kept\n"


# --- stop ------------------------------------------------------------------------------------------------------------


def test_stop_writes_the_stop_object_create_only(tmp_path):
    fakes = Fakes(cp=answer())
    out = io.StringIO()
    assert wb.main(["stop", "--intent", INTENT], run=fakes.run, environ={"TMPDIR": str(tmp_path)}, out=out) == 0
    assert fakes.uploaded == {f"{IN}stop": b"stop\n"}
    assert fakes.calls[0][0][:4] == ["gcloud", "storage", "cp", "--if-generation-match=0"]
    fakes = Fakes(cp=answer(1, err=PRECONDITION))
    out = io.StringIO()
    assert wb.main(["stop", "--intent", INTENT], run=fakes.run, environ={"TMPDIR": str(tmp_path)}, out=out) == 1
    assert out.getvalue() == (f"refused: {IN}stop is there already: the workbench was told to stop before (ERROR: "
                              "(gcloud.storage.cp) HTTPError 412: At least one of the pre-conditions you specified did "
                              "not hold.)\n")
