"""Tests of ``render_build.py``, BET-2428's builds-bet Jobs (plan.md v20, T2 and 5.11), and of build.sh's k3 steps
(Verification document v4, k3; plan.md v25, T6) and capture steps (plan.md v25 and v31, G1) as bash runs them.

Inputs as production makes them: BET-1402's real Job specs and F's real build outputs (``fixtures/``, with their
sources in ``fixtures/SOURCES.md``), the real ``git archive`` of F from this repository, the real scripts of this
directory and the fake bucket and manager of ``bench/conftest.py``. No test reaches gs:// or a cluster, and none runs
reports.sh (it sends signals: ``test_build_end.sh`` runs it in a Job). build.sh's k3 steps run with make, the check
scripts and the bucket client replaced by bash functions; ``test_k3.py`` runs them with the real inventory helper.
"""

from __future__ import annotations

import copy
import hashlib
import io
import json
import os
import re
import shlex
import subprocess
import sys
import tarfile
from pathlib import Path
from types import SimpleNamespace

import pytest

import host_ops
import k3_inventory
import ledger
import render_build as rb

F = "66799c56d6f73adcaef876c1328b96e2180c5837"
#: H1-F.yaml's INPUTS line for F's source tarball, and guard-F-H1-r2.yaml's SRC_SHA and TARBALL_SHA.
F_SOURCE_SHA256 = "7bf018a1654f981e777ee809a1c65dea9196d9f2e540267cce0140fa731b4d60"
F_TARBALL_SHA256 = "a29607a091b449933e78385310f5812dc82271784930c20ce91c3cf80f7e0b6c"
SESSION = "01a24815-5a66-77dc-931c-933d0793a7ed"
INTENT = "0a1b2c3d4e5f"
HERE = Path(rb.__file__).resolve().parent
BENCH = HERE.parent
FIXTURES = HERE / "fixtures"
SEVEN = ["utils", "common", "template-rocq", "pcuic", "safechecker", "template-pcuic", "safechecker-plugin"]
PODREPORT = (BENCH / "podreport.py").read_bytes()
PODREPORT_SHA256 = hashlib.sha256(PODREPORT).hexdigest()
TARBALL_OBJECT = f"in/bet/bet2428/build-inputs/metarocq-{F}.tar.gz"
PODREPORT_OBJECT = f"in/bet/bet2428/bench/{PODREPORT_SHA256}/podreport.py"
F_BUILD = f"results/BET-2428/bench/build-outputs/{F}"
PUBLICATION_OBJECT, PUBLICATION_BYTES = host_ops.helper_input("publication.py")
SYNC_OBJECT, SYNC_BYTES = host_ops.helper_input("workbench_sync.py")
C = ".spec.template.spec.containers[0]"
ISSUE_LABELS = {"theorem.dev/issue": "BET-2428", "theorem.dev/omp-session": SESSION, "theorem.dev/bench-intent": INTENT}
TITLE = {"theorem.dev/omp-session-title": "BET-2428 implementer"}
STAMP_ENV = {
    "BET2428_INTENT": {
        "name": "BET2428_INTENT",
        "valueFrom": {"fieldRef": {"fieldPath": "metadata.labels['theorem.dev/bench-intent']"}},
    },
    "BET2428_JOB_NAME": {
        "name": "BET2428_JOB_NAME",
        "valueFrom": {"fieldRef": {"fieldPath": "metadata.labels['batch.kubernetes.io/job-name']"}},
    },
    "BET2428_REPORTS": {"name": "BET2428_REPORTS", "value": "results/BET-2428/pre-drivers/"},
}
#: The paths that differ from BET-1402's Job in every Job of the renderer: names, labels, annotations, the script.
COMMON_CHANGES = {
    ".metadata.generateName",
    ".metadata.labels.theorem.dev/issue",
    ".metadata.labels.theorem.dev/omp-session",
    ".metadata.labels.theorem.dev/kind",
    ".metadata.labels.theorem.dev/bench-intent",
    ".metadata.annotations.theorem.dev/omp-session-title",
    ".metadata.annotations.bet1402/host",
    ".metadata.annotations.bet1402/checker",
    ".spec.template.metadata.labels.theorem.dev/kind",
    ".spec.template.metadata.labels.theorem.dev/issue",
    ".spec.template.metadata.labels.theorem.dev/omp-session",
    ".spec.template.metadata.labels.theorem.dev/cpu-qos",
    ".spec.template.metadata.labels.theorem.dev/bench-intent",
    ".spec.template.metadata.annotations.theorem.dev/omp-session-title",
    f"{C}.args[0]",
    *(f"{C}.env[{name}]" for name in ("PODREPORT", "PODREPORT_SHA256", *STAMP_ENV)),
}
MISSING = object()


def fixture(name: str) -> dict:
    return json.loads((FIXTURES / name).read_bytes())


def script(name: str) -> str:
    return (HERE / name).read_text(encoding="utf-8")


def render(tmp_path, *argv, bucket=None, name="job.json"):
    """``render_build.main`` as the command line runs it: (exit code, printed lines, manifest or None, --out path)."""
    out = io.StringIO()
    path = tmp_path / name
    code = rb.main([*argv, "--session", SESSION, "--out", str(path)], bucket=bucket, new_intent=lambda: INTENT, out=out)
    manifest = json.loads(path.read_bytes()) if code == 0 else None
    return code, out.getvalue().splitlines(), manifest, path


def flat(doc, path=""):
    """The leaves of a manifest by path; a container's env is keyed by each entry's name, the entry a leaf."""
    if isinstance(doc, dict):
        return {leaf: value for key, item in doc.items() for leaf, value in flat(item, f"{path}.{key}").items()}
    if isinstance(doc, list) and path.endswith(".env"):
        names = [entry["name"] for entry in doc]
        assert len(names) == len(set(names)), names
        return {f"{path}[{entry['name']}]": entry for entry in doc}
    if isinstance(doc, list):
        return {leaf: value for i, item in enumerate(doc) for leaf, value in flat(item, f"{path}[{i}]").items()}
    return {path: doc}


def changes(ours: dict, theirs: dict) -> set:
    a, b = flat(ours), flat(theirs)
    return {p for p in a.keys() | b.keys() if a.get(p, MISSING) != b.get(p, MISSING)}


def env(job: dict) -> dict:
    return {entry["name"]: entry for entry in job["spec"]["template"]["spec"]["containers"][0]["env"]}


def put_f_build(store, folder=F_BUILD):
    store[f"{folder}/build.json"] = (FIXTURES / "bet1402-H1-F-build.json").read_bytes()
    store[f"{folder}/metarocq.tar.gz.sha256"] = (FIXTURES / "bet1402-H1-F-metarocq.tar.gz.sha256").read_bytes()


def submit_line(path: Path, deadline: int) -> str:
    return (f"submit: python3 {BENCH / 'ledger.py'} create --manifest {path.resolve()} --namespace builds-bet "
            f"--deadline-seconds {deadline}")


def wrote_line(path: Path) -> str:
    data = path.read_bytes()
    return f"wrote {path.resolve()} ({len(data)} bytes): sha256 {hashlib.sha256(data).hexdigest()}"


# --- the build Job --------------------------------------------------------------------------------------------------


def test_build_job_is_h1f_with_the_listed_changes(tmp_path):
    code, lines, job, path = render(tmp_path, "--commit", F, "--reports", "pre-drivers")
    assert code == 0, lines
    theirs = fixture("bet1402-H1-F.json")
    added = {f"{C}.env[{name}]" for name in ("WITH_TEST_SUITE", "IN", "DEST", "PUBLICATION", "PUBLICATION_SHA256")}
    rule = ".spec.podFailurePolicy.rules[1]"
    assert {p for p in changes(job, theirs) if p.startswith(rule)} == {
        p for p in flat(job) if p.startswith(rule)
    }
    assert job["spec"]["podFailurePolicy"]["rules"] == [
        {"action": "Count", "onPodConditions": [{"type": "DisruptionTarget"}]},
        {"action": "FailJob", "onExitCodes": {"containerName": "build", "operator": "In",
                                               "values": [2, 11, 12, 13, 20, 21, 22, 23, 30, 31, 32, 33, 34, 35,
                                                          36, 37, 38, 39, 40, 41, 50, 51, 60, 61]}},
    ]
    # Shell return codes exclude the GCS Python block; helpers now live in ordinary modules.
    text = script("build.sh")
    shell = text.replace(host_ops.gcs_block(text), "")
    codes = {int(c) for c in re.findall(r"return (\d+)", shell)} - {10}
    assert codes == set(rb.BUILD_DETERMINISTIC_EXITS) - {2}
    assert re.search(r"exit 2\b", shell)
    assert {p for p in changes(job, theirs) if not p.startswith(rule)} == COMMON_CHANGES | added
    assert job["metadata"]["generateName"] == "bet2428-bench-build-66799c56d6f7-"
    assert job["metadata"]["labels"] == {**ISSUE_LABELS, "theorem.dev/kind": "bet2428-bench-build"}
    assert job["spec"]["template"]["metadata"]["labels"] == {
        **ISSUE_LABELS,
        "theorem.dev/kind": "bet2428-bench-build",
        "theorem.dev/cpu-qos": "guaranteed",
    }
    assert job["metadata"]["annotations"] == TITLE
    assert job["spec"]["template"]["metadata"]["annotations"] == {**TITLE, "size.theorem.dev/source": "placeholder"}
    e = env(job)
    assert e["WITH_TEST_SUITE"] == {"name": "WITH_TEST_SUITE", "value": "0"}
    assert e["IN"] == {"name": "IN", "value": "gs://theorem-build-io/in/bet/bet2428/build-inputs"}
    assert e["DEST"] == {"name": "DEST", "value": f"gs://theorem-build-io/{F_BUILD}"}
    assert e["PODREPORT"] == {"name": "PODREPORT", "value": f"gs://theorem-build-io/{PODREPORT_OBJECT}"}
    assert e["PODREPORT_SHA256"] == {"name": "PODREPORT_SHA256", "value": PODREPORT_SHA256}
    assert {name: e[name] for name in STAMP_ENV} == STAMP_ENV
    # F's INPUTS are H1-F.yaml's, byte for byte: the git archive of F is BET-1402's staged tarball.
    assert e["INPUTS"]["value"].splitlines()[0] == f"{F_SOURCE_SHA256} metarocq-{F}.tar.gz"
    assert e["INPUTS"] == env(theirs)["INPUTS"]
    assert job["spec"]["template"]["spec"]["containers"][0]["args"] == [script("reports.sh") + "\n" + script("build.sh")]
    assert "suspend" not in job["spec"]
    assert lines[-2:] == [wrote_line(path), submit_line(path, 14_400)]
    assert path.read_bytes() == (json.dumps(job, indent=2, sort_keys=True) + "\n").encode()


def test_build_with_the_test_suite(tmp_path):
    code, _, plain, _ = render(tmp_path, "--commit", F, "--reports", "pre-drivers", name="plain.json")
    assert code == 0
    code, lines, suite, _ = render(tmp_path, "--commit", F, "--reports", "pre-drivers", "--with-test-suite", name="ts.json")
    assert code == 0
    assert changes(suite, plain) == {f"{C}.env[{name}]" for name in
                                     ("WITH_TEST_SUITE", "DEST", "ADDED_TESTS", "K3_INVENTORY", "K3_INVENTORY_SHA256")}
    assert env(suite)["WITH_TEST_SUITE"]["value"] == "1"
    assert env(suite)["DEST"]["value"] == f"gs://theorem-build-io/{F_BUILD}-test-suite"
    assert env(suite)["ADDED_TESTS"] == {"name": "ADDED_TESTS", "value": ""}
    assert lines[1] == f"outputs gs://theorem-build-io/{F_BUILD}-test-suite/, ADDED_TESTS (none)"


def test_build_with_added_tests(tmp_path):
    code, lines, job, _ = render(tmp_path, "--commit", F, "--reports", "pre-drivers", "--with-test-suite",
                                 "--added-test", "eta_cbn_schedule.vo", "--added-test", "eta_cbn_schedule_timeout.vo")
    assert code == 0, lines
    assert env(job)["ADDED_TESTS"] == {"name": "ADDED_TESTS", "value": "eta_cbn_schedule.vo eta_cbn_schedule_timeout.vo"}
    assert lines[1] == (f"outputs gs://theorem-build-io/{F_BUILD}-test-suite/, ADDED_TESTS eta_cbn_schedule.vo "
                        "eta_cbn_schedule_timeout.vo")


TARGET_FORM = "is not a .vo target below test-suite/ (segments of letters, digits, _ and -, ending .vo)"


@pytest.mark.parametrize(
    "argv, reason",
    [
        (["--commit", F, "--added-test", "a.vo"], "--added-test needs --with-test-suite: only k3's build runs the added tests"),
        (["--commit", F, "--with-test-suite", "--added-test", "../a.vo"], f"--added-test '../a.vo' {TARGET_FORM}"),
        (["--commit", F, "--with-test-suite", "--added-test", "a.v"], f"--added-test 'a.v' {TARGET_FORM}"),
        (["--commit", F, "--with-test-suite", "--added-test=-k.vo"], f"--added-test '-k.vo' {TARGET_FORM}"),
        (["--commit", F, "--with-test-suite", "--added-test", "a b.vo"], f"--added-test 'a b.vo' {TARGET_FORM}"),
        (["--commit", F, "--with-test-suite", "--added-test", "a.vo", "--added-test", "a.vo"],
         "--added-test 'a.vo' is given twice"),
        (["--guard", "--commit", F, "--with-test-suite", "--added-test", "a.vo"],
         "--guard takes no --added-test: it reads the build's tarball, and the build ran the tests"),
        (["--workbench", "--commit", F, "--added-test", "a.vo"],
         "--workbench takes no --added-test: it builds --commit once with make all, then compiles the requests it is sent"),
        (["--test-build-end", "--added-test", "a.vo"],
         "--test-build-end takes no --added-test: it builds nothing and reads back its end.json"),
    ],
)
def test_added_test_refused(tmp_path, argv, reason):
    code, lines, job, path = render(tmp_path, *argv, "--reports", "pre-drivers")
    assert (code, lines, job) == (1, [f"refused: {reason}"], None)
    assert not path.exists()


def test_build_manifest_refuses_added_tests_without_the_test_suite():
    with pytest.raises(rb.Refused, match="^added tests are built only by a build with the test-suite$"):
        rb.build_manifest(F, with_test_suite=False, added_tests=("a.vo",), source_sha256=F_SOURCE_SHA256,
                          podreport_sha256=PODREPORT_SHA256, session=SESSION, planted=None, suspend=False)


def _block(text: str, start: str, end: str) -> str:
    i = text.index(start)
    return text[i : text.index(end, i)]


@pytest.mark.parametrize(
    "with_test_suite, compile_line",
    [("0", "make -j16 " + " ".join(SEVEN)), ("1", "k3_build")],
)
def test_compile_line_and_install_loop(with_test_suite, compile_line):
    """build.sh's own compile and install steps, run by bash with ``make`` replaced by an echo (and ``k3_build`` by
    one): the test-suite build changes the compile step only, and both install the seven directories."""
    text = script("build.sh")
    assert re.findall(r"^\s*TARGETS=.*$", text, re.M) == ['TARGETS="' + " ".join(SEVEN) + '"']
    # /usr/bin/time is renamed so that $TIMEV stays empty and the echo, not a real make, runs where GNU time exists.
    steps = _block(text, "  phase compile\n", "  phase pack\n").replace("/usr/bin/time", "/nonexistent/time")
    program = (
        "set -uo pipefail\nphase() { :; }\nmake() { printf '%s\\n' \"make $*\"; }\nk3_build() { echo k3_build; }\n"
        f'JOBS=16 TARGETS="{" ".join(SEVEN)}" WITH_TEST_SUITE={with_test_suite}\nsteps() {{\n{steps}}}\nsteps\n'
    )
    done = subprocess.run(["bash", "-c", program], capture_output=True, text=True, timeout=30, stdin=subprocess.DEVNULL)
    assert (done.returncode, done.stderr) == (0, "")
    assert done.stdout.splitlines() == [compile_line] + [f"make -C {d} install" for d in SEVEN]


@pytest.mark.parametrize(
    "with_test_suite, has_time, result",
    [("1", False, "TIMED=1 needs GNU time: rocq makefile times each file with 'command time -f'\nrc 35"),
     ("1", True, "rc 0"), ("0", False, "rc 0")],
)
def test_test_suite_build_needs_gnu_time(tmp_path, with_test_suite, has_time, result):
    text = script("build.sh")
    check = _block(text, '  if [ "$WITH_TEST_SUITE" = 1 ] && ! command time', "\n  phase deps-check")
    bin_dir = tmp_path / "bin"
    bin_dir.mkdir()
    if has_time:
        (bin_dir / "time").write_text("#!/bin/sh\nexit 0\n")
        (bin_dir / "time").chmod(0o755)
    program = f"WITH_TEST_SUITE={with_test_suite}\nstep() {{\n{check}\n  return 0\n}}\nstep; echo \"rc $?\"\n"
    done = subprocess.run(["/bin/bash", "-c", program], capture_output=True, text=True, timeout=30,
                          env={"PATH": str(bin_dir)}, stdin=subprocess.DEVNULL)
    assert done.stdout.strip() == result


@pytest.mark.parametrize("rc", [36, 37])
def test_a_failed_k3_build_fails_the_build_with_its_code(rc):
    steps = _block(script("build.sh"), "  phase compile\n", "  phase install\n")
    program = (f"set -uo pipefail\nphase() {{ :; }}\nk3_build() {{ return {rc}; }}\nWITH_TEST_SUITE=1\n"
               f'steps() {{\n{steps}  echo "not reached"\n}}\nsteps; echo "rc $?"\n')
    done = subprocess.run(["bash", "-c", program], capture_output=True, text=True, timeout=30, stdin=subprocess.DEVNULL)
    assert (done.stdout, done.stderr) == (f"rc {rc}\n", "")


def test_k3_build_runs_k3s_commands_in_order():
    """k3_build (build.sh's text) with make, bash and python3 replaced by echoes: the eight targets, the keep-going
    builds, each check of K3_CHECKS alone in test-suite/, each added target alone, then the inventory; commands.tsv
    holds each command's name, directory, exit and words (the inventory helper reads it)."""
    text = script("build.sh")
    definitions = _block(text, 'K3_REQUIRED="', "\nmain() {")
    program = (
        "set -uo pipefail\nmake() { echo \"make $*\"; }\nbash() { echo \"bash $*\"; return 1; }\n"
        "python3() { echo \"python3 $*\"; }\n" + definitions + "\n"
        'T=$(mktemp -d)\nmkdir -p "$T/src/metarocq/test-suite" "$T/out"\n'
        'OUT=$T/out SRC=$T/src COMMIT=0123 JOBS=16 TIMEV= ADDED_TESTS="a.vo sub/b.vo"\nunset OCAMLPATH\n'
        'k3_build; echo "rc $?"\ncat "$T/out/k3/commands.tsv"\nrm -r "$T"\n'
    )
    done = subprocess.run(["bash", "-c", program], capture_output=True, text=True, timeout=30, stdin=subprocess.DEVNULL,
                          env={"PATH": os.environ["PATH"], "TMPDIR": os.environ.get("TMPDIR", "/tmp")})
    assert done.stderr == ""
    lines = done.stdout.splitlines()
    required = "make -j16 utils common template-rocq pcuic safechecker template-pcuic safechecker-plugin quotation TIMED=1"
    checks = ["bash check_fail_messages.sh nested_positivity.v", "bash check_fail_messages.sh positivity_red.v",
              "bash check_fail_messages.sh template_partial.v", "bash check_fail_messages.sh prim_ops.v",
              "bash check_assumptions.sh prim_ops_instance.v", "bash check_fail_messages.sh coind_case.v",
              "bash check_fail_messages.sh eta_f1.v", "bash check_opaque_unreadable.sh", "make -C plugin-demo"]
    rows = [("required", ".", 0, required), ("erasure", ".", 0, "make -k -j16 -C erasure TIMED=1"),
            ("erasure-plugin", ".", 0, "make -k -j16 -C erasure-plugin TIMED=1"),
            ("test-suite-makefile", ".", 0, "make -C test-suite Makefile.rocq"),
            ("test-suite", ".", 0, "make -k -j16 -C test-suite -f Makefile.rocq TIMED=1"),
            *((f"check-{i}", "test-suite", 0 if check.startswith("make") else 1, check) for i, check in
              enumerate(checks, 1)),
            ("added-1", ".", 0, "make -C test-suite -f Makefile.rocq TIMED=1 a.vo"),
            ("added-2", ".", 0, "make -C test-suite -f Makefile.rocq TIMED=1 sub/b.vo")]
    assert [line for line in lines if line.startswith("k3 ") and "exit" in line] == [
        f"k3 {name} exit {rc} (log k3/{name}.log)" for name, _, rc, _ in rows]
    tree = lines[0].split("OCAMLPATH=", 1)[1].split("/template-rocq/:", 1)[0]
    ocamlpath = f"{tree}/template-rocq/:{tree}/safechecker-plugin/src:{tree}/erasure-plugin/src:"
    assert lines[0] == f"k3 OCAMLPATH={ocamlpath} (inherited: unset)"
    scratch = Path(tree).parent.parent
    assert lines[-len(rows) - 2] == (f"python3 /scratch/k3-inventory.py write --tree={tree} --logs={scratch}/out/k3 "
                                     f"--commit=0123 --ocamlpath={ocamlpath} --added-tests=a.vo sub/b.vo "
                                     f"--out={scratch}/out/k3-inventory.json")
    assert lines[-len(rows) - 1] == "rc 0"
    assert [tuple(line.split("\t")) for line in lines[-len(rows):]] == [(n, d, str(rc), c) for n, d, rc, c in rows]


def test_k3_checks_are_fs_test_suite_makefile_checks():
    """K3_CHECKS (build.sh, as bash reads the array) equals the checks of F's test-suite/Makefile as the inventory
    helper reads them (the one reader both the pod and this test use)."""
    text = script("build.sh")
    block = _block(text, "K3_CHECKS=(\n", "\n)\n") + "\n)\n"
    done = subprocess.run(["bash", "-c", block + 'printf "%s\\n" "${K3_CHECKS[@]}"'], capture_output=True, text=True,
                          timeout=30, stdin=subprocess.DEVNULL)
    with tarfile.open(fileobj=io.BytesIO(host_ops.git_archive(F)), mode="r:gz") as tar:
        makefile = tar.extractfile("metarocq/test-suite/Makefile").read().decode("utf-8")
    assert done.stdout.splitlines() == k3_inventory.makefile_checks(makefile)
    assert len(done.stdout.splitlines()) == 9


ADDED_SAMPLES = ["", "a.vo", "a.vo sub/b_c-2.vo", "../x.vo", "x.v", "a.vo a.vo", "*.vo", "-k.vo", "/abs.vo", "a//b.vo"]


@pytest.mark.parametrize("value", ADDED_SAMPLES)
def test_added_tests_rule_of_build_sh_and_of_the_renderer_agree(tmp_path, value):
    """build.sh's own ADDED_TESTS check downloads the staged module and runs it with python3; it
    refuses exactly what the renderer refuses; a glob is not expanded (a file z.vo is there to match *.vo)."""
    text = script("build.sh")
    block = _block(text, 'if [ "$WITH_TEST_SUITE" = 1 ]; then\n  [ "${ADDED_TESTS+set}"', "\nphase() {")
    helper = tmp_path / "k3-inventory.py"
    block = block.replace("/scratch/k3-inventory.py", str(helper))
    source = tmp_path / "staged.py"
    source.write_bytes(Path(k3_inventory.__file__).read_bytes())
    sha = hashlib.sha256(source.read_bytes()).hexdigest()
    bootstrap = (f"K3_INVENTORY=gs://fixture/inventory K3_INVENTORY_SHA256={sha}\n"
                 f'python3() {{ if [ "$1" = /scratch/gcs.py ]; then cp {shlex.quote(str(source))} "$4"; '
                 'else command python3 "$@"; fi; }\n')
    (tmp_path / "z.vo").write_text("")
    program = f"{bootstrap}WITH_TEST_SUITE=1 ADDED_TESTS={shlex.quote(value)}\n{block}\necho accepted\n"
    done = subprocess.run(["bash", "-c", program], capture_output=True, text=True, timeout=30, stdin=subprocess.DEVNULL,
                          cwd=tmp_path)
    targets = [f"--added-test={word}" for word in value.split()]
    code, lines, _, _ = render(tmp_path, "--commit", F, "--reports", "pre-drivers", "--with-test-suite", *targets)
    if code == 0:
        assert (done.returncode, done.stdout) == (0, f"{helper}: OK\naccepted\n")
    else:
        why = lines[0].removeprefix("refused: --added-test ")
        assert (done.returncode, done.stdout) == (2, f"{helper}: OK\nADDED_TESTS: {why}; refusing\n")
    assert value not in ("../x.vo", "*.vo", "/abs.vo", "a//b.vo") or code == 1


@pytest.mark.parametrize(
    "with_test_suite, added, result",
    [("1", None, (2, "ADDED_TESTS is unset: a build with the test-suite takes it (empty for none); refusing\n")),
     ("0", "", (2, "ADDED_TESTS is given to a build without the test-suite; refusing\n")),
     ("0", None, (0, "accepted\n"))],
)
def test_added_tests_only_with_the_test_suite(tmp_path, with_test_suite, added, result):
    block = _block(script("build.sh"), 'if [ "$WITH_TEST_SUITE" = 1 ]; then\n  [ "${ADDED_TESTS+set}"', "\nphase() {")
    block = block.replace("/scratch/k3-inventory.py", str(tmp_path / "k3-inventory.py"))
    assign = "" if added is None else f"ADDED_TESTS={shlex.quote(added)}\n"
    program = f"WITH_TEST_SUITE={with_test_suite}\n{assign}{block}\necho accepted\n"
    done = subprocess.run(["bash", "-c", program], capture_output=True, text=True, timeout=30, stdin=subprocess.DEVNULL,
                          env={"PATH": os.environ["PATH"]})
    assert (done.returncode, done.stdout) == result


@pytest.mark.parametrize("main_rc", [0, 36])
def test_work_uploads_k3s_logs_and_inventory_beside_build_json(tmp_path, main_rc):
    """The actual shell passes every success artifact to the publisher; failures retain the old failed/pod path."""
    work = _block(script("build.sh"), "work() {\n", "\nreports_begin\n")
    out, src = tmp_path / "out", tmp_path / "src"
    (src / "metarocq" / "safechecker-plugin" / "src").mkdir(parents=True)
    out.mkdir()
    inventory = "" if main_rc else ': > "$OUT/k3-inventory.json"; touch "$OUT/ok"; '
    program = (
        "set -uo pipefail\nphase() { :; }\n"
        'python3() { echo "$*" >> "$OUT/calls"; [ "$2" = resolve ] && return 1; return 0; }\n'
        f'main() {{ mkdir -p "$OUT/k3"; : > "$OUT/k3/required.log"; : > "$OUT/k3/commands.tsv"; {inventory}'
        f"return {main_rc}; }}\n"
        f"{work}\n"
        f"OUT={shlex.quote(str(out))} SRC={shlex.quote(str(src))} DEST=gs://b/d PATCH=none HOSTNAME=pod "
        f"WITH_TEST_SUITE=1 COMMIT={F}\nwork\n"
    )
    done = subprocess.run(["bash", "-c", program], capture_output=True, text=True, timeout=30, stdin=subprocess.DEVNULL,
                          env={"PATH": os.environ["PATH"]})
    assert done.returncode == main_rc, done.stdout + done.stderr
    calls = [line.split() for line in (out / "calls").read_text().splitlines()]
    if main_rc == 0:
        assert calls[-1][:5] == ["/scratch/publication.py", "publish", "gs://b/d", "build.json", F]
        assert calls[-1][-4:] == [f"k3-inventory.json={out}/k3-inventory.json", f"k3/commands.tsv={out}/k3/commands.tsv",
                                  f"k3/required.log={out}/k3/required.log", f"build.json={out}/build.json"]
    else:
        assert calls[-2:] == [["/scratch/gcs.py", "put", f"{out}/k3/commands.tsv", "gs://b/d/failed/pod/k3/commands.tsv"],
                              ["/scratch/gcs.py", "put", f"{out}/k3/required.log", "gs://b/d/failed/pod/k3/required.log"]]
        assert not [call for call in calls if call[1] == "publish"]


# --- the guard read ------------------------------------------------------------------------------------------------


def test_guard_job_is_guard_f_h1_r2_with_the_listed_changes(tmp_path, store, bucket):
    put_f_build(store)
    code, lines, job, path = render(tmp_path, "--guard", "--commit", F, "--reports", "pre-drivers", bucket=bucket)
    assert code == 0, lines
    theirs = fixture("bet1402-guard-F-H1-r2.json")
    added = {f"{C}.env[{name}]" for name in ("IN", "BUILD", "DEST", "PUBLICATION", "PUBLICATION_SHA256")}
    assert changes(job, theirs) == COMMON_CHANGES | added
    assert job["metadata"]["generateName"] == "bet2428-bench-guard-66799c56d6f7-"
    assert job["metadata"]["labels"] == {**ISSUE_LABELS, "theorem.dev/kind": "bet2428-bench-guard"}
    assert job["spec"]["template"]["metadata"]["labels"] == {
        **ISSUE_LABELS,
        "theorem.dev/kind": "bet2428-bench-guard",
        "theorem.dev/cpu-qos": "guaranteed",
    }
    e = env(job)
    assert e["SRC_SHA"]["value"] == F_SOURCE_SHA256
    assert e["TARBALL_SHA"]["value"] == F_TARBALL_SHA256
    assert e["IN"]["value"] == "gs://theorem-build-io/in/bet/bet2428/build-inputs"
    assert e["BUILD"]["value"] == f"gs://theorem-build-io/{F_BUILD}"
    assert e["DEST"]["value"] == f"gs://theorem-build-io/results/BET-2428/bench/guard-axioms/{F}"
    assert job["spec"]["template"]["spec"]["containers"][0]["args"] == [
        script("reports.sh") + "\n" + host_ops.compose_gcs(script("guard.sh"), script("build.sh"), "guard.sh")]
    assert lines[-2:] == [wrote_line(path), submit_line(path, 7_200)]
    assert bucket.calls == [("read", f"{F_BUILD}/complete.json"), ("read", f"{F_BUILD}/build.json"),
                            ("read", f"{F_BUILD}/build.json"), ("read", f"{F_BUILD}/metarocq.tar.gz.sha256")]


def test_guard_of_the_test_suite_build(tmp_path, store, bucket):
    put_f_build(store, F_BUILD + "-test-suite")
    code, lines, job, _ = render(tmp_path, "--guard", "--commit", F, "--with-test-suite", "--reports", "pre-drivers",
                                 bucket=bucket)
    assert code == 0, lines
    assert env(job)["BUILD"]["value"] == f"gs://theorem-build-io/{F_BUILD}-test-suite"
    assert env(job)["DEST"]["value"] == f"gs://theorem-build-io/results/BET-2428/bench/guard-axioms/{F}-test-suite"


def _other_commit(store):
    doc = json.loads(store[f"{F_BUILD}/build.json"])
    store[f"{F_BUILD}/build.json"] = json.dumps({**doc, "commit": "0" * 40}).encode()


@pytest.mark.parametrize(
    "case, change, reason",
    [
        ("no build.json", lambda s: s.pop(f"{F_BUILD}/build.json"),
         f"gs://theorem-build-io/{F_BUILD}/build.json is absent: that build is not done"),
        ("no sha256 file", lambda s: s.pop(f"{F_BUILD}/metarocq.tar.gz.sha256"),
         f"gs://theorem-build-io/{F_BUILD}/metarocq.tar.gz.sha256 is absent"),
        ("sha256 file of another form", lambda s: s.update({f"{F_BUILD}/metarocq.tar.gz.sha256": F_TARBALL_SHA256.encode()}),
         f"gs://theorem-build-io/{F_BUILD}/metarocq.tar.gz.sha256 is not one line '<sha256>  metarocq.tar.gz'"),
    ],
)
def test_guard_refuses_a_build_not_done(tmp_path, store, bucket, case, change, reason):
    put_f_build(store)
    change(store)
    code, lines, job, path = render(tmp_path, "--guard", "--commit", F, "--reports", "pre-drivers", bucket=bucket)
    assert (code, lines, job) == (1, [f"refused: {reason}"], None)


@pytest.mark.parametrize("change", [
    lambda s: s.update({f"{F_BUILD}/build.json": b""}),
    _other_commit,
], ids=["empty legacy build.json", "legacy build.json of another commit"])
def test_guard_refuses_a_legacy_build_without_the_expected_commit(tmp_path, store, bucket, change):
    import publication

    put_f_build(store)
    change(store)
    with pytest.raises(publication.Refused) as refused:
        rb.built_tarball(bucket, F, False)
    for cause in ("build.json", "commit", F):
        assert cause in str(refused.value)
    code, lines, job, path = render(tmp_path, "--guard", "--commit", F, "--reports", "pre-drivers", bucket=bucket)
    assert (code, job, path.exists()) == (1, None, False)
    for cause in ("build.json", "commit", F):
        assert cause in "\n".join(lines)


def test_guard_refuses_a_failed_read(tmp_path, store, bucket):
    put_f_build(store)
    error = f"gcloud cp gs://theorem-build-io/{F_BUILD}/build.json exited 1: ERROR: 403 denied"
    bucket.fail["read"][f"{F_BUILD}/build.json"] = error
    code, lines, _, path = render(tmp_path, "--guard", "--commit", F, "--reports", "pre-drivers", bucket=bucket)
    assert (code, lines) == (1, [f"refused: the read of gs://theorem-build-io/{F_BUILD}/build.json failed: {error}"])
    assert not path.exists()


# --- the TERM test's Job -------------------------------------------------------------------------------------------


def test_end_test_job(tmp_path):
    code, lines, job, path = render(tmp_path, "--test-build-end", "--reports", "pre-drivers")
    assert code == 0, lines
    theirs = fixture("bet1402-H1-F.json")
    removed = {f"{C}.env[{n}]" for n in ("HOST", "CHECKER", "COMMIT", "IMAGE_DIGEST", "PATCH", "INPUTS", "JOBS", "NODE_NAME")}
    resources = {f"{C}.resources.{kind}.{r}" for kind in ("requests", "limits") for r in ("cpu", "memory", "ephemeral-storage")}
    others = {".spec.backoffLimit", ".spec.activeDeadlineSeconds", ".spec.template.spec.activeDeadlineSeconds",
              f"{C}.name", f"{C}.env[BET2428_REPORTS_SH]", ".spec.template.spec.volumes[0].emptyDir.sizeLimit"}
    assert changes(job, theirs) == COMMON_CHANGES | removed | resources | others
    assert job["metadata"]["generateName"] == "bet2428-bench-build-end-test-"
    assert job["metadata"]["labels"]["theorem.dev/kind"] == "bet2428-bench-build"
    assert job["spec"]["template"]["metadata"]["labels"]["theorem.dev/bench-intent"] == INTENT
    assert (job["spec"]["backoffLimit"], job["spec"]["activeDeadlineSeconds"]) == (0, 900)
    assert job["spec"]["template"]["spec"]["activeDeadlineSeconds"] == 900
    container = job["spec"]["template"]["spec"]["containers"][0]
    assert container["resources"]["limits"] == {"cpu": "1", "memory": "1Gi", "ephemeral-storage": "1Gi"}
    assert container["args"] == [host_ops.gcs_block(script("build.sh")) + "\n" + script("test_build_end.sh")]
    assert env(job)["BET2428_REPORTS_SH"] == {"name": "BET2428_REPORTS_SH", "value": script("reports.sh")}
    assert lines[-2:] == [wrote_line(path), submit_line(path, 900)]


def test_gcs_block_is_build_sh_client():
    text = script("build.sh")
    block = host_ops.gcs_block(text)
    assert block.startswith("cat > /scratch/gcs.py <<'PY'\nimport http.client")
    assert block.endswith("\nPY\n") and block in text
    assert block.count("\nPY\n") == 1 and "def put(src, url, *, conflict=False):" in block
    with pytest.raises(host_ops.Refused, match=r"^build.sh does not hold the line \"cat > /scratch/gcs.py <<'PY'\" exactly once$"):
        host_ops.gcs_block(text + block)
    with pytest.raises(host_ops.Refused, match=r"^build.sh's GCS client block has no closing PY line$"):
        host_ops.gcs_block(block[: -len("PY\n")])


# --- the workbench ---------------------------------------------------------------------------------------------------

WB_ENV = {
    "WB_IN": "gs://theorem-build-io/in/bet/bet2428/workbench",
    "WB_OUT": "gs://theorem-build-io/results/BET-2428/bench/workbench",
    "WB_SECONDS": "20700",
    "WB_POLL": "15",
}
MARKER = "# BET2428-GCS-BLOCK"


def test_workbench_job_is_the_build_job_with_the_listed_changes(tmp_path):
    code, _, build, _ = render(tmp_path, "--commit", F, "--reports", "pre-drivers", name="build.json")
    assert code == 0
    code, lines, job, path = render(tmp_path, "--workbench", "--commit", F, "--reports", "pre-drivers")
    assert code == 0, lines
    rule = ".spec.podFailurePolicy.rules[1]"
    removed = {f"{C}.env[{name}]" for name in ("PATCH", "WITH_TEST_SUITE", "DEST", "PUBLICATION", "PUBLICATION_SHA256")}
    added = {f"{C}.env[{name}]" for name in (*WB_ENV, "WORKBENCH_SYNC", "WORKBENCH_SYNC_SHA256")}
    assert {p for p in changes(job, build) if p.startswith(rule)} == {p for p in flat(build) if p.startswith(rule)}
    assert {p for p in changes(job, build) if not p.startswith(rule)} == {
        ".metadata.generateName", ".spec.backoffLimit", f"{C}.args[0]", ".spec.activeDeadlineSeconds",
        ".spec.template.spec.activeDeadlineSeconds", ".spec.template.spec.nodeSelector.cloud.google.com/compute-class",
    } | removed | added
    assert job["metadata"]["generateName"] == "bet2428-bench-workbench-66799c56d6f7-"
    assert job["metadata"]["labels"] == {**ISSUE_LABELS, "theorem.dev/kind": "bet2428-bench-build"}
    assert job["spec"]["template"]["metadata"]["labels"] == {
        **ISSUE_LABELS,
        "theorem.dev/kind": "bet2428-bench-build",
        "theorem.dev/cpu-qos": "guaranteed",
    }
    assert (job["spec"]["activeDeadlineSeconds"], job["spec"]["template"]["spec"]["activeDeadlineSeconds"]) == (21_600,
                                                                                                              21_600)
    assert job["spec"]["template"]["spec"]["nodeSelector"] == {"cloud.google.com/compute-class": "default"}
    assert build["spec"]["template"]["spec"]["nodeSelector"] == {"cloud.google.com/compute-class": "spot"}
    assert job["spec"]["backoffLimit"] == 0
    assert job["spec"]["podFailurePolicy"]["rules"] == [{"action": "Count", "onPodConditions": [{"type": "DisruptionTarget"}]}]
    e = env(job)
    assert list(e) == ["BASH_ENV", "HOST", "CHECKER", "COMMIT", "IMAGE_DIGEST", "INPUTS", "JOBS", "NODE_NAME", "IN",
                       *WB_ENV, "PODREPORT", "PODREPORT_SHA256", "WORKBENCH_SYNC", "WORKBENCH_SYNC_SHA256", *STAMP_ENV]
    assert {name: e[name] for name in WB_ENV} == {name: {"name": name, "value": value} for name, value in WB_ENV.items()}
    assert e["COMMIT"] == {"name": "COMMIT", "value": F}
    assert e["INPUTS"]["value"].splitlines()[0] == f"{F_SOURCE_SHA256} metarocq-{F}.tar.gz"
    # The script: reports.sh, then workbench.sh with its marker line replaced by build.sh's GCS block, once.
    text = job["spec"]["template"]["spec"]["containers"][0]["args"][0]
    block = host_ops.gcs_block(script("build.sh"))
    assert text.startswith(script("reports.sh") + "\n")
    assert text == script("reports.sh") + "\n" + script("workbench.sh").replace(MARKER + "\n", block)
    assert text.count(block) == 1 and text.count("cat > /scratch/gcs.py <<'PY'\n") == 1
    assert "set -uo pipefail\numask 022\n" + block in text
    assert MARKER not in text and "BET2428-GCS-BLOCK" not in text
    parsed = subprocess.run(["bash", "-n", "-c", text], capture_output=True, text=True, timeout=30, stdin=subprocess.DEVNULL)
    assert (parsed.returncode, parsed.stderr) == (0, "")
    assert lines[0] == (f"bet2428-bench-build Job (workbench), intent {INTENT}, generateName "
                        "bet2428-bench-workbench-66799c56d6f7-, namespace builds-bet, activeDeadlineSeconds 21600, "
                        "reports results/BET-2428/pre-drivers/")
    assert lines[1] == (f"reads requests gs://theorem-build-io/in/bet/bet2428/workbench/{INTENT}/<n>.tar.gz and stop, "
                        f"writes gs://theorem-build-io/results/BET-2428/bench/workbench/{INTENT}/")
    assert lines[-2:] == [wrote_line(path), submit_line(path, 21_600)]


@pytest.mark.parametrize(
    "argv, reason",
    [
        (["--commit", F, "--with-test-suite"], "--workbench takes no --with-test-suite"),
        (["--commit", F, "--planted", "no-end"], "--workbench takes no --planted"),
        (["--commit", F, "--with-test-suite", "--planted", "no-end"], "--workbench takes no --with-test-suite, --planted"),
    ],
)
def test_workbench_refuses_a_test_suite_and_a_planted_mode(tmp_path, argv, reason):
    code, lines, job, path = render(tmp_path, "--workbench", *argv, "--reports", "pre-drivers")
    assert (code, lines, job) == (1, [f"refused: {reason}: it builds --commit once with make all, then compiles the "
                                      "requests it is sent"], None)
    assert not path.exists()


def test_workbench_needs_a_commit(tmp_path):
    code, lines, job, _ = render(tmp_path, "--workbench", "--reports", "pre-drivers")
    assert (code, lines, job) == (1, ["refused: --commit None is not 40 lower-case hex"], None)


@pytest.mark.parametrize(
    "change, reason",
    [
        (lambda t: t.replace(MARKER + "\n", ""), f"workbench.sh holds {MARKER!r} 0 times, not once"),
        (lambda t: t + MARKER + "\n", f"workbench.sh holds {MARKER!r} 2 times, not once"),
        (lambda t: t.replace(MARKER + "\n", "true " + MARKER + "\n"),
         f"workbench.sh holds {MARKER!r} other than as a line of its own"),
    ],
)
def test_workbench_script_needs_its_marker_line_once(change, reason):
    assert script("workbench.sh").count(MARKER) == 1
    with pytest.raises(host_ops.Refused) as refusal:
        host_ops.compose_gcs(change(script("workbench.sh")), script("build.sh"), "workbench.sh")
    assert str(refusal.value) == reason


def test_stage_of_the_workbench_writes_the_build_s_inputs(tmp_path, store, bucket):
    code, lines, job, _ = render(tmp_path, "--workbench", "--commit", F, "--reports", "pre-drivers", "--stage",
                                 bucket=bucket)
    assert code == 0, lines
    assert bucket.writes() == [("create", TARBALL_OBJECT), ("create", PODREPORT_OBJECT), ("create", SYNC_OBJECT)]
    assert hashlib.sha256(store[TARBALL_OBJECT]).hexdigest() == F_SOURCE_SHA256
    assert store[PODREPORT_OBJECT] == PODREPORT


def test_rendered_workbench_goes_through_ledger_create(tmp_path, store, bucket, manager, bet):
    code, lines, job, path = render(tmp_path, "--workbench", "--commit", F, "--reports", "pre-drivers")
    assert code == 0, lines
    out = io.StringIO()
    argv = ["create", "--manifest", str(path), "--namespace", "builds-bet", "--deadline-seconds", "21600"]
    created = ledger.main(argv, bucket=bucket, manager=manager, environ={"DISPATCH_SESSION_ID": SESSION, "TMPDIR": str(tmp_path)},
                          clock=lambda: "2026-12-06T10:00:00Z", out=out)
    assert created == 0, out.getvalue()
    intent = json.loads(store[f"results/BET-2428/pre-drivers/intent/{INTENT}.json"])
    assert (intent["generate_name"], intent["active_deadline_seconds"]) == ("bet2428-bench-workbench-66799c56d6f7-", 21_600)



# --- planted modes (D11's rule) -------------------------------------------------------------------------------------


def test_planted_no_end(tmp_path):
    code, _, plain, _ = render(tmp_path, "--commit", F, "--reports", "pre-drivers", name="plain.json")
    code2, lines, job, _ = render(tmp_path, "--commit", F, "--reports", "pre-drivers", "--planted", "no-end")
    assert (code, code2) == (0, 0), lines
    assert changes(job, plain) == {
        ".metadata.labels.theorem.dev/planted",
        ".spec.template.metadata.labels.theorem.dev/planted",
        f"{C}.env[BET2428_PLANTED]",
    }
    assert job["metadata"]["labels"]["theorem.dev/planted"] == "no-end"
    assert job["spec"]["template"]["metadata"]["labels"]["theorem.dev/planted"] == "no-end"
    assert env(job)["BET2428_PLANTED"] == {"name": "BET2428_PLANTED", "value": "no-end"}
    assert rb.check_planted(job) == "no-end"
    assert rb.check_planted(plain) is None


def _drop_labels(job):
    del job["metadata"]["labels"]["theorem.dev/planted"]
    del job["spec"]["template"]["metadata"]["labels"]["theorem.dev/planted"]


def _drop_env(job):
    container = job["spec"]["template"]["spec"]["containers"][0]
    container["env"] = [e for e in container["env"] if e["name"] != "BET2428_PLANTED"]


def _set_env(job, entry):
    _drop_env(job)
    job["spec"]["template"]["spec"]["containers"][0]["env"].append(entry)


def _all_cap(job):
    job["metadata"]["labels"]["theorem.dev/planted"] = "cap"
    job["spec"]["template"]["metadata"]["labels"]["theorem.dev/planted"] = "cap"
    _set_env(job, {"name": "BET2428_PLANTED", "value": "cap"})


JOB_LABEL = "the Job's label theorem.dev/planted"
POD_LABEL = "the pod template's label theorem.dev/planted"
ENV = "container 'build''s BET2428_PLANTED"


@pytest.mark.parametrize(
    "case, change, reason",
    [
        ("a mode without its label", _drop_labels,
         f"a planted mode without all of its marks: {JOB_LABEL}, {POD_LABEL} absent, while {{{ENV!r}: 'no-end'}}"),
        ("the label without the mode", _drop_env,
         f"a planted mode without all of its marks: {ENV} absent, while {{{JOB_LABEL!r}: 'no-end', {POD_LABEL!r}: 'no-end'}}"),
        ("the Job's label only", lambda j: (_drop_env(j), j["spec"]["template"]["metadata"]["labels"].pop("theorem.dev/planted")),
         f"a planted mode without all of its marks: {POD_LABEL}, {ENV} absent, while {{{JOB_LABEL!r}: 'no-end'}}"),
        ("an unknown mode on every mark", _all_cap, "planted mode 'cap' is not one of no-end"),
        ("two modes at once", lambda j: _set_env(j, {"name": "BET2428_PLANTED", "value": "deadline"}),
         f"two planted modes at once: {{{JOB_LABEL!r}: 'no-end', {POD_LABEL!r}: 'no-end', {ENV!r}: 'deadline'}}"),
        ("the mode from the downward API",
         lambda j: _set_env(j, {"name": "BET2428_PLANTED", "valueFrom": {"fieldRef": {"fieldPath": "metadata.name"}}}),
         "container 'build': BET2428_PLANTED is not a plain value"),
        ("the mode twice", lambda j: j["spec"]["template"]["spec"]["containers"][0]["env"].append(
            {"name": "BET2428_PLANTED", "value": "no-end"}), "container 'build' gives BET2428_PLANTED 2 times"),
    ],
)
def test_planted_marks_that_disagree_are_refused(tmp_path, case, change, reason):
    code, lines, job, _ = render(tmp_path, "--commit", F, "--reports", "pre-drivers", "--planted", "no-end")
    assert code == 0, lines
    broken = copy.deepcopy(job)
    change(broken)
    with pytest.raises(rb.Refused) as refusal:
        rb.check_planted(broken)
    assert str(refusal.value) == reason


@pytest.mark.parametrize(
    "argv, reason",
    [
        (["--commit", F, "--planted", "cap"], "--planted 'cap' is not one of no-end"),
        (["--commit", F, "--planted", ""], "--planted '' is not one of no-end"),
        (["--test-build-end", "--planted", "no-end"],
         "--test-build-end takes no --planted: it builds nothing and reads back its end.json"),
    ],
)
def test_planted_options_refused(tmp_path, argv, reason):
    code, lines, job, _ = render(tmp_path, *argv, "--reports", "pre-drivers")
    assert (code, lines, job) == (1, [f"refused: {reason}"], None)


def test_guard_planted_no_end(tmp_path, store, bucket):
    put_f_build(store)
    code, lines, job, _ = render(tmp_path, "--guard", "--commit", F, "--reports", "pre-drivers", "--planted", "no-end",
                                 bucket=bucket)
    assert code == 0, lines
    assert rb.check_planted(job) == "no-end"
    assert env(job)["BET2428_PLANTED"] == {"name": "BET2428_PLANTED", "value": "no-end"}


# --- --stage ---------------------------------------------------------------------------------------------------------


def test_stage_writes_the_inputs(tmp_path, store, bucket):
    code, lines, job, _ = render(tmp_path, "--commit", F, "--reports", "pre-drivers", "--stage", bucket=bucket)
    assert code == 0, lines
    assert hashlib.sha256(store[TARBALL_OBJECT]).hexdigest() == F_SOURCE_SHA256
    assert store[PODREPORT_OBJECT] == PODREPORT
    assert bucket.writes() == [("create", TARBALL_OBJECT), ("create", PODREPORT_OBJECT), ("create", PUBLICATION_OBJECT)]
    assert lines[:2] == [
        f"staged gs://theorem-build-io/{TARBALL_OBJECT}: sha256 {F_SOURCE_SHA256} (written)",
        f"staged gs://theorem-build-io/{PODREPORT_OBJECT}: sha256 {PODREPORT_SHA256} (written)",
    ]
    assert env(job)["PODREPORT"]["value"] == f"gs://theorem-build-io/{PODREPORT_OBJECT}"


def test_stage_passes_the_same_bytes(tmp_path, store, bucket):
    code, _, _, _ = render(tmp_path, "--commit", F, "--reports", "pre-drivers", "--stage", bucket=bucket, name="1.json")
    before = dict(store)
    code2, lines, _, _ = render(tmp_path, "--commit", F, "--reports", "pre-drivers", "--stage", bucket=bucket, name="2.json")
    assert (code, code2) == (0, 0), lines
    assert store == before
    assert lines[:2] == [
        f"staged gs://theorem-build-io/{TARBALL_OBJECT}: sha256 {F_SOURCE_SHA256} (there already, same bytes)",
        f"staged gs://theorem-build-io/{PODREPORT_OBJECT}: sha256 {PODREPORT_SHA256} (there already, same bytes)",
    ]


@pytest.mark.parametrize("which", ["tarball", "podreport"])
def test_stage_refuses_an_object_of_other_bytes(tmp_path, store, bucket, which):
    name, sha = (TARBALL_OBJECT, F_SOURCE_SHA256) if which == "tarball" else (PODREPORT_OBJECT, PODREPORT_SHA256)
    store[name] = b"other bytes"
    code, lines, job, path = render(tmp_path, "--commit", F, "--reports", "pre-drivers", "--stage", bucket=bucket)
    assert code == 1
    assert lines[-1] == f"refused: gs://theorem-build-io/{name} holds other bytes than these (sha256 {sha}); it is never replaced"
    assert store[name] == b"other bytes"
    assert (job, path.exists()) == (None, False)
    if which == "tarball":  # the first refusal stops the staging
        assert PODREPORT_OBJECT not in store


def test_stage_refuses_a_failed_write(tmp_path, store, bucket):
    error = "the write of gs://theorem-build-io/x: gcloud exited 1: ERROR: 403 denied"
    bucket.fail["create"][TARBALL_OBJECT] = error
    code, lines, _, path = render(tmp_path, "--commit", F, "--reports", "pre-drivers", "--stage", bucket=bucket)
    assert (code, lines) == (1, [f"refused: the write of gs://theorem-build-io/{TARBALL_OBJECT} failed: {error}"])
    assert not path.exists() and store == {}


def test_stage_of_the_end_test_writes_podreport_only(tmp_path, store, bucket):
    code, lines, _, _ = render(tmp_path, "--test-build-end", "--reports", "pre-drivers", "--stage", bucket=bucket)
    assert code == 0, lines
    assert sorted(store) == [PODREPORT_OBJECT]


# --- the report folder, the ledger and the command line -------------------------------------------------------------


def test_rendered_build_goes_through_ledger_create(tmp_path, store, bucket, manager, bet):
    code, lines, job, path = render(tmp_path, "--commit", F, "--reports", "pre-drivers")
    assert code == 0, lines
    out = io.StringIO()
    argv = ["create", "--manifest", str(path), "--namespace", "builds-bet", "--deadline-seconds", "14400"]
    created = ledger.main(argv, bucket=bucket, manager=manager, environ={"DISPATCH_SESSION_ID": SESSION, "TMPDIR": str(tmp_path)},
                          clock=lambda: "2026-12-06T10:00:00Z", out=out)
    assert created == 0, out.getvalue()
    intent = json.loads(store[f"results/BET-2428/pre-drivers/intent/{INTENT}.json"])
    assert (intent["generate_name"], intent["active_deadline_seconds"], intent["namespace"]) == (
        "bet2428-bench-build-66799c56d6f7-", 14_400, "builds-bet")
    assert intent["manifest_sha256"] == hashlib.sha256(path.read_bytes()).hexdigest()
    assert f"results/BET-2428/pre-drivers/created/{INTENT}.json" in store


def test_post_cutover_render(tmp_path):
    code, lines, job, path = render(tmp_path, "--commit", F, "--reports", "post-cutover")
    assert code == 0, lines
    assert env(job)["BET2428_REPORTS"] == {"name": "BET2428_REPORTS", "value": "results/BET-2428/bench/post-cutover/"}
    assert job["spec"]["suspend"] is True
    assert lines[-1] == (
        "submit: not through ledger.py create, which takes pre-drivers manifests only: after the cutover the drivers' "
        "budget gates this Job, created suspended, and it is registered from its create read-back (plan.md v20, 5.11, "
        "The cutover, step 4)"
    )
    with pytest.raises(ledger.Refused, match=r"^container 'build': its BET2428_INTENT, BET2428_JOB_NAME, BET2428_REPORTS"):
        ledger.check_manifest(job, "builds-bet", 14_400)


@pytest.mark.parametrize(
    "argv, reason",
    [
        (["--reports", "pre-drivers"], "--commit None is not 40 lower-case hex"),
        (["--commit", F[:12], "--reports", "pre-drivers"], f"--commit '{F[:12]}' is not 40 lower-case hex"),
        (["--commit", F.upper(), "--reports", "pre-drivers"], f"--commit '{F.upper()}' is not 40 lower-case hex"),
        (["--test-build-end", "--commit", F, "--reports", "pre-drivers"],
         "--test-build-end takes no --commit: it builds nothing and reads back its end.json"),
        (["--test-build-end", "--with-test-suite", "--reports", "pre-drivers"],
         "--test-build-end takes no --with-test-suite: it builds nothing and reads back its end.json"),
    ],
)
def test_inputs_refused(tmp_path, argv, reason):
    code, lines, job, _ = render(tmp_path, *argv)
    assert (code, lines, job) == (1, [f"refused: {reason}"], None)


def test_session_refused(tmp_path):
    out = io.StringIO()
    path = tmp_path / "job.json"
    code = rb.main(["--commit", F, "--reports", "pre-drivers", "--session", "BET-2428 implementer", "--out", str(path)],
                   out=out)
    assert (code, out.getvalue()) == (1, "refused: --session 'BET-2428 implementer' is not an omp session id\n")
    assert not path.exists()


def test_unknown_commit_refused(tmp_path):
    absent = "0123456789abcdef0123456789abcdef01234567"
    code, lines, job, _ = render(tmp_path, "--commit", absent, "--reports", "pre-drivers")
    assert (code, job, len(lines)) == (1, None, 1)
    assert lines[0].startswith(f"refused: git archive of {absent} in {host_ops.REPO} exited 128: fatal: ")


def test_git_archive_ignores_the_callers_git_settings():
    """A GIT_* setting of the caller (here another gzip, and another git directory) does not change the tarball."""
    environ = {**os.environ, "GIT_CONFIG_COUNT": "1", "GIT_CONFIG_KEY_0": "tar.tar.gz.command",
               "GIT_CONFIG_VALUE_0": "gzip -1 -n", "GIT_DIR": "/nonexistent"}
    assert hashlib.sha256(host_ops.git_archive(F, environ=environ)).hexdigest() == F_SOURCE_SHA256


@pytest.mark.parametrize(
    "answer, reason",
    [
        (subprocess.TimeoutExpired(["git"], 120), f"git archive of {F}: no answer in 120 s"),
        (FileNotFoundError(2, "No such file or directory", "git"), "git did not run: [Errno 2] No such file or directory: 'git'"),
        (subprocess.CompletedProcess(["git"], 0, b"", b""), f"git archive of {F} in {host_ops.REPO} printed no tarball"),
    ],
)
def test_git_archive_failures(answer, reason):
    def run(*args, **kwargs):
        if isinstance(answer, BaseException):
            raise answer
        return answer

    with pytest.raises(host_ops.Refused) as refusal:
        host_ops.git_archive(F, run=run)
    assert str(refusal.value) == reason


def test_out_is_create_only(tmp_path):
    path = tmp_path / "job.json"
    path.write_bytes(b"a manifest written before")
    code, lines, _, _ = render(tmp_path, "--commit", F, "--reports", "pre-drivers")
    assert (code, lines) == (1, [f"refused: --out {path} exists: a rendered manifest is never written twice"])
    assert path.read_bytes() == b"a manifest written before"


def test_script_runs_from_the_command_line(tmp_path):
    path = tmp_path / "job.json"
    argv = [sys.executable, str(HERE / "render_build.py"), "--commit", F, "--reports", "pre-drivers", "--session", SESSION,
            "--out", str(path)]
    done = subprocess.run(argv, capture_output=True, text=True, timeout=120, stdin=subprocess.DEVNULL, cwd=tmp_path)
    assert (done.returncode, done.stderr) == (0, ""), done.stdout
    job = json.loads(path.read_bytes())
    assert job["metadata"]["generateName"] == "bet2428-bench-build-66799c56d6f7-"
    assert re.fullmatch(r"[0-9a-f]{12}", job["metadata"]["labels"]["theorem.dev/bench-intent"])


# --- names and scripts ----------------------------------------------------------------------------------------------


def _all_jobs(tmp_path, store, bucket):
    put_f_build(store)
    jobs = []
    for i, argv in enumerate((["--commit", F], ["--commit", F, "--with-test-suite"], ["--guard", "--commit", F],
                              ["--test-build-end"], ["--workbench", "--commit", F])):
        code, lines, job, _ = render(tmp_path, *argv, "--reports", "pre-drivers", bucket=bucket, name=f"{i}.json")
        assert code == 0, lines
        jobs.append(job)
    return jobs


def test_no_bet1402_name(tmp_path, store, bucket):
    """No BET-1402 label, annotation, name or ``BET1402_*`` variable, and no BET-1402 folder in a script or value."""
    for job in _all_jobs(tmp_path, store, bucket):
        assert job["metadata"]["generateName"].startswith("bet2428-bench-")
        for holder in (job, job["spec"]["template"]):
            for key in ("labels", "annotations"):
                pairs = holder["metadata"].get(key, {}).items()
                assert not [(k, v) for k, v in pairs if re.search("1402", f"{k}={v}")], (key, pairs)
        container = job["spec"]["template"]["spec"]["containers"][0]
        assert not [e["name"] for e in container["env"] if "1402" in e["name"]]
        for text in (container["args"][0], *(e.get("value", "") for e in container["env"])):
            assert not re.search(r"BET1402_|bet1402[/_-]|in/bet/bet1402|results/BET-1402", text)


def test_scripts_end_with_the_reports_wrapper():
    defined = re.findall(r"^(reports_\w+)\(\) \{", script("reports.sh"), re.M)
    assert sorted(defined) == sorted(["reports_say", "reports_begin", "reports_run", "reports_stop_work",
                                      "reports_stop_beat", "reports_end", "reports_finish", "reports_on_term",
                                      "reports_on_exit"])
    for name in ("build.sh", "guard.sh", "workbench.sh"):
        text = script(name)
        assert [line for line in text.splitlines() if line.startswith("reports_")] == ["reports_begin", "reports_run work"]
        assert [line for line in text.splitlines() if line.strip()][-2:] == ["reports_begin", "reports_run work"]
        assert not re.search(r"^reports_\w+\(\)", text, re.M)


@pytest.mark.parametrize("flags,name,variable", [
    ([], "publication.py", "PUBLICATION"),
    (["--with-test-suite"], "k3_inventory.py", "K3_INVENTORY"),
    (["--workbench"], "workbench_sync.py", "WORKBENCH_SYNC"),
])
@pytest.mark.parametrize("state", ["good", "absent", "corrupt"])
def test_staged_helper_is_verified_before_compilation(tmp_path, store, bucket, flags, name, variable, state):
    code, lines, job, _ = render(tmp_path, "--commit", F, "--reports", "pre-drivers", "--stage", *flags, bucket=bucket)
    assert code == 0, lines
    e = env(job)
    sha = hashlib.sha256((BENCH / name).read_bytes()).hexdigest()
    key = f"in/bet/bet2428/bench/{sha}/{name}"
    assert e[variable]["value"] == "gs://theorem-build-io/" + key
    assert e[variable + "_SHA256"]["value"] == sha
    assert store[key] == (BENCH / name).read_bytes()
    text = job["spec"]["template"]["spec"]["containers"][0]["args"][0]
    steps = [line.strip() for line in text.splitlines() if "$" + variable in line]
    assert len(steps) == 2
    source, fetched, compiled = tmp_path / "staged.py", tmp_path / "fetched.py", tmp_path / "compiled"
    if state != "absent":
        source.write_bytes(store[key] if state == "good" else b"corrupt helper\n")
    block = "\n".join(steps).replace("/scratch/k3-inventory.py", str(fetched)).replace(
        "/scratch/publication.py", str(fetched))
    program = (f'{variable}=gs://theorem-build-io/{key} {variable}_SHA256={sha} '
               f'WB_HELPER={shlex.quote(str(fetched))} WB_GCS=/scratch/gcs.py\n'
               f'python3() {{ cp {shlex.quote(str(source))} "$4"; }}\n'
               + block + f"\ntouch {shlex.quote(str(compiled))}\n")
    done = subprocess.run(["bash", "-c", program], capture_output=True, text=True, timeout=30,
                          stdin=subprocess.DEVNULL)
    assert done.returncode == (0 if state == "good" else 2), done.stdout + done.stderr
    assert compiled.exists() == (state == "good")
    if state == "good":
        assert fetched.read_bytes() == (BENCH / name).read_bytes()


def test_build_cli_renders_without_sibling_renderers(tmp_path):
    from test_publication import minimal_checkout

    checkout = minimal_checkout(tmp_path, "build/render_build.py")
    path = tmp_path / "job.json"
    argv = [sys.executable, str(checkout / "build/render_build.py"), "--test-build-end", "--reports", "pre-drivers",
            "--session", SESSION, "--out", str(path)]
    done = subprocess.run(argv, capture_output=True, text=True, timeout=120, stdin=subprocess.DEVNULL, cwd=tmp_path)
    assert (done.returncode, done.stderr) == (0, ""), done.stdout
    assert json.loads(path.read_bytes())["metadata"]["generateName"] == "bet2428-bench-build-end-test-"


def test_guard_render_uses_the_completed_build_attempt(tmp_path, bucket, store):
    import publication
    from test_publication import Store, files

    artifacts = files(tmp_path, "build-input")
    record = json.loads(artifacts["build.json"].read_bytes())
    artifacts["build.json"].write_text(json.dumps({**record, "commit": F}))
    winner = publication.publish(Store(bucket), F_BUILD, "build.json", F, artifacts, attempt="winner")
    store[F_BUILD + "/metarocq.tar.gz"] = b"historical partial tarball"
    code, lines, job, _ = render(tmp_path, "--guard", "--commit", F, "--reports", "pre-drivers", bucket=bucket)
    assert code == 0, lines
    assert env(job)["BUILD"]["value"] == "gs://theorem-build-io/" + winner
    assert env(job)["TARBALL_SHA"]["value"] == hashlib.sha256(artifacts["metarocq.tar.gz"].read_bytes()).hexdigest()


@pytest.mark.parametrize("publish_rc", [0, 2])
def test_guard_work_resolves_build_before_publishing(tmp_path, publish_rc):
    work = _block(script("guard.sh"), "work() {\n", "\nreports_begin\n")
    out = tmp_path / "out"
    out.mkdir()
    program = (
        "set -uo pipefail\nphase() { :; }\n"
        'python3() { echo "$*" >> "$OUT/calls"; '
        'if [ "$2" = resolve ]; then [ "$3" = gs://b/build ] || return 1; echo gs://b/build/attempts/winner; return 0; fi; '
        f'[ "$2" = publish ] && return {publish_rc}; return 0; }}\n'
        'main() { [ "$BUILD" = gs://b/build/attempts/winner ] || return 7; '
        'touch "$OUT/ok" "$OUT/roots.txt" "$OUT/print-assumptions.out" "$OUT/print-assumptions.exit" "$OUT/pod-facts.txt"; }\n'
        + work + "\n" + f"OUT={shlex.quote(str(out))} DEST=gs://b/guard BUILD=gs://b/build COMMIT={F} CHECKER=F HOSTNAME=pod\nwork\n"
    )
    done = subprocess.run(["bash", "-c", program], capture_output=True, text=True, timeout=30,
                          stdin=subprocess.DEVNULL)
    assert done.returncode == (0 if publish_rc == 0 else 4), done.stdout + done.stderr
    calls = [line.split() for line in (out / "calls").read_text().splitlines()]
    assert calls[:2] == [["/scratch/publication.py", "resolve", "gs://b/guard", "pod-facts.txt", F],
                         ["/scratch/publication.py", "resolve", "gs://b/build", "build.json", F]]
    assert calls[-1][:5] == ["/scratch/publication.py", "publish", "gs://b/guard", "pod-facts.txt", F]
    assert calls[-1][-1] == f"pod-facts.txt={out}/pod-facts.txt"


# --- probe-only schedule captures ----------------------------------------------------------------------------------


@pytest.mark.parametrize("mode", [["--guard"], ["--test-build-end"], ["--workbench"], ["--planted", "no-end"]])
def test_schedule_capture_refuses_other_modes_before_archive_or_bucket(tmp_path, mode, bucket):
    code, lines, job, path = render(tmp_path, *mode, "--schedule-capture", "--reports", "pre-drivers", bucket=bucket)
    assert (code, lines, job) == (1, [
        "refused: --schedule-capture requires a build without --guard, --test-build-end, --workbench or --planted"
    ], None)
    assert bucket.calls == []
    assert not path.exists()


@pytest.mark.parametrize("capture_rc", [0, 2, 7])
def test_capture_command_runs_after_install_and_does_not_export_probe_flags(tmp_path, capture_rc):
    text = script("build.sh")
    steps = _block(text, "  phase compile\n", "  phase pack\n").replace("/usr/bin/time", "/nonexistent/time")
    out = tmp_path / "out"
    out.mkdir()
    program = (
        "set -uo pipefail\nphase() { :; }\n"
        'make() { printf "%s|%s|%s\\n" "$*" "${BET2428_PROBE-unset}" "${BET2428_PROBE_ALL-unset}"; '
        f'if [ "$*" = "-C bench/schedule_probe capture" ]; then return {capture_rc}; fi; }}\n'
        f'OUT={shlex.quote(str(out))} JOBS=16 TARGETS="{" ".join(SEVEN)}" WITH_TEST_SUITE=0 SCHEDULE_CAPTURE=1\n'
        f"steps() {{\n{steps}}}\nsteps; rc=$?\n"
        'echo "rc $rc flags ${BET2428_PROBE-unset} ${BET2428_PROBE_ALL-unset}"\n'
    )
    done = subprocess.run(["bash", "-c", program], capture_output=True, text=True, timeout=30, stdin=subprocess.DEVNULL,
                          env={"PATH": os.environ["PATH"]})
    expected = ["-j16 " + " ".join(SEVEN) + "|unset|unset"]
    expected += [f"-C {d} install|unset|unset" for d in SEVEN]
    expected += ["-C bench/schedule_probe capture|1|1"]
    if capture_rc:
        expected += [f"schedule capture exit {capture_rc}"]
    expected += [f"rc {38 if capture_rc else 0} flags unset unset"]
    assert (done.returncode, done.stderr, done.stdout.splitlines()) == (0, "", expected)
    assert (out / "schedule-probe" / "capture.log").read_text() == "-C bench/schedule_probe capture|1|1\n"
    assert (out / "schedule-probe" / "capture.exit").read_text() == f"{capture_rc}\n"


@pytest.mark.parametrize("value", ["", "0", "2"])
def test_capture_flag_is_unset_or_one(tmp_path, value):
    text = script("build.sh")
    block = _block(text, 'if [ "${SCHEDULE_CAPTURE+set}"', '\nTARGETS=')
    done = subprocess.run(["bash", "-c", f"SCHEDULE_CAPTURE={shlex.quote(value)}\n{block}\n"],
                          capture_output=True, text=True, timeout=30, stdin=subprocess.DEVNULL)
    assert (done.returncode, done.stdout, done.stderr) == (
        2, f"SCHEDULE_CAPTURE is '{value}', not 1; leave it unset for an ordinary build\n", "")


@pytest.mark.parametrize("main_rc", [0, 38])
@pytest.mark.parametrize("upload_failure", [False, True])
def test_capture_is_published_in_the_attempt_or_retained_without_success(tmp_path, main_rc, upload_failure):
    work = _block(script("build.sh"), "work() {\n", "\nreports_begin\n")
    out, src = tmp_path / "out", tmp_path / "src"
    (src / "metarocq" / "safechecker-plugin" / "src").mkdir(parents=True)
    out.mkdir()
    program = (
        "set -uo pipefail\nphase() { :; }\n"
        'python3() { echo "$*" >> "$OUT/calls"; [ "$2" = resolve ] && return 1; '
        + ('[ "$2" = publish ] && return 2; [[ "$3" = */schedule-probe/S1-Conv.stderr ]] && return 1; '
           if upload_failure else "")
        + 'return 0; }\n'
        'main() { mkdir -p "$OUT/schedule-probe"; echo partial > "$OUT/schedule-probe/S1-Conv.stderr"; '
        'echo 7 > "$OUT/schedule-probe/capture.exit"; '
        + ('touch "$OUT/ok"; ' if main_rc == 0 else "")
        + f"return {main_rc}; }}\n{work}\n"
        + f"OUT={shlex.quote(str(out))} SRC={shlex.quote(str(src))} DEST=gs://b/d PATCH=none HOSTNAME=pod "
        f"COMMIT={F} WITH_TEST_SUITE=0 SCHEDULE_CAPTURE=1\nwork\n"
    )
    done = subprocess.run(["bash", "-c", program], capture_output=True, text=True, timeout=30, stdin=subprocess.DEVNULL,
                          env={"PATH": os.environ["PATH"]})
    assert done.returncode == (4 if upload_failure else main_rc), done.stdout + done.stderr
    calls = [line.split() for line in (out / "calls").read_text().splitlines()]
    publications = [call for call in calls if call[1] == "publish"]
    names = ("S1-Conv.stderr", "capture.exit")
    if main_rc == 0:
        assert len(publications) == 1
        assert publications[0][:5] == ["/scratch/publication.py", "publish", "gs://b/d", "build.json", F]
        assert publications[0][-3:] == [*(f"schedule-probe/{name}={out}/schedule-probe/{name}" for name in names),
                                        f"build.json={out}/build.json"]
    else:
        assert publications == []
    puts = [call[2:] for call in calls if call[1] == "put" and "/schedule-probe/" in call[2]]
    if main_rc != 0 or upload_failure:
        assert puts == [[f"{out}/schedule-probe/{name}", f"gs://b/d/failed/pod/schedule-probe/{name}"] for name in names]
    else:
        assert puts == []


# --- the pre-force census capture (plan.md v31, G1, rows B1 to B13) ------------------------------------------------

#: The files that build.sh requires, each present and not empty, beside the raw outputs of bench/preforce_probe's
#: capture.
PREFORCE_REQUIRED = ("commands.txt", "source-sha256.txt", "raw-sha256.txt")
#: The files that ``_preforce_work``'s main leaves in the capture folder: a raw row output, capture.log and capture.exit.
CAPTURE_RAW = ("P5.stderr", "capture.exit", "capture.log")
PREFORCE_BUILD_ONLY = ("refused: --preforce-capture requires a build without --guard, --test-build-end, --workbench "
                       "or --planted")
BUCKET_ROOT = "gs://theorem-build-io/"


def _build_sh_variables(assign: str) -> tuple[int, str, str]:
    """build.sh from its first line as bash runs it, with the Job's variables and ``assign``, its first ``mkdir``
    replaced by a stop: (exit, stdout, stderr). Exit 99 with ``mkdir reached`` means that every variable check passed
    and the build would start; another exit came before the build's first step."""
    job = (f"HOST=H1 CHECKER=F COMMIT={F} IMAGE_DIGEST=d PATCH=none INPUTS=x JOBS=16 IN=gs://b/in DEST=gs://b/d "
           "WITH_TEST_SUITE=0")
    program = f'mkdir() {{ echo "mkdir reached"; exit 99; }}\n{job} {assign}\n{script("build.sh")}'
    done = subprocess.run(["bash", "-c", program], capture_output=True, text=True, timeout=30, stdin=subprocess.DEVNULL,
                          env={"PATH": os.environ["PATH"]})
    return done.returncode, done.stdout, done.stderr


def _installs(with_test_suite: str = "0") -> list[str]:
    """The printed compile and install steps of ``_preforce_steps``."""
    compile_line = "k3_build" if with_test_suite == "1" else "-j16 " + " ".join(SEVEN) + "|unset|unset"
    return [compile_line, *(f"-C {d} install|unset|unset" for d in SEVEN)]


def _preforce_steps(root: Path, assign: str, *, capture_rc: int = 0, leaves: dict | None = None,
                    with_test_suite: str = "0") -> tuple[list[str], Path]:
    """build.sh's steps from compile to pack as bash runs them, with ``make`` and ``k3_build`` replaced by echoes (make
    prints its arguments and both probe variables). The pre-force capture's make writes one raw row output and
    ``leaves`` (name: text; all required files by default) into ``$OUT/preforce-probe/`` and returns ``capture_rc``.
    (printed lines, the out folder)."""
    leaves = {name: f"{name}\n" for name in PREFORCE_REQUIRED} if leaves is None else leaves
    steps = _block(script("build.sh"), "  phase compile\n", "  phase pack\n").replace("/usr/bin/time", "/nonexistent/time")
    out = root / "out"
    out.mkdir(parents=True)
    leave = "".join(f'printf %s {shlex.quote(text)} > "$OUT/preforce-probe/{name}"; ' for name, text in leaves.items())
    program = (
        "set -uo pipefail\nphase() { :; }\nk3_build() { echo k3_build; }\n"
        'make() { printf "%s|%s|%s\\n" "$*" "${BET2428_PROBE-unset}" "${BET2428_PROBE_ALL-unset}"; '
        'if [ "$*" = "-C bench/preforce_probe capture CAPTURE_DIR=$OUT/preforce-probe" ]; then '
        f'echo raw > "$OUT/preforce-probe/P5.stderr"; {leave}return {capture_rc}; fi; }}\n'
        f'OUT={shlex.quote(str(out))} JOBS=16 TARGETS="{" ".join(SEVEN)}" WITH_TEST_SUITE={with_test_suite} {assign}\n'
        f"steps() {{\n{steps}}}\nsteps; rc=$?\n"
        'echo "rc $rc flags ${BET2428_PROBE-unset} ${BET2428_PROBE_ALL-unset}"\n'
    )
    done = subprocess.run(["bash", "-c", program], capture_output=True, text=True, timeout=30, stdin=subprocess.DEVNULL,
                          env={"PATH": os.environ["PATH"]})
    assert (done.returncode, done.stderr) == (0, ""), done.stdout + done.stderr
    return done.stdout.splitlines(), out


def _preforce_work(root: Path, dest: str, *, main_rc: int = 0, publish_rc: int = 0, assign: str = "PREFORCE_CAPTURE=1",
                   folder: str = "preforce-probe", with_test_suite: str = "0") -> tuple[int, list[list[str]], Path]:
    """build.sh's ``work`` as bash runs it, with python3 (publication.py and gcs.py) replaced by a log that answers
    resolve 1 (not finished) and publish ``publish_rc``. Its main leaves ``CAPTURE_RAW`` in ``$OUT/<folder>/`` (with
    the test-suite, k3's files too), and ``$OUT/ok`` when it returns 0. (exit, each logged call split in words, out)."""
    work = _block(script("build.sh"), "work() {\n", "\nreports_begin\n")
    out, src = root / "work-out", root / "src"
    (src / "metarocq" / "safechecker-plugin" / "src").mkdir(parents=True)
    out.mkdir()
    raw = "".join(f'echo {name} > "$OUT/{folder}/{name}"; ' for name in CAPTURE_RAW)
    k3 = ('mkdir -p "$OUT/k3"; : > "$OUT/k3/required.log"; : > "$OUT/k3-inventory.json"; '
          if with_test_suite == "1" else "")
    program = (
        "set -uo pipefail\nphase() { :; }\n"
        'python3() { echo "$*" >> "$OUT/calls"; [ "$2" = resolve ] && return 1; '
        f'[ "$2" = publish ] && return {publish_rc}; return 0; }}\n'
        f'main() {{ mkdir -p "$OUT/{folder}"; {raw}{k3}' + ('touch "$OUT/ok"; ' if main_rc == 0 else "")
        + f"return {main_rc}; }}\n{work}\n"
        f"OUT={shlex.quote(str(out))} SRC={shlex.quote(str(src))} DEST={dest} PATCH=none HOSTNAME=pod "
        f"COMMIT={F} WITH_TEST_SUITE={with_test_suite} {assign}\nwork\n"
    )
    done = subprocess.run(["bash", "-c", program], capture_output=True, text=True, timeout=30, stdin=subprocess.DEVNULL,
                          env={"PATH": os.environ["PATH"]})
    calls = [line.split() for line in (out / "calls").read_text().splitlines()]
    return done.returncode, calls, out


def _capture_artifacts(out: Path, folder: str = "preforce-probe") -> list[str]:
    return [f"{folder}/{name}={out}/{folder}/{name}" for name in sorted(CAPTURE_RAW)]


def _refused_first(ctx, *argv: str) -> tuple[int, list[str]]:
    """``render_build.main`` with ``--stage``, the fake bucket and a repository that does not exist: no bucket call
    and no manifest, and a refusal other than the archive's, so it came before the archive, the stage and the write."""
    out = io.StringIO()
    path = ctx.tmp_path / "refused.json"
    code = rb.main([*argv, "--reports", "pre-drivers", "--stage", "--session", SESSION, "--out", str(path)],
                   bucket=ctx.bucket, repo=ctx.tmp_path / "no-repository", new_intent=lambda: INTENT, out=out)
    assert ctx.bucket.calls == []
    assert not path.exists()
    return code, out.getvalue().splitlines()


def _b1(ctx):
    code, lines, job, _ = render(ctx.tmp_path, "--commit", F, "--reports", "pre-drivers")
    assert code == 0, lines
    e = env(job)
    assert "PREFORCE_CAPTURE" not in e and "SCHEDULE_CAPTURE" not in e
    assert host_ops.build_output(F, False) == F_BUILD
    assert e["DEST"] == {"name": "DEST", "value": BUCKET_ROOT + F_BUILD}
    assert lines[1] == f"outputs {BUCKET_ROOT}{F_BUILD}/"
    assert _build_sh_variables("") == (99, "mkdir reached\n", "")
    printed, out = _preforce_steps(ctx.tmp_path / "steps", "")
    assert printed == [*_installs(), "rc 0 flags unset unset"]
    assert not (out / "preforce-probe").exists()
    # Files in a preforce-probe/ folder are no part of an ordinary build's attempt.
    rc, calls, out = _preforce_work(ctx.tmp_path / "work", BUCKET_ROOT + F_BUILD, assign="")
    assert rc == 0
    (publication,) = [call for call in calls if call[1] == "publish"]
    assert publication[:5] == ["/scratch/publication.py", "publish", BUCKET_ROOT + F_BUILD, "build.json", F]
    assert publication[-1] == f"build.json={out}/build.json"
    assert not [word for word in publication if word.startswith("preforce-probe/")]


def _b2(ctx):
    code, _, plain, _ = render(ctx.tmp_path, "--commit", F, "--reports", "pre-drivers", name="plain.json")
    code2, lines, job, _ = render(ctx.tmp_path, "--commit", F, "--reports", "pre-drivers", "--preforce-capture",
                                  name="census.json")
    assert (code, code2) == (0, 0), lines
    assert changes(job, plain) == {f"{C}.env[DEST]", f"{C}.env[PREFORCE_CAPTURE]"}
    e = env(job)
    assert e["PREFORCE_CAPTURE"] == {"name": "PREFORCE_CAPTURE", "value": "1"}
    prefix = host_ops.build_output(F, False, preforce_capture=True)
    assert prefix == F_BUILD + "-preforce-capture"
    assert e["DEST"] == {"name": "DEST", "value": BUCKET_ROOT + prefix}
    # The checker and commit that build.json records (build_record.py's --checker and --commit) are the plain build's.
    assert (e["CHECKER"], e["COMMIT"]) == (env(plain)["CHECKER"], env(plain)["COMMIT"]) == (
        {"name": "CHECKER", "value": "F"}, {"name": "COMMIT", "value": F})
    assert lines[1] == f"outputs {BUCKET_ROOT}{prefix}/"
    assert _build_sh_variables("PREFORCE_CAPTURE=1") == (99, "mkdir reached\n", "")
    printed, out = _preforce_steps(ctx.tmp_path / "steps", "PREFORCE_CAPTURE=1")
    command = f"-C bench/preforce_probe capture CAPTURE_DIR={out}/preforce-probe|1|unset"
    # After the install, with BET2428_PROBE=1 on that command only.
    assert printed == [*_installs(), command, "rc 0 flags unset unset"]
    capture = out / "preforce-probe"
    assert (capture / "capture.log").read_text() == command + "\n"
    assert (capture / "capture.exit").read_text() == "0\n"
    assert sorted(path.name for path in capture.iterdir()) == sorted(
        ["P5.stderr", "capture.exit", "capture.log", *PREFORCE_REQUIRED])
    rc, calls, out = _preforce_work(ctx.tmp_path / "work", BUCKET_ROOT + prefix)
    assert rc == 0
    assert calls[0] == ["/scratch/publication.py", "resolve", BUCKET_ROOT + prefix, "build.json", F]
    (publication,) = [call for call in calls if call[1] == "publish"]
    assert publication[:5] == ["/scratch/publication.py", "publish", BUCKET_ROOT + prefix, "build.json", F]
    assert publication[-4:] == [*_capture_artifacts(out), f"build.json={out}/build.json"]
    assert not [call for call in calls if call[1] == "put"]


def _b3(ctx):
    code, _, plain, _ = render(ctx.tmp_path, "--commit", F, "--reports", "pre-drivers", name="plain.json")
    code2, lines, job, _ = render(ctx.tmp_path, "--commit", F, "--reports", "pre-drivers", "--schedule-capture",
                                  name="schedule.json")
    assert (code, code2) == (0, 0), lines
    assert changes(job, plain) == {f"{C}.env[DEST]", f"{C}.env[SCHEDULE_CAPTURE]"}
    assert env(job)["SCHEDULE_CAPTURE"] == {"name": "SCHEDULE_CAPTURE", "value": "1"}
    assert env(job)["DEST"]["value"] == f"{BUCKET_ROOT}{F_BUILD}-schedule-capture"
    assert host_ops.build_output(F, True, schedule_capture=True) == F_BUILD + "-test-suite-schedule-capture"
    assert _build_sh_variables("SCHEDULE_CAPTURE=1") == (99, "mkdir reached\n", "")
    printed, out = _preforce_steps(ctx.tmp_path / "steps", "SCHEDULE_CAPTURE=1")
    assert printed == [*_installs(), "-C bench/schedule_probe capture|1|1", "rc 0 flags unset unset"]
    assert not (out / "preforce-probe").exists()
    assert (out / "schedule-probe" / "capture.exit").read_text() == "0\n"
    rc, calls, out = _preforce_work(ctx.tmp_path / "work", "gs://b/d", assign="SCHEDULE_CAPTURE=1",
                                    folder="schedule-probe")
    assert rc == 0
    (publication,) = [call for call in calls if call[1] == "publish"]
    assert publication[-4:] == [*_capture_artifacts(out, "schedule-probe"), f"build.json={out}/build.json"]


def _b4(ctx):
    for extra in ([], ["--with-test-suite"]):
        code, lines = _refused_first(ctx, "--commit", F, "--schedule-capture", "--preforce-capture", *extra)
        assert (code, lines) == (1, [
            "refused: --schedule-capture and --preforce-capture cannot be combined: a build runs one capture"])
    both = "^a build runs one capture: schedule capture and preforce capture are both asked for$"
    with pytest.raises(host_ops.Refused, match=both):
        host_ops.build_output(F, False, schedule_capture=True, preforce_capture=True)
    with pytest.raises(host_ops.Refused, match=both):
        rb.build_manifest(F, with_test_suite=False, source_sha256=F_SOURCE_SHA256, podreport_sha256=PODREPORT_SHA256,
                          session=SESSION, planted=None, suspend=False, schedule_capture=True, preforce_capture=True)
    assert _build_sh_variables("SCHEDULE_CAPTURE=1 PREFORCE_CAPTURE=1") == (
        2, "SCHEDULE_CAPTURE and PREFORCE_CAPTURE are both 1; a build runs one capture\n", "")


def _b5(ctx):
    for value in ("", "0", "2", "yes"):
        assert _build_sh_variables(f"PREFORCE_CAPTURE={shlex.quote(value)}") == (
            2, f"PREFORCE_CAPTURE is '{value}', not 1; leave it unset for an ordinary build\n", "")


def _b6(ctx):
    import render_job as rj

    # 2: make's own failure (no capture target, a link error); 7: the capture's own failure (a row failed).
    for capture_rc in (2, 7):
        printed, out = _preforce_steps(ctx.tmp_path / f"exit-{capture_rc}", "PREFORCE_CAPTURE=1", capture_rc=capture_rc)
        command = f"-C bench/preforce_probe capture CAPTURE_DIR={out}/preforce-probe|1|unset"
        assert printed == [*_installs(), command, f"preforce capture exit {capture_rc}", "rc 39 flags unset unset"]
        assert (out / "preforce-probe" / "capture.log").read_text() == command + "\n"
        assert (out / "preforce-probe" / "capture.exit").read_text() == f"{capture_rc}\n"
    required = {name: f"{name}\n" for name in PREFORCE_REQUIRED}
    for name in PREFORCE_REQUIRED:
        for case, leaves in (("absent", {n: t for n, t in required.items() if n != name}), ("empty", {**required, name: ""})):
            printed, out = _preforce_steps(ctx.tmp_path / f"{case}-{name}", "PREFORCE_CAPTURE=1", leaves=leaves)
            assert printed[-2:] == [f"preforce capture left no {name}", "rc 39 flags unset unset"], (case, printed)
            assert (out / "preforce-probe" / "capture.exit").read_text() == "0\n"
    # The failed pod: no attempt is published; build.log, build.exit and the raw capture files go to failed/<pod>/.
    prefix = host_ops.build_output(F, False, preforce_capture=True)
    dest = BUCKET_ROOT + prefix
    rc, calls, out = _preforce_work(ctx.tmp_path / "work", dest, main_rc=39)
    assert rc == 39
    assert not [call for call in calls if call[1] == "publish"]
    puts = [call[2:] for call in calls if call[1] == "put"]
    assert [f"{out}/build.log", f"{dest}/failed/pod/build.log"] in puts
    assert [f"{out}/build.exit", f"{dest}/failed/pod/build.exit"] in puts
    assert (out / "build.exit").read_text() == "39\n"
    assert [put for put in puts if "/preforce-probe/" in put[1]] == [
        [f"{out}/preforce-probe/{name}", f"{dest}/failed/pod/preforce-probe/{name}"] for name in sorted(CAPTURE_RAW)]
    # Those retained files are never a usable capture: no reader resolves them.
    for source, target in puts:
        ctx.store[target.removeprefix(BUCKET_ROOT)] = Path(source).read_bytes()
    assert host_ops.resolve_output(ctx.bucket, prefix, "build.json") is None
    with pytest.raises(rj.Refused, match=f"^{re.escape(dest)}/build.json is absent or empty$"):
        rj.read_build(ctx.bucket, prefix + "/metarocq.tar.gz", "a" * 64)


def _b7(ctx):
    import publication
    from test_publication import COMMIT, Store, files

    code, _, plain, _ = render(ctx.tmp_path, "--commit", F, "--reports", "pre-drivers", name="plain.json")
    code2, _, job, _ = render(ctx.tmp_path, "--commit", F, "--reports", "pre-drivers", "--preforce-capture",
                              name="census.json")
    assert (code, code2) == (0, 0)
    # The build's failure and retry rule: a failed capture (39) fails the Job at once, as a failed compile does; a
    # failed upload (4) or a lost pod is retried by a new pod, up to backoffLimit 3.
    assert (job["spec"]["podFailurePolicy"], job["spec"]["backoffLimit"]) == (
        plain["spec"]["podFailurePolicy"], plain["spec"]["backoffLimit"])
    assert job["spec"]["backoffLimit"] == 3
    failing = job["spec"]["podFailurePolicy"]["rules"][1]["onExitCodes"]["values"]
    assert 39 in failing and 4 not in failing
    # The intent and the pod reports, as every build keeps them.
    assert job["metadata"]["labels"]["theorem.dev/bench-intent"] == INTENT
    assert {name: env(job)[name] for name in (*STAMP_ENV, "PODREPORT", "PODREPORT_SHA256")} == {
        name: env(plain)[name] for name in (*STAMP_ENV, "PODREPORT", "PODREPORT_SHA256")}
    # A failed upload of the attempt: exit 4, and the raw capture files kept under failed/<pod>/.
    dest = BUCKET_ROOT + host_ops.build_output(F, False, preforce_capture=True)
    rc, calls, out = _preforce_work(ctx.tmp_path / "work", dest, publish_rc=2)
    assert rc == 4
    assert [call[2:] for call in calls if call[1] == "put"] == [
        [f"{out}/preforce-probe/{name}", f"{dest}/failed/pod/preforce-probe/{name}"] for name in sorted(CAPTURE_RAW)]
    # A lost attempt is not finished, so the next pod builds again; its fresh attempt leaves the lost one's bytes and
    # a later attempt leaves the winner's reference as they are: nothing is deleted or written twice over.
    prefix = host_ops.build_output(COMMIT, False, preforce_capture=True)
    artifacts = files(ctx.tmp_path, "census")
    for name in CAPTURE_RAW:
        path = ctx.tmp_path / "census" / name
        path.write_bytes(f"{name} partial\n".encode())
        artifacts[f"preforce-probe/{name}"] = path
    writer = Store(ctx.bucket)
    writer.fail_upload = f"{prefix}/attempts/lost/preforce-probe/capture.log"
    with pytest.raises(publication.Refused, match="^upload refused: HTTP 503$"):
        publication.publish(writer, prefix, "build.json", COMMIT, artifacts, attempt="lost")
    lost = {name: data for name, data in ctx.store.items() if name.startswith(f"{prefix}/attempts/lost/")}
    assert f"{prefix}/attempts/lost/preforce-probe/P5.stderr" in lost
    assert host_ops.resolve_output(ctx.bucket, prefix, "build.json") is None
    writer.fail_upload = None
    winner = publication.publish(writer, prefix, "build.json", COMMIT, artifacts, attempt="retry")
    assert winner == f"{prefix}/attempts/retry"
    reference = ctx.store[f"{prefix}/complete.json"]
    assert publication.publish(writer, prefix, "build.json", COMMIT, artifacts, attempt="late") == winner
    assert ctx.store[f"{prefix}/complete.json"] == reference
    assert {name: data for name, data in ctx.store.items() if name.startswith(f"{prefix}/attempts/lost/")} == lost
    assert host_ops.resolve_output(ctx.bucket, prefix, "build.json") == winner
    assert not [call for call in ctx.bucket.writes() if call[0] == "delete"]


def _b8(ctx):
    import capture_diagnostics as cd
    import publication
    import render_job as rj
    from test_publication import COMMIT, Store, files

    other = "2" * 40
    for suite in (False, True):
        for layout in ("direct", "reference"):
            ctx.store.clear()
            root = ctx.tmp_path / f"{'suite' if suite else 'plain'}-{layout}"
            root.mkdir()
            prefix = host_ops.build_output(COMMIT, suite, preforce_capture=True)
            assert prefix == (f"results/BET-2428/bench/build-outputs/{COMMIT}" + ("-test-suite" if suite else "")
                              + "-preforce-capture")
            artifacts = files(root, "census")
            if layout == "direct":
                for name, path in artifacts.items():
                    ctx.store[f"{prefix}/{name}"] = path.read_bytes()
                winner = prefix
            else:
                winner = publication.publish(Store(ctx.bucket), prefix, "build.json", COMMIT, artifacts, attempt="winner")
            sha = hashlib.sha256(artifacts["metarocq.tar.gz"].read_bytes()).hexdigest()
            for tarball in (prefix + "/metarocq.tar.gz", winner + "/metarocq.tar.gz"):
                assert host_ops.resolve_output(ctx.bucket, tarball.rpartition("/")[0], "build.json") == winner
                read = rj.read_build(ctx.bucket, tarball, sha)
                assert (read.object, read.build_json_object, read.commit) == (
                    winner + "/metarocq.tar.gz", winner + "/build.json", COMMIT)
                assert cd.resolved_tarball(ctx.bucket, tarball, "build.json") == winner + "/metarocq.tar.gz"
            assert publication.resolve(Store(ctx.bucket), prefix, "build.json", commit=COMMIT) == winner
            # A marker of another commit.
            marker = ctx.store[winner + "/build.json"]
            ctx.store[winner + "/build.json"] = json.dumps({**json.loads(marker), "commit": other}).encode()
            for resolve in (lambda: host_ops.resolve_output(ctx.bucket, prefix, "build.json"),
                            lambda: rj.read_build(ctx.bucket, prefix + "/metarocq.tar.gz", sha),
                            lambda: cd.resolved_tarball(ctx.bucket, prefix + "/metarocq.tar.gz", "build.json")):
                with pytest.raises(publication.Refused) as refused:
                    resolve()
                assert str(refused.value) == f"build.json: completion record is not of commit {COMMIT}"
            ctx.store[winner + "/build.json"] = marker
            # A marker (direct) or a reference of COMMIT below the folder of another commit.
            elsewhere = host_ops.build_output(other, suite, preforce_capture=True)
            if layout == "direct":
                ctx.store[elsewhere + "/build.json"] = marker
                reason = f"build.json: completion record is not of commit {other}"
            else:
                publication.publish(Store(ctx.bucket), elsewhere, "build.json", COMMIT, artifacts, attempt="winner")
                reason = f"{elsewhere}/complete.json: reference is of commit {COMMIT}, not {other}"
            for resolve in (lambda: host_ops.resolve_output(ctx.bucket, elsewhere, "build.json"),
                            lambda: rj.read_build(ctx.bucket, elsewhere + "/metarocq.tar.gz", sha),
                            lambda: cd.resolved_tarball(ctx.bucket, elsewhere + "/metarocq.tar.gz", "build.json")):
                with pytest.raises(publication.Refused) as refused:
                    resolve()
                assert str(refused.value) == reason


def _b9(ctx):
    assert _refused_first(ctx, "--guard", "--commit", F, "--preforce-capture") == (1, [PREFORCE_BUILD_ONLY])


def _b10(ctx):
    assert _refused_first(ctx, "--test-build-end", "--preforce-capture") == (1, [PREFORCE_BUILD_ONLY])


def _b11(ctx):
    assert _refused_first(ctx, "--workbench", "--commit", F, "--preforce-capture") == (1, [PREFORCE_BUILD_ONLY])


def _b12(ctx):
    assert _refused_first(ctx, "--commit", F, "--planted", "no-end", "--preforce-capture") == (1, [PREFORCE_BUILD_ONLY])
    with pytest.raises(rb.Refused, match="^preforce capture takes no planted mode$"):
        rb.build_manifest(F, with_test_suite=False, source_sha256=F_SOURCE_SHA256, podreport_sha256=PODREPORT_SHA256,
                          session=SESSION, planted="no-end", suspend=False, preforce_capture=True)


def _b13(ctx):
    suite_args = ("--commit", F, "--reports", "pre-drivers", "--with-test-suite", "--added-test", "eta_cbn_schedule.vo")
    code, _, suite, _ = render(ctx.tmp_path, *suite_args, name="suite.json")
    code2, lines, job, _ = render(ctx.tmp_path, *suite_args, "--preforce-capture", name="census.json")
    assert (code, code2) == (0, 0), lines
    assert changes(job, suite) == {f"{C}.env[DEST]", f"{C}.env[PREFORCE_CAPTURE]"}
    e = env(job)
    prefix = host_ops.build_output(F, True, preforce_capture=True)
    assert prefix == F_BUILD + "-test-suite-preforce-capture"
    assert (e["DEST"]["value"], e["WITH_TEST_SUITE"]["value"], e["ADDED_TESTS"]["value"], e["PREFORCE_CAPTURE"]["value"]) == (
        BUCKET_ROOT + prefix, "1", "eta_cbn_schedule.vo", "1")
    assert "K3_INVENTORY" in e
    assert lines[1] == f"outputs {BUCKET_ROOT}{prefix}/, ADDED_TESTS eta_cbn_schedule.vo"
    # Both operations: k3's build, the install, then the capture.
    printed, out = _preforce_steps(ctx.tmp_path / "steps", "PREFORCE_CAPTURE=1", with_test_suite="1")
    assert printed == [*_installs("1"), f"-C bench/preforce_probe capture CAPTURE_DIR={out}/preforce-probe|1|unset",
                       "rc 0 flags unset unset"]
    rc, calls, out = _preforce_work(ctx.tmp_path / "work", BUCKET_ROOT + prefix, with_test_suite="1")
    assert rc == 0
    (publication,) = [call for call in calls if call[1] == "publish"]
    assert publication[-6:] == [f"k3-inventory.json={out}/k3-inventory.json", f"k3/required.log={out}/k3/required.log",
                                *_capture_artifacts(out), f"build.json={out}/build.json"]


PREFORCE_CAPTURE_ROWS = {
    "B1: no capture flag, variable absent: ordinary build, unchanged output identity": _b1,
    "B2: --preforce-capture alone, PREFORCE_CAPTURE=1: native census capture, distinct output suffix, same recorded "
    "checker commit": _b2,
    "B3: --schedule-capture alone: existing schedule capture behavior unchanged": _b3,
    "B4: both capture flags: refuse before staging or creating a Job": _b4,
    "B5: PREFORCE_CAPTURE empty, 0 or another value: refuse before building, name the invalid variable": _b5,
    "B6: native capture exits nonzero or a required output is absent: failed build evidence with raw log and exit, "
    "never a usable capture": _b6,
    "B7: build, capture or upload fails, or its Job is lost: intent, pod reports and output kept, the existing "
    "failure/retry rule, no earlier record overwritten": _b7,
    "B8: a tarball under -preforce-capture or -test-suite-preforce-capture, direct or referenced layout: the complete "
    "same-commit attempt; a marker or reference of another commit refused": _b8,
    "B9: --preforce-capture with --guard: refuse before staging or create": _b9,
    "B10: --preforce-capture with --test-build-end: refuse before staging or create": _b10,
    "B11: --preforce-capture with --workbench: refuse before staging or create": _b11,
    "B12: --preforce-capture with --planted: refuse before staging or create": _b12,
    "B13: --preforce-capture with --with-test-suite: the -test-suite-preforce-capture suffix, both operations": _b13,
}


@pytest.mark.parametrize("row", list(PREFORCE_CAPTURE_ROWS), ids=list(PREFORCE_CAPTURE_ROWS))
def test_render_preforce_capture(tmp_path, store, bucket, row):
    """plan.md v31, G1, the build-mode rows B1 to B13 (owners ``render_build`` and ``host_ops.build_output``), each
    through ``render_build.main`` or ``build_manifest``, build.sh's own text as bash runs it (make, k3_build and
    python3 replaced by bash functions), and ``publication``, ``host_ops.resolve_output``, ``render_job.read_build``
    and ``capture_diagnostics.resolved_tarball`` over the fake bucket."""
    PREFORCE_CAPTURE_ROWS[row](SimpleNamespace(tmp_path=tmp_path, store=store, bucket=bucket))
