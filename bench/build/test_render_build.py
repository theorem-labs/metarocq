"""Tests of ``render_build.py``, BET-2428's builds-bet Jobs (plan.md v20, T2 and 5.11), and of build.sh's k3 steps
(Verification document v4, k3; plan.md v25, T6) as bash runs them.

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

import pytest

import host_ops
import gt_checkpoint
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
                                                          36, 37, 38, 40, 41, 50, 51, 60, 61]}},
    ]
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


@pytest.fixture(scope="module")
def checkpoint_input():
    return rb.checkpoint_input()


def test_checkpoint_restores_pinned_loader_without_source_configuration(tmp_path, checkpoint_input, monkeypatch):
    name, data = checkpoint_input
    sha = hashlib.sha256(data).hexdigest()
    assert name == host_ops.helper_object(sha, rb.GT_CHECKPOINT_NAME)
    with tarfile.open(fileobj=io.BytesIO(data), mode="r:") as archive:
        assert set(archive.getnames()) == {"checkpoint.json", "objects.pack"}
        metadata = json.load(archive.extractfile("checkpoint.json"))
    assert metadata["commit"] == rb.bet1402.COMMIT
    archive = tmp_path / "checkpoint.tar"
    archive.write_bytes(data)
    root = tmp_path / "restored"
    monkeypatch.setenv("GIT_DIR", str(tmp_path / "not-a-repo"))
    gt_checkpoint.restore(archive, sha, rb.bet1402.COMMIT, root)
    config = (root / ".git/config").read_text()
    assert "url =" not in config and "credential" not in config and "include" not in config
    assert "promisor = true" in config and "sparsecheckout = true" in config.lower()
    assert all((root / path).is_dir() for path in rb.bet1402.SOURCE_DIRS)
    assert all((root / path).is_file() or (root / path).is_dir() for path in metadata["paths"])
    for path in root.rglob("*"):
        relative = path.relative_to(root)
        if path.is_file() and relative.parts[0] != ".git":
            assert any(relative.is_relative_to(selected) for selected in metadata["paths"]), relative
    assert not (root / ".git/objects/info/alternates").exists()
    environ = {k: v for k, v in os.environ.items() if not k.startswith("GIT_")}
    environ.update(PYTHONPATH=str(BENCH), BET2428_GT_E68F=str(root), PYTHONDONTWRITEBYTECODE="1")
    done = subprocess.run([sys.executable, "-c", 'import bet1402; print(bet1402.load("records").__file__)'],
                          env=environ, capture_output=True, text=True, timeout=30, stdin=subprocess.DEVNULL)
    assert done.returncode == 0, done.stdout + done.stderr
    assert done.stdout.strip().startswith(str(root) + "/")


def test_checkpoint_restores_tree_attributes_without_lazy_fetch(tmp_path, monkeypatch):
    monkeypatch.setenv("TMPDIR", str(tmp_path))
    environ = {key: value for key, value in os.environ.items() if not key.startswith("GIT_")}
    environ.update(GIT_NO_LAZY_FETCH="1", GIT_CONFIG_NOSYSTEM="1", GIT_CONFIG_GLOBAL=os.devnull)

    def git(root, *args):
        done = subprocess.run(["git", "-c", "protocol.allow=never", "-c", "user.name=checkpoint fixture",
                               "-c", "user.email=checkpoint@test.invalid", "-C", str(root), *args],
                              env=environ, capture_output=True, text=True, timeout=30, stdin=subprocess.DEVNULL)
        assert done.returncode == 0, done.stdout + done.stderr
        return done.stdout

    source = tmp_path / "source"
    source.mkdir()
    git(source, "init", "--template=")
    (source / "package/src").mkdir(parents=True)
    (source / ".gitattributes").write_text("package/src/* checkpoint-root=from-root\n")
    (source / "package/.gitattributes").write_text("src/* checkpoint-ancestor=from-ancestor\n")
    selected = "package/src/selected.txt"
    (source / selected).write_text("real tracked fixture\n")
    git(source, "add", ".gitattributes", "package")
    git(source, "commit", "-m", "attribute fixture")
    commit = git(source, "rev-parse", "HEAD").strip()
    expected = {
        f"{selected}: checkpoint-root: from-root",
        f"{selected}: checkpoint-ancestor: from-ancestor",
    }
    assert set(git(source, "check-attr", "--source=HEAD", "-a", "--", selected).splitlines()) == expected

    data = gt_checkpoint.create(source, commit, ("package/src",))
    archive = tmp_path / "checkpoint.tar"
    archive.write_bytes(data)
    root = tmp_path / "restored"
    gt_checkpoint.restore(archive, hashlib.sha256(data).hexdigest(), commit, root)
    # Missing attribute blobs can silently produce no output, even when check-attr exits 0.
    # Assert the consumer-visible values from both the root and ancestor declarations.
    assert set(git(root, "check-attr", "--source=HEAD", "-a", "--", selected).splitlines()) == expected


def test_checkpoint_refuses_corrupt_input_before_creating_checkout(tmp_path, checkpoint_input):
    _, data = checkpoint_input
    archive = tmp_path / "checkpoint.tar"
    archive.write_bytes(data + b"corrupt")
    root = tmp_path / "restored"
    with pytest.raises(gt_checkpoint.Refused, match="SHA-256"):
        gt_checkpoint.restore(archive, hashlib.sha256(data).hexdigest(), rb.bet1402.COMMIT, root)
    assert not root.exists()


def test_checkpoint_refuses_missing_selected_blob(tmp_path, checkpoint_input):
    _, data = checkpoint_input
    sha = hashlib.sha256(data).hexdigest()
    archive = tmp_path / "checkpoint.tar"
    archive.write_bytes(data)
    root = tmp_path / "complete"
    gt_checkpoint.restore(archive, sha, rb.bet1402.COMMIT, root)
    # A genuine Git-generated promisor pack with the same commit/trees but no blobs:
    # fsck's promisor exception must not excuse a missing loader input.
    trees = gt_checkpoint._git("-C", str(root), "rev-list", "--objects", "--no-walk", "--no-object-names",
                               "--filter=blob:none", rb.bet1402.COMMIT)
    pack = gt_checkpoint._git("-C", str(root), "pack-objects", "--stdout", "--window=0", data=trees)
    with tarfile.open(fileobj=io.BytesIO(data), mode="r:") as source:
        metadata = source.extractfile("checkpoint.json").read()
    buffer = io.BytesIO()
    with tarfile.open(fileobj=buffer, mode="w") as target:
        for name, contents in (("checkpoint.json", metadata), ("objects.pack", pack)):
            info = tarfile.TarInfo(name)
            info.size = len(contents)
            target.addfile(info, io.BytesIO(contents))
    incomplete = buffer.getvalue()
    archive.write_bytes(incomplete)
    with pytest.raises(gt_checkpoint.Refused, match="absent required object"):
        gt_checkpoint.restore(archive, hashlib.sha256(incomplete).hexdigest(), rb.bet1402.COMMIT,
                              tmp_path / "incomplete")


@pytest.mark.parametrize("extra", [None, "config", "../escape", "objects/info/alternates"])
def test_checkpoint_refuses_head_only_or_foreign_members(tmp_path, extra):
    buffer = io.BytesIO()
    with tarfile.open(fileobj=buffer, mode="w") as archive:
        for name in ["HEAD", "shallow"] + ([] if extra is None else [extra]):
            contents = (rb.bet1402.COMMIT + "\n").encode()
            member = tarfile.TarInfo(name)
            member.size = len(contents)
            archive.addfile(member, io.BytesIO(contents))
    data = buffer.getvalue()
    path = tmp_path / "checkpoint.tar"
    path.write_bytes(data)
    root = tmp_path / "restored"
    with pytest.raises(gt_checkpoint.Refused):
        gt_checkpoint.restore(path, hashlib.sha256(data).hexdigest(), rb.bet1402.COMMIT, root)
    assert not root.exists()


def test_schedule_capture_refuses_checkpoint_staging(tmp_path, checkpoint_input, monkeypatch, bucket):
    name, _ = checkpoint_input
    monkeypatch.setattr(rb, "checkpoint_input", lambda: checkpoint_input)
    bucket.fail["create"][name] = "checkpoint staging refused"
    code, lines, job, path = render(tmp_path, "--commit", F, "--schedule-capture", "--reports", "pre-drivers",
                                    "--stage", bucket=bucket)
    assert code == 1 and "checkpoint staging refused" in lines[-1]
    assert job is None and not path.exists()


def test_schedule_capture_refuses_missing_checkpoint_source_before_staging(tmp_path, monkeypatch, bucket):
    def absent():
        raise rb.bet1402.Refused("pinned grading-tools checkout is absent")
    monkeypatch.setattr(rb, "checkpoint_input", absent)
    code, lines, job, path = render(tmp_path, "--commit", F, "--schedule-capture", "--reports", "pre-drivers",
                                    "--stage", bucket=bucket)
    assert code == 1 and "pinned grading-tools checkout is absent" in lines[-1]
    assert job is None and not path.exists() and bucket.calls == []


@pytest.mark.parametrize("failure,expected", [("missing", 2), ("helper-download", 10), ("helper-hash", 11),
                                             ("checkpoint-download", 10), ("restore", 38)])
def test_checkpoint_preflight_fails_before_compilation_with_receipts(tmp_path, failure, expected):
    text = script("build.sh")
    restore = _block(text, "p1_checkpoint() (\n", "\nmain() {")
    # Run the real main preflight only, never the remainder of the build or reports wrapper.
    preflight = _block(text, '  if [ "${SCHEDULE_CAPTURE-}" = 1 ]; then\n    mkdir -p "$OUT/gt-checkpoint"',
                       '    { command -v uv && uv --version; }')
    out = tmp_path / "out"
    out.mkdir()
    program = (
        "set -uo pipefail\n"
        'python3() { if [ "$1" = /scratch/gcs.py ]; then '
        '  if [ "$FAILURE" = helper-download ] && [ "$3" = helper ]; then return 7; fi; '
        '  if [ "$FAILURE" = checkpoint-download ] && [ "$3" = checkpoint ]; then return 7; fi; '
        '  return 0; fi; [ "$FAILURE" != restore ]; }\n'
        'sha256sum() { cat > /dev/null; [ "$FAILURE" != helper-hash ]; }\n'
        f"{restore}\nmain() {{\n{preflight}  fi\n"
        'echo compiled > "$OUT/compiled"\n}\n'
        f"OUT={shlex.quote(str(out))} FAILURE={shlex.quote(failure)} SCHEDULE_CAPTURE=1\n"
        "GT_CHECKPOINT=checkpoint GT_CHECKPOINT_SHA256=sha GT_CHECKPOINT_COMMIT=commit "
        "GT_CHECKPOINT_HELPER=helper GT_CHECKPOINT_HELPER_SHA256=helper-sha\n"
        + ("unset GT_CHECKPOINT\n" if failure == "missing" else "")
        + 'main; rc=$?; echo "$rc" > "$OUT/main.exit"\n'
    )
    done = subprocess.run(["bash", "-c", program], capture_output=True, text=True, timeout=30,
                          stdin=subprocess.DEVNULL, env={"PATH": os.environ["PATH"]})
    assert done.returncode == 0, done.stdout + done.stderr
    assert (out / "main.exit").read_text() == f"{expected}\n"
    assert (out / "gt-checkpoint/restore.exit").read_text() == f"{expected}\n"
    assert (out / "gt-checkpoint/inputs.txt").is_file()
    assert (out / "gt-checkpoint/restore.log").is_file()
    assert not (out / "compiled").exists()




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
        'main() { mkdir -p "$OUT/schedule-probe" "$OUT/schedule-probe-gc" "$OUT/p1-checks" "$OUT/baseline-clean" "$OUT/extraction-clean"; '
        'echo partial > "$OUT/schedule-probe/S1-Conv.stderr"; echo 7 > "$OUT/schedule-probe/capture.exit"; '
        'echo partial > "$OUT/schedule-probe-gc/gc-shadow-Conv.cap.stderr"; '
        'echo 0 > "$OUT/p1-checks/eta_f1.vo.exit"; '
        'echo partial > "$OUT/p1-checks/python-checks.log"; echo 0 > "$OUT/p1-checks/python-checks.exit"; '
        'echo partial > "$OUT/python-tooling.log"; echo partial > "$OUT/private-fixtures.lock"; '
        'mkdir -p "$OUT/gt-checkpoint"; echo pins > "$OUT/gt-checkpoint/inputs.txt"; '
        'echo restored > "$OUT/gt-checkpoint/restore.log"; echo 0 > "$OUT/gt-checkpoint/restore.exit"; '
        'echo records > "$OUT/gt-checkpoint/load.log"; echo 0 > "$OUT/gt-checkpoint/load.exit"; '
        'echo partial > "$OUT/extraction-clean/pCUICFuelEta.ml"; '
        'echo partial > "$OUT/extraction-clean/inventory.json"; '
        'echo partial > "$OUT/baseline-clean/recovery.json"; '
        'echo partial > "$OUT/baseline-clean/inventory.json"; '
        'echo partial > "$OUT/extraction-comparison.json"; '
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
        published = dict(arg.split("=", 1) for arg in publications[0][5:])
        expected = ["schedule-probe/" + name for name in names] + [
            "schedule-probe-gc/gc-shadow-Conv.cap.stderr", "p1-checks/eta_f1.vo.exit",
            "p1-checks/python-checks.log", "p1-checks/python-checks.exit", "python-tooling.log", "private-fixtures.lock",
            "extraction-clean.tar.gz", "extraction-clean/inventory.json", "baseline-clean/recovery.json",
            "baseline-clean/inventory.json", "extraction-comparison.json", "extracted-src.tar.gz", "build.json"]
        expected += ["gt-checkpoint/" + name for name in ("inputs.txt", "restore.log", "restore.exit", "load.log", "load.exit")]
        assert all(published[name] == f"{out}/{name}" for name in expected)
        assert publications[0][-1] == f"build.json={out}/build.json"
    else:
        assert publications == []
    puts = [call[2:] for call in calls if call[1] == "put" and "/schedule-probe/" in call[2]]
    if main_rc != 0 or upload_failure:
        assert puts == [[f"{out}/schedule-probe/{name}", f"gs://b/d/failed/pod/schedule-probe/{name}"] for name in names]
        retained = {call[3] for call in calls if call[1] == "put"}
        assert {f"gs://b/d/failed/pod/{name}" for name in [
            "schedule-probe-gc/gc-shadow-Conv.cap.stderr", "p1-checks/eta_f1.vo.exit",
            "p1-checks/python-checks.log", "p1-checks/python-checks.exit", "python-tooling.log", "private-fixtures.lock",
            "extraction-clean.tar.gz", "extraction-clean/inventory.json", "baseline-clean/recovery.json",
            "baseline-clean/inventory.json", "extraction-comparison.json", "extracted-src.tar.gz",
            *("gt-checkpoint/" + name for name in ("inputs.txt", "restore.log", "restore.exit", "load.log", "load.exit"))]} <= retained
    else:
        assert puts == []


# --- P2 direct-portfolio captures ----------------------------------------------------------------------------------

P2_C_ARCHIVE = f"gs://theorem-build-io/{F_BUILD}/attempts/clean-c/extracted-src.tar.gz"
P2_C_SHA256 = "ab" * 32
P2_CHANGED = b"safechecker/theories/PCUICSafeReduceEtaBridge.v\nsafechecker/theories/SafeTemplateCheckerEtaConv.v\n"


def p2_args(tmp_path):
    changed = tmp_path / "changed-files.txt"
    changed.write_bytes(P2_CHANGED)
    return ["--p2-capture", "--commit", F, "--clean-ref-archive", P2_C_ARCHIVE,
            "--clean-ref-sha256", P2_C_SHA256.upper(), "--changed-files", str(changed)]


@pytest.mark.parametrize("suite", [False, True])
def test_p2_capture_stages_pinned_inputs_and_uses_its_own_destination(tmp_path, store, bucket, checkpoint_input,
                                                                  monkeypatch, suite):
    monkeypatch.setattr(rb, "checkpoint_input", lambda: checkpoint_input)
    monkeypatch.setattr(rb, "historical_patch", lambda repo: pytest.fail("P2 must not read P1's historical patch"))
    flags = p2_args(tmp_path) + (["--with-test-suite"] if suite else [])
    code, lines, job, path = render(tmp_path, *flags, "--reports", "pre-drivers", "--stage", bucket=bucket)
    assert code == 0, lines
    e = env(job)
    changed_sha = hashlib.sha256(P2_CHANGED).hexdigest()
    changed_object = host_ops.helper_object(changed_sha, "changed-files.txt")
    checkpoint_object, checkpoint_bytes = checkpoint_input
    expected = {
        TARBALL_OBJECT: host_ops.git_archive(F),
        PODREPORT_OBJECT: PODREPORT,
        checkpoint_object: checkpoint_bytes,
        changed_object: P2_CHANGED,
    }
    for name, variable in (("publication.py", "PUBLICATION"), ("extraction_compare.py", "EXTRACTION_COMPARE"),
                           ("gt_checkpoint.py", "GT_CHECKPOINT_HELPER")):
        key, data = host_ops.helper_input(name)
        expected[key] = data
        assert e[variable]["value"] == host_ops.gs(key)
        assert e[variable + "_SHA256"]["value"] == hashlib.sha256(data).hexdigest()
    if suite:
        key, data = host_ops.helper_input("k3_inventory.py")
        expected[key] = data
    assert store == expected
    for name, value in {
        "P2_CAPTURE": "1", "CLEAN_REF_ARCHIVE": P2_C_ARCHIVE, "CLEAN_REF_SHA256": P2_C_SHA256,
        "BET2428_TIMEOUT_DEADLINE_SECONDS": str(rb.DEADLINES[rb.BUILD]),
        "CHANGED_FILES": host_ops.gs(changed_object), "CHANGED_FILES_SHA256": changed_sha,
        "GT_CHECKPOINT": host_ops.gs(checkpoint_object),
        "GT_CHECKPOINT_SHA256": hashlib.sha256(checkpoint_bytes).hexdigest(),
        "GT_CHECKPOINT_COMMIT": rb.bet1402.COMMIT,
        "DEST": host_ops.gs(F_BUILD + "-p2-capture"),
    }.items():
        assert e[name] == {"name": name, "value": value}
    fixtures = rb.private_fixtures.read_lock(BENCH / "private_fixtures.lock")
    assert e["PRIVATE_FIXTURES_ARCHIVE"]["value"] == host_ops.gs(fixtures.object)
    assert e["PRIVATE_FIXTURES_SHA256"]["value"] == fixtures.sha256
    assert e["PRIVATE_FIXTURES_NAME"]["value"] == f"private-fixtures-{fixtures.sha256}.tar.gz"
    assert e["PRIVATE_FIXTURES_LOCK_SHA256"]["value"] == hashlib.sha256(
        (BENCH / "private_fixtures.lock").read_bytes()).hexdigest()
    assert not any(name.startswith(("BASE_ARCHIVE", "BASE_PATCH")) or name == "SCHEDULE_CAPTURE" for name in e)
    assert e["DEST"]["value"] not in {
        host_ops.gs(host_ops.build_output(F, False, schedule_capture=True)),
        host_ops.gs(host_ops.build_output(F, True)),
    }
    assert job["spec"]["activeDeadlineSeconds"] == 14_400
    assert job["spec"]["template"]["spec"]["activeDeadlineSeconds"] == 14_400
    assert job["spec"]["template"]["spec"]["nodeSelector"]["cloud.google.com/compute-class"] == "spot"
    assert job["spec"]["template"]["spec"]["containers"][0]["args"] == [script("reports.sh") + "\n" + script("build.sh")]
    assert lines[-2:] == [wrote_line(path), submit_line(path, 14_400)]
    assert f"clean reference input: {P2_C_ARCHIVE} sha256 {P2_C_SHA256}" in "\n".join(lines)


@pytest.mark.parametrize("missing", ["--clean-ref-archive", "--clean-ref-sha256", "--changed-files"])
def test_p2_capture_requires_all_companions_before_archive_or_staging(tmp_path, bucket, monkeypatch, missing):
    flags = p2_args(tmp_path)
    index = flags.index(missing)
    del flags[index:index + 2]
    monkeypatch.setattr(host_ops, "git_archive", lambda *args: pytest.fail("source archive read before validation"))
    code, lines, job, path = render(tmp_path, *flags, "--reports", "pre-drivers", "--stage", bucket=bucket)
    assert (code, lines, job) == (1, [f"refused: --p2-capture requires {missing}"], None)
    assert bucket.calls == [] and not path.exists()


@pytest.mark.parametrize("flag,value", [
    ("--clean-ref-archive", ""),
    ("--clean-ref-archive", P2_C_ARCHIVE.replace("gs://", "https://")),
    ("--clean-ref-archive", P2_C_ARCHIVE.replace("theorem-build-io", "another-bucket")),
    ("--clean-ref-archive", P2_C_ARCHIVE.replace("BET-2428", "BET-1402")),
    ("--clean-ref-archive", P2_C_ARCHIVE.replace("/clean-c/", "/../")),
    ("--clean-ref-archive", P2_C_ARCHIVE.replace("/clean-c/", "//")),
    ("--clean-ref-archive", P2_C_ARCHIVE.replace("extracted-src.tar.gz", "metarocq.tar.gz")),
    ("--clean-ref-archive", P2_C_ARCHIVE + "?generation=1"),
    ("--clean-ref-sha256", ""),
    ("--clean-ref-sha256", "a" * 63),
    ("--clean-ref-sha256", "a" * 65),
    ("--clean-ref-sha256", "g" * 64),
    ("--clean-ref-sha256", " " + P2_C_SHA256),
])
def test_p2_capture_refuses_malformed_reference_before_staging(tmp_path, bucket, flag, value):
    flags = p2_args(tmp_path)
    flags[flags.index(flag) + 1] = value
    code, lines, job, path = render(tmp_path, *flags, "--reports", "pre-drivers", "--stage", bucket=bucket)
    assert code == 1 and lines[0].startswith(f"refused: {flag} must ")
    assert job is None and not path.exists() and bucket.calls == []


@pytest.mark.parametrize("case", ["missing", "directory", "empty", "blank", "absolute", "parent", "dot",
                                   "backslash", "nul", "utf8", "whitespace"])
def test_p2_capture_refuses_malformed_changed_paths_before_staging(tmp_path, bucket, case):
    flags = p2_args(tmp_path)
    path = Path(flags[flags.index("--changed-files") + 1])
    if case == "missing":
        path.unlink()
    elif case == "directory":
        flags[flags.index("--changed-files") + 1] = str(tmp_path)
    else:
        path.write_bytes({
            "empty": b"", "blank": b"\n", "absolute": b"/safechecker/theories/PCUICFuelEta.v\n",
            "parent": b"safechecker/../PCUICFuelEta.v\n", "dot": b"./safechecker/theories/PCUICFuelEta.v\n",
            "backslash": b"safechecker\\theories\\PCUICFuelEta.v\n", "nul": b"bad\0path\n",
            "utf8": b"\xff\n", "whitespace": b" safechecker/theories/PCUICFuelEta.v\n",
        }[case])
    code, lines, job, output = render(tmp_path, *flags, "--reports", "pre-drivers", "--stage", bucket=bucket)
    assert code == 1 and lines[0].startswith("refused: --changed-files ")
    assert job is None and not output.exists() and bucket.calls == []


@pytest.mark.parametrize("flag,value", [
    ("--clean-ref-archive", P2_C_ARCHIVE), ("--clean-ref-sha256", P2_C_SHA256), ("--changed-files", "changed.txt"),
])
def test_p2_companions_are_refused_without_p2_capture(tmp_path, bucket, flag, value):
    code, lines, job, path = render(tmp_path, "--commit", F, flag, value, "--reports", "pre-drivers",
                                    "--stage", bucket=bucket)
    assert (code, lines, job) == (1, [f"refused: {flag} requires --p2-capture"], None)
    assert bucket.calls == [] and not path.exists()


@pytest.mark.parametrize("mode", [
    ["--schedule-capture"], ["--guard"], ["--test-build-end"], ["--workbench"], ["--planted", "no-end"],
])
def test_p2_capture_refuses_other_modes_before_archive_or_staging(tmp_path, bucket, mode):
    code, lines, job, path = render(tmp_path, "--p2-capture", *mode, "--reports", "pre-drivers",
                                    "--stage", bucket=bucket)
    assert (code, lines, job) == (1, [
        "refused: --p2-capture requires a build without --schedule-capture, --guard, --test-build-end, "
        "--workbench or --planted"
    ], None)
    assert bucket.calls == [] and not path.exists()


@pytest.mark.parametrize("field", ["changed_files_sha256", "gt_checkpoint_sha256"])
@pytest.mark.parametrize("value", [None, "", "0" * 63, "z" * 64])
def test_p2_manifest_requires_staged_input_digests(field, value):
    inputs = dict(p2_capture=True, clean_ref_archive=P2_C_ARCHIVE, clean_ref_sha256=P2_C_SHA256,
                  changed_files_sha256="1" * 64, gt_checkpoint_sha256="2" * 64)
    inputs[field] = value
    with pytest.raises(rb.Refused, match="P2 capture requires the staged "):
        rb.build_manifest(F, with_test_suite=False, source_sha256=F_SOURCE_SHA256,
                          podreport_sha256=PODREPORT_SHA256, session=SESSION, planted=None, suspend=False, **inputs)


@pytest.mark.parametrize("state", ["good", "absent", "corrupt"])
def test_p2_changed_file_download_is_verified_before_comparison(tmp_path, state):
    text = script("build.sh")
    steps = _block(text, '    python3 /scratch/gcs.py get "$CLEAN_REF_ARCHIVE"',
                   '  tar -xzf "/scratch/in/metarocq-')
    steps = steps.removesuffix("  fi\n")
    source, fetched, out = tmp_path / "staged.txt", tmp_path / "in", tmp_path / "out"
    fetched.mkdir()
    out.mkdir()
    if state != "absent":
        source.write_bytes(P2_CHANGED if state == "good" else b"corrupt\n")
    clean = tmp_path / "clean.tar.gz"
    clean.write_bytes(b"archive bytes checked before the comparator reads them\n")
    program = (
        "set -uo pipefail\n"
        f"OUT={shlex.quote(str(out))} CLEAN_REF_ARCHIVE=clean CHANGED_FILES=changed "
        f"CLEAN_REF_SHA256={hashlib.sha256(clean.read_bytes()).hexdigest()} "
        f"CHANGED_FILES_SHA256={hashlib.sha256(P2_CHANGED).hexdigest()}\n"
        'python3() { if [ "$3" = clean ]; then '
        f'cp {shlex.quote(str(clean))} "$4"; else cp {shlex.quote(str(source))} "$4"; fi; }}\n'
        + "step() {\n" + steps.replace("/scratch/in/", str(fetched) + "/")
        + 'echo compared > "$OUT/compared"\n}\nstep\n'
    )
    done = subprocess.run(["bash", "-c", program], capture_output=True, text=True, timeout=30,
                          stdin=subprocess.DEVNULL, env={"PATH": os.environ["PATH"]})
    assert done.returncode == {"good": 0, "absent": 10, "corrupt": 11}[state], done.stdout + done.stderr
    assert (out / "compared").exists() == (state == "good")
    if state == "good":
        assert (out / "changed-files.txt").read_bytes() == P2_CHANGED


def test_p2_compiles_receipts_and_installs_all_eight_targets(tmp_path):
    text = script("build.sh")
    definitions = _block(text, 'K3_REQUIRED="', "\nmain() {")
    steps = _block(text, "  phase compile\n",
                   '  if [ "${SCHEDULE_CAPTURE-}" = 1 ] || [ "${P2_CAPTURE-}" = 1 ]; then\n    phase clean-comparison')
    steps = steps.replace('  TIMEV=; [ -x /usr/bin/time ] && TIMEV="/usr/bin/time -v"', "  TIMEV=")
    program = (
        "set -uo pipefail\nP2_CAPTURE=1\nphase() { :; }\n"
        'make() { echo "make $*" >> "$OUT/make-calls"; }\n'
        f"{definitions}\nOUT={shlex.quote(str(tmp_path))} WITH_TEST_SUITE=0 JOBS=16\n"
        f"step() {{\n{steps}\n}}\nstep\n"
    )
    done = subprocess.run(["bash", "-c", program], capture_output=True, text=True, timeout=30,
                          stdin=subprocess.DEVNULL, env={"PATH": os.environ["PATH"]})
    assert done.returncode == 0, done.stdout + done.stderr
    targets = SEVEN + ["quotation"]
    assert (tmp_path / "make-calls").read_text().splitlines() == (
        [f"make -j16 {target}" for target in targets] + [f"make -C {target} install" for target in targets])
    for target in targets:
        assert (tmp_path / f"p1-checks/required-{target}.exit").read_text() == "0\n"
    assert len((tmp_path / "p1-checks/commands.tsv").read_text().splitlines()) == 8


@pytest.mark.parametrize("comparison_rc", [0, 1])
def test_p2_runs_exact_comparison_named_targets_both_captures_and_format6_checks(tmp_path, comparison_rc):
    text = script("build.sh")
    steps = _block(text, '  if [ "${SCHEDULE_CAPTURE-}" = 1 ] || [ "${P2_CAPTURE-}" = 1 ]; then\n    phase clean-comparison',
                   "\n  phase pack")
    program = (
        "set -uo pipefail\n"
        f"OUT={shlex.quote(str(tmp_path))} P2_CAPTURE=1 CLEAN_REF_SHA256={P2_C_SHA256}\n"
        'BET2428_CLEAN_SNAPSHOT="$OUT/extraction-clean"\n'
        'phase() { echo "$1" >> "$OUT/phases"; }\n'
        f'python3() {{ echo "$*" >> "$OUT/calls"; return {comparison_rc}; }}\n'
        'make() { echo "PROBE=$BET2428_PROBE ALL=$BET2428_PROBE_ALL make $*" >> "$OUT/calls"; }\n'
        'p1_run() { echo "$*" >> "$OUT/calls"; P1_RC=0; '
        'if [ "$1" = python-checks ]; then printf "%s\\n%s\\n" "$BET2428_FORMAT6_CAPTURE" '
        '"$BET2428_FORMAT6_GC_CAPTURE" > "$OUT/capture-env"; fi; '
        'if [ "$1" = stack-cuts ]; then printf "%s\\n" "$PYTHONPATH" > "$OUT/stack-cuts-env"; fi; }\n'
        f"step() {{\n{steps}\n}}\nstep\n"
    )
    done = subprocess.run(["bash", "-c", program], capture_output=True, text=True, timeout=30,
                          stdin=subprocess.DEVNULL, env={"PATH": os.environ["PATH"]})
    assert done.returncode == (0 if comparison_rc == 0 else 38), done.stdout + done.stderr
    assert (tmp_path / "extraction-comparison.exit").read_text() == f"{comparison_rc}\n"
    calls = (tmp_path / "calls").read_text().splitlines()
    assert calls[0] == (
        "/scratch/extraction_compare.py compare-exact --c-archive /scratch/in/c-extracted-src.tar.gz "
        f"--c-archive-sha256 {P2_C_SHA256} --d-clean {tmp_path}/extraction-clean "
        f"--changed-files /scratch/in/changed-files.txt --out {tmp_path}/extraction-comparison.json")
    if comparison_rc:
        assert len(calls) == 1
        assert (tmp_path / "phases").read_text() == "clean-comparison\n"
        return
    assert (tmp_path / "phases").read_text().splitlines() == [
        "clean-comparison", "named-checks", "schedule-capture", "python-checks"]
    assert calls[1:5] == [
        "test-suite-makefile make -C test-suite Makefile.rocq",
        *[f"{target} make -C test-suite -f Makefile.rocq {target}"
          for target in ("eta_fuel.vo", "eta_f1.vo", "eta_cbn_portfolio.vo")],
    ]
    assert calls[5:7] == [
        "PROBE=1 ALL=1 make -C bench/schedule_probe capture CAPTURE_DIR=/scratch/out/schedule-probe",
        "PROBE=1 ALL=1 make -C bench/schedule_probe capture-gc GC_CAPTURE_DIR=/scratch/out/schedule-probe-gc",
    ]
    assert not (tmp_path / "schedule-probe-timeout").exists()
    assert calls[7] == (
        "python-checks uv run --with pytest --no-project pytest -p no:cacheprovider "
        "bench/test_probe_read.py::test_portfolio_fuel_entry_rows bench/test_probe_read.py::test_format6_capture_limits "
        "bench/test_p2_measure.py::test_inventory_rows bench/test_p2_measure.py::test_preflight_rows "
        "bench/test_p2_measure.py::test_outcome_rows bench/test_extraction_compare.py::test_compare_exact_rows")
    assert (tmp_path / "capture-env").read_text().splitlines() == [
        f"{tmp_path}/schedule-probe", f"{tmp_path}/schedule-probe-gc"]
    # After those checks, the core's stack-cut record of both folders, with this tree's bench on PYTHONPATH.
    assert calls[8] == ("stack-cuts uv run --no-project python -c import sys, probe_read; "
                        f"probe_read.write_stack_cuts(sys.argv[1]) {tmp_path}")
    assert (tmp_path / "stack-cuts-env").read_text() == f"{os.getcwd()}/bench\n"
    # No guarded native row runs before core publication: these nine are main's commands up to the core checks.
    assert len(calls) == 9


@pytest.mark.parametrize("refused", [False, True])
def test_p2_python_checks_record_and_report_each_stack_cut(tmp_path, refused):
    """Option A's rules (3) and (4) in build.sh: once the format-6 Python checks pass, the P2 python-checks phase runs
    probe_read.write_stack_cuts over $OUT through p1_run, with this tree's bench on PYTHONPATH and uv here a script
    that runs this Python. Over the Makefile's actual `capture` and `capture-gc` folders, each with a stack cut, it
    writes the core's stack-cuts.json, both folders' cuts by name, prints one `stack cut: <folder> <stem>` report
    trigger each into build.log (main's output) and passes. A list the reader refuses fails the phase with 38 and
    leaves no record."""
    import probe_read as pr
    import test_probe_read as tpr

    out = tmp_path / "out"
    (out / "p1-checks").mkdir(parents=True)
    done = tpr._capture_run(tmp_path / "capture", "capture", out / "schedule-probe", OVERFLOW="P2-R2/Conv/on")
    assert done.returncode == 0, done.stdout + done.stderr
    done = tpr._capture_run(tmp_path / "capture-gc", "capture-gc", out / "schedule-probe-gc",
                            OVERFLOW="gc-full/Cumul/on")
    assert done.returncode == 0, done.stdout + done.stderr
    if refused:
        tpr._listed(out / "schedule-probe", "stack-cuts.txt", b"")
    bin_dir = tmp_path / "bin"
    bin_dir.mkdir()
    tpr._script(bin_dir / "uv", '#!/bin/bash\n[ "$1 $2 $3" = "run --with pytest" ] && exit 0\n'
                                '[ "$1 $2 $3" = "run --no-project python" ] || exit 97\n'
                                f'shift 3\nexec {shlex.quote(sys.executable)} "$@"\n')
    branch = _block(script("build.sh"), "    phase python-checks\n", "    else\n    BET2428_BASE_ARCHIVE")
    program = (f"set -uo pipefail\n{_functions()}\nphase() {{ echo \"phase $1\"; }}\n"
               f"OUT={shlex.quote(str(out))} P2_CAPTURE=1\n"
               f'step() {{\n{branch}    fi\n    [ "$P1_RC" = 0 ] || return 38\n}}\nstep\n')
    done = subprocess.run(["bash", "-c", program], cwd=BENCH.parent, capture_output=True, text=True, timeout=60,
                          stdin=subprocess.DEVNULL,
                          env={"PATH": f"{bin_dir}:{os.environ['PATH']}", "PYTHONDONTWRITEBYTECODE": "1"})
    triggers = [line for line in done.stdout.splitlines() if line.startswith("stack cut: ")]
    commands = (out / "p1-checks/commands.tsv").read_text().splitlines()
    assert [line.split("\t")[:2] for line in commands] == [
        ["python-checks", "0"], ["stack-cuts", "1" if refused else "0"]]
    if refused:
        assert done.returncode == 38, done.stdout + done.stderr
        assert "P2-R2-Conv: a stack overflow" in (out / "p1-checks/stack-cuts.log").read_text()
        assert triggers == [] and not (out / "stack-cuts.json").exists()
        return
    assert done.returncode == 0, done.stdout + done.stderr
    expected = {"schedule-probe": ["P2-R2-Conv"], "schedule-probe-gc": ["gc-full-Cumul.cap", "gc-full-Cumul.end"]}
    assert (out / "stack-cuts.json").read_bytes() == pr.stack_cut_bytes(expected)
    assert triggers == ["stack cut: schedule-probe P2-R2-Conv", "stack cut: schedule-probe-gc gc-full-Cumul.cap",
                        "stack cut: schedule-probe-gc gc-full-Cumul.end"]


@pytest.mark.parametrize("main_rc", [0, 38])
def test_p2_publishes_full_capture_artifacts_or_retains_failure(tmp_path, main_rc):
    work = _block(script("build.sh"), "work() {\n", "\nreports_begin\n")
    out, src = tmp_path / "out", tmp_path / "src"
    (src / "metarocq/safechecker-plugin/src").mkdir(parents=True)
    out.mkdir()
    artifacts = ["schedule-probe/P2-R5-Conv.stderr", "schedule-probe/stack-cuts.txt",
                 "schedule-probe-gc/gc-Conv.stderr", "schedule-probe-gc/stack-cuts.txt", "stack-cuts.json",
                 "p1-checks/required-quotation.exit", "extraction-clean/pCUICSafeReduceEtaBridge.ml",
                 "extraction-clean/inventory.json", "extraction-comparison.json", "extraction-inputs.txt",
                 "changed-files.txt", "gt-checkpoint/restore.exit"]
    for name in artifacts:
        path = out / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text("retained evidence\n")
    timeout_evidence = out / "schedule-probe-timeout/timeout_c_24.stderr"
    timeout_evidence.parent.mkdir()
    timeout_evidence.write_text("optional evidence\n")
    program = (
        "set -uo pipefail\nphase() { :; }\n"
        'python3() { echo "$*" >> "$OUT/calls"; [ "$2" = resolve ] && return 1; return 0; }\n'
        'sha256sum() { printf "%064d  %s\\n" 0 "$1"; }\n'
        'p2_native_rows() { echo "native rows" >> "$OUT/calls"; }\n'
        'optional_timeout_capture() { echo "optional capture" >> "$OUT/calls"; }\n'
        "main() { " + ('touch "$OUT/ok"; ' if main_rc == 0 else "") + f"return {main_rc}; }}\n"
        f"{work}\n"
        f"OUT={shlex.quote(str(out))} SRC={shlex.quote(str(src))} DEST=gs://b/p2 PATCH=none HOSTNAME=pod "
        f"COMMIT={F} WITH_TEST_SUITE=0 P2_CAPTURE=1\nwork\n"
    )
    done = subprocess.run(["bash", "-c", program], capture_output=True, text=True, timeout=30,
                          stdin=subprocess.DEVNULL, env={"PATH": os.environ["PATH"]})
    assert done.returncode == main_rc, done.stdout + done.stderr
    calls = [shlex.split(line) for line in (out / "calls").read_text().splitlines()]
    artifacts += ["extracted-src.tar.gz", "extraction-clean.tar.gz"]
    publications = [call for call in calls if call[1] == "publish"]
    if main_rc == 0:
        assert len(publications) == 1
        published = dict(arg.split("=", 1) for arg in publications[0][5:])
        assert all(published[name] == f"{out}/{name}" for name in artifacts)
        assert published["metarocq.tar.gz"] == "/scratch/metarocq.tar.gz"
        assert publications[0][-1] == f"build.json={out}/build.json"
        assert published["core-sha256.txt"] == f"{out}/core-sha256.txt"
        assert not any(name.startswith("schedule-probe-timeout/") for name in published)
        assert calls[-2:] == [["native", "rows"], ["optional", "capture"]]
    else:
        assert publications == []
        retained = {call[3] for call in calls if call[1] == "put"}
        assert {f"gs://b/p2/failed/pod/{name}" for name in artifacts} <= retained
        assert ["native", "rows"] not in calls


def test_p2_core_hash_failure_retains_failure_and_publishes_nothing(tmp_path):
    """A core artifact that cannot be hashed ends the attempt as a failed publication does: retained, unpublished."""
    work = _block(script("build.sh"), "work() {\n", "\nreports_begin\n")
    out, src = tmp_path / "out", tmp_path / "src"
    (src / "metarocq/safechecker-plugin/src").mkdir(parents=True)
    (out / "extraction-clean").mkdir(parents=True)
    (out / "extraction-clean/inventory.json").write_text("retained evidence\n")
    program = (
        "set -uo pipefail\nphase() { :; }\n"
        'python3() { echo "$*" >> "$OUT/calls"; [ "$2" = resolve ] && return 1; return 0; }\n'
        'sha256sum() { echo "$1" >> "$OUT/hashed"; [ "$1" = "$OUT/extracted-src.tar.gz" ] && return 1; '
        'printf "%064d  %s\\n" 0 "$1"; }\n'
        'p2_native_rows() { echo "native rows" >> "$OUT/calls"; }\n'
        'optional_timeout_capture() { echo "optional capture" >> "$OUT/calls"; }\n'
        'main() { touch "$OUT/ok"; return 0; }\n'
        f"{work}\n"
        f"OUT={shlex.quote(str(out))} SRC={shlex.quote(str(src))} DEST=gs://b/p2 PATCH=none HOSTNAME=pod "
        f"COMMIT={F} WITH_TEST_SUITE=0 P2_CAPTURE=1\nwork\n"
    )
    done = subprocess.run(["bash", "-c", program], capture_output=True, text=True, timeout=30,
                          stdin=subprocess.DEVNULL, env={"PATH": os.environ["PATH"]})
    assert done.returncode == 38, done.stdout + done.stderr
    assert (out / "hashed").read_text().splitlines()[-1] == f"{out}/extracted-src.tar.gz"
    calls = [shlex.split(line) for line in (out / "calls").read_text().splitlines()]
    assert [call for call in calls if call[1] == "publish"] == []
    assert ["native", "rows"] not in calls
    assert ["optional", "capture"] not in calls
    retained = {call[3] for call in calls if call[1] == "put"}
    assert {f"gs://b/p2/failed/pod/{name}" for name in ("build.log", "build.exit", "extracted-src.tar.gz",
            "extraction-clean.tar.gz", "extraction-clean/inventory.json")} <= retained


@pytest.mark.parametrize("value", ["", "0", "2"])
def test_p2_shell_flag_is_unset_or_one(tmp_path, value):
    block = _block(script("build.sh"), 'if [ "${SCHEDULE_CAPTURE+set}"', "\nTARGETS=")
    done = subprocess.run(["bash", "-c", f"P2_CAPTURE={shlex.quote(value)}\n{block}\n"],
                          capture_output=True, text=True, timeout=30, stdin=subprocess.DEVNULL,
                          env={"PATH": os.environ["PATH"]})
    assert (done.returncode, done.stdout, done.stderr) == (
        2, f"P2_CAPTURE is '{value}', not 1; leave it unset for an ordinary build\n", "")


def test_p2_shell_refuses_p1_capture():
    block = _block(script("build.sh"), 'if [ "${SCHEDULE_CAPTURE+set}"', "\nTARGETS=")
    done = subprocess.run(["bash", "-c", f"P2_CAPTURE=1 SCHEDULE_CAPTURE=1\n{block}\n"],
                          capture_output=True, text=True, timeout=30, stdin=subprocess.DEVNULL)
    assert (done.returncode, done.stdout, done.stderr) == (
        2, "P2_CAPTURE and SCHEDULE_CAPTURE are mutually exclusive\n", "")


@pytest.mark.parametrize("state", ["good", "absent", "corrupt"])
def test_p2_comparison_helper_is_digest_verified(tmp_path, state):
    block = _block(script("build.sh"), "# The comparison helper is from the renderer checkout",
                   "# k3's inventory helper")
    source, fetched, checked = tmp_path / "source.py", tmp_path / "helper.py", tmp_path / "checked"
    data = host_ops.helper_bytes("extraction_compare.py")
    if state != "absent":
        source.write_bytes(data if state == "good" else b"corrupt\n")
    program = (
        f"P2_CAPTURE=1 EXTRACTION_COMPARE=gs://fixture/helper EXTRACTION_COMPARE_SHA256={hashlib.sha256(data).hexdigest()}\n"
        f'python3() {{ cp {shlex.quote(str(source))} "$4"; }}\n'
        + block.replace("/scratch/extraction_compare.py", str(fetched))
        + f"\ntouch {shlex.quote(str(checked))}\n"
    )
    done = subprocess.run(["bash", "-c", program], capture_output=True, text=True, timeout=30,
                          stdin=subprocess.DEVNULL, env={"PATH": os.environ["PATH"]})
    assert done.returncode == (0 if state == "good" else 2), done.stdout + done.stderr
    assert checked.exists() == (state == "good")


@pytest.mark.parametrize("failure,expected", [
    ("none", 0), ("missing", 2), ("helper-download", 10), ("helper-hash", 11),
    ("checkpoint-download", 10), ("restore", 38),
])
def test_p2_checkpoint_preflight_retains_receipts_before_compilation(tmp_path, failure, expected):
    text = script("build.sh")
    restore = _block(text, "p1_checkpoint() (\n", "\nmain() {")
    preflight = _block(text, '  elif [ "${P2_CAPTURE-}" = 1 ]; then\n    mkdir -p "$OUT/gt-checkpoint"',
                       "  while read -r sha name; do")
    out = tmp_path / "out"
    out.mkdir()
    program = (
        "set -uo pipefail\n"
        'python3() { if [ "$1" = /scratch/gcs.py ]; then '
        'if [ "$FAILURE" = helper-download ] && [ "$3" = helper ]; then return 7; fi; '
        'if [ "$FAILURE" = checkpoint-download ] && [ "$3" = checkpoint ]; then return 7; fi; '
        'return 0; fi; [ "$FAILURE" != restore ]; }\n'
        'sha256sum() { cat > /dev/null; [ "$FAILURE" != helper-hash ]; }\n'
        'uv() { echo uv-fixture; }\n'
        f"{restore}\nmain() {{\nif false; then :\n{preflight}"
        'echo compiled > "$OUT/compiled"\n}\n'
        f"OUT={shlex.quote(str(out))} FAILURE={shlex.quote(failure)} P2_CAPTURE=1\n"
        "GT_CHECKPOINT=checkpoint GT_CHECKPOINT_SHA256=sha GT_CHECKPOINT_COMMIT=commit "
        "GT_CHECKPOINT_HELPER=helper GT_CHECKPOINT_HELPER_SHA256=helper-sha\n"
        + ("unset GT_CHECKPOINT\n" if failure == "missing" else "")
        + 'main; rc=$?; echo "$rc" > "$OUT/main.exit"\n'
    )
    done = subprocess.run(["bash", "-c", program], capture_output=True, text=True, timeout=30,
                          stdin=subprocess.DEVNULL, env={"PATH": os.environ["PATH"]})
    assert done.returncode == 0, done.stdout + done.stderr
    assert (out / "main.exit").read_text() == f"{expected}\n"
    assert (out / "gt-checkpoint/restore.exit").read_text() == f"{expected}\n"
    assert (out / "gt-checkpoint/inputs.txt").is_file()
    assert (out / "gt-checkpoint/restore.log").is_file()
    assert (out / "compiled").exists() == (expected == 0)


def test_p2_native_upload_failure_stops_next_command(tmp_path, monkeypatch):
    import sys
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
    from schedule_probe import native_capture as nc
    capture = tmp_path / "capture"
    capture.mkdir()
    def failed_upload(path, prefix):
        raise nc.tp.Refused("upload failed")
    monkeypatch.setattr(nc, "upload_file", failed_upload)
    monkeypatch.setattr(nc, "memory_gate", lambda: {"allowed": False, "reason": "unknown memory"})
    monkeypatch.setattr(nc.time, "time_ns", lambda: 1000_000_000_000)
    spec = {"row": "P2-R5", "pb": "Conv", "sample": "main", "k": None, "off": False}
    clock = {"error": None, "creation_epoch_floor": 0, "deadline_epoch_lower_bound": 14400}
    record = nc.capture_command(tmp_path, capture, spec, {}, clock, "gs://b/native")
    assert record["window"]["allowed"] is True
    assert record["upload_error"] == "upload failed"
    assert record["state"] == "unrun"
    assert (capture / "P2-R5-Conv.record.json").exists()


#: The directory of the harness switch's executables, first on main's PATH.
HARNESS_BIN = "/opt/opam-root/harness/bin"
#: A bash command that writes the environment a child process of its shell inherits, one NAME=value line each: the
#: stack limit, PATH, main's three exports and the marker that _opam's `opam env` exports. A new bash prints it, so a
#: variable the shell set but did not export reads empty.
ENV_RECORD = "bash -c " + shlex.quote(
    'printf "STACK=%s\\nPATH=%s\\nOPAMROOT=%s\\nCOQBIN=%s\\nCOQEXTRAFLAGS=%s\\nMARKER=%s\\n" "$(ulimit -s)" '
    '"$PATH" "${OPAMROOT-}" "${COQBIN-}" "${COQEXTRAFLAGS-}" "${BET2428_OPAM_MARKER-}"')
#: The first step of each program that runs harness_env: the soft stack at Linux's default 8 MiB, whatever the host's
#: soft limit, so that a recorded unlimited stack is harness_env's own `ulimit -s unlimited`.
STACK_START = "ulimit -S -s 8192\n"


def _need_unlimited_hard_stack():
    """Skip the calling test unless the host's hard stack limit (`ulimit -Hs`) is unlimited: only then can
    harness_env lift STACK_START's soft stack to unlimited."""
    import resource

    if resource.getrlimit(resource.RLIMIT_STACK)[1] != resource.RLIM_INFINITY:
        pytest.skip("the host's hard stack limit (ulimit -Hs) is not unlimited, so harness_env cannot reach an "
                    "unlimited stack")


def _opam(rc: int) -> str:
    """`opam` as a bash function: `opam env` for the harness switch prints an export of a marker variable, or, with a
    nonzero ``rc``, prints why on stderr and fails with ``rc``; any other opam command fails."""
    return ('opam() { [ "$*" = "env --root=/opt/opam-root --switch=harness --set-switch" ] || return 2; '
            f'[ {rc} = 0 ] || {{ echo "opam: no switch harness" >&2; return {rc}; }}; '
            "echo 'export BET2428_OPAM_MARKER=harness-switch'; }\n")


def _env(path: Path) -> dict:
    return dict(line.split("=", 1) for line in path.read_text().splitlines())


def _functions() -> str:
    """build.sh from its phase() to the end of work: every function of the build, main and phase included, with the
    k3 settings between them, but none of the top-level steps that stage the helpers."""
    return _block(script("build.sh"), "\nphase() {", "\nreports_begin\n")


def _p2_work(tmp_path, main_body, *, publish_rc=0, native_rc=0, opam_rc=0):
    """build.sh's actual functions (_functions: p2_native_rows, optional_timeout_capture, work and every helper they
    call) and work of a P2 build, with phase and main's body replaced. The bucket client, the publisher, make, uv,
    timeout and sha256sum are bash functions; each call is a line of events. opam is _opam(opam_rc), and each make
    call writes the environment it runs in (ENV_RECORD) to env-TARGET. The program starts at STACK_START."""
    out, src = tmp_path / "out", tmp_path / "src"
    (src / "metarocq/safechecker-plugin/src").mkdir(parents=True)
    (out / "extraction-clean").mkdir(parents=True)
    (out / "extraction-clean/inventory.json").write_text("retained evidence\n")
    (out / "schedule-probe").mkdir()
    (out / "schedule-probe/raw-sha256.txt").write_text("earlier capture hashes\n")
    (out / "stack-cuts.json").write_text("the core's stack-cut record\n")
    program = (
        f"set -uo pipefail\n{STACK_START}{_functions()}\n"
        'phase() { echo "phase $1" >> "$OUT/events"; }\n'
        'python3() { echo "python3 $*" >> "$OUT/events"; [ "$2" = resolve ] && return 1; '
        f'[ "$2" = publish ] && return {publish_rc}; [ "$2" = get ] && printf "{{}}\\n" > "$4"; return 0; }}\n'
        'timeout() { echo "timeout $1 $2 $3" >> "$OUT/events"; shift 3; "$@"; }\n'
        'sha256sum() { printf "%064d  %s\\n" 0 "$1"; }\n'
        'make() { echo "make $* PROBE=${BET2428_PROBE-} ALL=${BET2428_PROBE_ALL-} '
        'PREFIX=${BET2428_NATIVE_UPLOAD_PREFIX-} CORE=${BET2428_NATIVE_CORE_REFERENCE-} '
        f'COMMIT=${{BET2428_NATIVE_EXPECTED_COMMIT-}} STACK_CUTS=${{BET2428_NATIVE_STACK_CUTS-}} PWD=$PWD" '
        f'>> "$OUT/events"; {ENV_RECORD} > "$OUT/env-$3"; '
        f'[ "$3" = capture-guarded ] && return {native_rc}; return 0; }}\n'
        'uv() { echo "uv $*" >> "$OUT/events"; }\n'
        f"{_opam(opam_rc)}main() {{\n{main_body}\n}}\n"
        f"OUT={shlex.quote(str(out))} SRC={shlex.quote(str(src))} DEST=gs://b/p2 PATCH=none HOSTNAME=pod "
        f"COMMIT={F} WITH_TEST_SUITE=0 P2_CAPTURE=1 BET2428_REPORTS=results/BET-2428/bench/pre-drivers/ "
        f"BET2428_INTENT={INTENT}\nwork\n"
    )
    done = subprocess.run(["bash", "-c", program], capture_output=True, text=True, timeout=30,
                          stdin=subprocess.DEVNULL, env={"PATH": os.environ["PATH"]})
    return done, out, src, (out / "events").read_text().splitlines()


def _main_env_step(tmp_path, *, opam_rc=0):
    """main's actual env step (from `phase env` to its host facts) after build.sh's functions, with opam as
    _opam(opam_rc): its exit, and the environment it leaves (ENV_RECORD), None when it returns before its end. The
    program starts at STACK_START."""
    step = _block(script("build.sh"), "  phase env\n", '  {\n    echo "rocq --version:"')
    tmp_path.mkdir()
    program = (f"set -uo pipefail\n{STACK_START}{_functions()}\nphase() {{ :; }}\n{_opam(opam_rc)}"
               f"env_step() {{\n{step}  {ENV_RECORD} > \"$OUT/env\"\n}}\nOUT={shlex.quote(str(tmp_path))}\nenv_step\n")
    done = subprocess.run(["bash", "-c", program], capture_output=True, text=True, timeout=30,
                          stdin=subprocess.DEVNULL, env={"PATH": os.environ["PATH"]})
    record = tmp_path / "env"
    return done.returncode, _env(record) if record.exists() else None


def test_p2_post_publication_phases_run_in_mains_harness_environment(tmp_path):
    """p2_native_rows and optional_timeout_capture run after main's subshell has ended, so main's environment is gone
    there (D's build intent 7c800f5d244d: P2-R9 overflowed the default 8 MiB stack, and every Timeout row exited 127
    with `exec: rocq: not found`). Each enters it again before its make: the capture-guarded and capture-timeout make
    calls see the stack unlimited (from STACK_START's 8 MiB), the harness switch's opam env, its bin first on PATH and
    main's exported OPAMROOT, COQBIN and COQEXTRAFLAGS, the very environment that main's own env step leaves."""
    _need_unlimited_hard_stack()
    expected = {"STACK": "unlimited", "PATH": f"{HARNESS_BIN}:{os.environ['PATH']}", "OPAMROOT": "/opt/opam-root",
                "COQBIN": f"{HARNESS_BIN}/", "COQEXTRAFLAGS": "-native-compiler no", "MARKER": "harness-switch"}
    done, out, _, events = _p2_work(tmp_path / "work", 'touch "$OUT/ok"; return 0')
    assert done.returncode == 0, done.stdout + done.stderr
    targets = ("capture-guarded", "capture-timeout")
    assert [e.split()[3] for e in events if e.startswith("make ")] == list(targets)
    assert {target: _env(out / f"env-{target}") for target in targets} == {target: expected for target in targets}
    assert _main_env_step(tmp_path / "main") == (0, expected)


def test_p2_guarded_native_command_runs_at_the_grade_stack_inside_the_harness_environment(tmp_path):
    """BET-59's condition 2 (dispatch://BET-2428/comment/70407e2f-bc24-47d6-9af6-26a09ebd5087): the make and compile
    steps keep harness_env's unlimited stack, and each guarded native command entered from that environment runs at
    the grade runner's 16 GiB soft and hard stack (native_capture.STACK_BYTES) and records it. This runs
    native_capture.row_command's prlimit, wrapper and arguments after build.sh's harness_env (opam as _opam(0)),
    without `timeout` and the `--as` cap: a test under the pod's 2 GiB address-space cap cannot raise it, so the
    recorded as_bytes is the inherited cap. Its ./schedule_probe.exe prints the stack it runs at and its arguments.
    The program starts at STACK_START."""
    import resource
    from schedule_probe import native_capture as nc

    _need_unlimited_hard_stack()

    capture, probe = tmp_path / "capture", tmp_path / "schedule_probe"
    capture.mkdir()
    probe.mkdir()
    exe = probe / "schedule_probe.exe"
    exe.write_text('#!/usr/bin/env bash\nprintf "soft=%s hard=%s args=%s\\n" "$(ulimit -Ss)" "$(ulimit -Hs)" "$*"\n')
    exe.chmod(0o755)
    command = nc.row_command(capture, {"row": "P2-R9", "pb": "Conv", "sample": "main", "k": None, "off": False})
    assert command[:4] == ["timeout", "--foreground", f"--kill-after={nc.KILL_AFTER}", str(nc.ROW_LIMIT)]
    guarded = [arg for arg in command[4:] if not arg.startswith("--as=")]
    program = (f"set -uo pipefail\n{STACK_START}{_functions()}\n{_opam(0)}OUT={shlex.quote(str(tmp_path))}\n"
               f'harness_env || exit 9\n{ENV_RECORD} > "$OUT/env-make"\n'
               f"cd {shlex.quote(str(probe))} && exec {shlex.join(guarded)}\n")
    done = subprocess.run(["bash", "-c", program], capture_output=True, text=True, timeout=30, stdin=subprocess.DEVNULL,
                          env={"PATH": os.environ["PATH"]})
    assert done.returncode == 0, done.stdout + done.stderr
    assert _env(tmp_path / "env-make")["STACK"] == "unlimited"
    assert done.stdout == "soft=16777216 hard=16777216 args=P2-R9 Conv main\n"
    soft_as = resource.getrlimit(resource.RLIMIT_AS)[0]
    inherited = "unlimited" if soft_as == resource.RLIM_INFINITY else str(soft_as)
    assert (capture / "P2-R9-Conv.limits.txt").read_text() == (
        f"core_blocks=0\nas_bytes={inherited}\nstack_soft_bytes=17179869184\nstack_hard_bytes=17179869184\n")



def test_p2_post_publication_phases_without_the_harness_environment_run_no_make(tmp_path):
    """When `opam env` cannot enter the harness switch, each post-publication phase records exit 13 (main's code for
    it) and why in its capture.log, runs no make, makes the same transfers, and the Job still exits 0; main's own env
    step returns 13 at once."""
    from schedule_probe import native_capture as nc

    done, out, _, events = _p2_work(tmp_path / "work", 'touch "$OUT/ok"; return 0', opam_rc=5)
    assert done.returncode == 0, done.stdout + done.stderr
    assert not any(e.startswith("make ") for e in events)
    for folder in ("schedule-probe-native", "schedule-probe-timeout"):
        assert (out / folder / "capture.exit").read_text() == "13\n"
        log = (out / folder / "capture.log").read_text()
        assert "opam: no switch harness\nno harness environment: opam env for switch harness exited 5\n" in log
    start = events.index("phase native-rows")
    transfers = [e for e in events[start:] if e.startswith(("python3 /scratch/gcs.py put ",
                                                            "python3 /scratch/gcs.py get "))]
    assert len(transfers) == 1 + nc.BUILD_UPLOADS + 1 + 6
    assert [e for e in events if e.startswith("phase ")][-4:] == [
        "phase upload", "phase native-rows", "phase optional-timeout-capture", "phase done"]
    assert _main_env_step(tmp_path / "main", opam_rc=5) == (13, None)


@pytest.mark.parametrize("native_rc", [0, 1, 124, 137])
def test_p2_guarded_rows_follow_core_publication_and_keep_its_exit(tmp_path, native_rc):
    """The guarded runner starts only after the core attempt is published: from the source tree, under observation,
    with the native prefix, that attempt's complete.json, the build's commit and the core's stack-cut record that main
    left in $OUT, once the create readback is in its own capture folder. Its exit (0 a witness, 1 a non-witness or a
    core with a stack cut, 124 or 137 a cut) is recorded and uploaded at once, the Timeout rows still follow, and the
    Job exits 0."""
    done, out, src, events = _p2_work(tmp_path, 'touch "$OUT/ok"; return 0', native_rc=native_rc)
    assert done.returncode == 0, done.stdout + done.stderr
    native = out / "schedule-probe-native"
    publish = next(i for i, e in enumerate(events)
                   if e.startswith(f"python3 /scratch/publication.py publish gs://b/p2 build.json {F} "))
    readback = events.index("python3 /scratch/gcs.py get gs://theorem-build-io/results/BET-2428/bench/pre-drivers/"
                            f"created/{INTENT}.json {native}/job-created.json")
    guarded = events.index("make -C bench/schedule_probe capture-guarded CAPTURE_DIR=/scratch/out/schedule-probe-native "
                           "PROBE=1 ALL=1 PREFIX=gs://b/p2/native-captures/pod CORE=gs://b/p2/complete.json "
                           f"COMMIT={F} STACK_CUTS={out}/stack-cuts.json PWD={src}/metarocq")
    timeout_rows = next(i for i, e in enumerate(events) if e.startswith("make -C bench/schedule_probe capture-timeout "))
    assert publish < readback < guarded < timeout_rows
    assert [i for i, e in enumerate(events) if e.startswith("make ")] == [guarded, timeout_rows]
    assert (native / "capture.exit").read_text() == f"{native_rc}\n"
    uploads = [(i, e.split()[3:]) for i, e in enumerate(events)
               if e.startswith("python3 /scratch/gcs.py put ") and "/native-captures/" in e]
    assert [upload for _, upload in uploads] == [[f"{native}/{name}", f"gs://b/p2/native-captures/pod/{name}"]
                                                 for name in ("capture.log", "capture.exit", "readback.log",
                                                              "post-sha256.txt")]
    assert all(guarded < i < timeout_rows for i, _ in uploads)
    assert [e for e in events if e.startswith("phase ")][-4:] == [
        "phase upload", "phase native-rows", "phase optional-timeout-capture", "phase done"]


def test_p2_native_rows_transfers_are_the_native_bounds(tmp_path):
    """What native_capture's NATIVE_TAIL and TIMEOUT_NEED count of build.sh: after the guarded runner ends,
    p2_native_rows makes exactly BUILD_UPLOADS uploads; and each download or upload of p2_native_rows and of
    optional_timeout_capture's readback runs under native_capture.UPLOAD_TIMEOUT, so it ends within UPLOAD_SECONDS."""
    from schedule_probe import native_capture as nc

    done, out, _, events = _p2_work(tmp_path, 'touch "$OUT/ok"; return 0')
    assert done.returncode == 0, done.stdout + done.stderr
    guarded = next(i for i, e in enumerate(events) if e.startswith("make -C bench/schedule_probe capture-guarded "))
    optional = events.index("phase optional-timeout-capture")
    native_puts = [e for e in events[guarded:optional] if e.startswith("python3 /scratch/gcs.py put ")]
    assert len(native_puts) == nc.BUILD_UPLOADS
    start = events.index("phase native-rows")
    transfers = [i for i, e in enumerate(events) if i > start and e.startswith(("python3 /scratch/gcs.py put ",
                                                                                "python3 /scratch/gcs.py get "))]
    # Both readback downloads, the native uploads, and optional_timeout_capture's six files (no report in this run).
    assert len(transfers) == 1 + nc.BUILD_UPLOADS + 1 + 6
    assert {events[i - 1] for i in transfers} == {" ".join(nc.UPLOAD_TIMEOUT)}


def test_p2_failed_core_publication_runs_no_guarded_row(tmp_path):
    done, out, _, events = _p2_work(tmp_path, 'touch "$OUT/ok"; return 0', publish_rc=2)
    assert done.returncode == 4, done.stdout + done.stderr
    assert not any(e.startswith("make ") for e in events)
    assert "phase native-rows" not in events
    assert not (out / "schedule-probe-native").exists()


def test_p2_order_is_capture_gc_checks_publication_guarded_rows_then_timeout(tmp_path):
    """main's actual steps from the clean comparison to the core Python checks, then the actual work: capture,
    capture-gc, the format-6 Python checks, core publication, the guarded native rows, then the Timeout rows."""
    steps = _block(script("build.sh"),
                   '  if [ "${SCHEDULE_CAPTURE-}" = 1 ] || [ "${P2_CAPTURE-}" = 1 ]; then\n    phase clean-comparison',
                   "\n  phase pack")
    body = ('p1_run() { echo "p1_run $1" >> "$OUT/events"; P1_RC=0; }\n'
            f'CLEAN_REF_SHA256={P2_C_SHA256} BET2428_CLEAN_SNAPSHOT="$OUT/extraction-clean"\n'
            f'{steps}\ntouch "$OUT/ok"')
    done, _, _, events = _p2_work(tmp_path, body)
    assert done.returncode == 0, done.stdout + done.stderr
    order = []
    for event in events:
        if event.startswith("make -C bench/schedule_probe "):
            order.append(event.split()[3])
        elif event == "p1_run python-checks":
            order.append("python-checks")
        elif event.startswith("python3 /scratch/publication.py publish "):
            order.append("publish")
    assert order == ["capture", "capture-gc", "python-checks", "publish", "capture-guarded", "capture-timeout"]


def test_p2_published_core_hashes_are_what_the_native_checkpoint_reads(tmp_path):
    """The core-sha256.txt that work publishes names the build archive, the earlier capture's raw hashes and the
    core's stack-cut record at the pod paths that native_capture's checkpoint reads; OUT is /scratch/out in the Job."""
    from schedule_probe import native_capture as nc

    assert re.search(r"^OUT=/scratch/out SRC=/scratch/src$", script("build.sh"), re.M)
    done, out, _, _ = _p2_work(tmp_path, 'touch "$OUT/ok"; return 0')
    assert done.returncode == 0, done.stdout + done.stderr
    text = (out / "core-sha256.txt").read_text().replace(str(out), "/scratch/out")
    assert nc.core_hashes(text) == {"metarocq.tar.gz": "0" * 64, "schedule-probe/raw-sha256.txt": "0" * 64,
                                    "stack-cuts.json": "0" * 64}
