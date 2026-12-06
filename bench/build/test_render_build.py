"""Tests of ``render_build.py``, BET-2428's builds-bet Jobs (plan.md v20, T2 and 5.11).

Inputs as production makes them: BET-1402's real Job specs and F's real build outputs (``fixtures/``, with their
sources in ``fixtures/SOURCES.md``), the real ``git archive`` of F from this repository, the real scripts of this
directory and the fake bucket and manager of ``bench/conftest.py``. No test reaches gs:// or a cluster, and none runs
reports.sh (it sends signals: ``test_build_end.sh`` runs it in a Job).
"""

from __future__ import annotations

import copy
import hashlib
import io
import json
import os
import re
import subprocess
import sys
from pathlib import Path

import pytest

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
    added = {f"{C}.env[{name}]" for name in ("WITH_TEST_SUITE", "IN", "DEST")}
    rule = ".spec.podFailurePolicy.rules[1]"
    assert {p for p in changes(job, theirs) if p.startswith(rule)} == {
        p for p in flat(job) if p.startswith(rule)
    }
    assert job["spec"]["podFailurePolicy"]["rules"] == [
        {"action": "Count", "onPodConditions": [{"type": "DisruptionTarget"}]},
        {"action": "FailJob", "onExitCodes": {"containerName": "build", "operator": "In",
                                               "values": [2, 11, 12, 13, 20, 21, 22, 23, 30, 31, 32, 33, 34, 35,
                                                          40, 41, 50, 51, 60, 61]}},
    ]
    # build.sh's shell returns (its GCS client's Python is left out) are exactly these codes besides 10, a download,
    # which a new pod tries again; 2 is the script's own refusal of an input (`exit 2`).
    shell = script("build.sh").replace(rb.gcs_block(script("build.sh")), "")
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
    code, _, suite, _ = render(tmp_path, "--commit", F, "--reports", "pre-drivers", "--with-test-suite", name="ts.json")
    assert code == 0
    assert changes(suite, plain) == {f"{C}.env[WITH_TEST_SUITE]", f"{C}.env[DEST]"}
    assert env(suite)["WITH_TEST_SUITE"]["value"] == "1"
    assert env(suite)["DEST"]["value"] == f"gs://theorem-build-io/{F_BUILD}-test-suite"


def _block(text: str, start: str, end: str) -> str:
    i = text.index(start)
    return text[i : text.index(end, i)]


@pytest.mark.parametrize(
    "with_test_suite, compile_line",
    [("0", "make -j16 " + " ".join(SEVEN)), ("1", "make -j16 all test-suite TIMED=1")],
)
def test_compile_line_and_install_loop(with_test_suite, compile_line):
    """build.sh's own compile and install steps, run by bash with ``make`` replaced by an echo: the test-suite build
    changes the compile line only, and both install the seven directories."""
    text = script("build.sh")
    assert re.findall(r"^\s*TARGETS=.*$", text, re.M) == ['TARGETS="' + " ".join(SEVEN) + '"']
    # /usr/bin/time is renamed so that $TIMEV stays empty and the echo, not a real make, runs where GNU time exists.
    steps = _block(text, "  phase compile\n", "  phase pack\n").replace("/usr/bin/time", "/nonexistent/time")
    program = (
        "set -uo pipefail\nphase() { :; }\nmake() { printf '%s\\n' \"make $*\"; }\n"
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


# --- the guard read ------------------------------------------------------------------------------------------------


def test_guard_job_is_guard_f_h1_r2_with_the_listed_changes(tmp_path, store, bucket):
    put_f_build(store)
    code, lines, job, path = render(tmp_path, "--guard", "--commit", F, "--reports", "pre-drivers", bucket=bucket)
    assert code == 0, lines
    theirs = fixture("bet1402-guard-F-H1-r2.json")
    added = {f"{C}.env[{name}]" for name in ("IN", "BUILD", "DEST")}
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
    assert job["spec"]["template"]["spec"]["containers"][0]["args"] == [script("reports.sh") + "\n" + script("guard.sh")]
    assert lines[-2:] == [wrote_line(path), submit_line(path, 7_200)]
    assert bucket.calls == [("read", f"{F_BUILD}/build.json"), ("read", f"{F_BUILD}/metarocq.tar.gz.sha256")]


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
        ("empty build.json", lambda s: s.update({f"{F_BUILD}/build.json": b""}),
         f"gs://theorem-build-io/{F_BUILD}/build.json is not JSON: Expecting value: line 1 column 1 (char 0)"),
        ("build.json of another commit", _other_commit,
         f"gs://theorem-build-io/{F_BUILD}/build.json is not the build.json (format 1, tarball metarocq.tar.gz) of {F}"),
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
    assert container["args"] == [rb.gcs_block(script("build.sh")) + "\n" + script("test_build_end.sh")]
    assert env(job)["BET2428_REPORTS_SH"] == {"name": "BET2428_REPORTS_SH", "value": script("reports.sh")}
    assert lines[-2:] == [wrote_line(path), submit_line(path, 900)]


def test_gcs_block_is_build_sh_client():
    text = script("build.sh")
    block = rb.gcs_block(text)
    assert block.startswith("cat > /scratch/gcs.py <<'PY'\nimport http.client")
    assert block.endswith("\nPY\n") and block in text
    assert block.count("\nPY\n") == 1 and "def put(src, url):" in block
    with pytest.raises(rb.Refused, match=r"^build.sh does not hold the line \"cat > /scratch/gcs.py <<'PY'\" exactly once$"):
        rb.gcs_block(text + block)
    with pytest.raises(rb.Refused, match=r"^build.sh's GCS client block has no closing PY line$"):
        rb.gcs_block(block[: -len("PY\n")])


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
    removed = {f"{C}.env[{name}]" for name in ("PATCH", "WITH_TEST_SUITE", "DEST")}
    added = {f"{C}.env[{name}]" for name in WB_ENV}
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
                       *WB_ENV, "PODREPORT", "PODREPORT_SHA256", *STAMP_ENV]
    assert {name: e[name] for name in WB_ENV} == {name: {"name": name, "value": value} for name, value in WB_ENV.items()}
    assert e["COMMIT"] == {"name": "COMMIT", "value": F}
    assert e["INPUTS"]["value"].splitlines()[0] == f"{F_SOURCE_SHA256} metarocq-{F}.tar.gz"
    # The script: reports.sh, then workbench.sh with its marker line replaced by build.sh's GCS block, once.
    text = job["spec"]["template"]["spec"]["containers"][0]["args"][0]
    block = rb.gcs_block(script("build.sh"))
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
    with pytest.raises(rb.Refused) as refusal:
        rb.workbench_script(change(script("workbench.sh")), script("build.sh"))
    assert str(refusal.value) == reason


def test_stage_of_the_workbench_writes_the_build_s_inputs(tmp_path, store, bucket):
    code, lines, job, _ = render(tmp_path, "--workbench", "--commit", F, "--reports", "pre-drivers", "--stage",
                                 bucket=bucket)
    assert code == 0, lines
    assert bucket.writes() == [("create", TARBALL_OBJECT), ("create", PODREPORT_OBJECT)]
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
    assert bucket.writes() == [("create", TARBALL_OBJECT), ("create", PODREPORT_OBJECT)]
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
    assert lines[0].startswith(f"refused: git archive of {absent} in {rb.REPO} exited 128: fatal: ")


def test_git_archive_ignores_the_callers_git_settings():
    """A GIT_* setting of the caller (here another gzip, and another git directory) does not change the tarball."""
    environ = {**os.environ, "GIT_CONFIG_COUNT": "1", "GIT_CONFIG_KEY_0": "tar.tar.gz.command",
               "GIT_CONFIG_VALUE_0": "gzip -1 -n", "GIT_DIR": "/nonexistent"}
    assert hashlib.sha256(rb.git_archive(F, environ=environ)).hexdigest() == F_SOURCE_SHA256


@pytest.mark.parametrize(
    "answer, reason",
    [
        (subprocess.TimeoutExpired(["git"], 120), f"git archive of {F}: no answer in 120 s"),
        (FileNotFoundError(2, "No such file or directory", "git"), "git did not run: [Errno 2] No such file or directory: 'git'"),
        (subprocess.CompletedProcess(["git"], 0, b"", b""), f"git archive of {F} in {rb.REPO} printed no tarball"),
    ],
)
def test_git_archive_failures(answer, reason):
    def run(*args, **kwargs):
        if isinstance(answer, BaseException):
            raise answer
        return answer

    with pytest.raises(rb.Refused) as refusal:
        rb.git_archive(F, run=run)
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
