#!/usr/bin/env python3
"""Render one BET-2428 bench Job for namespace builds-bet (plan.md v20, T2 and 5.11; v23, G1), and never submit it.

Four Jobs: the build of one commit (``build.sh``), the guard-axiom read of a build (``guard.sh``, ``--guard``), the
TERM test of the pods' time reports (``test_build_end.sh``, ``--test-build-end``), and the workbench (``workbench.sh``,
``--workbench``: one build of the commit, then the requests ``bench/workbench.py`` sends it). Each has the shape of
BET-1402's Jobs (``w4-builds/jobs/H1-F.yaml`` for a build, the test and the workbench, ``guard-F-H1-r2.yaml`` for a
guard read; ``fixtures/`` holds both as JSON, and ``test_render_build.py`` pins every difference): ``generateName``
``bet2428-bench-build-<first 12 hex of the commit>-`` (``bet2428-bench-guard-...``, ``bet2428-bench-build-end-test-``,
``bet2428-bench-workbench-...``);
the labels ``theorem.dev/issue: BET-2428``, ``theorem.dev/kind`` (``KINDS``), ``theorem.dev/omp-session`` and
``theorem.dev/bench-intent`` on the Job and its pod template, ``theorem.dev/cpu-qos: guaranteed`` on the pod template;
the annotation ``theorem.dev/omp-session-title`` on both; no queue label (the build queue policy writes it);
``ttlSecondsAfterFinished`` 86,400; ``podReplacementPolicy: Failed``; ``activeDeadlineSeconds`` on the Job and the pod;
the container's script is ``reports.sh`` followed by ``build.sh``, ``guard.sh`` or ``workbench.sh`` (whose marker line
``WORKBENCH_MARKER`` becomes build.sh's GCS client block); the test's is build.sh's GCS client block followed by
``test_build_end.sh``, with ``reports.sh`` in ``BET2428_REPORTS_SH``. ``--with-test-suite`` makes the build k3's build of
one tree (Verification document v4, k3; ``build.sh``'s ``k3_build``), with ``ADDED_TESTS``: the ``--added-test``
targets, each refused unless the inventory helper's ``targets_refusal`` (``bench/k3.py``, ``k3.helper()``) passes it.

The manifest is stamped with a fresh intent id (``ledger.new_intent_id``, ``ledger.stamp_intent``: the intent label,
``BET2428_INTENT`` and ``BET2428_JOB_NAME`` from the downward API, ``BET2428_REPORTS``) and written as JSON to
``--out``, create-only. ``--stage`` first writes the Job's inputs to the bucket, create-only (an object there with
other bytes is refused): the commit's ``git archive`` tarball under ``in/bet/bet2428/build-inputs/`` and
``podreport.py`` under ``in/bet/bet2428/bench/<sha256>/``. The command prints the manifest's sha256 and the
``ledger.py create`` command that submits it. Exit 0: written; 1: refused (``refused: <reason>``); 2: a usage error.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import subprocess
import sys
from collections.abc import Callable, Mapping
from pathlib import Path

HERE = Path(__file__).resolve().parent
BENCH = HERE.parent
REPO = BENCH.parent
if __name__ == "__main__":  # run as a script: ledger.py and podreport.py are in bench/, the parent of this directory
    sys.path.insert(1, str(BENCH))

import bet1402  # noqa: E402
import h1  # noqa: E402
import k3  # noqa: E402
import ledger  # noqa: E402
import podreport  # noqa: E402
import workbench  # noqa: E402

NAMESPACE = "builds-bet"
BUILD, GUARD, TEST, WORKBENCH = "build", "guard", "test-build-end", "workbench"
#: The workbench is sized by the cluster as a build: its kind is the build's.
KINDS = {BUILD: "bet2428-bench-build", GUARD: "bet2428-bench-guard", TEST: "bet2428-bench-build",
         WORKBENCH: "bet2428-bench-build"}
NAME_PREFIX = "bet2428-bench-"
SESSION_LABEL = "theorem.dev/omp-session"
SESSION_TITLE_ANNOTATION = "theorem.dev/omp-session-title"
SESSION_TITLE = "BET-2428 implementer"
#: On the pod template only: the CPU-burst policy leaves the CPU request of a pod with it as set (architect's note 4).
CPU_QOS_LABEL, CPU_QOS = "theorem.dev/cpu-qos", "guaranteed"
#: A planted failure (plan Section 9; D11's rule, 5.12): the label on the Job and its pod template, the variable in
#: each container, both with one of ``PLANTED_MODES``. ``no-end``: the pod writes no end.json (``reports.sh``).
PLANTED_LABEL = "theorem.dev/planted"
PLANTED_ENV = "BET2428_PLANTED"
PLANTED_MODES = ("no-end",)
#: H1 of BET-1402 (H1-F.yaml): the host and the checker line every bench build records in build.json; its image is
#: ``h1.image()`` (the repository from the environment, the digest pinned).
HOST, CHECKER = "H1", "F"
IMAGE_DIGEST = h1.IMAGE_DIGEST
BUCKET = ledger.BUCKET
BUILD_INPUTS = "in/bet/bet2428/build-inputs/"
BENCH_INPUTS = "in/bet/bet2428/bench/"
BUILD_OUTPUTS = ledger.ROOT + "bench/build-outputs/"
GUARD_OUTPUTS = ledger.ROOT + "bench/guard-axioms/"
TEST_SUITE_SUFFIX = "-test-suite"
#: BET-1402's other build inputs (H1-F.yaml's INPUTS), staged under BUILD_INPUTS with the same bytes.
FIXED_INPUTS = (
    ("20700251021076519b4afc5f53725ab15b2ad169c40801562cf1eb1f610b83af", "ext-lib-dd32f1c56f41d699ed2ffd4193a876c87fc44926.tar.gz"),
    ("636f43e9d48bb9792380f3781e1accf6e744b2679a2c55546571718e08d7e077", "equations-80195d4db7de6544dddde9d03f583b42497cc846.tar.gz"),
    ("81fc1bef6e1684d42388dc1f473bbc4d312d252e42e805cbe361ba6341d69b83", "build_record.py"),
)
TTL_SECONDS = 86_400
DEADLINES = {BUILD: 14_400, GUARD: 7_200, TEST: 900, WORKBENCH: 21_600}
#: The compute class of each kind's pod. The workbench cannot resume (a lost pod loses its built tree and the
#: proof loop's place) and runs past 4 hours, so it takes the pool's on-demand class, `default`, whose use rule
#: names that case (agent-infra catalog, computeClasses); a Spot reclaim (taint eviction) ended workbench
#: 243e4d926a35 after 18 minutes. Every other kind keeps BET-1402's Spot class.
COMPUTE_CLASSES = {BUILD: "spot", GUARD: "spot", TEST: "spot", WORKBENCH: "default"}
#: The workbench loop's own stop (``WB_SECONDS``), this many seconds before its deadline, so that the request it ends
#: on still uploads its log; and the seconds between two polls of its request folder (``WB_POLL``).
WORKBENCH_MARGIN_SECONDS = 900
WORKBENCH_POLL_SECONDS = 15
#: The line of workbench.sh that the container's script replaces by build.sh's GCS client block.
WORKBENCH_MARKER = "# BET2428-GCS-BLOCK"
#: The build's variables that the workbench has not: it applies no patch, builds no test-suite and writes no build
#: outputs.
BUILD_ONLY_ENV = ("PATCH", "WITH_TEST_SUITE", "DEST")
GIT_SECONDS = 120
#: ``--reports``: the report folders of ``ledger.FOLDERS`` by their last segment.
REPORTS = {folder.rstrip("/").rsplit("/", 1)[-1]: folder for folder in ledger.FOLDERS}
#: The block of build.sh that writes its GCS client /scratch/gcs.py (the TERM test's script starts with it).
GCS_BLOCK_START = "cat > /scratch/gcs.py <<'PY'\n"
GCS_BLOCK_END = "\nPY\n"
_COMMIT = re.compile(r"[0-9a-f]{40}")
_SESSION = re.compile(r"[0-9a-f]{8}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{12}")
#: ``metarocq.tar.gz.sha256`` of a build: ``sha256sum metarocq.tar.gz`` run in its directory (build.sh, phase pack).
_TARBALL_SHA_FILE = re.compile(r"([0-9a-f]{64})  metarocq\.tar\.gz\n")


class Refused(Exception):
    """The render is refused: the message names the input and the cause."""


def gs(name: str) -> str:
    return f"gs://{BUCKET}/{name}"


def build_output(commit: str, with_test_suite: bool) -> str:
    """The folder of a build's outputs (build.sh's ``DEST``; guard.sh's ``BUILD``), without its final slash."""
    return BUILD_OUTPUTS + commit + (TEST_SUITE_SUFFIX if with_test_suite else "")


def guard_output(commit: str, with_test_suite: bool) -> str:
    """The folder of a guard read's outputs (guard.sh's ``DEST``), without its final slash."""
    return GUARD_OUTPUTS + commit + (TEST_SUITE_SUFFIX if with_test_suite else "")


def source_tarball(commit: str) -> str:
    return f"{BUILD_INPUTS}metarocq-{commit}.tar.gz"


def podreport_object(sha256: str) -> str:
    return f"{BENCH_INPUTS}{sha256}/podreport.py"


def inputs_text(commit: str, source_sha256: str) -> str:
    """build.sh's ``INPUTS``: ``<sha256> <name>`` of each object it downloads from ``BUILD_INPUTS``, one a line."""
    rows = ((source_sha256, source_tarball(commit).rsplit("/", 1)[-1]), *FIXED_INPUTS)
    return "".join(f"{sha} {name}\n" for sha, name in rows)


def git_archive(
    commit: str, repo: Path = REPO, *, run: Callable = subprocess.run, environ: Mapping[str, str] | None = None
) -> bytes:
    """``git archive --format=tar.gz --prefix=metarocq/ <commit>`` of ``repo``, the source tarball of a build (for F,
    BET-1402's staged tarball byte for byte). Git runs with no system, global or ``GIT_*`` configuration of
    ``environ`` (the process's), with its own gzip and no line-ending conversion, so no setting of the caller chooses
    the bytes; bounded by ``GIT_SECONDS``."""
    environ = os.environ if environ is None else environ
    env = {key: value for key, value in environ.items() if not key.startswith("GIT_")}
    env.update(GIT_CONFIG_NOSYSTEM="1", GIT_CONFIG_GLOBAL=os.devnull)
    settings = ("tar.tar.gz.command=git archive gzip", "core.autocrlf=false", "core.eol=lf")
    argv = ["git", *(word for s in settings for word in ("-c", s)), "-C", str(repo)]
    argv += ["archive", "--format=tar.gz", "--prefix=metarocq/", commit]
    try:
        done = run(argv, capture_output=True, timeout=GIT_SECONDS, stdin=subprocess.DEVNULL, env=env)
    except subprocess.TimeoutExpired:
        raise Refused(f"git archive of {commit}: no answer in {GIT_SECONDS} s") from None
    except OSError as error:
        raise Refused(f"git did not run: {error}") from None
    if done.returncode != 0:
        lines = [line for line in done.stderr.decode("utf-8", "replace").splitlines() if line.strip()]
        raise Refused(f"git archive of {commit} in {repo} exited {done.returncode}: {lines[-1] if lines else 'no message'}")
    if not done.stdout:
        raise Refused(f"git archive of {commit} in {repo} printed no tarball")
    return done.stdout


def _script(name: str) -> str:
    try:
        return (HERE / name).read_text(encoding="utf-8")
    except (OSError, UnicodeDecodeError) as error:
        raise Refused(f"{HERE / name} cannot be read: {error}") from None


def gcs_block(script: str) -> str:
    """The lines of ``script`` (build.sh) that write /scratch/gcs.py, from ``GCS_BLOCK_START`` to its ``PY`` line."""
    if script.count(GCS_BLOCK_START) != 1:
        raise Refused(f"build.sh does not hold the line {GCS_BLOCK_START.strip()!r} exactly once")
    start = script.index(GCS_BLOCK_START)
    end = script.find(GCS_BLOCK_END, start)
    if end < 0:
        raise Refused("build.sh's GCS client block has no closing PY line")
    return script[start : end + len(GCS_BLOCK_END)]


def workbench_script(script: str, build_script: str) -> str:
    """``script`` (workbench.sh) with its one line ``WORKBENCH_MARKER`` replaced by ``build_script``'s (build.sh's)
    GCS client block."""
    count = script.count(WORKBENCH_MARKER)
    if count != 1:
        raise Refused(f"workbench.sh holds {WORKBENCH_MARKER!r} {count} times, not once")
    if f"\n{WORKBENCH_MARKER}\n" not in f"\n{script}":
        raise Refused(f"workbench.sh holds {WORKBENCH_MARKER!r} other than as a line of its own")
    return script.replace(WORKBENCH_MARKER + "\n", gcs_block(build_script), 1)


def container_script(kind: str) -> str:
    """The container's script: reports.sh then build.sh, guard.sh or workbench.sh (its marker line replaced by
    build.sh's GCS block); the test: build.sh's GCS block then its file."""
    if kind == TEST:
        return gcs_block(_script("build.sh")) + "\n" + _script("test_build_end.sh")
    if kind == WORKBENCH:
        return _script("reports.sh") + "\n" + workbench_script(_script("workbench.sh"), _script("build.sh"))
    return _script("reports.sh") + "\n" + _script("build.sh" if kind == BUILD else "guard.sh")


def _value(name: str, value: str) -> dict:
    return {"name": name, "value": value}


def _field(name: str, path: str) -> dict:
    return {"name": name, "valueFrom": {"fieldRef": {"fieldPath": path}}}


def _labels(kind: str, session: str, planted: str | None, *, pod: bool) -> dict:
    labels = {ledger.ISSUE_LABEL: ledger.ISSUE, ledger.KIND_LABEL: KINDS[kind], SESSION_LABEL: session}
    if pod:
        labels[CPU_QOS_LABEL] = CPU_QOS
    if planted is not None:
        labels[PLANTED_LABEL] = planted
    return labels


def _reports_env(podreport_sha256: str, planted: str | None) -> list:
    env = [_value("PODREPORT", gs(podreport_object(podreport_sha256))), _value("PODREPORT_SHA256", podreport_sha256)]
    return env + ([] if planted is None else [_value(PLANTED_ENV, planted)])


def _job(
    kind: str,
    *,
    generate_name: str,
    session: str,
    planted: str | None,
    suspend: bool,
    backoff: int,
    failure_rules: list,
    container: dict,
    scratch: str,
) -> dict:
    """A builds-bet Job of BET-1402's shape around one container."""
    title = {SESSION_TITLE_ANNOTATION: SESSION_TITLE}
    deadline = DEADLINES[kind]
    spec = {
        "backoffLimit": backoff,
        "podReplacementPolicy": "Failed",
        "ttlSecondsAfterFinished": TTL_SECONDS,
        "activeDeadlineSeconds": deadline,
        "podFailurePolicy": {"rules": failure_rules},
        "template": {
            "metadata": {
                "labels": _labels(kind, session, planted, pod=True),
                "annotations": {**title, "size.theorem.dev/source": "placeholder"},
            },
            "spec": {
                "restartPolicy": "Never",
                "automountServiceAccountToken": False,
                "activeDeadlineSeconds": deadline,
                "terminationGracePeriodSeconds": 25,
                "nodeSelector": {"cloud.google.com/compute-class": COMPUTE_CLASSES[kind]},
                "containers": [container],
                "volumes": [{"name": "scratch", "emptyDir": {"sizeLimit": scratch}}],
            },
        },
    }
    if suspend:
        spec["suspend"] = True
    metadata = {
        "generateName": generate_name,
        "namespace": NAMESPACE,
        "labels": _labels(kind, session, planted, pod=False),
        "annotations": title,
    }
    return {"apiVersion": "batch/v1", "kind": "Job", "metadata": metadata, "spec": spec}


def _container(name: str, script: str, env: list, cpu: str, memory: str, ephemeral: str) -> dict:
    resources = {"cpu": cpu, "memory": memory, "ephemeral-storage": ephemeral}
    return {
        "name": name,
        "image": h1.image(),
        "command": ["/bin/bash", "-c"],
        "args": [script],
        "env": env,
        "resources": {"requests": dict(resources), "limits": dict(resources)},
        "volumeMounts": [{"name": "scratch", "mountPath": "/scratch"}],
    }


_COUNT_DISRUPTION = {"action": "Count", "onPodConditions": [{"type": "DisruptionTarget"}]}
#: The exit codes of build.sh's ``main`` that fail the same way on any pod (a sha256 that is not the pinned one, a
#: compile or install error, a smoke check that does not pass; with the test-suite, 36: the eight required targets
#: fail, 37: k3's inventory is not written), and 2 (an input of the Job refused): a new pod would repeat the failure,
#: so the Job fails at once. Not here, so a new pod tries again: 10 (a download failed), 3 (the output folder could not
#: be read), 4 (an upload failed), 6 (the beat loop died) and 143 (TERM). Measured on
#: builds-bet/bet2428-bench-build-cd5d0867a126-lcw62 (2026-12-06): a syntax error of the probe stopped the compile at
#: exit 33, and with BET-1402's rules alone the Job made a new pod to compile it again.
BUILD_DETERMINISTIC_EXITS = [2, 11, 12, 13, 20, 21, 22, 23, 30, 31, 32, 33, 34, 35, 36, 37, 40, 41, 50, 51, 60, 61]
_FAIL_BUILD = {
    "action": "FailJob",
    "onExitCodes": {"containerName": "build", "operator": "In", "values": BUILD_DETERMINISTIC_EXITS},
}
#: A build's container (H1-F.yaml's): CPU, memory and ephemeral storage, and its scratch volume; the workbench's too.
BUILD_RESOURCES = ("16", "64Gi", "64Gi")
BUILD_SCRATCH = "48Gi"


def _build_env(commit: str, *, with_test_suite: bool, source_sha256: str, added_tests: tuple[str, ...] = ()) -> list:
    """The build's variables before the pod reports' (H1-F.yaml's, with ``WITH_TEST_SUITE``, ``IN`` and ``DEST``, and
    with the test-suite ``ADDED_TESTS``, the added targets space-separated, empty for none)."""
    return [
        _value("BASH_ENV", ""),
        _value("HOST", HOST),
        _value("CHECKER", CHECKER),
        _value("COMMIT", commit),
        _value("IMAGE_DIGEST", IMAGE_DIGEST),
        _value("PATCH", "none"),
        _value("INPUTS", inputs_text(commit, source_sha256)),
        {"name": "JOBS", "valueFrom": {"resourceFieldRef": {"resource": "limits.cpu"}}},
        _field("NODE_NAME", "spec.nodeName"),
        _value("WITH_TEST_SUITE", "1" if with_test_suite else "0"),
        _value("IN", gs(BUILD_INPUTS.rstrip("/"))),
        _value("DEST", gs(build_output(commit, with_test_suite))),
        *([_value("ADDED_TESTS", " ".join(added_tests))] if with_test_suite else []),
    ]


def build_manifest(
    commit: str,
    *,
    with_test_suite: bool,
    source_sha256: str,
    podreport_sha256: str,
    session: str,
    planted: str | None,
    suspend: bool,
    added_tests: tuple[str, ...] = (),
) -> dict:
    """The build Job of ``commit`` (H1-F.yaml's shape), before its intent stamp."""
    if added_tests and not with_test_suite:
        raise Refused("added tests are built only by a build with the test-suite")
    env = [
        *_build_env(commit, with_test_suite=with_test_suite, source_sha256=source_sha256, added_tests=added_tests),
        *_reports_env(podreport_sha256, planted),
    ]
    return _job(
        BUILD,
        generate_name=f"{NAME_PREFIX}build-{commit[:12]}-",
        session=session,
        planted=planted,
        suspend=suspend,
        backoff=3,
        failure_rules=[_COUNT_DISRUPTION, _FAIL_BUILD],
        container=_container("build", container_script(BUILD), env, *BUILD_RESOURCES),
        scratch=BUILD_SCRATCH,
    )


def workbench_manifest(commit: str, *, source_sha256: str, podreport_sha256: str, session: str, suspend: bool) -> dict:
    """The workbench Job of ``commit``, before its intent stamp: the build Job's shape without the build's patch,
    test-suite and outputs (``BUILD_ONLY_ENV``), with the workbench's folders (``WB_IN``, ``WB_OUT``), its loop's stop
    and poll (``WB_SECONDS``, ``WB_POLL``), its own name and deadline, no retry, and the disruption rule alone."""
    shared = _build_env(commit, with_test_suite=False, source_sha256=source_sha256)
    env = [
        *(entry for entry in shared if entry["name"] not in BUILD_ONLY_ENV),
        _value("WB_IN", gs(workbench.IN_PREFIX.rstrip("/"))),
        _value("WB_OUT", gs(workbench.OUT_PREFIX.rstrip("/"))),
        _value("WB_SECONDS", str(DEADLINES[WORKBENCH] - WORKBENCH_MARGIN_SECONDS)),
        _value("WB_POLL", str(WORKBENCH_POLL_SECONDS)),
        *_reports_env(podreport_sha256, None),
    ]
    return _job(
        WORKBENCH,
        generate_name=f"{NAME_PREFIX}workbench-{commit[:12]}-",
        session=session,
        planted=None,
        suspend=suspend,
        backoff=0,
        failure_rules=[_COUNT_DISRUPTION],
        container=_container("build", container_script(WORKBENCH), env, *BUILD_RESOURCES),
        scratch=BUILD_SCRATCH,
    )


def guard_manifest(
    commit: str,
    *,
    with_test_suite: bool,
    source_sha256: str,
    tarball_sha256: str,
    podreport_sha256: str,
    session: str,
    planted: str | None,
    suspend: bool,
) -> dict:
    """The guard-axiom read of the build of ``commit`` (guard-F-H1-r2.yaml's shape), before its intent stamp."""
    env = [
        _value("BASH_ENV", ""),
        _value("HOST", HOST),
        _value("CHECKER", CHECKER),
        _value("COMMIT", commit),
        _value("IMAGE_DIGEST", IMAGE_DIGEST),
        _value("SRC_SHA", source_sha256),
        _value("TARBALL_SHA", tarball_sha256),
        _field("NODE_NAME", "spec.nodeName"),
        _field("JOB_NAME", "metadata.labels['job-name']"),
        _value("IN", gs(BUILD_INPUTS.rstrip("/"))),
        _value("BUILD", gs(build_output(commit, with_test_suite))),
        _value("DEST", gs(guard_output(commit, with_test_suite))),
        *_reports_env(podreport_sha256, planted),
    ]
    fail_on_7 = {"action": "FailJob", "onExitCodes": {"containerName": "check", "operator": "In", "values": [7]}}
    return _job(
        GUARD,
        generate_name=f"{NAME_PREFIX}guard-{commit[:12]}-",
        session=session,
        planted=planted,
        suspend=suspend,
        backoff=3,
        failure_rules=[fail_on_7, _COUNT_DISRUPTION],
        container=_container("check", container_script(GUARD), env, "2", "16Gi", "16Gi"),
        scratch="10Gi",
    )


def end_test_manifest(*, podreport_sha256: str, session: str, suspend: bool) -> dict:
    """The Job of test_build_end.sh: kind ``bet2428-bench-build``, a deadline of 900 s, no retry, a small pod."""
    env = [
        _value("BASH_ENV", ""),
        *_reports_env(podreport_sha256, None),
        _value("BET2428_REPORTS_SH", _script("reports.sh")),
    ]
    return _job(
        TEST,
        generate_name=f"{NAME_PREFIX}build-end-test-",
        session=session,
        planted=None,
        suspend=suspend,
        backoff=0,
        failure_rules=[_COUNT_DISRUPTION],
        container=_container("test", container_script(TEST), env, "1", "1Gi", "1Gi"),
        scratch="512Mi",
    )


def check_planted(manifest: Mapping, modes: tuple[str, ...] = PLANTED_MODES) -> str | None:
    """The planted mode of a rendered Job: None, or the one mode that the Job and its pod template carry as the label
    ``PLANTED_LABEL`` and each container as ``PLANTED_ENV`` (a plain value). :class:`Refused`, naming them, for a mode
    without its label, a label without its mode, a value not in ``modes``, or two values at once."""
    template = manifest["spec"]["template"]
    sites: dict[str, object] = {
        f"the Job's label {PLANTED_LABEL}": (manifest["metadata"].get("labels") or {}).get(PLANTED_LABEL),
        f"the pod template's label {PLANTED_LABEL}": (template["metadata"].get("labels") or {}).get(PLANTED_LABEL),
    }
    for container in template["spec"]["containers"]:
        entries = [entry for entry in container.get("env", []) if entry.get("name") == PLANTED_ENV]
        if len(entries) > 1:
            raise Refused(f"container {container['name']!r} gives {PLANTED_ENV} {len(entries)} times")
        if entries and set(entries[0]) != {"name", "value"}:
            raise Refused(f"container {container['name']!r}: {PLANTED_ENV} is not a plain value")
        sites[f"container {container['name']!r}'s {PLANTED_ENV}"] = entries[0]["value"] if entries else None
    given = {site: value for site, value in sites.items() if value is not None}
    if not given:
        return None
    missing = [site for site, value in sites.items() if value is None]
    if missing:
        raise Refused(f"a planted mode without all of its marks: {', '.join(missing)} absent, while {given}")
    values = set(given.values())
    if len(values) != 1:
        raise Refused(f"two planted modes at once: {given}")
    mode = values.pop()
    if mode not in modes:
        raise Refused(f"planted mode {mode!r} is not one of {', '.join(modes)}")
    return mode


def planted_mode(value: str) -> str:
    if value not in PLANTED_MODES:
        raise Refused(f"--planted {value!r} is not one of {', '.join(PLANTED_MODES)}")
    return value


def _read(bucket: ledger.Bucket, name: str) -> bytes | None:
    try:
        return bucket.read(name)
    except ledger.BucketError as error:
        raise Refused(f"the read of {gs(name)} failed: {error}") from None


def built_tarball_sha256(bucket: ledger.Bucket, commit: str, with_test_suite: bool) -> str:
    """The sha256 of the build's ``metarocq.tar.gz``, from its ``metarocq.tar.gz.sha256``, once its ``build.json``
    (the last object a build writes) names ``commit``. :class:`Refused`, naming the object, for an absent, unreadable
    or other-form object."""
    folder = build_output(commit, with_test_suite)
    raw = _read(bucket, f"{folder}/build.json")
    if raw is None:
        raise Refused(f"{gs(folder)}/build.json is absent: that build is not done")
    try:
        record = json.loads(raw)
    except ValueError as error:
        raise Refused(f"{gs(folder)}/build.json is not JSON: {error}") from None
    shape = isinstance(record, dict) and record.get("format") == 1 and record.get("tarball") == "metarocq.tar.gz"
    if not shape or record.get("commit") != commit:
        raise Refused(f"{gs(folder)}/build.json is not the build.json (format 1, tarball metarocq.tar.gz) of {commit}")
    raw = _read(bucket, f"{folder}/metarocq.tar.gz.sha256")
    if raw is None:
        raise Refused(f"{gs(folder)}/metarocq.tar.gz.sha256 is absent")
    match = _TARBALL_SHA_FILE.fullmatch(raw.decode("utf-8", "replace"))
    if match is None:
        raise Refused(f"{gs(folder)}/metarocq.tar.gz.sha256 is not one line '<sha256>  metarocq.tar.gz'")
    return match.group(1)


def stage(bucket: ledger.Bucket, objects: list[tuple[str, bytes]], say: Callable[[str], None]) -> None:
    """Write each object create-only, in order; one there with the same bytes passes, one with other bytes stops."""
    for name, data in objects:
        sha = hashlib.sha256(data).hexdigest()
        try:
            result = bucket.create(name, data)
        except ledger.BucketError as error:
            raise Refused(f"the write of {gs(name)} failed: {error}") from None
        if result == "other":
            raise Refused(f"{gs(name)} holds other bytes than these (sha256 {sha}); it is never replaced")
        if result not in ("created", "same"):
            raise Refused(f"the write of {gs(name)} answered {result!r}")
        say(f"staged {gs(name)}: sha256 {sha} ({'written' if result == 'created' else 'there already, same bytes'})")


def write_out(path: Path, data: bytes) -> None:
    """Create ``path`` with ``data``: a manifest is never written over another (note 2: never created twice)."""
    try:
        fd = os.open(path, os.O_WRONLY | os.O_CREAT | os.O_EXCL, 0o644)
    except FileExistsError:
        raise Refused(f"--out {path} exists: a rendered manifest is never written twice") from None
    except OSError as error:
        raise Refused(f"--out {path} cannot be created: {error}") from None
    try:
        with os.fdopen(fd, "wb") as handle:
            handle.write(data)
    except OSError as error:
        path.unlink(missing_ok=True)
        raise Refused(f"--out {path} was not written: {error}") from None


def _parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(prog="render_build.py", description=__doc__.split("\n\n")[0], allow_abbrev=False)
    which = parser.add_mutually_exclusive_group()
    which.add_argument("--guard", action="store_true", help="the guard.sh read of the build of --commit")
    which.add_argument("--test-build-end", action="store_true", help="the Job of test_build_end.sh (no commit)")
    which.add_argument("--workbench", action="store_true",
                       help="the workbench: --commit built once, then the requests of bench/workbench.py compiled")
    parser.add_argument("--commit", help="the commit to build (40 hex), or whose build the guard reads")
    parser.add_argument("--with-test-suite", action="store_true", help="the build with the test-suite (its own folder)")
    parser.add_argument("--added-test", action="append", default=[], metavar="TARGET",
                        help="with --with-test-suite: a .vo target of test-suite/ that the change adds, built on its own "
                             "after the keep-going suite (k3); once for each")
    parser.add_argument("--reports", choices=sorted(REPORTS), required=True, help="the pods' report folder")
    parser.add_argument("--session", required=True, help="the omp session id that makes the Job (the label's value)")
    parser.add_argument("--planted", help=f"a planted mode, with its label: one of {', '.join(PLANTED_MODES)}")
    parser.add_argument("--stage", action="store_true", help="write the Job's inputs to the bucket first, create-only")
    parser.add_argument("--out", type=Path, required=True, help="the manifest to write, JSON (never over a file)")
    return parser


def main(
    argv: list[str] | None = None,
    *,
    bucket: ledger.Bucket | None = None,
    repo: Path = REPO,
    new_intent: Callable[[], str] = ledger.new_intent_id,
    out=None,
) -> int:
    args = _parser().parse_args(argv)
    out = out or sys.stdout

    def say(line: str) -> None:
        print(line, file=out, flush=True)

    try:
        kind = GUARD if args.guard else TEST if args.test_build_end else WORKBENCH if args.workbench else BUILD
        folder = REPORTS[args.reports]
        if not _SESSION.fullmatch(args.session):
            raise Refused(f"--session {args.session!r} is not an omp session id")
        planted = None if args.planted is None else planted_mode(args.planted)
        suspend = folder != ledger.PRE_DRIVERS
        try:
            podreport_bytes = (BENCH / "podreport.py").read_bytes()
        except OSError as error:
            raise Refused(f"{BENCH / 'podreport.py'} cannot be read: {error}") from None
        podreport_sha256 = hashlib.sha256(podreport_bytes).hexdigest()
        objects = [(podreport_object(podreport_sha256), podreport_bytes)]
        if kind == TEST:
            given = [flag for flag, on in (("--commit", args.commit), ("--with-test-suite", args.with_test_suite),
                                           ("--planted", args.planted), ("--added-test", args.added_test)) if on]
            if given:
                raise Refused(f"--test-build-end takes no {', '.join(given)}: it builds nothing and reads back its end.json")
            manifest = end_test_manifest(podreport_sha256=podreport_sha256, session=args.session, suspend=suspend)
            line = "the TERM test of the pod reports"
        else:
            if kind == WORKBENCH:
                given = [flag for flag, on in (("--with-test-suite", args.with_test_suite),
                                               ("--planted", args.planted is not None),
                                               ("--added-test", args.added_test)) if on]
                if given:
                    raise Refused(f"--workbench takes no {', '.join(given)}: it builds --commit once with make all, "
                                  "then compiles the requests it is sent")
            if kind == GUARD and args.added_test:
                raise Refused("--guard takes no --added-test: it reads the build's tarball, and the build ran the tests")
            if args.added_test and not args.with_test_suite:
                raise Refused("--added-test needs --with-test-suite: only k3's build runs the added tests")
            why = k3.helper().targets_refusal(args.added_test)
            if why is not None:
                raise Refused(f"--added-test {why}")
            if args.commit is None or not _COMMIT.fullmatch(args.commit):
                raise Refused(f"--commit {args.commit!r} is not 40 lower-case hex")
            source = git_archive(args.commit, repo)
            source_sha256 = hashlib.sha256(source).hexdigest()
            objects.insert(0, (source_tarball(args.commit), source))
            common = dict(with_test_suite=args.with_test_suite, source_sha256=source_sha256,
                          podreport_sha256=podreport_sha256, session=args.session, planted=planted, suspend=suspend)
            if kind == BUILD:
                manifest = build_manifest(args.commit, added_tests=tuple(args.added_test), **common)
                line = f"outputs {gs(build_output(args.commit, args.with_test_suite))}/"
                if args.with_test_suite:
                    line += f", ADDED_TESTS {' '.join(args.added_test) or '(none)'}"
            elif kind == WORKBENCH:
                manifest = workbench_manifest(args.commit, source_sha256=source_sha256,
                                              podreport_sha256=podreport_sha256, session=args.session, suspend=suspend)
            else:
                bucket = bucket or ledger.GcloudBucket()
                tarball_sha256 = built_tarball_sha256(bucket, args.commit, args.with_test_suite)
                manifest = guard_manifest(args.commit, tarball_sha256=tarball_sha256, **common)
                line = (f"reads {gs(build_output(args.commit, args.with_test_suite))}/ (metarocq.tar.gz sha256 "
                        f"{tarball_sha256}), outputs {gs(guard_output(args.commit, args.with_test_suite))}/")
        intent = new_intent()
        if kind == WORKBENCH:
            line = (f"reads requests {gs(workbench.request_folder(intent))}<n>.tar.gz and {workbench.STOP}, "
                    f"writes {gs(workbench.output_folder(intent))}")
        manifest = ledger.stamp_intent(manifest, intent, folder)
        if check_planted(manifest) != planted:
            raise Refused(f"the rendered Job's planted mode is not --planted {planted!r}")
        data = podreport.dumps(manifest)
        if args.stage:
            stage(bucket or ledger.GcloudBucket(), objects, say)
        write_out(args.out, data)
    except (Refused, ledger.Refused, bet1402.Refused, h1.Refused, k3.Refused) as refusal:
        say(f"refused: {refusal}")
        return 1
    deadline = manifest["spec"]["activeDeadlineSeconds"]
    say(f"{KINDS[kind]} Job ({kind}), intent {intent}, generateName {manifest['metadata']['generateName']}, "
        f"namespace {NAMESPACE}, activeDeadlineSeconds {deadline}, reports {ledger.ROOT}{folder}"
        + (f", planted {planted}" if planted else "") + (", suspended" if suspend else ""))
    say(line)
    say("inputs: " + "; ".join(f"{gs(name)} sha256 {hashlib.sha256(data_).hexdigest()}" for name, data_ in objects)
        + ("" if args.stage else " (not staged here: --stage writes them, create-only)"))
    out_path = args.out.resolve()
    say(f"wrote {out_path} ({len(data)} bytes): sha256 {hashlib.sha256(data).hexdigest()}")
    if folder == ledger.PRE_DRIVERS:
        ledger_py = Path(ledger.__file__).resolve()
        say(f"submit: python3 {ledger_py} create --manifest {out_path} --namespace {NAMESPACE} --deadline-seconds {deadline}")
    else:
        say("submit: not through ledger.py create, which takes pre-drivers manifests only: after the cutover the "
            "drivers' budget gates this Job, created suspended, and it is registered from its create read-back "
            "(plan.md v20, 5.11, The cutover, step 4)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
