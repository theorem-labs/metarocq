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
the container's script is ``reports.sh`` followed by ``build.sh``, ``guard.sh`` or ``workbench.sh`` (the guard's and
workbench's marker line becomes build.sh's one GCS client, through ``host_ops.compose_gcs``); the test's is that block followed by
``test_build_end.sh``, with ``reports.sh`` in ``BET2428_REPORTS_SH``. ``--with-test-suite`` makes the build k3's build of
one tree (Verification document v4, k3; ``build.sh``'s ``k3_build``), with ``ADDED_TESTS``: the ``--added-test``
targets, each refused unless ``k3_inventory.targets_refusal`` passes it (the host imports that ordinary module).
P2's ``--p2-capture`` builds the eight required targets, compares D's pre-observer extraction with C's
``--clean-ref-archive`` and ``--clean-ref-sha256``, and runs portfolio captures and their Python checks.
``--changed-files`` lists relative source paths from BASE..C; its bytes are digest-staged and verified in H1.
P2 uses ``<commit>-p2-capture/`` and never downloads P1's historical baseline or patch.

The manifest is stamped with a fresh intent id (``ledger.new_intent_id``, ``ledger.stamp_intent``: the intent label,
``BET2428_INTENT`` and ``BET2428_JOB_NAME`` from the downward API, ``BET2428_REPORTS``) and written as JSON to
``--out``, create-only. ``--stage`` first writes the Job's inputs to the bucket, create-only (an object there with
other bytes is refused): the commit's ``git archive`` tarball under ``in/bet/bet2428/build-inputs/`` and
``podreport.py`` and the Job's helper modules under ``in/bet/bet2428/bench/<sha256>/``. Jobs verify their digests before execution. The command prints the manifest's sha256 and the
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
import tomllib
from collections.abc import Callable, Mapping
from pathlib import Path, PurePosixPath

HERE = Path(__file__).resolve().parent
BENCH = HERE.parent
if __name__ == "__main__":  # run as a script: ledger.py and podreport.py are in bench/, the parent of this directory
    sys.path.insert(1, str(BENCH))

import bet1402  # noqa: E402
import extraction_compare  # noqa: E402
import gt_checkpoint  # noqa: E402
import h1  # noqa: E402
import host_ops  # noqa: E402
import k3_inventory  # noqa: E402
import ledger  # noqa: E402
import podreport  # noqa: E402
import private_fixtures  # noqa: E402
import publication  # noqa: E402
import workbench  # noqa: E402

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
#: BET-1402's other build inputs (H1-F.yaml's INPUTS), staged under BUILD_INPUTS with the same bytes.
FIXED_INPUTS = (
    ("20700251021076519b4afc5f53725ab15b2ad169c40801562cf1eb1f610b83af", "ext-lib-dd32f1c56f41d699ed2ffd4193a876c87fc44926.tar.gz"),
    ("636f43e9d48bb9792380f3781e1accf6e744b2679a2c55546571718e08d7e077", "equations-80195d4db7de6544dddde9d03f583b42497cc846.tar.gz"),
    ("81fc1bef6e1684d42388dc1f473bbc4d312d252e42e805cbe361ba6341d69b83", "build_record.py"),
)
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
#: The build's variables that the workbench has not: it applies no patch, builds no test-suite and writes no build
#: outputs.
BUILD_ONLY_ENV = ("PATCH", "WITH_TEST_SUITE", "DEST")
#: ``--reports``: the report folders of ``ledger.FOLDERS`` by their last segment.
REPORTS = {folder.rstrip("/").rsplit("/", 1)[-1]: folder for folder in ledger.FOLDERS}
_COMMIT = re.compile(r"[0-9a-f]{40}")
_SESSION = re.compile(r"[0-9a-f]{8}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{12}")
#: ``metarocq.tar.gz.sha256`` of a build: ``sha256sum metarocq.tar.gz`` run in its directory (build.sh, phase pack).
_TARBALL_SHA_FILE = re.compile(r"([0-9a-f]{64})  metarocq\.tar\.gz\n")
GT_CHECKPOINT_NAME = f"grading-tools-{bet1402.COMMIT}-checkpoint.tar"


class Refused(Exception):
    """The render is refused: the message names the input and the cause."""


def inputs_text(commit: str, source_sha256: str) -> str:
    """build.sh's ``INPUTS``: ``<sha256> <name>`` of each object it downloads from ``BUILD_INPUTS``, one a line."""
    rows = ((source_sha256, host_ops.source_tarball(commit).rsplit("/", 1)[-1]), *FIXED_INPUTS)
    return "".join(f"{sha} {name}\n" for sha, name in rows)

def historical_patch(repo: Path) -> tuple[str, bytes]:
    """Read the exact historical Git blob without caller Git configuration or worktree conversion."""
    env = {key: value for key, value in os.environ.items() if not key.startswith("GIT_")}
    env.update(GIT_CONFIG_NOSYSTEM="1", GIT_CONFIG_GLOBAL=os.devnull)
    revision = extraction_compare.BASE_COMMIT + ":safechecker-plugin/probe_patch.py"
    try:
        done = subprocess.run(["git", "-C", str(repo), "show", revision], env=env,
                              capture_output=True, stdin=subprocess.DEVNULL, timeout=host_ops.GIT_SECONDS)
    except (OSError, subprocess.TimeoutExpired) as error:
        raise Refused(f"historical probe table {revision}: {error}") from error
    if done.returncode != 0:
        raise Refused(f"historical probe table {revision}: git show exited {done.returncode}: "
                      + done.stderr.decode("utf-8", "replace").strip())
    actual = hashlib.sha256(done.stdout).hexdigest()
    if actual != extraction_compare.PATCH_SHA256:
        raise Refused(f"historical probe table: sha256 {actual}, expected {extraction_compare.PATCH_SHA256}")
    return host_ops.helper_object(actual, extraction_compare.PATCH_NAME), done.stdout


def checkpoint_paths(source: Path | None = None) -> tuple[str, ...]:
    """Loader import directories plus runtime resources owned by pinned wheel force-include metadata."""
    source = bet1402.checkout() if source is None else source
    projects = tuple(str(PurePosixPath(path).parent / "pyproject.toml")
                     for path in bet1402.SOURCE_DIRS if path.endswith("/src"))
    paths = list(bet1402.SOURCE_DIRS)
    declarations = gt_checkpoint.read_files(source, bet1402.COMMIT, projects) if projects else {}
    for project, data in declarations.items():
        try:
            table = tomllib.loads(data.decode("utf-8"))
        except (UnicodeError, tomllib.TOMLDecodeError) as error:
            raise Refused(f"checkpoint metadata {project}: {error}") from error
        for key in ("tool", "hatch", "build", "targets", "wheel", "force-include"):
            if not isinstance(table, dict):
                raise Refused(f"checkpoint metadata {project}: wheel force-include is not a table")
            table = table.get(key, {})
        if not isinstance(table, dict):
            raise Refused(f"checkpoint metadata {project}: wheel force-include is not a table")
        for resource in table:
            relative = PurePosixPath(resource)
            if relative.is_absolute() or ".." in relative.parts:
                raise Refused(f"checkpoint metadata {project}: resource {resource!r} leaves the package")
            paths.append(str(PurePosixPath(project).parent / relative))
    return tuple(dict.fromkeys(paths))


def checkpoint_input() -> tuple[str, bytes]:
    """The pinned commit's trees, import sources and declared runtime resources, without source configuration."""
    try:
        source = bet1402.checkout()
        data = gt_checkpoint.create(source, bet1402.COMMIT, checkpoint_paths(source))
    except OSError as error:
        raise Refused(f"grading-tools checkpoint: {error}") from error
    return host_ops.helper_object(hashlib.sha256(data).hexdigest(), GT_CHECKPOINT_NAME), data


def p2_reference(archive: str | None, sha256: str | None) -> tuple[str, str]:
    """Validate C's results archive and normalize its exact SHA-256."""
    if archive is None:
        raise Refused("--p2-capture requires --clean-ref-archive")
    if (re.fullmatch(r"gs://theorem-build-io/results/BET-2428/(?:[A-Za-z0-9_.-]+/)+extracted-src\.tar\.gz",
                     archive) is None
            or any(part in (".", "..") for part in archive.split("/"))):
        raise Refused("--clean-ref-archive must name extracted-src.tar.gz below gs://theorem-build-io/results/BET-2428/")
    if sha256 is None:
        raise Refused("--p2-capture requires --clean-ref-sha256")
    if re.fullmatch(r"[0-9a-fA-F]{64}", sha256) is None:
        raise Refused("--clean-ref-sha256 must be exactly 64 hex digits")
    return archive, sha256.lower()


def changed_files_input(path: Path | None) -> tuple[str, bytes]:
    """Stage the original UTF-8 path list, refusing paths the exact comparator cannot use."""
    if path is None:
        raise Refused("--p2-capture requires --changed-files")
    try:
        data = path.read_bytes()
        paths = data.decode("utf-8").splitlines()
        if not paths or any(line != line.strip() for line in paths):
            raise Refused("expected one relative repository path per line")
        extraction_compare.derive_p2_files(paths, ())
    except (OSError, UnicodeError, extraction_compare.Refused, Refused) as error:
        raise Refused(f"--changed-files {path}: {error}") from error
    return host_ops.helper_object(hashlib.sha256(data).hexdigest(), "changed-files.txt"), data


def _script(name: str) -> str:
    try:
        return (HERE / name).read_text(encoding="utf-8")
    except (OSError, UnicodeDecodeError) as error:
        raise Refused(f"{HERE / name} cannot be read: {error}") from None


def container_script(kind: str) -> str:
    """The reports wrapper and script, composing the one GCS client into guard/workbench scripts."""
    build = _script("build.sh")
    if kind == TEST:
        return host_ops.gcs_block(build) + "\n" + _script("test_build_end.sh")
    name = "workbench.sh" if kind == WORKBENCH else "guard.sh" if kind == GUARD else "build.sh"
    script = build if kind == BUILD else host_ops.compose_gcs(_script(name), build, name)
    return _script("reports.sh") + "\n" + script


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
    env = [_value("PODREPORT", host_ops.gs(host_ops.podreport_object(podreport_sha256))), _value("PODREPORT_SHA256", podreport_sha256)]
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
        "ttlSecondsAfterFinished": host_ops.TTL_SECONDS,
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
        "namespace": host_ops.BUILD_NAMESPACE,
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
BUILD_DETERMINISTIC_EXITS = [2, 11, 12, 13, 20, 21, 22, 23, 30, 31, 32, 33, 34, 35, 36, 37, 38, 40, 41, 50, 51, 60, 61]
_FAIL_BUILD = {
    "action": "FailJob",
    "onExitCodes": {"containerName": "build", "operator": "In", "values": BUILD_DETERMINISTIC_EXITS},
}
#: A build's container (H1-F.yaml's): CPU, memory and ephemeral storage, and its scratch volume; the workbench's too.
BUILD_RESOURCES = ("16", "64Gi", "64Gi")
BUILD_SCRATCH = "48Gi"


def _build_env(commit: str, *, with_test_suite: bool, schedule_capture: bool, source_sha256: str,
               added_tests: tuple[str, ...] = (), p2_capture: bool = False) -> list:
    """The build's variables, including separate P1/P2 destinations and shared capture fixture pins."""
    fixtures = private_fixtures.read_lock(BENCH / "private_fixtures.lock") if schedule_capture or p2_capture else None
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
        _value("IN", host_ops.gs(host_ops.BUILD_INPUTS.rstrip("/"))),
        _value("DEST", host_ops.gs(host_ops.build_output(commit, with_test_suite,
                                                       schedule_capture=schedule_capture, p2_capture=p2_capture))),
        *([_value("ADDED_TESTS", " ".join(added_tests))] if with_test_suite else []),
        *([
            _value("SCHEDULE_CAPTURE", "1"),
            _value("BASE_ARCHIVE", extraction_compare.ARCHIVE_URI),
            _value("BASE_ARCHIVE_SHA256", extraction_compare.ARCHIVE_SHA256),
            _value("BASE_ARCHIVE_NAME", extraction_compare.ARCHIVE_NAME),
            _value("BASE_PATCH", host_ops.gs(host_ops.helper_object(
                extraction_compare.PATCH_SHA256, extraction_compare.PATCH_NAME))),
            _value("BASE_PATCH_SHA256", extraction_compare.PATCH_SHA256),
            _value("BASE_PATCH_NAME", extraction_compare.PATCH_NAME),
        ] if schedule_capture else []),
        *([
            _value("PRIVATE_FIXTURES_ARCHIVE", host_ops.gs(fixtures.object)),
            _value("PRIVATE_FIXTURES_SHA256", fixtures.sha256),
            _value("PRIVATE_FIXTURES_NAME", f"private-fixtures-{fixtures.sha256}.tar.gz"),
            _value("PRIVATE_FIXTURES_LOCK_SHA256", hashlib.sha256(host_ops.helper_bytes("private_fixtures.lock")).hexdigest()),
        ] if schedule_capture or p2_capture else []),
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
    schedule_capture: bool = False,
    gt_checkpoint_sha256: str | None = None,
    p2_capture: bool = False,
    clean_ref_archive: str | None = None,
    clean_ref_sha256: str | None = None,
    changed_files_sha256: str | None = None,
) -> dict:
    """The build Job of ``commit`` (H1-F.yaml's shape), before its intent stamp."""
    if added_tests and not with_test_suite:
        raise Refused("added tests are built only by a build with the test-suite")
    if p2_capture:
        if schedule_capture or planted is not None:
            raise Refused("P2 capture takes no schedule capture or planted mode")
        clean_ref_archive, clean_ref_sha256 = p2_reference(clean_ref_archive, clean_ref_sha256)
        if changed_files_sha256 is None or re.fullmatch(r"[0-9a-f]{64}", changed_files_sha256) is None:
            raise Refused("P2 capture requires the staged changed-files SHA-256")
    elif any(value is not None for value in (clean_ref_archive, clean_ref_sha256, changed_files_sha256)):
        raise Refused("clean reference and changed-files inputs require P2 capture")
    if schedule_capture and planted is not None:
        raise Refused("schedule capture takes no planted mode")
    if schedule_capture and (gt_checkpoint_sha256 is None or not re.fullmatch(r"[0-9a-f]{64}", gt_checkpoint_sha256)):
        raise Refused("schedule capture requires the staged grading-tools checkpoint SHA-256")
    if p2_capture and (gt_checkpoint_sha256 is None or not re.fullmatch(r"[0-9a-f]{64}", gt_checkpoint_sha256)):
        raise Refused("P2 capture requires the staged grading-tools checkpoint SHA-256")
    env = [
        *_build_env(commit, with_test_suite=with_test_suite, schedule_capture=schedule_capture,
                    source_sha256=source_sha256, added_tests=added_tests, p2_capture=p2_capture),
        *_reports_env(podreport_sha256, planted),
        *host_ops.helper_env("publication.py", "PUBLICATION"),
        *(host_ops.helper_env("k3_inventory.py", "K3_INVENTORY") if with_test_suite else []),
        *(host_ops.helper_env("extraction_compare.py", "EXTRACTION_COMPARE") if schedule_capture or p2_capture else []),
        *(host_ops.helper_env("gt_checkpoint.py", "GT_CHECKPOINT_HELPER") if schedule_capture or p2_capture else []),
        *([
            _value("GT_CHECKPOINT", host_ops.gs(host_ops.helper_object(gt_checkpoint_sha256, GT_CHECKPOINT_NAME))),
            _value("GT_CHECKPOINT_SHA256", gt_checkpoint_sha256),
            _value("GT_CHECKPOINT_COMMIT", bet1402.COMMIT),
        ] if schedule_capture or p2_capture else []),
        *([
            _value("P2_CAPTURE", "1"),
            _value("BET2428_TIMEOUT_DEADLINE_SECONDS", str(DEADLINES[BUILD])),
            _value("CLEAN_REF_ARCHIVE", clean_ref_archive),
            _value("CLEAN_REF_SHA256", clean_ref_sha256),
            _value("CHANGED_FILES", host_ops.gs(host_ops.helper_object(changed_files_sha256, "changed-files.txt"))),
            _value("CHANGED_FILES_SHA256", changed_files_sha256),
        ] if p2_capture else []),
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
    shared = _build_env(commit, with_test_suite=False, schedule_capture=False, source_sha256=source_sha256)
    env = [
        *(entry for entry in shared if entry["name"] not in BUILD_ONLY_ENV),
        _value("WB_IN", host_ops.gs(workbench.IN_PREFIX.rstrip("/"))),
        _value("WB_OUT", host_ops.gs(workbench.OUT_PREFIX.rstrip("/"))),
        _value("WB_SECONDS", str(DEADLINES[WORKBENCH] - WORKBENCH_MARGIN_SECONDS)),
        _value("WB_POLL", str(WORKBENCH_POLL_SECONDS)),
        *_reports_env(podreport_sha256, None),
        *host_ops.helper_env("workbench_sync.py", "WORKBENCH_SYNC"),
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
    build_prefix: str,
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
        _value("IN", host_ops.gs(host_ops.BUILD_INPUTS.rstrip("/"))),
        _value("BUILD", host_ops.gs(build_prefix)),
        _value("DEST", host_ops.gs(host_ops.guard_output(commit, with_test_suite))),
        *_reports_env(podreport_sha256, planted),
        *host_ops.helper_env("publication.py", "PUBLICATION"),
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
        raise Refused(f"the read of {host_ops.gs(name)} failed: {error}") from None


def built_tarball(bucket: ledger.Bucket, commit: str, with_test_suite: bool) -> tuple[str, str]:
    """Resolve one complete build and read its unchanged build.json and tarball digest."""
    prefix = host_ops.build_output(commit, with_test_suite)
    folder = host_ops.resolve_output(bucket, prefix, "build.json", commit=commit)
    if folder is None:
        raise Refused(f"{host_ops.gs(prefix)}/build.json is absent: that build is not done")
    raw = _read(bucket, f"{folder}/build.json")
    try:
        record = json.loads(raw)
    except ValueError as error:
        raise Refused(f"{host_ops.gs(folder)}/build.json is not JSON: {error}") from None
    shape = isinstance(record, dict) and record.get("format") == 1 and record.get("tarball") == "metarocq.tar.gz"
    if not shape or record.get("commit") != commit:
        raise Refused(f"{host_ops.gs(folder)}/build.json is not the build.json (format 1, tarball metarocq.tar.gz) of {commit}")
    raw = _read(bucket, f"{folder}/metarocq.tar.gz.sha256")
    if raw is None:
        raise Refused(f"{host_ops.gs(folder)}/metarocq.tar.gz.sha256 is absent")
    match = _TARBALL_SHA_FILE.fullmatch(raw.decode("utf-8", "replace"))
    if match is None:
        raise Refused(f"{host_ops.gs(folder)}/metarocq.tar.gz.sha256 is not one line '<sha256>  metarocq.tar.gz'")
    return folder, match.group(1)


def _parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(prog="render_build.py", description=__doc__.split("\n\n")[0], allow_abbrev=False)
    which = parser.add_mutually_exclusive_group()
    which.add_argument("--guard", action="store_true", help="the guard.sh read of the build of --commit")
    which.add_argument("--test-build-end", action="store_true", help="the Job of test_build_end.sh (no commit)")
    which.add_argument("--workbench", action="store_true",
                       help="the workbench: --commit built once, then the requests of bench/workbench.py compiled")
    parser.add_argument("--commit", help="the commit to build (40 hex), or whose build the guard reads")
    parser.add_argument("--with-test-suite", action="store_true", help="the build with the test-suite (its own folder)")
    parser.add_argument("--schedule-capture", action="store_true",
                        help="probe build only: run the real extracted schedule harness after installing the plugin")
    parser.add_argument("--p2-capture", action="store_true",
                        help="direct-portfolio capture with exact clean C-versus-D extraction comparison")
    parser.add_argument("--clean-ref-archive", metavar="GS_URI", help="with --p2-capture: C's extracted-src.tar.gz")
    parser.add_argument("--clean-ref-sha256", metavar="HEX64", help="with --p2-capture: C's archive SHA-256")
    parser.add_argument("--changed-files", type=Path, metavar="PATH",
                        help="with --p2-capture: local UTF-8 relative changed paths BASE..C, one per line")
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
    repo: Path = host_ops.REPO,
    new_intent: Callable[[], str] = ledger.new_intent_id,
    out=None,
) -> int:
    args = _parser().parse_args(argv)
    out = out or sys.stdout

    def say(line: str) -> None:
        print(line, file=out, flush=True)

    try:
        kind = GUARD if args.guard else TEST if args.test_build_end else WORKBENCH if args.workbench else BUILD
        if args.p2_capture and (kind != BUILD or args.schedule_capture or args.planted is not None):
            raise Refused("--p2-capture requires a build without --schedule-capture, --guard, --test-build-end, "
                          "--workbench or --planted")
        changed_input = None
        if args.p2_capture:
            args.clean_ref_archive, args.clean_ref_sha256 = p2_reference(args.clean_ref_archive, args.clean_ref_sha256)
            changed_input = changed_files_input(args.changed_files)
        else:
            given = [flag for flag, value in (("--clean-ref-archive", args.clean_ref_archive),
                                              ("--clean-ref-sha256", args.clean_ref_sha256),
                                              ("--changed-files", args.changed_files)) if value is not None]
            if given:
                raise Refused(f"{', '.join(given)} requires --p2-capture")
        if args.schedule_capture and (kind != BUILD or args.planted is not None):
            raise Refused("--schedule-capture requires a build without --guard, --test-build-end, --workbench or --planted")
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
        objects = [(host_ops.podreport_object(podreport_sha256), podreport_bytes)]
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
            why = k3_inventory.targets_refusal(args.added_test)
            if why is not None:
                raise Refused(f"--added-test {why}")
            if args.commit is None or not _COMMIT.fullmatch(args.commit):
                raise Refused(f"--commit {args.commit!r} is not 40 lower-case hex")
            source = host_ops.git_archive(args.commit, repo)
            source_sha256 = hashlib.sha256(source).hexdigest()
            objects.insert(0, (host_ops.source_tarball(args.commit), source))
            common = dict(with_test_suite=args.with_test_suite, source_sha256=source_sha256,
                          podreport_sha256=podreport_sha256, session=args.session, planted=planted, suspend=suspend)
            if kind in (BUILD, GUARD):
                objects.append(host_ops.helper_input("publication.py"))
            if kind == BUILD and args.with_test_suite:
                objects.append(host_ops.helper_input("k3_inventory.py"))
            checkpoint_sha256 = None
            if kind == BUILD and (args.schedule_capture or args.p2_capture):
                objects.append(host_ops.helper_input("extraction_compare.py"))
                if args.schedule_capture:
                    objects.append(historical_patch(repo))
                objects.append(host_ops.helper_input("gt_checkpoint.py"))
                checkpoint = checkpoint_input()
                objects.append(checkpoint)
                checkpoint_sha256 = hashlib.sha256(checkpoint[1]).hexdigest()
                if changed_input is not None:
                    objects.append(changed_input)
            if kind == WORKBENCH:
                objects.append(host_ops.helper_input("workbench_sync.py"))
            if kind == BUILD:
                manifest = build_manifest(args.commit, added_tests=tuple(args.added_test),
                                          schedule_capture=args.schedule_capture,
                                          p2_capture=args.p2_capture, clean_ref_archive=args.clean_ref_archive,
                                          clean_ref_sha256=args.clean_ref_sha256,
                                          changed_files_sha256=(hashlib.sha256(changed_input[1]).hexdigest()
                                                                if changed_input is not None else None),
                                          gt_checkpoint_sha256=checkpoint_sha256, **common)
                destination = host_ops.build_output(args.commit, args.with_test_suite,
                                                    schedule_capture=args.schedule_capture, p2_capture=args.p2_capture)
                line = f"outputs {host_ops.gs(destination)}/"
                if args.with_test_suite:
                    line += f", ADDED_TESTS {' '.join(args.added_test) or '(none)'}"
            elif kind == WORKBENCH:
                manifest = workbench_manifest(args.commit, source_sha256=source_sha256,
                                              podreport_sha256=podreport_sha256, session=args.session, suspend=suspend)
            else:
                bucket = bucket or ledger.GcloudBucket()
                build_prefix, tarball_sha256 = built_tarball(bucket, args.commit, args.with_test_suite)
                manifest = guard_manifest(args.commit, build_prefix=build_prefix, tarball_sha256=tarball_sha256, **common)
                line = (f"reads {host_ops.gs(build_prefix)}/ (metarocq.tar.gz sha256 "
                        f"{tarball_sha256}), outputs {host_ops.gs(host_ops.guard_output(args.commit, args.with_test_suite))}/")
        intent = new_intent()
        if kind == WORKBENCH:
            line = (f"reads requests {host_ops.gs(workbench.request_folder(intent))}<n>.tar.gz and {workbench.STOP}, "
                    f"writes {host_ops.gs(workbench.output_folder(intent))}")
        manifest = ledger.stamp_intent(manifest, intent, folder)
        if check_planted(manifest) != planted:
            raise Refused(f"the rendered Job's planted mode is not --planted {planted!r}")
        data = podreport.dumps(manifest)
        if args.stage:
            host_ops.stage(bucket or ledger.GcloudBucket(), objects, say)
        host_ops.write_out(args.out, data)
    except (Refused, host_ops.Refused, publication.Refused, private_fixtures.Refused, gt_checkpoint.Refused,
            ledger.Refused, bet1402.Refused, h1.Refused) as refusal:
        say(f"refused: {refusal}")
        return 1
    deadline = manifest["spec"]["activeDeadlineSeconds"]
    say(f"{KINDS[kind]} Job ({kind}), intent {intent}, generateName {manifest['metadata']['generateName']}, "
        f"namespace {host_ops.BUILD_NAMESPACE}, activeDeadlineSeconds {deadline}, reports {ledger.ROOT}{folder}"
        + (f", planted {planted}" if planted else "") + (", suspended" if suspend else ""))
    say(line)
    say("inputs: " + "; ".join(f"{host_ops.gs(name)} sha256 {hashlib.sha256(data_).hexdigest()}" for name, data_ in objects)
        + ("" if args.stage else " (not staged here: --stage writes them, create-only)"))
    if args.schedule_capture:
        say(f"baseline input: {extraction_compare.ARCHIVE_URI} sha256 {extraction_compare.ARCHIVE_SHA256} "
            f"(downloaded directly in H1 as {extraction_compare.ARCHIVE_NAME})")
    if args.p2_capture:
        say(f"clean reference input: {args.clean_ref_archive} sha256 {args.clean_ref_sha256} "
            "(downloaded directly in H1 as c-extracted-src.tar.gz)")
    out_path = args.out.resolve()
    say(f"wrote {out_path} ({len(data)} bytes): sha256 {hashlib.sha256(data).hexdigest()}")
    if folder == ledger.PRE_DRIVERS:
        ledger_py = Path(ledger.__file__).resolve()
        say(f"submit: python3 {ledger_py} create --manifest {out_path} --namespace {host_ops.BUILD_NAMESPACE} --deadline-seconds {deadline}")
    else:
        say("submit: not through ledger.py create, which takes pre-drivers manifests only: after the cutover the "
            "drivers' budget gates this Job, created suspended, and it is registered from its create read-back "
            "(plan.md v20, 5.11, The cutover, step 4)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
