#!/usr/bin/env python3
"""Render one BET-2428 check Job for namespace grade (plan.md v20, T3, 5.12, C3), and never submit it.

The Job runs one or more check runs of ``check_run.py`` in turn, in the shape of BET-1402's check Jobs
(``submit.render`` at grading-tools ``e68f6769c57e``): namespace ``grade``, queue label ``kueue.x-k8s.io/queue-name:
legion``, ``suspend: true``, ServiceAccount ``grade-jobs``, ``hostUsers: false``, ``procMount: Unmasked``, writable
cgroups, compute class ``grade`` with its toleration, Unconfined profiles, requests equal to limits, 2 CPUs, memory of
the largest memory cap plus ``manifests.RUNNER_MARGIN_BYTES``, 32 GiB of disk for the tree, the on-demand affinity for
a time cap of 4 hours or more, the ``podFailurePolicy`` rule that ignores ``DisruptionTarget``, ``backoffLimit`` 1,
``ttlSecondsAfterFinished`` 86,400 s and ``podReplacementPolicy: Failed``. Its ``activeDeadlineSeconds``, on the Job
and the pod, is :func:`job_deadline_for` (5.12), or the planted deadline. Its name is
``bet2428-bench-check-<intent id>``; the Job and its pod template carry ``theorem.dev/issue: BET-2428``,
``theorem.dev/bench-intent``, ``theorem.dev/kind: bet2428-bench-check``, ``theorem.dev/omp-session`` and, with a planted
mode, ``theorem.dev/planted``; the pod template also ``theorem.dev/cpu-qos: guaranteed``; the Job the annotation
``theorem.dev/bench-run-ids`` (its run ids, which ``ledger.py record-job`` keeps). The container runs the strict cgroup
prelude, then :data:`BOOTSTRAP`, which downloads the staged driver files and runs ``check_run.py``; its env holds
``BET2428_CONFIG`` (``check_run.parse_config``'s document), ``BET2428_PLANTED`` (the planted label, by the downward
API), ``BET2428_PROBE=1`` for a probe build (``--probe``), ``NODE_NAME``, and the intent's entries
(``ledger.stamp_intent``).

``--sample N`` (default 1; plan.md v23, "Independent samples and historical records") gives each run of the Job its
independent sample index: the config (format ``check_run.CONFIG_FORMAT``) carries it in each run, and the run id
(``check_run.run_id``), so the run directory and the annotation, carries it: sample 1's run id has no suffix (every run
before the sample index had that one), sample 2 and above end in ``-sample<N>``. A retry of a sample renders the same
index; the full-object probe that a declaration run names by default is sample 1's.

``--stage`` first writes, create-only (an object there with other bytes is refused; ``render_build.stage``),
``check_run.py`` and ``podreport.py`` of ``bench/``, BET-1402's ``runner.py`` and ``setup_gate.py`` and
``answers/r188/objects.json`` at ``e68f6769c57e`` (``git show``), and the private fixture store's ``f_rows.json``
(``private_fixtures.root()``: it names the r188 answer's content, kept out of this public repository), each to
``in/bet/bet2428/driver/<sha256>/<name>``. The command writes the manifest as JSON to ``--out`` (never over a file) and
prints its sha256 and the ``ledger.py create`` command that submits it. Exit 0: written; 1: refused
(``refused: <reason>``); 2: a usage error.
"""

from __future__ import annotations

import argparse
import functools
import hashlib
import importlib.util
import json
import math
import re
import shlex
import sys
from collections.abc import Callable, Mapping, Sequence
from fractions import Fraction
from pathlib import Path
from typing import NamedTuple

BENCH = Path(__file__).resolve().parent
if __name__ == "__main__":  # run as a script: its siblings are in bench/
    sys.path.insert(1, str(BENCH))

import bet1402  # noqa: E402
import check_run  # noqa: E402
import h1  # noqa: E402
import ledger  # noqa: E402
import podreport  # noqa: E402
import private_fixtures  # noqa: E402

NAMESPACE = "grade"
KIND = "bet2428-bench-check"
NAME_PREFIX = "bet2428-bench-check-"
SESSION_LABEL = "theorem.dev/omp-session"
SESSION_TITLE_ANNOTATION = "theorem.dev/omp-session-title"
SESSION_TITLE = "BET-2428 implementer"
#: On the pod template only (architect's note 4): the CPU-burst policy leaves a pod with it at its request.
CPU_QOS_LABEL, CPU_QOS = "theorem.dev/cpu-qos", "guaranteed"
CONTAINER = "runner"
#: C3's node selector key; the worker's GKE Warden webhook refuses it (README, "The check Jobs").
INSTANCE_TYPE_LABEL = "node.kubernetes.io/instance-type"
OBJECTS_PATH = "scripts/metarocq_measurement/answers/r188/objects.json"
#: 5.12: an accepted object's expected time is ten times F's wall, at least 300 s.
WALL_FACTOR, FLOOR_SECONDS = 10, 300
REPORTS = {folder.rstrip("/").rsplit("/", 1)[-1]: folder for folder in ledger.FOLDERS}
_SESSION = re.compile(r"[0-9a-f]{8}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{12}")
_SHA256 = re.compile(r"[0-9a-f]{64}")
_SECONDS = re.compile(r"[0-9]+")
_SAMPLE = re.compile(r"[1-9][0-9]*")

#: The pod's bootstrap (standard library, H1's ``python3``): each driver file of ``BET2428_CONFIG`` downloaded with the
#: metadata server's token into ``DEST``. ``check_run.py`` and ``podreport.py`` are required (4: not downloaded, 5:
#: another sha256; nothing can record a run without them); BET-1402's ``runner.py`` and ``setup_gate.py`` are kept as
#: they came, with each answer in ``fetched.json``, for ``check_run.py``'s driver row (5.2). Then ``check_run.py``.
BOOTSTRAP = """\
import hashlib, http.client, json, os, sys, time, urllib.parse

DEST = "/tmp/bet2428-driver"
REQUIRED = ("check_run.py", "podreport.py")
META = ("metadata.google.internal", "/computeMetadata/v1/instance/service-accounts/default/token")
API = ("storage.googleapis.com", "/storage/v1/b/")


def get(connection, path, headers):
    try:
        connection.request("GET", path, headers=headers)
        answer = connection.getresponse()
        return answer.status, answer.read()
    finally:
        connection.close()


def fetch(bucket, name):
    status, body = get(http.client.HTTPConnection(META[0], 80, timeout=30), META[1], {"Metadata-Flavor": "Google"})
    if status != 200:
        raise RuntimeError("the metadata token: HTTP %d" % status)
    token = json.loads(body)["access_token"]
    path = API[1] + bucket + "/o/" + urllib.parse.quote(name, safe="") + "?alt=media"
    return get(http.client.HTTPSConnection(API[0], 443, timeout=300), path, {"Authorization": "Bearer " + token})


# Each driver file into dest, three tries each: 0, or 4 (a required file not downloaded) or 5 (of another sha256).
def fetch_all(config, dest, fetch, sleep):
    os.makedirs(dest, exist_ok=True)
    answers = {}
    for name, entry in sorted(config["driver"].items()):
        status, body, error = None, None, None
        for attempt in (1, 2, 3):
            try:
                status, body = fetch(config["bucket"], entry["object"])
                error = None
            except (OSError, http.client.HTTPException, RuntimeError, ValueError, KeyError) as caught:
                status, error = None, "%s: %s" % (type(caught).__name__, caught)
            if status in (200, 404):
                break
            print("bootstrap: %s attempt %d: %s" % (name, attempt, error or "HTTP %s" % status), flush=True)
            if attempt < 3:
                sleep(10 * attempt)
        if name in REQUIRED and status != 200:
            print("bootstrap: %s not downloaded: %s" % (name, error or "HTTP %s" % status), flush=True)
            return 4
        if name in REQUIRED and hashlib.sha256(body).hexdigest() != entry["sha256"]:
            print("bootstrap: %s has sha256 %s, not %s" % (name, hashlib.sha256(body).hexdigest(), entry["sha256"]), flush=True)
            return 5
        if status == 200:
            with open(os.path.join(dest, name), "wb") as out:
                out.write(body)
        answers[name] = {"status": status} if status is not None else {"error": error}
        print("bootstrap: %s: %s" % (name, json.dumps(answers[name])), flush=True)
    with open(os.path.join(dest, "fetched.json"), "w") as out:
        json.dump(answers, out)
    return 0


if __name__ == "__main__":
    code = fetch_all(json.loads(os.environ["BET2428_CONFIG"]), DEST, fetch, time.sleep)
    if code:
        sys.exit(code)
    os.execv(sys.executable, [sys.executable, "-I", os.path.join(DEST, "check_run.py")])
"""


class Refused(Exception):
    """The render is refused: the message names the input and the cause."""


@functools.cache
def _render_build():
    """``bench/build/render_build.py``, for its ``stage`` and ``write_out`` (one owner of each)."""
    spec = importlib.util.spec_from_file_location("bet2428_render_build", BENCH / "build" / "render_build.py")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def gs(name: str) -> str:
    return f"gs://{ledger.BUCKET}/{name}"


# --- 5.12: the deadline of a bench Job -----------------------------------------------------------------------------


class DeadlineRun(NamedTuple):
    """A run as :func:`job_deadline_for` reads it: its object, kind, time cap, F's row of the object (None: no row),
    and whether it reruns a lost run."""

    object: str
    kind: str
    time_cap: int
    f_row: Mapping | None
    rerun: bool = False


def expected_seconds(run: DeadlineRun) -> tuple[Fraction, bool]:
    """5.12's expected time of one run, exact, and whether the run must be alone in its Job: an object that F accepts
    ten times F's wall, at least 300 s (D1, D2); one of the 15 that F's row shows at the cap, a declaration run, and a
    rerun of a lost run, their time cap, alone (D4, D5, D6). :class:`Refused` names the object for an accepted object
    with no F row or no positive wall (D3), and for an F row of another verdict."""
    if run.kind == check_run.DECLARATION or run.rerun:
        return Fraction(run.time_cap), True
    row = run.f_row
    if row is None:
        raise Refused(f"5.12 D3: {run.object} has no F row")
    verdict = row["verdict"]["verdict"] if isinstance(row.get("verdict"), Mapping) else None
    if verdict == "no verdict: time":
        return Fraction(run.time_cap), True
    if verdict != "accepted":
        raise Refused(f"5.12: F's row of {run.object} is {verdict!r}, neither accepted nor at the cap")
    wall = row.get("wall_seconds")
    if not isinstance(wall, (int, float)) or isinstance(wall, bool) or not math.isfinite(wall) or wall <= 0:
        raise Refused(f"5.12 D3: F's row of {run.object} has no positive wall ({wall!r})")
    return max(Fraction(FLOOR_SECONDS), WALL_FACTOR * Fraction(str(wall))), False


def job_deadline_for(runs: Sequence[DeadlineRun], *, planted_deadline: object = None) -> int:
    """5.12: ``activeDeadlineSeconds`` of a Job of ``runs``, 1,800 s (``manifests.DEADLINE_MARGIN_SECONDS``) plus the
    sum of each run's expected time (:func:`expected_seconds`), rounded up to a whole second (D8); with a planted
    deadline, that deadline, a positive whole number of seconds (D10). :class:`Refused` for no run (D7), for a run that
    must be alone beside another (D9), and by :func:`expected_seconds`."""
    if not runs:
        raise Refused("5.12 D7: a Job of no run")
    expected = [(run, *expected_seconds(run)) for run in runs]
    alone = [run.object for run, _seconds, solo in expected if solo]
    if alone and len(runs) > 1:
        raise Refused(f"5.12 D9: {', '.join(alone)} run alone in a Job, here beside {len(runs) - 1} more")
    if planted_deadline is not None:
        if not isinstance(planted_deadline, int) or isinstance(planted_deadline, bool) or planted_deadline <= 0:
            raise Refused(f"5.12 D10: the planted deadline {planted_deadline!r} is not a positive whole number of seconds")
        return planted_deadline
    margin = bet1402.load("manifests").DEADLINE_MARGIN_SECONDS
    return math.ceil(margin + sum(seconds for _run, seconds, _solo in expected))


# --- the Job ---------------------------------------------------------------------------------------------------------


def container_command(prelude: str) -> list:
    """BET-1402's command (``submit.container_command``: the strict cgroup prelude through its last line) with
    :data:`BOOTSTRAP` in place of BET-1402's bootstrap."""
    submit = bet1402.load("submit")
    try:
        shell, flag, text = submit.container_command(prelude)
    except submit.Refused as refusal:
        raise Refused(f"the prelude: {refusal}") from None
    theirs = f"exec python3 -I -c {shlex.quote(submit.BOOTSTRAP)}\n"
    if not text.endswith(theirs):
        raise Refused("submit.container_command's text does not end in its bootstrap")
    return [shell, flag, text[: -len(theirs)] + f"exec python3 -I -c {shlex.quote(BOOTSTRAP)}\n"]


class Build(NamedTuple):
    object: str
    sha256: str
    build_json_object: str
    build_json_sha256: str
    commit: str


def read_build(bucket: ledger.Bucket, tarball: str, sha256: str) -> Build:
    """The build of ``tarball`` (an object of the bucket) with sha256 ``sha256``: its ``build.json`` beside it, read
    once, must be format 1 of the tarball ``metarocq.tar.gz``, built on H1's image, with its 40-hex ``commit`` (the
    commit the build built; never its ``checker``). :class:`Refused` names the object and the cause."""
    if not _SHA256.fullmatch(sha256 or ""):
        raise Refused(f"--build-sha256 {sha256!r} is not 64 hex")
    if not tarball.endswith("/metarocq.tar.gz") or tarball.startswith("gs://"):
        raise Refused(f"--build-tarball {tarball!r} is not an object .../metarocq.tar.gz of gs://{ledger.BUCKET}")
    name = tarball.rpartition("/")[0] + "/build.json"
    try:
        data = bucket.read(name)
    except ledger.BucketError as error:
        raise Refused(f"the read of {gs(name)} failed: {error}") from None
    if not data:
        raise Refused(f"{gs(name)} is absent or empty")
    try:
        record = json.loads(data)
    except ValueError as error:
        raise Refused(f"{gs(name)} is not JSON: {error}") from None
    shape = isinstance(record, dict) and record.get("format") == 1 and record.get("tarball") == "metarocq.tar.gz"
    if not shape or record.get("host_image_digest") != h1.IMAGE_DIGEST or not re.fullmatch(r"[0-9a-f]{40}", str(record.get("commit"))):
        raise Refused(f"{gs(name)} is not the build.json (format 1, tarball metarocq.tar.gz, H1's image, a commit) of a build")
    return Build(tarball, sha256, name, hashlib.sha256(data).hexdigest(), record["commit"])


def make_runs(
    objects: Sequence[str], *, kind: str, profile: str, declaration: str | None, probe_run: str | None,
    planted_cap: int | None, build: Build, entries: Mapping, rows: Mapping, sample: int
) -> list:
    """The config's runs (``check_run.parse_config``), in the order given, each of sample ``sample`` and checked here
    by the pod's own rules (``check_run.sample_problem``, ``run_id``, ``declaration_refusal`` and ``caps_refusal``) so
    a render the pod would refuse is refused first. A declaration run's probe run is ``probe_run``, else the object's
    full-object probe of sample 1 at the build (``kind=object``, ``profile=none``, cap 19,780 s), whatever its own
    sample."""
    runner = bet1402.load("runner")
    planted = None if planted_cap is None else "cap"
    problem = check_run.sample_problem(sample)
    if problem is not None:
        raise Refused(f"--sample: {problem}")
    if len(set(objects)) != len(objects):
        raise Refused(f"an object is named twice: {', '.join(objects)}")
    runs = []
    for name in objects:
        if name not in entries:
            raise Refused(f"--object {name!r} is not one of the 60 objects of answers/r188/objects.json")
        probe = probe_run
        if kind == check_run.DECLARATION and probe is None:
            probe = check_run.run_id(build.commit, name, check_run.OBJECT, None, check_run.NONE,
                                     check_run.TIME_CAP_SECONDS, sample=1)
        if probe is not None:
            try:
                check_run.read_run_id(probe)
            except ValueError as error:
                raise Refused(f"--probe-run: {error}") from None
        if check_run.declaration_refusal(kind, declaration, probe, runner.QUALID, commit=build.commit, object_name=name):
            raise Refused(f"--declaration {declaration!r} with --probe-run {probe!r} is refused for kind {kind} of {name}")
        if kind == check_run.DECLARATION and planted_cap is not None:
            raise Refused("--planted-cap is a test cap of an object run; a declaration run's cap is 7,200 s")
        time_cap = check_run.standard_cap(kind) if planted_cap is None else planted_cap
        caps = {"time_seconds": time_cap, "memory_bytes": rows[name]["caps"]["memory_bytes"]} if name in rows else None
        if check_run.caps_refusal(kind, caps, planted, rows.get(name)):
            raise Refused(f"the caps {caps} of {name} are refused (5.2)")
        try:
            rid = check_run.run_id(build.commit, name, kind, declaration, profile, time_cap, sample=sample)
        except ValueError as error:
            raise Refused(f"the run id of {name}, sample {sample}: {error}") from None
        runs.append({
            "run_id": rid,
            "sample": sample,
            "object": name,
            "object_entry": entries[name],
            "kind": kind,
            "profile": profile,
            "declaration": declaration,
            "probe_run": probe,
            "caps": caps,
        })
    return runs


def pinned(name: str, data: bytes) -> dict:
    sha = hashlib.sha256(data).hexdigest()
    return {"object": check_run.driver_object(sha, name), "sha256": sha}


def config_doc(runs: list, build: Build, staged: Mapping[str, bytes], tree: Mapping) -> dict:
    """``BET2428_CONFIG``: the runs, H1's image digest and child environment (``submit.HOSTS["H1"]``), the build, the
    tree (``answers/r188/compile.json``'s), ``objects.json`` and ``f_rows.json``, and the four driver files."""
    submit = bet1402.load("submit")
    return {
        "format": check_run.CONFIG_FORMAT,
        "bucket": check_run.BUCKET,
        "image_digest": h1.IMAGE_DIGEST,
        "child_env": dict(submit.HOSTS["H1"]["child_env"]),
        "build": build._asdict(),
        "tree": {"object": tree["object"], "sha256": tree["sha256"]},
        "objects": pinned("objects.json", staged["objects.json"]),
        "f_rows": pinned("f_rows.json", staged["f_rows.json"]),
        "driver": {name: pinned(name, staged[name]) for name in check_run.DRIVER_FILES},
        "runs": runs,
    }


def render(
    config: dict, *, name: str, session: str, deadline: int, planted: str | None, probe: bool,
    instance_type: str | None, command: list
) -> dict:
    """The Job of ``config`` before its intent stamp (``ledger.stamp_intent``), in ``submit.render``'s shape."""
    manifests, submit = bet1402.load("manifests"), bet1402.load("submit")
    grade_stage = bet1402.load("grade_stage")
    caps = [run["caps"] for run in config["runs"]]
    memory = max(cap["memory_bytes"] for cap in caps) + manifests.RUNNER_MARGIN_BYTES
    on_demand = max(cap["time_seconds"] for cap in caps) >= manifests.ON_DEMAND_SECONDS
    resources = {"cpu": submit.CPU, "memory": str(memory), "ephemeral-storage": submit.EPHEMERAL["tree"]}
    labels = {ledger.ISSUE_LABEL: ledger.ISSUE, ledger.KIND_LABEL: KIND, SESSION_LABEL: session}
    if planted is not None:
        labels[check_run.PLANTED_LABEL] = planted
    pod_labels = {**labels, CPU_QOS_LABEL: CPU_QOS}
    env = [
        {"name": check_run.CONFIG_ENV, "value": json.dumps(config, sort_keys=True)},
        {"name": check_run.PLANTED_ENV,
         "valueFrom": {"fieldRef": {"fieldPath": f"metadata.labels['{check_run.PLANTED_LABEL}']"}}},
        *([{"name": check_run.PROBE_ENV, "value": "1"}] if probe else []),
        {"name": check_run.NODE_ENV, "valueFrom": {"fieldRef": {"fieldPath": "spec.nodeName"}}},
    ]
    selector = {"cloud.google.com/compute-class": "grade"}
    if instance_type is not None:
        selector[INSTANCE_TYPE_LABEL] = instance_type
    pod = {
        "restartPolicy": "Never",
        "serviceAccountName": grade_stage.GRADE_JOBS,
        "automountServiceAccountToken": False,
        "enableServiceLinks": False,
        "hostUsers": False,
        "activeDeadlineSeconds": deadline,
        "securityContext": {"appArmorProfile": {"type": "Unconfined"}, "seccompProfile": {"type": "Unconfined"}},
        "nodeSelector": selector,
        "tolerations": [{"key": "grade", "operator": "Equal", "value": "true", "effect": "NoSchedule"}],
        "containers": [
            {
                "name": CONTAINER,
                "image": h1.image(),
                "command": list(command),
                "env": env,
                "resources": {"requests": dict(resources), "limits": dict(resources)},
                "securityContext": {
                    "privileged": False,
                    "allowPrivilegeEscalation": False,
                    "procMount": "Unmasked",
                    "runAsUser": 0,
                    "runAsGroup": 0,
                    "capabilities": {"add": []},
                },
            }
        ],
    }
    if on_demand:
        pod["affinity"] = grade_stage.on_demand_affinity()
    run_ids = json.dumps([run["run_id"] for run in config["runs"]])
    return {
        "apiVersion": "batch/v1",
        "kind": "Job",
        "metadata": {
            "name": name,
            "namespace": NAMESPACE,
            "labels": {manifests.QUEUE_LABEL: manifests.QUEUE, **labels},
            "annotations": {SESSION_TITLE_ANNOTATION: SESSION_TITLE, ledger.RUN_IDS_ANNOTATION: run_ids},
        },
        "spec": {
            "suspend": True,
            "backoffLimit": 1,
            "completions": 1,
            "parallelism": 1,
            "activeDeadlineSeconds": deadline,
            "ttlSecondsAfterFinished": manifests.TTL_SECONDS,
            "podReplacementPolicy": "Failed",
            "podFailurePolicy": {
                "rules": [{"action": "Ignore", "onPodConditions": [{"type": "DisruptionTarget", "status": "True"}]}]
            },
            "template": {
                "metadata": {
                    "labels": pod_labels,
                    "annotations": {
                        "cluster-autoscaler.kubernetes.io/safe-to-evict": "false",
                        f"node.gke.io/enable-writable-cgroups.{CONTAINER}": "true",
                        SESSION_TITLE_ANNOTATION: SESSION_TITLE,
                    },
                },
                "spec": pod,
            },
        },
    }


def check_planted(manifest: Mapping, mode: str | None, computed_deadline: int) -> None:
    """D11 over a rendered Job: the label ``theorem.dev/planted`` on the Job and its pod template, each the planted
    mode (both absent without one), a mode of ``check_run.PLANTED_MODES``; the container's ``BET2428_PLANTED`` that
    label through the downward API; a test cap exactly with the mode ``cap``, and a deadline other than 5.12's exactly
    with ``deadline``. :class:`Refused` names them."""
    template = manifest["spec"]["template"]
    sites = {
        "the Job's label": (manifest["metadata"].get("labels") or {}).get(check_run.PLANTED_LABEL),
        "the pod template's label": (template["metadata"].get("labels") or {}).get(check_run.PLANTED_LABEL),
    }
    if any(value != mode for value in sites.values()):
        raise Refused(f"5.12 D11: planted mode {mode!r}, but {check_run.PLANTED_LABEL} is {sites}")
    if mode is not None and mode not in check_run.PLANTED_MODES:
        raise Refused(f"5.12 D11: planted mode {mode!r} is not one of {', '.join(check_run.PLANTED_MODES)}")
    wanted = {"name": check_run.PLANTED_ENV,
              "valueFrom": {"fieldRef": {"fieldPath": f"metadata.labels['{check_run.PLANTED_LABEL}']"}}}
    for container in template["spec"]["containers"]:
        entries = [entry for entry in container.get("env", []) if entry.get("name") == check_run.PLANTED_ENV]
        if entries != [wanted]:
            raise Refused(f"5.12 D11: container {container['name']!r}'s {check_run.PLANTED_ENV} is not its label by the downward API")
    config = json.loads(next(e["value"] for e in template["spec"]["containers"][0]["env"] if e["name"] == check_run.CONFIG_ENV))
    tested = [run["run_id"] for run in config["runs"] if run["caps"]["time_seconds"] != check_run.standard_cap(run["kind"])]
    if bool(tested) != (mode == "cap"):
        raise Refused(f"5.12 D11: test caps of {tested or 'no run'} with planted mode {mode!r}")
    moved = manifest["spec"]["activeDeadlineSeconds"] != computed_deadline
    if moved != (mode == "deadline"):
        raise Refused(f"5.12 D11: activeDeadlineSeconds {manifest['spec']['activeDeadlineSeconds']} (5.12 gives "
                      f"{computed_deadline}) with planted mode {mode!r}")


def instance_type_of(objects: Sequence[str], rows: Mapping) -> str:
    """C3: the one instance type that F's rows of ``objects`` ran on; :class:`Refused` when one is ``unknown`` or two
    differ."""
    types = {rows[name]["instance_type"] for name in objects}
    if len(types) != 1 or "unknown" in types:
        raise Refused(f"--instance-type: F's rows of these objects ran on {sorted(types)}, not one known type")
    return types.pop()


def staged_files() -> dict:
    """The six files the pod reads from ``in/bet/bet2428/driver/``: this directory's ``check_run.py`` and
    ``podreport.py``, the private fixture store's ``f_rows.json``, and BET-1402's ``runner.py``, ``setup_gate.py`` and
    ``objects.json`` at ``bet1402.COMMIT`` (``git show``)."""
    files = {name: _bytes(BENCH / name) for name in check_run.CODE_FILES}
    for name in check_run.BET1402_FILES:
        files[name] = _at_commit(f"scripts/metarocq_measurement/{name}")
    files["objects.json"] = _at_commit(OBJECTS_PATH)
    if hashlib.sha256(files["objects.json"]).hexdigest() != check_run.OBJECTS_SHA256:
        raise Refused(f"{OBJECTS_PATH} at {bet1402.COMMIT} is not sha256 {check_run.OBJECTS_SHA256}")
    try:
        files["f_rows.json"] = _bytes(private_fixtures.root() / "f_rows.json")
    except private_fixtures.Refused as refusal:
        raise Refused(str(refusal)) from None
    return files


def _bytes(path: Path) -> bytes:
    try:
        return path.read_bytes()
    except OSError as error:
        raise Refused(f"{path} cannot be read: {error}") from None


def _at_commit(path: str) -> bytes:
    submit = bet1402.load("submit")
    try:
        return submit.read_at_commit(bet1402.COMMIT, path)
    except submit.Failed as error:
        raise Refused(str(error)) from None


def tree_of_r188() -> dict:
    """The tree of the r188 answer (``answers/r188/compile.json``'s ``tree``) at ``bet1402.COMMIT``."""
    tree = json.loads(_at_commit("scripts/metarocq_measurement/answers/r188/compile.json"))["tree"]
    if tree.get("sha256") != check_run.TREE_SHA256:
        raise Refused(f"answers/r188/compile.json's tree is not sha256 {check_run.TREE_SHA256}")
    return tree


def _seconds(value: str | None, what: str) -> int | None:
    if value is None:
        return None
    if not _SECONDS.fullmatch(value) or int(value) <= 0:
        raise Refused(f"{what} {value!r} is not a positive whole number of seconds")
    return int(value)


def _sample(value: str) -> int:
    """``--sample``'s text: a whole number of 1 or more in decimal, no sign, space or leading zero (1 when absent)."""
    if not _SAMPLE.fullmatch(value):
        raise Refused(f"--sample: sample {value!r} is not a whole number of 1 or more")
    return int(value)


def _parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(prog="render_job.py", description=__doc__.split("\n\n")[0], allow_abbrev=False)
    parser.add_argument("--object", action="append", required=True, help="an object of answers/r188/objects.json (repeat: runs in this order)")
    parser.add_argument("--kind", choices=check_run.KINDS, required=True)
    parser.add_argument("--profile", choices=check_run.PROFILES, required=True)
    parser.add_argument("--declaration", help="kind declaration: the qualified name to check alone")
    parser.add_argument("--probe-run", help="kind declaration: the probe run that names it (default: the object's "
                                            "kind=object profile=none run of sample 1 at the build, cap 19780)")
    parser.add_argument("--sample", default="1", metavar="N",
                        help="the independent sample's index, 1 or more (default 1: the run id and directory every run "
                             "had before the sample index; N >= 2 appends -sample<N> to the run id)")
    parser.add_argument("--build-tarball", required=True, help="the build's metarocq.tar.gz, an object of the bucket")
    parser.add_argument("--build-sha256", required=True, help="the tarball's sha256")
    parser.add_argument("--probe", action="store_true", help="the build is a probe build: BET2428_PROBE=1")
    parser.add_argument("--rerun", action="store_true", help="a rerun of a lost run (5.12 D6: its cap, alone)")
    parser.add_argument("--instance-type", action="store_true",
                        help="C3: a node selector for the instance type F's rows ran on (README: the worker refuses it)")
    planted = parser.add_mutually_exclusive_group()
    planted.add_argument("--planted-deadline", metavar="S", help="planted: activeDeadlineSeconds S (5.12 D10)")
    planted.add_argument("--planted-cap", metavar="S", help="planted: a test time cap of 1 to 19,779 s (5.2)")
    planted.add_argument("--planted-no-end", action="store_true", help="planted: the pod writes no end.json")
    parser.add_argument("--reports", choices=sorted(REPORTS), required=True, help="the pod's report folder")
    parser.add_argument("--session", required=True, help="the omp session id that makes the Job (the label's value)")
    parser.add_argument("--stage", action="store_true", help="write the staged files first, create-only")
    parser.add_argument("--out", type=Path, required=True, help="the manifest to write, JSON (never over a file)")
    return parser


def main(
    argv: list[str] | None = None,
    *,
    bucket: ledger.Bucket | None = None,
    new_intent: Callable[[], str] = ledger.new_intent_id,
    out=None,
) -> int:
    args = _parser().parse_args(argv)
    out = out or sys.stdout

    def say(line: str) -> None:
        print(line, file=out, flush=True)

    rb = _render_build()
    try:
        folder = REPORTS[args.reports]
        if not _SESSION.fullmatch(args.session):
            raise Refused(f"--session {args.session!r} is not an omp session id")
        sample = _sample(args.sample)
        planted_deadline = _seconds(args.planted_deadline, "--planted-deadline")
        planted_cap = _seconds(args.planted_cap, "--planted-cap")
        if planted_cap is not None and planted_cap >= check_run.TIME_CAP_SECONDS:
            raise Refused(f"--planted-cap {planted_cap} is not a test cap of 1 to {check_run.TIME_CAP_SECONDS - 1} s")
        given = {"deadline": planted_deadline is not None, "cap": planted_cap is not None, "no-end": args.planted_no_end}
        mode = next((name for name, on in given.items() if on), None)
        if args.kind == check_run.OBJECT and (args.declaration or args.probe_run):
            raise Refused("--declaration and --probe-run belong to --kind declaration")
        staged = staged_files()
        try:
            rows = check_run.read_f_rows(staged["f_rows.json"])
        except ValueError as error:
            raise Refused(f"the store's f_rows.json: {error}") from None
        entries = check_run.read_objects(staged["objects.json"])
        bucket = bucket or ledger.GcloudBucket()
        build = read_build(bucket, args.build_tarball, args.build_sha256)
        runs = make_runs(args.object, kind=args.kind, profile=args.profile, declaration=args.declaration,
                         probe_run=args.probe_run, planted_cap=planted_cap, build=build, entries=entries, rows=rows,
                         sample=sample)
        timed = [DeadlineRun(run["object"], run["kind"], run["caps"]["time_seconds"], rows.get(run["object"]), args.rerun)
                 for run in runs]
        computed = job_deadline_for(timed)
        deadline = job_deadline_for(timed, planted_deadline=planted_deadline)
        config = config_doc(runs, build, staged, tree_of_r188())
        try:
            check_run.parse_config(json.dumps(config))
        except check_run.ConfigRefused as refusal:
            raise Refused(f"the pod would refuse this config: {refusal}") from None
        command = container_command(_at_commit(bet1402.load("submit").PRELUDE_PATH).decode("utf-8"))
        instance_type = instance_type_of(args.object, rows) if args.instance_type else None
        intent = new_intent()
        manifest = render(config, name=f"{NAME_PREFIX}{intent}", session=args.session, deadline=deadline,
                          planted=mode, probe=args.probe, instance_type=instance_type, command=command)
        manifest = ledger.stamp_intent(manifest, intent, folder)
        check_planted(manifest, mode, computed)
        if folder == ledger.PRE_DRIVERS:
            ledger.check_manifest(manifest, NAMESPACE, deadline)
        data = podreport.dumps(manifest)
        objects = [(entry["object"], staged[name]) for name, entry in
                   [*config["driver"].items(), ("objects.json", config["objects"]), ("f_rows.json", config["f_rows"])]]
        if args.stage:
            rb.stage(bucket, objects, say)
        rb.write_out(args.out, data)
    except (Refused, rb.Refused, ledger.Refused, bet1402.Refused, h1.Refused) as refusal:
        say(f"refused: {refusal}")
        return 1
    say(f"{KIND} Job {manifest['metadata']['name']}, intent {intent}, namespace {NAMESPACE}, "
        f"activeDeadlineSeconds {deadline} (5.12 gives {computed}), reports {ledger.ROOT}{folder}"
        + (f", planted {mode}" if mode else "") + (", probe build" if args.probe else "")
        + (f", instance type {instance_type}" if instance_type else ""))
    say(f"build {gs(build.object)} sha256 {build.sha256}, commit {build.commit}, build.json sha256 {build.build_json_sha256}")
    for run in runs:
        say(f"run {run['run_id']}: sample {run['sample']}, caps {run['caps']}, run directory "
            f"{gs(check_run.run_dir(run['run_id']))}")
    say("staged files: " + "; ".join(f"{gs(name)} sha256 {hashlib.sha256(body).hexdigest()}" for name, body in objects)
        + ("" if args.stage else " (not staged here: --stage writes them, create-only)"))
    out_path = args.out.resolve()
    say(f"wrote {out_path} ({len(data)} bytes): sha256 {hashlib.sha256(data).hexdigest()}")
    if folder == ledger.PRE_DRIVERS:
        say(f"submit: python3 {Path(ledger.__file__).resolve()} create --manifest {out_path} --namespace {NAMESPACE} "
            f"--deadline-seconds {deadline}")
    else:
        say("submit: not through ledger.py create, which takes pre-drivers manifests only: after the cutover the "
            "drivers' budget gates this Job, and it is registered from its create read-back (plan.md v20, 5.11, "
            "The cutover, step 4)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
