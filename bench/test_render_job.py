"""``render_job.py`` and ``make_f_rows.py``: 5.12's deadline one case per row (``test_job_deadline_table``, D1 to D11),
every label, annotation and env entry of the rendered check Job and the absence of BET-1402's names, each field that
differs from the Job BET-1402's ``submit.render`` makes for F's run of the same object, ``--stage``, C3's
``--instance-type``, the bootstrap, ``f_rows.json`` against its maker and BET-1402's own reader, and plan.md v23's
identity rows I1 to I8 through ``--sample`` (``test_sample_manifest_table``).

F's rows, run records and Job records come from the private fixture store (``private_fixtures.root()``; a store not
fetched fails this module with the fetch command), the objects from BET-1402's ``objects.json`` through the store's
rows, never from literals: this public repository holds no r188 content. The renders read F's real build.json
(``build/fixtures/``) through the fake bucket of ``conftest.py``, and BET-1402's documents at ``e68f6769c57e`` through
``bet1402.load``.
"""

from __future__ import annotations

import hashlib
import io
import json
import math
import shutil
import os
import subprocess
import sys
from fractions import Fraction
from pathlib import Path

import pytest

import bet1402
import check_run as cr
import h1
import host_ops
import ledger
import make_f_rows
import podreport
import private_fixtures
import render_job as rj
from test_check_run import HISTORICAL_RUN_ID, sample_of_length

BENCH = Path(__file__).resolve().parent
STORE = private_fixtures.root()
ROWS = cr.read_f_rows((STORE / "f_rows.json").read_bytes())
ACCEPTED = [name for name, row in ROWS.items() if row["verdict"]["verdict"] == "accepted"]
#: The first object (the plan's example of T3), another F accepts, one F's row shows at the cap, one of type unknown.
FAST, OTHER = ACCEPTED[0], ACCEPTED[1]
SLOW = next(name for name, row in ROWS.items() if row["verdict"]["verdict"] == "no verdict: time")
UNKNOWN_TYPE = next(name for name, row in ROWS.items() if row["instance_type"] == "unknown")
#: A qualified declaration of FAST: its first root, by its checker prefix.
DECL = ROWS[FAST]["object_entry"]["checker_prefix"] + ROWS[FAST]["object_entry"]["roots"][0]
SESSION = "01a24815-5a66-77dc-931c-933d0793a7ed"
INTENT = "0123456789ab"
F = "66799c56d6f73adcaef876c1328b96e2180c5837"
BUILD_OBJECT = "results/BET-1402/builds/H1-F/metarocq.tar.gz"
BUILD_SHA = "a29607a091b449933e78385310f5812dc82271784930c20ce91c3cf80f7e0b6c"
BUILD_JSON = (BENCH / "build" / "fixtures" / "bet1402-H1-F-build.json").read_bytes()
GIB = 1024**3


@pytest.fixture
def built(bucket, store):
    store["results/BET-1402/builds/H1-F/build.json"] = BUILD_JSON
    return bucket


def _render(tmp_path, bucket, *extra, objects=(FAST,), kind="object", profile="none", name="job.json"):
    out = tmp_path / name
    argv = [arg for obj in objects for arg in ("--object", obj)]
    argv += ["--kind", kind, "--profile", profile, "--build-tarball", BUILD_OBJECT, "--build-sha256", BUILD_SHA,
             "--reports", "pre-drivers", "--session", SESSION, "--out", str(out), *extra]
    text = io.StringIO()
    code = rj.main(argv, bucket=bucket, new_intent=lambda: INTENT, out=text)
    manifest = json.loads(out.read_bytes()) if code == 0 else None
    return code, manifest, text.getvalue()


def _env(manifest) -> dict:
    return {entry["name"]: entry for entry in manifest["spec"]["template"]["spec"]["containers"][0]["env"]}


def _config(manifest) -> dict:
    return cr.parse_config(_env(manifest)[cr.CONFIG_ENV]["value"])


# --- f_rows.json ------------------------------------------------------------------------------------------------


def test_f_rows_is_its_makers_output():
    """The store's ``f_rows.json`` is byte for byte ``make_f_rows.make`` over the store's copies of F's run records
    and Job records (the same bytes as over ``gs://`` itself: the store's ``SOURCES.md``); FAST is the first object of
    ``objects.json``, whose check file plan.md v20 T3 names by its sha256."""
    assert make_f_rows.make() == (STORE / "f_rows.json").read_bytes()
    assert FAST == next(iter(ROWS))
    assert len(ROWS) == 60 and list(ROWS) == list(cr.read_objects(rj.staged_files()["objects.json"]))
    verdicts = [row["verdict"]["verdict"] for row in ROWS.values()]
    assert (verdicts.count("accepted"), verdicts.count("no verdict: time")) == (45, 15)
    types = [row["instance_type"] for row in ROWS.values()]
    assert (types.count("n2-highmem-80"), types.count("unknown")) == (47, 13)
    assert ROWS[FAST]["check_file_sha256"].startswith("5c2f5c30") and ROWS[FAST]["wall_seconds"] == 30.246


def test_f_rows_verdicts_are_bet1402s_reader(tmp_path, bet):
    """Each row's verdict is the verdict BET-1402's ``records.read_run`` gives the run (a copy whose Job records name a
    mirror-form image by the same digest, since the fixtures hold no image path)."""
    submit, records = bet1402.load("submit"), bet["records"]
    docs = submit.documents()
    jobs = tmp_path / "ends"
    jobs.mkdir()
    for row in ROWS.values():
        run_dir = tmp_path / "runs" / row["run_id"]
        shutil.copytree(STORE / "f-runs" / row["run_id"], run_dir)
        record = json.loads((STORE / "f-jobs" / f"{row['job']}.json").read_bytes())
        mirror = "us-west1-docker.pkg.dev/theorem-agent-infra/grade-mirror/h1-image@" + h1.IMAGE_DIGEST
        record["image"] = mirror
        for pod in record["pods"]:
            pod["image_id"] = mirror
        (run_dir / "jobs").mkdir()
        (run_dir / "jobs" / f"{row['job']}.json").write_text(json.dumps(record))
        read = records.read_run(run_dir, docs.pins, submit.answer_lists(docs), docs.forged, jobs)
        assert read.answer == "accepted"
        assert [read.verdict.verdict, read.verdict.row, list(read.verdict.lines)] == [
            row["verdict"]["verdict"], row["verdict"]["row"], row["verdict"]["lines"]]


def test_make_f_rows_refuses_a_record_of_another_run(tmp_path):
    runs = tmp_path / "runs"
    shutil.copytree(STORE / "f-runs", runs)
    pod = next((runs / f"f-h1-r188-{FAST}").iterdir())
    (pod / "bet1402_check.v").write_text("Require Other.\n")
    with pytest.raises(make_f_rows.Refused, match="is not the check file the record names"):
        make_f_rows.make(runs)


# --- 5.12: the deadline, one case per row ----------------------------------------------------------------------------


def _row(**changes):
    return {**ROWS[FAST], **changes}


def _accepted(wall):
    return rj.DeadlineRun(FAST, "object", 19780, _row(wall_seconds=wall))


DEADLINE_ROWS = {
    "D1 F accepts, wall 30.2 s: 302 s": ([_accepted(30.2)], Fraction(302)),
    "D1a wall 30.000 s: 300.000 s": ([_accepted(30.0)], Fraction(300)),
    "D1b wall 30.001 s: 300.010 s": ([_accepted(30.001)], Fraction("300.010")),
    "D2 wall 25.0 s: the floor, 300 s": ([_accepted(25.0)], Fraction(300)),
    "D4 one of the 15: its cap": ([rj.DeadlineRun(SLOW, "object", 19780, ROWS[SLOW])], Fraction(19780)),
    "D4 one of the 15 with a planted test cap": ([rj.DeadlineRun(SLOW, "object", 60, ROWS[SLOW])], Fraction(60)),
    "D5 a declaration run: 7,200 s": ([rj.DeadlineRun(FAST, "declaration", 7200, ROWS[FAST])], Fraction(7200)),
    "D6 a rerun of a lost run: its cap": ([rj.DeadlineRun(FAST, "object", 19780, ROWS[FAST], rerun=True)], Fraction(19780)),
}


@pytest.mark.parametrize("row", list(DEADLINE_ROWS))
def test_job_deadline_table(row):
    runs, expected = DEADLINE_ROWS[row]
    assert rj.expected_seconds(runs[0])[0] == expected
    assert rj.job_deadline_for(runs) == math.ceil(1800 + expected)


@pytest.mark.parametrize(
    "run",
    [rj.DeadlineRun(FAST, "object", 19780, None), _accepted(None), _accepted(0), _accepted(-1.0),
     _accepted(float("nan")), _accepted("30.2"), _accepted(True), _accepted(10 ** 400)],
    ids=["no F row", "wall absent", "wall zero", "wall negative", "wall NaN", "wall not a number", "wall a bool",
         "numeric_overflow wall no float holds"],
)
def test_job_deadline_table_D3_refuses(run):
    with pytest.raises(rj.Refused, match=f"D3: .*{FAST}"):
        rj.job_deadline_for([run])


def test_job_deadline_table_D7_and_D8():
    with pytest.raises(rj.Refused, match="D7"):
        rj.job_deadline_for([])
    assert rj.job_deadline_for([_accepted(30.2), _accepted(25.0), _accepted(30.001)]) == 2703


@pytest.mark.parametrize(
    "alone",
    [rj.DeadlineRun(SLOW, "object", 19780, ROWS[SLOW]), rj.DeadlineRun(FAST, "declaration", 7200, ROWS[FAST]),
     rj.DeadlineRun(FAST, "object", 19780, ROWS[FAST], rerun=True)],
    ids=["D4", "D5", "D6"],
)
def test_job_deadline_table_D9_refuses(alone):
    with pytest.raises(rj.Refused, match="D9"):
        rj.job_deadline_for([alone, _accepted(30.2)])


def test_job_deadline_table_D10():
    assert rj.job_deadline_for([_accepted(30.2)], planted_deadline=600) == 600
    for planted in (0, -5, 1.5, True, "600"):
        with pytest.raises(rj.Refused, match="D10"):
            rj.job_deadline_for([_accepted(30.2)], planted_deadline=planted)


@pytest.mark.parametrize("value", ["0", "-5", "1.5", "", "six"])
def test_job_deadline_table_D10_render_refuses(tmp_path, built, value):
    code, manifest, out = _render(tmp_path, built, "--planted-deadline", value)
    assert (code, manifest) == (1, None) and "is not a positive whole number of seconds" in out


def test_job_deadline_table_D11(tmp_path, built):
    """D11: a planted mode without its label, the label without its mode, an unknown value, a value by any other route
    than the label's downward API, and two modes at once, each refused; each mode with its label renders."""
    renders = {}
    for mode, extra in (("cap", ["--planted-cap", "60"]), ("deadline", ["--planted-deadline", "600"]),
                        ("no-end", ["--planted-no-end"]), (None, [])):
        code, manifest, _ = _render(tmp_path, built, *extra, name=f"{mode}.json")
        assert code == 0
        labels = (manifest["metadata"]["labels"].get(cr.PLANTED_LABEL),
                  manifest["spec"]["template"]["metadata"]["labels"].get(cr.PLANTED_LABEL))
        assert labels == (mode, mode)
        renders[mode] = manifest
    computed = renders[None]["spec"]["activeDeadlineSeconds"]
    assert renders["deadline"]["spec"]["activeDeadlineSeconds"] == 600
    assert renders["deadline"]["spec"]["template"]["spec"]["activeDeadlineSeconds"] == 600
    assert renders["no-end"]["spec"]["activeDeadlineSeconds"] == computed
    for mode, manifest in renders.items():
        rj.check_planted(manifest, mode, computed)
    refusals = []
    without_label = json.loads(json.dumps(renders["cap"]))
    del without_label["metadata"]["labels"][cr.PLANTED_LABEL]
    refusals.append((without_label, "cap"))
    label_without_mode = json.loads(json.dumps(renders[None]))
    for holder in (label_without_mode["metadata"], label_without_mode["spec"]["template"]["metadata"]):
        holder["labels"][cr.PLANTED_LABEL] = "cap"
    refusals.append((label_without_mode, None))
    unknown = json.loads(json.dumps(renders["no-end"]))
    for holder in (unknown["metadata"], unknown["spec"]["template"]["metadata"]):
        holder["labels"][cr.PLANTED_LABEL] = "eviction"
    refusals.append((unknown, "eviction"))
    plain = json.loads(json.dumps(renders["no-end"]))
    entry = next(e for e in plain["spec"]["template"]["spec"]["containers"][0]["env"] if e["name"] == cr.PLANTED_ENV)
    entry.pop("valueFrom")
    entry["value"] = "no-end"
    refusals.append((plain, "no-end"))
    cap_as_deadline = json.loads(json.dumps(renders["cap"]))
    for holder in (cap_as_deadline["metadata"], cap_as_deadline["spec"]["template"]["metadata"]):
        holder["labels"][cr.PLANTED_LABEL] = "deadline"
    refusals.append((cap_as_deadline, "deadline"))
    for source, label in (("cap", "no-end"), (None, "cap")):
        relabelled = json.loads(json.dumps(renders[source]))
        for holder in (relabelled["metadata"], relabelled["spec"]["template"]["metadata"]):
            holder["labels"][cr.PLANTED_LABEL] = label
        refusals.append((relabelled, label))
    for manifest, mode in refusals:
        with pytest.raises(rj.Refused, match="D11"):
            rj.check_planted(manifest, mode, computed)
    with pytest.raises(SystemExit) as ended:
        _render(tmp_path, built, "--planted-cap", "60", "--planted-no-end", name="two.json")
    assert ended.value.code == 2


# --- the rendered Job ---------------------------------------------------------------------------------------------


def test_render_check_job(tmp_path, built, h1_image_repo):
    """Every field of the check Job of one fast object, kind object, profile none, with F's build."""
    code, manifest, out = _render(tmp_path, built)
    assert code == 0, out
    deadline = math.ceil(1800 + 10 * Fraction("30.246"))
    assert deadline == 2103
    run_id = f"{F[:12]}-{FAST}-object-none-none-cap19780"
    assert manifest["metadata"] == {
        "name": f"bet2428-bench-check-{INTENT}",
        "namespace": "grade",
        "labels": {"kueue.x-k8s.io/queue-name": "legion", "theorem.dev/issue": "BET-2428",
                   "theorem.dev/kind": "bet2428-bench-check", "theorem.dev/omp-session": SESSION,
                   "theorem.dev/bench-intent": INTENT},
        "annotations": {"theorem.dev/omp-session-title": "BET-2428 implementer",
                        "theorem.dev/bench-run-ids": json.dumps([run_id])},
    }
    spec = manifest["spec"]
    assert {key: spec[key] for key in spec if key != "template"} == {
        "suspend": True, "backoffLimit": 1, "completions": 1, "parallelism": 1, "activeDeadlineSeconds": deadline,
        "ttlSecondsAfterFinished": 86400, "podReplacementPolicy": "Failed",
        "podFailurePolicy": {"rules": [{"action": "Ignore", "onPodConditions": [{"type": "DisruptionTarget", "status": "True"}]}]},
    }
    template = spec["template"]
    assert template["metadata"] == {
        "labels": {"theorem.dev/issue": "BET-2428", "theorem.dev/kind": "bet2428-bench-check",
                   "theorem.dev/omp-session": SESSION, "theorem.dev/cpu-qos": "guaranteed",
                   "theorem.dev/bench-intent": INTENT},
        "annotations": {"cluster-autoscaler.kubernetes.io/safe-to-evict": "false",
                        "node.gke.io/enable-writable-cgroups.runner": "true",
                        "theorem.dev/omp-session-title": "BET-2428 implementer"},
    }
    pod = dict(template["spec"])
    container = pod.pop("containers")[0]
    assert pod == {
        "restartPolicy": "Never", "serviceAccountName": "grade-jobs", "automountServiceAccountToken": False,
        "enableServiceLinks": False, "hostUsers": False, "activeDeadlineSeconds": deadline,
        "securityContext": {"appArmorProfile": {"type": "Unconfined"}, "seccompProfile": {"type": "Unconfined"}},
        "nodeSelector": {"cloud.google.com/compute-class": "grade"},
        "tolerations": [{"key": "grade", "operator": "Equal", "value": "true", "effect": "NoSchedule"}],
        "affinity": bet1402.load("grade_stage").on_demand_affinity(),
    }
    resources = {"cpu": "2", "memory": str(126976000000 + 4 * GIB), "ephemeral-storage": "32Gi"}
    assert container["resources"] == {"requests": resources, "limits": resources}
    assert container["image"] == f"{h1_image_repo}@{h1.IMAGE_DIGEST}" and container["name"] == "runner"
    assert container["securityContext"] == {"privileged": False, "allowPrivilegeEscalation": False,
                                            "procMount": "Unmasked", "runAsUser": 0, "runAsGroup": 0,
                                            "capabilities": {"add": []}}
    submit = bet1402.load("submit")
    prelude = submit.read_at_commit(bet1402.COMMIT, submit.PRELUDE_PATH).decode()
    head = prelude[: prelude.index(submit.CGROUP_END) + len(submit.CGROUP_END) + 1]
    assert container["command"][:2] == ["/bin/sh", "-c"]
    assert container["command"][2].startswith(head) and container["command"][2].endswith(
        f"exec python3 -I -c {__import__('shlex').quote(rj.BOOTSTRAP)}\n")
    env = _env(manifest)
    assert list(env) == ["BET2428_CONFIG", "BET2428_PLANTED", "NODE_NAME", "BET2428_INTENT", "BET2428_JOB_NAME",
                         "BET2428_REPORTS"]
    assert env["BET2428_PLANTED"] == {"name": "BET2428_PLANTED",
                                      "valueFrom": {"fieldRef": {"fieldPath": "metadata.labels['theorem.dev/planted']"}}}
    assert env["NODE_NAME"]["valueFrom"] == {"fieldRef": {"fieldPath": "spec.nodeName"}}
    assert env["BET2428_INTENT"] == ledger.ENV_INTENT and env["BET2428_JOB_NAME"] == ledger.ENV_JOB_NAME
    assert env["BET2428_REPORTS"] == {"name": "BET2428_REPORTS", "value": "results/BET-2428/pre-drivers/"}
    config = _config(manifest)
    staged = rj.staged_files()
    assert config["build"] == {"object": BUILD_OBJECT, "sha256": BUILD_SHA,
                               "build_json_object": "results/BET-1402/builds/H1-F/build.json",
                               "build_json_sha256": hashlib.sha256(BUILD_JSON).hexdigest(), "commit": F}
    assert config["tree"] == {"object": "results/BET-1402/w5/r188-H1/bet1402-w5-r188s3-h1-c1d10c/compiled-tree.tar.gz",
                              "sha256": cr.TREE_SHA256}
    assert config["image_digest"] == h1.IMAGE_DIGEST
    assert config["child_env"] == submit.HOSTS["H1"]["child_env"]
    assert {name: entry["sha256"] for name, entry in config["driver"].items()} == {
        name: hashlib.sha256(staged[name]).hexdigest() for name in cr.DRIVER_FILES}
    assert config["objects"]["sha256"] == cr.OBJECTS_SHA256
    assert config["f_rows"]["sha256"] == hashlib.sha256((STORE / "f_rows.json").read_bytes()).hexdigest()
    assert config["format"] == cr.CONFIG_FORMAT == 2
    assert config["runs"] == [{"run_id": run_id, "sample": 1, "object": FAST, "object_entry": ROWS[FAST]["object_entry"],
                               "kind": "object", "profile": "none", "declaration": None, "probe_run": None,
                               "caps": {"time_seconds": 19780, "memory_bytes": 126976000000}}]
    ledger.check_manifest(manifest, "grade", deadline)
    assert f"create --manifest {(tmp_path / 'job.json').resolve()} --namespace grade --deadline-seconds {deadline}" in out


def _names(value, found=None):
    """Every key and every string value of a manifest, but the config's value (an object path may name BET-1402)."""
    found = [] if found is None else found
    if isinstance(value, dict):
        for key, item in value.items():
            found.append(key)
            if not (isinstance(item, str) and key == "value" and item.startswith("{")):
                _names(item, found)
    elif isinstance(value, list):
        for item in value:
            _names(item, found)
    elif isinstance(value, str):
        found.append(value)
    return found


def test_no_bet1402_label_annotation_or_variable(tmp_path, built):
    code, manifest, _ = _render(tmp_path, built, "--probe")
    assert code == 0
    words = _names(manifest)
    assert [word for word in words if "1402" in word.lower()] == []
    env = _env(manifest)
    assert not [name for name in env if name.startswith("BET1402")]
    assert env["BET2428_PROBE"] == {"name": "BET2428_PROBE", "value": "1"}


#: The paths at which the rendered Job differs from BET-1402's ``submit.render`` of F's run of the same object (the
#: implementer reads each: README, "The check Jobs").
DIFFERS_FROM_BET1402 = {
    "metadata.name",
    "metadata.labels.theorem.dev/issue",
    "metadata.labels.theorem.dev/kind",
    "metadata.labels.theorem.dev/cpu-qos",
    "metadata.labels.theorem.dev/bench-intent",
    "metadata.annotations.theorem.dev/omp-session-title",
    "metadata.annotations.theorem.dev/bet1402-losses",
    "metadata.annotations.theorem.dev/bench-run-ids",
    "spec.activeDeadlineSeconds",
    "spec.podReplacementPolicy",
    "spec.template.metadata.labels.theorem.dev/issue",
    "spec.template.metadata.labels.theorem.dev/kind",
    "spec.template.metadata.labels.theorem.dev/bench-intent",
    "spec.template.metadata.annotations.theorem.dev/bet1402-job",
    "spec.template.metadata.annotations.theorem.dev/omp-session-title",
    "spec.template.spec.activeDeadlineSeconds",
    "spec.template.spec.containers.runner.image",
    "spec.template.spec.containers.runner.command",
    "spec.template.spec.containers.runner.env.BET1402_JOB",
    "spec.template.spec.containers.runner.env.BET1402_CONFIG",
    "spec.template.spec.containers.runner.env.BET1402_DRIVER",
    "spec.template.spec.containers.runner.env.BET1402_JOB_NAME",
    "spec.template.spec.containers.runner.env.BET2428_CONFIG",
    "spec.template.spec.containers.runner.env.BET2428_PLANTED",
    "spec.template.spec.containers.runner.env.BET2428_INTENT",
    "spec.template.spec.containers.runner.env.BET2428_JOB_NAME",
    "spec.template.spec.containers.runner.env.BET2428_REPORTS",
}


def _flat(value, path="", out=None):
    out = {} if out is None else out
    if isinstance(value, dict):
        for key, item in value.items():
            _flat(item, f"{path}.{key}" if path else key, out)
    elif isinstance(value, list) and value and all(isinstance(item, dict) and "name" in item for item in value):
        for item in value:
            if path.endswith(".env"):
                out[f"{path}.{item['name']}"] = item
            else:
                _flat(item, f"{path}.{item['name']}", out)
    else:
        out[path] = value
    return out


def bet1402_job_of(session: str) -> dict:
    """BET-1402's check Job of F's run of FAST on H1, as ``submit.check`` renders it (``plan``, ``runner_config``,
    ``container_command``, ``render``), with the driver commit e68f6769c57e."""
    submit, manifests = bet1402.load("submit"), bet1402.load("manifests")
    docs = submit.documents()
    subject = {"kind": "answer", "answer": "r188", "object": FAST}
    planned = submit.plan(docs, checker="F", host="H1", subjects=[subject], commit=bet1402.COMMIT, runs_root="runs")
    config = submit.runner_config(docs.pins, "F", "H1", [p["run"] for p in planned], bet1402.COMMIT)
    prelude = submit.read_at_commit(bet1402.COMMIT, submit.PRELUDE_PATH).decode()
    shas = {name: hashlib.sha256(submit.read_at_commit(bet1402.COMMIT, f"scripts/metarocq_measurement/{name}")).hexdigest()
            for name in submit.DRIVER_FILES}
    return submit.render("bet1402-check-f-h1-e618e8", "check", manifests.job_of([p["entry"] for p in planned]), config,
                         pins=docs.pins, command=submit.container_command(prelude),
                         driver=submit.driver_env(bet1402.COMMIT, shas), session=session)


def test_differs_from_bet1402s_job_only_where_listed(tmp_path, built):
    code, ours, _ = _render(tmp_path, built)
    assert code == 0
    theirs = bet1402_job_of(SESSION)
    mine, others = _flat(ours), _flat(theirs)
    differing = {path for path in mine.keys() | others.keys() if mine.get(path, "<absent>") != others.get(path, "<absent>")}
    assert differing == DIFFERS_FROM_BET1402
    assert theirs["spec"]["activeDeadlineSeconds"] == 21580 and ours["spec"]["activeDeadlineSeconds"] == 2103


def test_render_batch_slow_declaration_and_instance_type(tmp_path, built):
    objects = [name for name, row in ROWS.items() if row["verdict"]["verdict"] == "accepted"][:15]
    code, manifest, out = _render(tmp_path, built, objects=objects, name="batch.json")
    assert code == 0, out
    walls = sum(max(Fraction(300), 10 * Fraction(str(ROWS[name]["wall_seconds"]))) for name in objects)
    assert manifest["spec"]["activeDeadlineSeconds"] == math.ceil(1800 + walls)
    assert [run["object"] for run in _config(manifest)["runs"]] == objects
    code, manifest, _ = _render(tmp_path, built, objects=(SLOW,), name="slow.json")
    assert (code, manifest["spec"]["activeDeadlineSeconds"]) == (0, 19780 + 1800)
    code, _, out = _render(tmp_path, built, objects=(SLOW, FAST), name="slow-and-fast.json")
    assert code == 1 and "D9" in out
    code, manifest, out = _render(tmp_path, built, "--declaration", DECL, kind="declaration",
                                  profile="perf", name="decl.json")
    assert code == 0, out
    run = _config(manifest)["runs"][0]
    assert (run["caps"]["time_seconds"], run["profile"], run["probe_run"]) == (
        7200, "perf", f"{F[:12]}-{FAST}-object-none-none-cap19780")
    assert run["run_id"] == cr.run_id(F, FAST, "declaration", DECL, "perf", 7200, sample=1)
    assert manifest["spec"]["activeDeadlineSeconds"] == 9000
    code, _, out = _render(tmp_path, built, "--declaration", "not_qualified", kind="declaration", name="bad.json")
    assert code == 1 and "--declaration" in out
    code, _, out = _render(tmp_path, built, "--declaration", DECL, kind="declaration",
                           objects=(FAST, OTHER), name="two-decl.json")
    assert code == 1 and "D9" in out
    code, manifest, _ = _render(tmp_path, built, "--instance-type", name="it.json")
    assert manifest["spec"]["template"]["spec"]["nodeSelector"] == {
        "cloud.google.com/compute-class": "grade", "node.kubernetes.io/instance-type": "n2-highmem-80"}
    code, _, out = _render(tmp_path, built, "--instance-type", objects=(UNKNOWN_TYPE,), name="it2.json")
    assert code == 1 and "unknown" in out
    code, manifest, _ = _render(tmp_path, built, "--planted-cap", "60", name="cap.json")
    assert "affinity" not in manifest["spec"]["template"]["spec"]
    assert _config(manifest)["runs"][0]["caps"]["time_seconds"] == 60


# --- plan.md v23: independent samples, the identity rows through the renderer -----------------------------------

SAMPLE_MANIFEST_ROWS = (
    "I1: --sample omitted: sample 1, the historical run id and directory",
    "I2: --sample 1: the manifest of I1, byte for byte",
    "I3: --sample 2 and 3: two other run ids and directories, the same inputs and caps",
    "I3: a declaration run of sample 2 names the full-object probe of sample 1",
    "I4: --sample 0, -1, empty, 1.5, nan, inf, true, x, +2 or 02",
    "I4: make_runs given 0, -1, True, None, empty text, 1.5, NaN, infinity or the text 2",
    "I5: the rendered config without its sample, or with another, read by the pod's parse_config",
    "I6: --probe-run of a malformed suffix, of -sample1 or of another form; a config of another format",
    "I7: run ids of 199 and 200 bytes",
    "I8: a run id of 201 bytes",
)


@pytest.mark.parametrize("row", SAMPLE_MANIFEST_ROWS, ids=SAMPLE_MANIFEST_ROWS)
def test_sample_manifest_table(tmp_path, built, row):
    """plan.md v23's identity rows I1 to I8 through ``render_job.main`` (``--sample``), each rendered Job's annotation
    ``theorem.dev/bench-run-ids`` read back through ``ledger._run_ids`` as opaque text; the pod's rows I9 to I15 are
    ``test_check_run.py``'s. Each refusal names ``sample`` or the run id's precise cause."""
    if row.startswith(("I1", "I2")):
        code, manifest, out = _render(tmp_path, built, name="omitted.json")
        assert code == 0, out
        assert [(run["run_id"], run["sample"]) for run in _config(manifest)["runs"]] == [(HISTORICAL_RUN_ID, 1)]
        assert ledger._run_ids(manifest) == [HISTORICAL_RUN_ID]
        assert [line for line in out.splitlines() if line.startswith("run ")] == [
            f"run {HISTORICAL_RUN_ID}: sample 1, caps {{'time_seconds': 19780, 'memory_bytes': 126976000000}}, run "
            f"directory gs://theorem-build-io/results/BET-2428/bench/run-dirs/{HISTORICAL_RUN_ID}/"]
        if row.startswith("I2"):
            code, _, out = _render(tmp_path, built, "--sample", "1", name="one.json")
            assert code == 0, out
            assert (tmp_path / "one.json").read_bytes() == (tmp_path / "omitted.json").read_bytes()
    elif row.startswith("I3: --sample 2"):
        _, first, _ = _render(tmp_path, built, name="s1.json")
        dirs = {cr.run_dir(HISTORICAL_RUN_ID)}
        for sample in (2, 3):
            code, manifest, out = _render(tmp_path, built, "--sample", str(sample), name=f"s{sample}.json")
            assert code == 0, out
            run = _config(manifest)["runs"][0]
            assert (run["run_id"], run["sample"]) == (f"{HISTORICAL_RUN_ID}-sample{sample}", sample)
            assert ledger._run_ids(manifest) == [run["run_id"]]
            mine, base = _flat(manifest), _flat(first)
            assert {path for path in mine.keys() | base.keys() if mine.get(path) != base.get(path)} == {
                "metadata.annotations.theorem.dev/bench-run-ids", "spec.template.spec.containers.runner.env.BET2428_CONFIG"}
            config, config1 = _config(manifest), _config(first)
            assert {**config, "runs": None} == {**config1, "runs": None}
            assert {**run, "run_id": None, "sample": None} == {**config1["runs"][0], "run_id": None, "sample": None}
            dirs.add(cr.run_dir(run["run_id"]))
        assert len(dirs) == 3
    elif row.startswith("I3: a declaration"):
        code, manifest, out = _render(tmp_path, built, "--declaration", DECL, "--sample", "2", kind="declaration",
                                      name="d2.json")
        assert code == 0, out
        run = _config(manifest)["runs"][0]
        assert (run["probe_run"], run["sample"]) == (HISTORICAL_RUN_ID, 2)
        assert run["run_id"] == cr.run_id(F, FAST, "declaration", DECL, "none", 7200, sample=1) + "-sample2"
        assert ledger._run_ids(manifest) == [run["run_id"]]
    elif row.startswith("I4: --sample"):
        for index, value in enumerate(("0", "-1", "", "1.5", "nan", "inf", "true", "x", "+2", "02")):
            code, manifest, out = _render(tmp_path, built, f"--sample={value}", name=f"bad{index}.json")
            assert (code, manifest, out) == (1, None, f"refused: --sample: sample {value!r} is not a whole number of 1 or more\n")
            assert not (tmp_path / f"bad{index}.json").exists()
    elif row.startswith("I4: make_runs"):
        staged = rj.staged_files()
        build = rj.Build(BUILD_OBJECT, BUILD_SHA, "results/BET-1402/builds/H1-F/build.json",
                         hashlib.sha256(BUILD_JSON).hexdigest(), F)
        for value in (0, -1, True, None, "", 1.5, float("nan"), float("inf"), "2"):
            with pytest.raises(rj.Refused) as refused:
                rj.make_runs([FAST], kind="object", profile="none", declaration=None, probe_run=None, planted_cap=None,
                             build=build, entries=cr.read_objects(staged["objects.json"]), rows=ROWS, sample=value)
            assert str(refused.value) == f"--sample: sample {value!r} is not a whole number of 1 or more"
    elif row.startswith("I5"):
        code, manifest, out = _render(tmp_path, built, "--sample", "2", name="s2.json")
        assert code == 0, out
        doc = json.loads(_env(manifest)[cr.CONFIG_ENV]["value"])
        rid = f"{HISTORICAL_RUN_ID}-sample2"
        run = doc["runs"][0]
        without = {key: value for key, value in run.items() if key != "sample"}
        for runs, form, reason in (
                ([without], 2, "run 0 has no sample: each run of config format 2 gives its own"),
                ([{**run, "sample": 3}], 2, f"run 0: sample 3 disagrees with run id '{rid}', whose sample is 2"),
                ([without], 1, f"run 0: sample 1 disagrees with run id '{rid}', whose sample is 2")):
            with pytest.raises(cr.ConfigRefused) as refused:
                cr.parse_config(json.dumps({**doc, "format": form, "runs": runs}))
            assert str(refused.value) == reason
        code, manifest, out = _render(tmp_path, built, name="s1.json")
        assert code == 0, out
        doc = json.loads(_env(manifest)[cr.CONFIG_ENV]["value"])
        bare = {key: value for key, value in doc["runs"][0].items() if key != "sample"}
        with pytest.raises(cr.ConfigRefused) as refused:
            cr.parse_config(json.dumps({**doc, "runs": [bare]}))
        assert str(refused.value) == "run 0 has no sample: each run of config format 2 gives its own"
    elif row.startswith("I6"):
        for index, (probe, reason) in enumerate((
                (f"{HISTORICAL_RUN_ID}-sample", "its suffix -sample is not -sample<N> of a whole number N without leading zeros"),
                (f"{HISTORICAL_RUN_ID}-sample0", "its suffix -sample0 is not -sample<N> of a whole number N without leading zeros"),
                (f"{HISTORICAL_RUN_ID}-sample02", "its suffix -sample02 is not -sample<N> of a whole number N without leading zeros"),
                (f"{HISTORICAL_RUN_ID}-sample1", "sample 1's run id has no suffix, never -sample1"))):
            code, manifest, out = _render(tmp_path, built, "--declaration", DECL, "--probe-run", probe, kind="declaration",
                                          name=f"p{index}.json")
            assert (code, manifest, out) == (1, None, f"refused: --probe-run: run id {probe!r}: {reason}\n")
        other = f"{HISTORICAL_RUN_ID}-other"
        code, _, out = _render(tmp_path, built, "--declaration", DECL, "--probe-run", other, kind="declaration", name="o.json")
        assert (code, out) == (1, f"refused: --probe-run: run id {other!r} is not of run_id's form\n")
        code, manifest, _ = _render(tmp_path, built, name="f.json")
        doc = json.loads(_env(manifest)[cr.CONFIG_ENV]["value"])
        for form in (3, 0, "2", True, None):
            with pytest.raises(cr.ConfigRefused) as refused:
                cr.parse_config(json.dumps({**doc, "format": form}))
            assert str(refused.value) == f"BET2428_CONFIG's format {form!r} is not 1 or 2"
    elif row.startswith("I7"):
        for length in (199, 200):
            sample = sample_of_length(HISTORICAL_RUN_ID, length)
            code, manifest, out = _render(tmp_path, built, "--sample", str(sample), name=f"len{length}.json")
            assert code == 0, out
            (rid,) = ledger._run_ids(manifest)
            assert (rid, len(rid.encode()), _config(manifest)["runs"][0]["sample"]) == (
                f"{HISTORICAL_RUN_ID}-sample{sample}", length, sample)
    else:
        sample = sample_of_length(HISTORICAL_RUN_ID, 201)
        rid = f"{HISTORICAL_RUN_ID}-sample{sample}"
        code, manifest, out = _render(tmp_path, built, "--sample", str(sample), name="len201.json")
        assert (code, manifest, out) == (1, None, f"refused: the run id of {FAST}, sample {sample}: run id {rid!r} (201 "
                                                  "bytes) is not a run directory's name of at most 200 bytes\n")


@pytest.mark.parametrize(
    "change, reason",
    [
        ("absent", "absent or empty"),
        ("another image", "H1's image"),
        ("no commit", "a commit"),
    ],
)
def test_render_refuses_a_build_json_of_another_form(tmp_path, bucket, store, change, reason):
    record = json.loads(BUILD_JSON)
    if change == "another image":
        record["host_image_digest"] = "sha256:" + "0" * 64
    elif change == "no commit":
        record["commit"] = "F"
    if change != "absent":
        store["results/BET-1402/builds/H1-F/build.json"] = json.dumps(record).encode()
    code, manifest, out = _render(tmp_path, bucket)
    assert (code, manifest) == (1, None) and reason in out


def test_stage_writes_each_file_create_only(tmp_path, built, store):
    code, manifest, out = _render(tmp_path, built, "--stage")
    assert code == 0, out
    staged = rj.staged_files()
    wanted = {cr.driver_object(hashlib.sha256(body).hexdigest(), name): body for name, body in staged.items()}
    assert {name: store[name] for name in wanted} == wanted and len(wanted) == 6
    assert out.count("staged gs://theorem-build-io/in/bet/bet2428/driver/") == 6
    code, _, out = _render(tmp_path, built, "--stage", name="again.json")
    assert code == 0 and out.count("there already, same bytes") == 6
    name = cr.driver_object(hashlib.sha256(staged["runner.py"]).hexdigest(), "runner.py")
    store[name] = b"other bytes\n"
    code, manifest, out = _render(tmp_path, built, "--stage", name="other.json")
    assert (code, manifest) == (1, None) and "holds other bytes" in out


def test_post_cutover_render(tmp_path, built):
    argv = ["--object", FAST, "--kind", "object", "--profile", "none", "--build-tarball", BUILD_OBJECT,
            "--build-sha256", BUILD_SHA, "--reports", "post-cutover", "--session", SESSION, "--out", str(tmp_path / "p.json")]
    text = io.StringIO()
    assert rj.main(argv, bucket=built, new_intent=lambda: INTENT, out=text) == 0
    manifest = json.loads((tmp_path / "p.json").read_bytes())
    assert _env(manifest)["BET2428_REPORTS"]["value"] == "results/BET-2428/bench/post-cutover/"
    assert "not through ledger.py create" in text.getvalue()


def test_render_never_writes_over_a_file(tmp_path, built):
    (tmp_path / "job.json").write_text("kept")
    code, _, out = _render(tmp_path, built)
    assert code == 1 and "never written twice" in out and (tmp_path / "job.json").read_text() == "kept"


# --- the bootstrap -----------------------------------------------------------------------------------------------


def _bootstrap():
    namespace = {"__name__": "bootstrap_test"}
    exec(compile(rj.BOOTSTRAP, "bootstrap", "exec"), namespace)
    return namespace


def test_bootstrap_constants_are_check_runs():
    namespace = _bootstrap()
    assert namespace["DEST"] == cr.DRIVER_DIR and namespace["REQUIRED"] == cr.CODE_FILES
    assert cr.FETCHED in rj.BOOTSTRAP and '"-I"' in rj.BOOTSTRAP


@pytest.mark.parametrize(
    "answers, code, sleeps",
    [
        ({}, 0, []),
        ({"check_run.py": [404, 404, 404]}, 4, []),
        ({"podreport.py": [OSError("reset")] * 3}, 4, [10, 20]),
        ({"podreport.py": [b"other bytes\n"]}, 5, []),
        ({"runner.py": [OSError("reset"), (200, None)]}, 0, [10]),
    ],
    ids=["all at their sha256", "check_run.py absent", "podreport.py not downloaded", "podreport.py other sha256",
         "runner.py on its second try"],
)
def test_bootstrap_fetch_all(tmp_path, built, answers, code, sleeps):
    _, manifest, _ = _render(tmp_path, built)
    config = _config(manifest)
    staged = rj.staged_files()
    by_object = {entry["object"]: (name, list(answers.get(name, []))) for name, entry in config["driver"].items()}
    slept = []

    def fetch(bucket, name):
        assert bucket == "theorem-build-io"
        driver_name, queue = by_object[name]
        answer = queue.pop(0) if queue else (200, None)
        if isinstance(answer, BaseException):
            raise answer
        if answer == 404:
            return 404, b""
        if isinstance(answer, bytes):
            return 200, answer
        return 200, staged[driver_name]

    dest = tmp_path / "driver"
    assert _bootstrap()["fetch_all"](config, str(dest), fetch, slept.append) == code
    assert slept == sleeps
    if code == 0:
        assert {name: (dest / name).read_bytes() for name in cr.DRIVER_FILES} == {name: staged[name] for name in cr.DRIVER_FILES}
        assert json.loads((dest / cr.FETCHED).read_text()) == {name: {"status": 200} for name in cr.DRIVER_FILES}
        assert cr.driver_refusal(str(dest), config["driver"]) is None


def test_container_command_refuses_a_prelude_without_its_end():
    with pytest.raises(host_ops.Refused, match="prelude"):
        host_ops.container_command("#!/bin/sh\nset -eu\n", rj.BOOTSTRAP)


def test_check_cli_renders_without_sibling_renderers(tmp_path):
    from test_publication import minimal_checkout

    checkout = minimal_checkout(tmp_path, "render_job.py")
    path = tmp_path / "job.json"
    argv = ["--object", FAST, "--kind", "object", "--profile", "none", "--build-tarball", BUILD_OBJECT,
            "--build-sha256", BUILD_SHA, "--reports", "pre-drivers", "--session", SESSION, "--out", str(path)]
    program = (
        "import render_job, sys\n"
        f"store = {{'results/BET-1402/builds/H1-F/build.json': {BUILD_JSON!r}}}\n"
        "class Bucket:\n"
        " def read(self, name): return store.get(name)\n"
        " def list(self, prefix): return [name for name in store if name.startswith(prefix)]\n"
        f"sys.exit(render_job.main({argv!r}, bucket=Bucket()))\n"
    )
    done = subprocess.run([sys.executable, "-c", program], capture_output=True, text=True, timeout=120,
                          stdin=subprocess.DEVNULL, cwd=tmp_path, env={**os.environ, "PYTHONPATH": str(checkout)})
    assert (done.returncode, done.stderr) == (0, ""), done.stdout
    job = json.loads(path.read_bytes())
    assert _config(job)["build"]["object"] == BUILD_OBJECT


#: The build output folders of ``host_ops.build_output``: the ordinary build, the schedule capture and the pre-force
#: census capture (plan.md v31, G1, row B8), each with and without the test-suite.
BUILD_FOLDERS = {"build": {}, "schedule capture": {"schedule_capture": True},
                 "preforce capture": {"preforce_capture": True}}


@pytest.mark.parametrize("capture", list(BUILD_FOLDERS))
@pytest.mark.parametrize("suite", [False, True])
@pytest.mark.parametrize("layout", ["legacy", "reference"])
def test_build_reader_resolves_one_complete_attempt(tmp_path, bucket, store, suite, capture, layout):
    import publication
    from test_publication import COMMIT, Store, files

    prefix = host_ops.build_output(COMMIT, suite, **BUILD_FOLDERS[capture])
    artifacts = files(tmp_path, "build")
    if layout == "legacy":
        for name, path in artifacts.items():
            store[f"{prefix}/{name}"] = path.read_bytes()
        winner = prefix
    else:
        winner = publication.publish(Store(bucket), prefix, "build.json", COMMIT, artifacts, attempt="winner")
        store[prefix + "/metarocq.tar.gz"] = b"historical partial tarball"
    sha = hashlib.sha256(artifacts["metarocq.tar.gz"].read_bytes()).hexdigest()
    read = rj.read_build(bucket, prefix + "/metarocq.tar.gz", sha)
    assert read == rj.read_build(bucket, winner + "/metarocq.tar.gz", sha)
    assert (read.object, read.build_json_object, read.commit) == (
        winner + "/metarocq.tar.gz", winner + "/build.json", COMMIT)


@pytest.mark.parametrize("capture", list(BUILD_FOLDERS))
@pytest.mark.parametrize("suite", [False, True])
@pytest.mark.parametrize("layout", ["legacy", "reference"])
def test_build_reader_refuses_other_commit(tmp_path, bucket, store, suite, capture, layout):
    import publication
    from test_publication import COMMIT, Store, files

    expected = "2" * 40
    prefix = host_ops.build_output(expected, suite, **BUILD_FOLDERS[capture])
    artifacts = files(tmp_path, "build")
    if layout == "legacy":
        store[prefix + "/build.json"] = artifacts["build.json"].read_bytes()
        reason = f"build.json: completion record is not of commit {expected}"
    else:
        publication.publish(Store(bucket), prefix, "build.json", COMMIT, artifacts, attempt="winner")
        reason = f"{prefix}/complete.json: reference is of commit {COMMIT}, not {expected}"
    with pytest.raises(publication.Refused) as refused:
        rj.read_build(bucket, prefix + "/metarocq.tar.gz", "a" * 64)
    assert str(refused.value) == reason
