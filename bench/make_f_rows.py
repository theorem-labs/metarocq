#!/usr/bin/env python3
"""Make ``f_rows.json`` of the private fixture store: F's 60 rows (plan.md v20, 5.2, 5.12, C3), from BET-1402's run
records of F on H1.

Inputs: the run directories ``f-h1-r188-<object>/`` of ``gs://theorem-build-io/results/BET-1402/runs/`` (each with its
one pod directory: ``record.json``, ``output.txt``, the check file, ``done.json``; ``--runs``, default the store's
``f-runs/``), BET-1402's Job records ``results/BET-1402/jobs/<job>.json`` (``--jobs``, default the store's
``f-jobs/``; ``private_fixtures.root()``), and ``answers/r188/objects.json`` of grading-tools at ``bet1402.COMMIT`` (``git show``;
its sha256 must be ``check_run.OBJECTS_SHA256``). One row per object, in ``objects.json``'s order: its run id, Job and
pod; F's verdict by BET-1402's T1 (``outcome.run_verdict`` over the record's raw facts and the whole ``output.txt``, as
``records.read_run`` gives it); wall and CPU seconds and ``memory.peak``; the caps; the exit status and
``timer_fired``; the node; the instance type of its pod in the Job record (C3; ``unknown`` where it is null); the check
file's sha256; the object's entry of ``objects.json``; and the sha256 of the record's bytes. A record of another run,
commit, build or object, a check file or output whose sha256 is not the record's, or a Job record that does not list
the pod, stops the maker (exit 1, ``refused: <reason>``).

    python3 bench/make_f_rows.py [--runs DIR] [--jobs DIR] --out <the store's source>/f_rows.json

The file names the r188 answer's content, which the public repository's leak check refuses: it lives in the private
fixture store (``private_fixtures.py``), never in ``bench/``.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import sys
from pathlib import Path

BENCH = Path(__file__).resolve().parent
if __name__ == "__main__":  # run as a script: its siblings are in bench/
    sys.path.insert(1, str(BENCH))

import bet1402  # noqa: E402
import check_run  # noqa: E402
import podreport  # noqa: E402
import private_fixtures  # noqa: E402


#: The store's folders of F's run directories and Job records.
RUNS, JOBS = "f-runs", "f-jobs"
OBJECTS_PATH = "scripts/metarocq_measurement/answers/r188/objects.json"
RUN_PREFIX = "f-h1-r188-"
F_COMMIT = "66799c56d6f73adcaef876c1328b96e2180c5837"
F_BUILD_SHA256 = "a29607a091b449933e78385310f5812dc82271784930c20ce91c3cf80f7e0b6c"
SOURCE = {
    "answer": "r188",
    "checker": "F",
    "host": "H1",
    "commit": F_COMMIT,
    "build_tarball_sha256": F_BUILD_SHA256,
    "tree_sha256": check_run.TREE_SHA256,
    "objects_json_sha256": check_run.OBJECTS_SHA256,
    "driver_commit": bet1402.COMMIT,
    "runs": "gs://theorem-build-io/results/BET-1402/runs/f-h1-r188-<object>/",
    "jobs": "gs://theorem-build-io/results/BET-1402/jobs/<job>.json",
}


class Refused(Exception):
    """A record that is not F's record of its object: the message names it."""


def _sha256(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def _pod_dir(run_dir: Path) -> Path:
    pods = [path for path in run_dir.iterdir() if path.is_dir() and path.name != "jobs"] if run_dir.is_dir() else []
    if len(pods) != 1 or not (pods[0] / "done.json").is_file():
        raise Refused(f"{run_dir} does not hold one pod directory with done.json")
    return pods[0]


def row_of(name: str, entry: dict, runs: Path, jobs: Path, outcome) -> dict:
    """F's row of the object ``name`` (the module docstring)."""
    run_id = RUN_PREFIX + name
    pod_dir = _pod_dir(runs / run_id)
    data = (pod_dir / "record.json").read_bytes()
    record = json.loads(data)
    subject = {"kind": "answer", "answer": "r188", "object": name}
    facts = (record.get("run_id"), record.get("pod"), record.get("subject"), record.get("checker"), record.get("host"),
             record.get("commit"), record.get("build"), (record.get("setup") or {}).get("answer"))
    want = (run_id, pod_dir.name, subject, "F", "H1", F_COMMIT, {"kind": "tarball", "tarball_sha256": F_BUILD_SHA256}, "ok")
    if facts != want:
        raise Refused(f"{pod_dir}/record.json is not F's record of {name} on H1 with F's build: {facts}")
    raw, measure = record["raw"], record["measure"]
    check = pod_dir / "bet1402_check.v"
    if _sha256(check.read_bytes()) != record["check_file_sha256"]:
        raise Refused(f"{check} is not the check file the record names")
    output = (pod_dir / "output.txt").read_bytes()
    if _sha256(output) != raw["output_sha256"]:
        raise Refused(f"{pod_dir}/output.txt is not the output the record names")
    verdict = outcome.run_verdict(
        raw["exit_status"],
        output.decode("utf-8", "replace"),
        outcome.reached_time_cap(raw["timer_fired"], raw["child_exit_seen_first"]),
        outcome.oom_killed(raw["memory_events_local_before"], raw["memory_events_local_after"]),
        True,
    )
    job = pod_dir.name.rsplit("-", 1)[0]
    job_record = json.loads((jobs / f"{job}.json").read_bytes())
    pods = [pod for pod in job_record.get("pods", []) if pod.get("name") == pod_dir.name]
    if job_record.get("job") != job or job_record.get("run_ids") != [run_id] or len(pods) != 1:
        raise Refused(f"{jobs}/{job}.json is not the record of the Job that ran {pod_dir.name} for {run_id}")
    return {
        "object": name,
        "run_id": run_id,
        "job": job,
        "pod": pod_dir.name,
        "verdict": {"verdict": verdict.verdict, "row": verdict.row, "lines": list(verdict.lines)},
        "wall_seconds": measure["wall_seconds"],
        "cpu_seconds": measure["cpu_seconds"],
        "memory_peak_bytes": measure["memory_peak_bytes"],
        "caps": record["caps"],
        "exit_status": raw["exit_status"],
        "timer_fired": raw["timer_fired"],
        "node": record["node"],
        "instance_type": pods[0].get("instance_type") or "unknown",
        "check_file_sha256": record["check_file_sha256"],
        "object_entry": entry,
        "record_sha256": _sha256(data),
    }


def make(runs: Path | None = None, jobs: Path | None = None, objects: bytes | None = None) -> bytes:
    """The bytes of ``f_rows.json`` (``podreport.dumps``; ``check_run.read_f_rows`` reads them); ``runs`` and ``jobs``
    default to the store's (:class:`private_fixtures.Refused` when it is not fetched)."""
    if runs is None or jobs is None:
        store = private_fixtures.root()
        runs, jobs = runs or store / RUNS, jobs or store / JOBS
    if objects is None:
        submit = bet1402.load("submit")
        try:
            objects = submit.read_at_commit(bet1402.COMMIT, OBJECTS_PATH)
        except submit.Failed as error:
            raise Refused(str(error)) from None
    if _sha256(objects) != check_run.OBJECTS_SHA256:
        raise Refused(f"objects.json is not sha256 {check_run.OBJECTS_SHA256}")
    outcome = bet1402.load("outcome")
    rows = [row_of(name, entry, Path(runs), Path(jobs), outcome) for name, entry in check_run.read_objects(objects).items()]
    data = podreport.dumps({"format": check_run.FORMAT, "source": SOURCE, "objects": rows})
    check_run.read_f_rows(data)
    return data


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(prog="make_f_rows.py", description=__doc__.split("\n\n")[0])
    parser.add_argument("--runs", type=Path, help="F's run directories f-h1-r188-<object>/ (default: the store's)")
    parser.add_argument("--jobs", type=Path, help="BET-1402's Job records <job>.json (default: the store's)")
    parser.add_argument("--out", type=Path, required=True, help="f_rows.json to write")
    args = parser.parse_args(argv)
    try:
        data = make(args.runs, args.jobs)
    except (Refused, OSError, ValueError, KeyError, bet1402.Refused, private_fixtures.Refused) as refusal:
        print(f"refused: {type(refusal).__name__}: {refusal}", flush=True)
        return 1
    args.out.write_bytes(data)
    print(f"wrote {args.out} ({len(data)} bytes): sha256 {_sha256(data)}", flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
