#!/usr/bin/env python3
"""BET-2428's pre-drivers ledger: the spend evidence and the admission of every bench Job (plan.md v20, 5.11).

Owner functions, each pure over plain data (bytes of objects, the text of manager reads, ``Failed`` for a read that
failed):

- ``pod_hours(start, beats, end, deadline, *, intent, pod, job)``: one pod's hours from its time reports (rows
  P1-P12);
- ``job_record(...)``: the record that ``record-job`` writes (``record_job`` is its I/O), and
  ``hand_record_doc(...)``: a hand record (``written_by: hand``) from the bucket's reports;
- ``budget_snapshot(job_records, pod_reports, manager_jobs, intent_inventory, created_inventory, canonical_listing,
  next_manifest)``: the spent hours, the reservations and BET-1402's ``manifests.may_submit`` at ceiling 450, or the
  refusals (rows 1-24, note 2).

The I/O goes through two seams: a ``Bucket`` (``GcloudBucket``: BET-1402's ``submit.Bucket`` over ``gcloud storage``,
each call bounded) and a ``Manager`` (``KubectlManager``: ``grade_stage.kubectl`` on the MultiKueue manager, each call
bounded). Every Job of the issue is keyed by its intent id (``theorem.dev/bench-intent``); the objects of a report
folder ``<prefix>`` (``pre-drivers/`` or ``bench/post-cutover/`` below ``results/BET-2428/``) are
``intent/<id>.json``, ``created/<id>.json``, ``jobs/<id>.json``, ``jobs/<id>/manager-final.json`` and
``jobs/<id>/pods/<pod>/{start.json,end.json,beats/<seq>.json}`` (every pod object create-only: ``podreport.py`` says
why). A snapshot and a record read every object of a pods folder but the beats, then the beats of each pod that has no
``end.json`` alone: ``pod_hours`` reads no beat beside an ``end.json``, and the beats grow by one object every 30 s of
each pod. Commands: ``record-job``, ``record-ended``, ``hand-record``, ``may-create`` and ``create`` (``--help`` of
each).
"""

from __future__ import annotations

import argparse
import copy
import functools
import hashlib
import json
import math
import os
import re
import secrets
import subprocess
import sys
import tempfile
import time
from collections.abc import Callable, Iterable, Mapping
from dataclasses import dataclass
from datetime import datetime, timedelta, timezone
from pathlib import Path
from types import SimpleNamespace
from typing import NamedTuple, Protocol

import bet1402
import podreport

FORMAT = 1
ISSUE = "BET-2428"
ISSUE_LABEL = "theorem.dev/issue"
ISSUE_SELECTOR = f"{ISSUE_LABEL}={ISSUE}"
INTENT_LABEL = podreport.INTENT_LABEL
KIND_LABEL = "theorem.dev/kind"
#: The Job's annotation that names its runs: a JSON list of run ids (``run_ids`` of the record; null without it).
RUN_IDS_ANNOTATION = "theorem.dev/bench-run-ids"
BUCKET = podreport.BUCKET
ROOT = podreport.ISSUE_ROOT
FOLDERS = podreport.REPORT_FOLDERS
PRE_DRIVERS = FOLDERS[0]
#: The drivers' own ledger (BET-2432): any object there ends the pre-drivers creates (row 18).
CANONICAL = ROOT + "jobs/"
#: The create lock: under ``in/``, where the issue pod may delete (it may not delete under ``results/``).
LOCK = "in/bet/bet2428/lock"
CEILING_POD_HOURS = 450.0
NAMESPACES = ("grade", "builds-bet")
#: Both namespaces are read on the MultiKueue manager: ``grade`` as ``grade-submit@`` (its kubeconfig), ``builds-bet``
#: as the pod's own identity (``grade-submit@`` may not list it); each file names the manager by this context.
MANAGER_CONTEXT = "gke_theorem-agent-infra_us-central1_theorem-multikueue"
KUBECONFIGS = {"grade": "grade-kubeconfig", "builds-bet": "multikueue-kubeconfig"}
#: A Job has ended when one of these conditions is True (``record-job`` runs then; row 5b).
ENDED = ("Complete", "Failed")
BEAT_GRACE_SECONDS = 60
SESSION_ENV = "DISPATCH_SESSION_ID"
RUNNER, BEAT, DEADLINE = "runner", "beat", "deadline"
END_SOURCES = (RUNNER, BEAT, DEADLINE)
RECORD_JOB, HAND = "record-job", "hand"
NEVER_CREATED, UNKNOWN_OUTCOME, RAN = "never-created", "unknown-outcome", "ran"
HANDS = (NEVER_CREATED, UNKNOWN_OUTCOME, RAN)
RECORD_KEYS = frozenset(
    (
        "format",
        "intent",
        "written_by",
        "hand",
        "kind",
        "job",
        "uid",
        "namespace",
        "cluster",
        "queue",
        "active_deadline_seconds",
        "status_counts",
        "run_ids",
        "admitted",
        "start_clusters",
        "pods",
        "hours",
        "evidence",
    )
)
POD_KEYS = frozenset(("name", "start", "end", "end_source", "hours", "node", "instance_type"))
COUNT_KEYS = ("active", "succeeded", "failed")
INTENT_KEYS = frozenset(
    (
        "format",
        "issue",
        "intent",
        "namespace",
        "name",
        "generate_name",
        "active_deadline_seconds",
        "manifest_sha256",
        "written_at",
        "written_by",
    )
)
#: The most characters of a refused create's output that a ``never-created`` hand record keeps.
EVIDENCE_CHARS = 20_000
_SHA256 = re.compile(r"[0-9a-f]{64}")
_ID_FILE = re.compile(r"([0-9a-f]{12})\.json")
_JOBS_RECORD = re.compile(r"([0-9a-f]{12})\.json")
_JOBS_FINAL = re.compile(r"([0-9a-f]{12})/manager-final\.json")
_JOBS_POD_OBJECT = re.compile(r"([0-9a-f]{12})/pods/([^/]+)/(.+)")
_POD_OBJECT = re.compile(r"([^/]+)/(.+)")
#: The objects that ``read_all(..., without_beats=True)`` leaves out: those below a ``beats/`` folder, matched against
#: their path below the folder read (``gcloud storage rsync --exclude`` takes a Python regex of that relative path).
#: It must not start with ``^``: gcloud reads a list flag that starts with ``^`` as ``^DELIM^values`` (measured: an
#: exclude ``^(.*/)?<pod>/[^/]*$`` excluded nothing, ``.*/<pod>/.*`` excluded that pod's objects).
BEATS_EXCLUDE = r".*/beats/[^/]+$"

ENV_INTENT = {
    "name": podreport.INTENT_ENV,
    "valueFrom": {"fieldRef": {"fieldPath": f"metadata.labels['{INTENT_LABEL}']"}},
}
ENV_JOB_NAME = {
    "name": podreport.JOB_NAME_ENV,
    "valueFrom": {"fieldRef": {"fieldPath": f"metadata.labels['{podreport.JOB_NAME_LABEL}']"}},
}
POD_ENV_NAMES = (podreport.INTENT_ENV, podreport.JOB_NAME_ENV, podreport.REPORTS_ENV)


@dataclass(frozen=True)
class Failed:
    """A read that failed, as a value: its service error word for word."""

    error: str


class Refused(Exception):
    """A rule refused: the message names the Job, pod, object or namespace, and the cause."""


class RecordRefused(Refused):
    """A Job record that ``budget_snapshot`` refuses, by its row (9 or 10)."""

    def __init__(self, row: str, reason: str):
        super().__init__(reason)
        self.row = row


class BucketError(Exception):
    """A bucket call that failed: gcloud's own error."""


class ManagerError(Exception):
    """A manager call that failed: kubectl's own error."""


class Bucket(Protocol):
    def list(self, prefix: str) -> list[str]:
        """The names of the objects below ``prefix`` (none: an empty list)."""

    def read_all(self, prefix: str, *, without_beats: bool) -> dict[str, bytes]:
        """Every object below ``prefix``, by name, with its bytes (none: an empty dict); with ``without_beats``, no
        object below a ``beats/`` folder under ``prefix`` (:data:`BEATS_EXCLUDE`)."""

    def read(self, name: str) -> bytes | None:
        """The object's bytes, or None when there is no such object."""

    def create(self, name: str, data: bytes) -> str:
        """Create the object (never a replace): ``created``; ``same`` or ``other`` when one is there already."""

    def delete(self, name: str) -> None: ...


class Manager(Protocol):
    def jobs(self, namespace: str, selector: str) -> str:
        """The text of ``kubectl get jobs -l <selector> -o json`` in the namespace, on the manager."""

    def workload(self, namespace: str, job: dict) -> dict | None:
        """The manager Workload of the Job (by ``kueue.x-k8s.io/job-uid``), or None."""

    def dry_run(self, namespace: str, path: Path) -> str:
        """What ``kubectl create --dry-run=server -f <path>`` prints as ``.spec.managedBy``."""

    def create(self, namespace: str, path: Path) -> str:
        """The output of ``kubectl create -f <path> -o json``."""


@functools.cache
def _m() -> SimpleNamespace:
    """BET-1402's modules, loaded once a process through ``bet1402.load``."""
    return SimpleNamespace(
        manifests=bet1402.load("manifests"),
        records=bet1402.load("records"),
        pins=bet1402.load("pins"),
        multikueue=bet1402.load("grade_stage.multikueue"),
    )


def _positive_int(value: object) -> bool:
    return isinstance(value, int) and not isinstance(value, bool) and value > 0


def _name(value: object) -> bool:
    return isinstance(value, str) and bool(value.strip())


def _optional_name(value: object) -> bool:
    return value is None or _name(value)


def _hours_value(value: object) -> bool:
    """Whether ``value`` is a count of hours: an int or a float, not a bool, 0 or more, that a float holds as a finite
    value. An int beyond the float range is not one (``math.isfinite`` raises for it)."""
    if isinstance(value, bool) or not isinstance(value, (int, float)):
        return False
    try:
        finite = math.isfinite(value)
    except OverflowError:
        return False
    return finite and value >= 0


def _sum_hours(hours: Iterable[float], what: str) -> float:
    """The sum of counts of hours by ``math.fsum``. :class:`Refused`, naming ``what``, when no finite float represents
    the sum: ``math.fsum`` raises ``OverflowError`` there."""
    try:
        return math.fsum(hours)
    except OverflowError:
        raise Refused(f"{what} sum to hours outside the finite numeric range") from None


def _time(text: str, what: str) -> datetime:
    if not isinstance(text, str) or not podreport.TIME.fullmatch(text):
        raise Refused(f"{what} {text!r} is not of the form YYYY-MM-DDTHH:MM:SSZ")
    try:
        return datetime.strptime(text, podreport.TIME_FORMAT).replace(tzinfo=timezone.utc)
    except ValueError:
        raise Refused(f"{what} {text!r} is no time") from None


def _format_time(moment: datetime) -> str:
    return moment.strftime(podreport.TIME_FORMAT)


# --- the layout of a report folder --------------------------------------------------------------------------------


def check_folder(prefix: str) -> None:
    if prefix not in FOLDERS:
        raise Refused(f"the report folder {prefix!r} is not one of {', '.join(FOLDERS)}")


def check_intent_id(intent_id: object) -> None:
    if not isinstance(intent_id, str) or not podreport.INTENT_ID.fullmatch(intent_id):
        raise Refused(f"{intent_id!r} is not an intent id (12 lower-case hex digits)")


def intent_object(prefix: str, intent_id: str) -> str:
    return f"{ROOT}{prefix}intent/{intent_id}.json"


def created_object(prefix: str, intent_id: str) -> str:
    return f"{ROOT}{prefix}created/{intent_id}.json"


def record_object(prefix: str, intent_id: str) -> str:
    return f"{ROOT}{prefix}jobs/{intent_id}.json"


def manager_final_object(prefix: str, intent_id: str) -> str:
    return f"{ROOT}{prefix}jobs/{intent_id}/manager-final.json"


def pods_folder(prefix: str, intent_id: str) -> str:
    return podreport.PODS_FOLDER.format(prefix=ROOT + prefix, intent=intent_id)


def _rest(name: str, folder: str, what: str) -> str:
    if not name.startswith(folder):
        raise Refused(f"{what}: {name} is not below {folder}")
    return name[len(folder) :]


def split_ids(objects: Mapping[str, object], folder: str, what: str) -> dict[str, object]:
    """The objects of ``intent/`` or ``created/`` by intent id: each must be ``<folder><id>.json``."""
    found = {}
    for name, value in objects.items():
        matched = _ID_FILE.fullmatch(_rest(name, folder, what))
        if matched is None:
            raise Refused(f"{what}: {name} is not <intent id>.json")
        found[matched.group(1)] = value
    return found


def pod_object_name(rest: str) -> bool:
    """Whether ``rest`` names an object of a pod's folder: ``start.json``, ``end.json``, a beat
    (``podreport.beat_seq``) or the legacy ``beat.json`` (``podreport.LEGACY_BEAT``)."""
    return rest in (podreport.START, podreport.END, podreport.LEGACY_BEAT) or podreport.beat_seq(rest) is not None


def _pod_object(pod: str, rest: str, name: str, what: str) -> None:
    if not podreport.POD_NAME.fullmatch(pod) or not pod_object_name(rest):
        raise Refused(f"{what}: {name} is not a pod's start.json, end.json or beats/<seq>.json")


def split_pods(objects: Mapping[str, object], folder: str, what: str) -> dict[str, dict[str, object]]:
    """The objects of one Job's ``pods/`` folder by pod, then by their name in the pod's folder."""
    found: dict[str, dict[str, object]] = {}
    for name, value in objects.items():
        matched = _POD_OBJECT.fullmatch(_rest(name, folder, what))
        if matched is None:
            raise Refused(f"{what}: {name} is not a pod's start.json, end.json or beats/<seq>.json")
        pod, rest = matched.groups()
        _pod_object(pod, rest, name, what)
        found.setdefault(pod, {})[rest] = value
    return found


class JobsFolder(NamedTuple):
    records: dict
    finals: dict
    reports: dict


def split_jobs(objects: Mapping[str, object], folder: str, what: str) -> JobsFolder:
    """The objects of ``jobs/``: each Job's record, ``manager-final.json`` and pod objects, by intent id."""
    records, finals, reports = {}, {}, {}
    for name, value in objects.items():
        rest = _rest(name, folder, what)
        if matched := _JOBS_RECORD.fullmatch(rest):
            records[matched.group(1)] = value
        elif matched := _JOBS_FINAL.fullmatch(rest):
            finals[matched.group(1)] = value
        elif matched := _JOBS_POD_OBJECT.fullmatch(rest):
            intent_id, pod, pod_rest = matched.groups()
            _pod_object(pod, pod_rest, name, what)
            reports.setdefault(intent_id, {}).setdefault(pod, {})[pod_rest] = value
        else:
            raise Refused(f"{what}: {name} is no Job record, manager-final.json or pod report")
    return JobsFolder(records, finals, reports)


def split_pod(found: Mapping[str, object]) -> tuple[object, dict, object]:
    """``(start, beats, end)`` of one pod's objects (by their name in its folder): ``start.json``'s and ``end.json``'s
    values, None for one absent, and every other object (its beats, and a legacy ``beat.json``) by name."""
    beats = {name: value for name, value in found.items() if name not in (podreport.START, podreport.END)}
    return found.get(podreport.START), beats, found.get(podreport.END)


# --- the documents ------------------------------------------------------------------------------------------------


def _text(raw: object, what: str) -> str:
    if not isinstance(raw, bytes):
        raise Refused(f"{what}: not the bytes of an object")
    try:
        return raw.decode("utf-8")
    except UnicodeDecodeError:
        raise Refused(f"{what}: unreadable (not UTF-8)") from None


def _document(raw: object, what: str) -> dict:
    """The JSON object with ``"format": 1`` of an object's bytes (BET-1402's ``pins.read_document``)."""
    try:
        return _m().pins.read_document(what, _text(raw, what))
    except ValueError as error:
        raise Refused(str(error)) from None


def _report(raw: object, report: str, keys: frozenset, time_key: str, *, intent: str, pod: str, job: str) -> dict:
    """``start.json`` or a beat of the pod: its keys, its intent id (note 12), pod and Job, and its time."""
    doc = _document(raw, report)
    if set(doc) != keys:
        raise Refused(f"{report}: its keys are {sorted(doc)}, not {sorted(keys)}")
    if doc["intent"] != intent:
        raise Refused(f"{report}: the report of intent {doc['intent']!r}, not {intent}")
    if doc["pod"] != pod:
        raise Refused(f"{report}: the report of pod {doc['pod']!r}")
    if doc["job"] != job:
        raise Refused(f"{report}: the report of Job {doc['job']!r}, not {job}")
    _time(doc[time_key], f"{report}: {time_key}")
    return doc


def read_intent(raw: object, intent_id: str) -> dict:
    """``intent/<id>.json`` (row 24): its keys, of this issue and intent, with one of a name and a generateName, a
    positive deadline, the manifest's sha256 and the time and session that wrote it."""
    what = f"intent/{intent_id}.json"
    doc = _document(raw, what)
    if set(doc) != INTENT_KEYS:
        raise Refused(f"{what}: its keys are {sorted(doc)}, not {sorted(INTENT_KEYS)}")
    if doc["issue"] != ISSUE:
        raise Refused(f"{what}: the intent of issue {doc['issue']!r}, not {ISSUE}")
    if doc["intent"] != intent_id:
        raise Refused(f"{what}: the intent {doc['intent']!r}")
    if doc["namespace"] not in NAMESPACES:
        raise Refused(f"{what}: namespace {doc['namespace']!r} is not one of {', '.join(NAMESPACES)}")
    if sum(_name(doc[key]) for key in ("name", "generate_name")) != 1 or not all(
        doc[key] is None or _name(doc[key]) for key in ("name", "generate_name")
    ):
        raise Refused(f"{what}: it names neither one name nor one generateName")
    if not _positive_int(doc["active_deadline_seconds"]):
        raise Refused(f"{what}: activeDeadlineSeconds {doc['active_deadline_seconds']!r} is not positive")
    if not isinstance(doc["manifest_sha256"], str) or not _SHA256.fullmatch(doc["manifest_sha256"]):
        raise Refused(f"{what}: manifest_sha256 is not a sha256")
    _time(doc["written_at"], f"{what}: written_at")
    if not _name(doc["written_by"]):
        raise Refused(f"{what}: it names no writer")
    return doc


def _job_meta(job: object) -> dict:
    meta = job.get("metadata") if isinstance(job, dict) else None
    return meta if isinstance(meta, dict) else {}


def _labels(job: dict) -> dict:
    labels = _job_meta(job).get("labels")
    return labels if isinstance(labels, dict) else {}


def _intent_of(job: dict) -> object:
    return _labels(job).get(INTENT_LABEL)


def read_created(raw: object, intent_id: str) -> dict:
    """``created/<id>.json``, the create's read-back (row 20): a Job of this issue and intent with its name and UID."""
    what = f"created/{intent_id}.json"
    text = _text(raw, what)
    if not text.strip():
        raise Refused(f"{what}: empty")
    try:
        job = json.loads(text)
    except ValueError:
        raise Refused(f"{what}: not JSON") from None
    if not isinstance(job, dict) or job.get("kind") != "Job" or not _job_meta(job):
        raise Refused(f"{what}: not a Job")
    if _labels(job).get(ISSUE_LABEL) != ISSUE:
        raise Refused(f"{what}: a Job of issue {_labels(job).get(ISSUE_LABEL)!r}, not {ISSUE}")
    if not _name(_job_meta(job).get("uid")):
        raise Refused(f"{what}: a Job without a UID")
    if _intent_of(job) != intent_id:
        raise Refused(f"{what}: a Job of intent {_intent_of(job)!r}")
    if not _name(_job_meta(job).get("name")):
        raise Refused(f"{what}: a Job without a name")
    return job


def _run_ids(job: dict) -> list | None:
    annotations = _job_meta(job).get("annotations")
    text = annotations.get(RUN_IDS_ANNOTATION) if isinstance(annotations, dict) else None
    if text is None:
        return None
    try:
        run_ids = json.loads(text)
    except (TypeError, ValueError):
        run_ids = None
    if not isinstance(run_ids, list) or not all(_name(run_id) for run_id in run_ids):
        raise Refused(f"Job {_job_meta(job).get('name')}: {RUN_IDS_ANNOTATION} is not a JSON list of run ids")
    return run_ids


# --- one pod's hours (rows P1 to P12) -----------------------------------------------------------------------------


class PodHours(NamedTuple):
    """One pod's entry of a Job record, and the cluster its ``start.json`` names (not written in the entry)."""

    name: str | None
    start: str | None
    end: str | None
    end_source: str
    hours: float
    cluster: str | None = None

    def entry(self) -> dict:
        return {
            "name": self.name,
            "start": self.start,
            "end": self.end,
            "end_source": self.end_source,
            "hours": self.hours,
            "node": None,
            "instance_type": None,
        }


def _deadline(deadline: object, what: str) -> int:
    if not _positive_int(deadline):
        raise Refused(f"{what}: the Job's deadline {deadline!r} is not a positive whole number of seconds")
    return deadline


def _deadline_hours(deadline: object, what: str) -> float:
    """The Job's deadline (:func:`_deadline`, with no other bound) in hours: :class:`Refused`, naming ``what``, when no
    finite float holds them. An int divided by an int raises where the quotient is beyond the float range."""
    seconds = _deadline(deadline, what)
    try:
        return seconds / 3600
    except OverflowError:
        raise Refused(f"{what}: the Job's deadline {seconds} s in hours is outside the finite numeric range") from None


def _record_hours(hand: str | None, pods_hours: float, deadline: int, what: str) -> float:
    """The hours of a Job record from its pods' hours: those hours for a record that ``record-job`` wrote (``hand``
    None); 0 for a ``never-created`` hand record, the whole deadline for ``unknown-outcome``, and the larger of the two
    for ``ran``. Only a deadline that the record counts is turned into hours (:func:`_deadline_hours`, naming
    ``what``)."""
    if hand is None:
        return pods_hours
    if hand == NEVER_CREATED:
        return 0.0
    whole = _deadline_hours(deadline, what)
    return whole if hand == UNKNOWN_OUTCOME else max(pods_hours, whole)


def unseen_pod(deadline: int) -> PodHours:
    """A pod that the manager's Job status counts and no report shows (P5): the Job's whole deadline."""
    return PodHours(None, None, None, DEADLINE, _deadline_hours(deadline, "an unseen pod"))


def pod_hours(
    start: object, beats: Mapping[str, object], end: object, deadline: object, *, intent: str, pod: str, job: str
) -> PodHours:
    """The hours of pod ``pod`` of Job ``job`` (intent ``intent``) from its reports: ``start`` and ``end`` each its
    object's bytes, None when there is none, or :class:`Failed` for a read that failed; ``beats`` the pod's beats
    listed, by their name in its folder (``beats/<seq>.json``, ``podreport.beat_name``) to the same; ``deadline`` the
    Job's ``activeDeadlineSeconds``. The rows, as ``test_pod_hours_table`` runs them:

    - P1, P2: ``start.json`` and ``end.json``: end minus start (no beat is read beside an ``end.json``);
    - P3: ``start.json``, beats and no ``end.json``: the newest beat by ``<seq>`` plus 60 s minus start;
    - P4: ``start.json``, no beat at all and no ``end.json``: 60 s;
    - P5, P6: no ``start.json``: the Job's whole deadline (P5 for an unseen pod is :func:`unseen_pod`), refused,
      naming the pod, where no finite float holds its hours (:func:`_deadline_hours`);
    - P7: ``start.json`` empty, unreadable, malformed or of another Job, pod or intent: refused, naming the pod;
    - P8: with no ``end.json``, any beat empty, unreadable, malformed or of another Job, pod or intent, or of another
      name than ``beats/<seq>.json`` (the legacy rewritten ``beat.json`` among them): refused, naming the pod;
    - P9: with no ``end.json``, any beat before ``started_at``, or a beat whose time is earlier than the beat before it
      by ``<seq>``: refused, naming the pod;
    - P10: ``end.json`` empty, unreadable, malformed, of another Job or pod, or ending before it starts: refused;
    - P11: a read of ``start.json``, ``end.json`` or a beat failed: refused, preserving the service error;
    - P12: beats with a gap in their ``<seq>`` (a beat write that failed after the first): the newest beat written
      counts, as P3."""

    def refuse(reason: str):
        raise Refused(f"pod {pod}: {reason}")

    named = [(podreport.START, start), *sorted(beats.items()), (podreport.END, end)]
    for report, value in named:
        if isinstance(value, Failed):
            refuse(f"the read of {report} failed: {value.error}")  # P11
    started = cluster = started_text = None
    if start is not None:  # P7
        try:
            doc = _report(start, podreport.START, podreport.START_KEYS, "started_at", intent=intent, pod=pod, job=job)
        except Refused as refusal:
            refuse(str(refusal))
        if not _optional_name(doc["cluster"]):
            refuse(f"start.json: cluster {doc['cluster']!r} is neither null nor a name")
        started_text, cluster = doc["started_at"], doc["cluster"]
        started = _time(started_text, "start.json: started_at")
    end_at = ended_text = None
    if end is not None:  # P10
        try:
            text = _text(end, podreport.END)
        except Refused as refusal:
            refuse(str(refusal))
        try:
            ended_text = _m().records.runner_end(text, job=job, pod=pod).ended_at
            end_at = _time(ended_text, "end.json: ended_at")
        except (ValueError, Refused) as error:
            refuse(str(error))
        if started is not None and end_at < started:
            refuse(f"end.json: it ends at {ended_text}, before start.json's start {started_text}")
    newest = None
    if end is None and beats:
        written = []
        for name, raw in beats.items():  # P8
            seq = podreport.beat_seq(name)
            if seq is None:
                refuse(f"{name}: not a beat of the form beats/<seq>.json, so it gives no hours with no end.json")
            try:
                doc = _report(raw, name, podreport.BEAT_KEYS, "at", intent=intent, pod=pod, job=job)
            except Refused as refusal:
                refuse(str(refusal))
            written.append((seq, name, doc["at"], _time(doc["at"], f"{name}: at")))
        written.sort()
        before = None
        for _seq, name, text, moment in written:  # P9
            if started is not None and moment < started:
                refuse(f"{name}: its beat {text} is before start.json's start {started_text}")
            if before is not None and moment < before[2]:
                refuse(f"{name}: its beat {text} is earlier than the beat before it, {before[0]} of {before[1]}")
            before = (name, text, moment)
        newest = written[-1][3]  # P3, P12
    if started is None:  # P5, P6
        return PodHours(pod, None, None, DEADLINE, _deadline_hours(deadline, f"pod {pod}"))
    if end_at is not None:  # P1, P2
        return PodHours(pod, started_text, ended_text, RUNNER, (end_at - started).total_seconds() / 3600, cluster)
    stop = (started if newest is None else newest) + timedelta(seconds=BEAT_GRACE_SECONDS)  # P3, P4, P12
    return PodHours(pod, started_text, _format_time(stop), BEAT, (stop - started).total_seconds() / 3600, cluster)


# --- manager reads ------------------------------------------------------------------------------------------------


def _manager_read(manager: Manager, namespace: str, selector: str) -> str | Failed:
    try:
        return manager.jobs(namespace, selector)
    except ManagerError as error:
        return Failed(str(error))


def job_items(text: object, what: str) -> list[dict]:
    """The Jobs of one manager read (row 12): a JSON object with an ``items`` list, each a Job with its name and UID."""
    if isinstance(text, Failed):
        raise Refused(f"{what} failed: {text.error}")
    if not isinstance(text, str) or not text.strip():
        raise Refused(f"{what} is empty text")
    try:
        doc = json.loads(text)
    except ValueError as error:
        raise Refused(f"{what} is not JSON: {error}") from None
    items = doc.get("items") if isinstance(doc, dict) else None
    if not isinstance(items, list):
        raise Refused(f"{what} has no items list")
    for item in items:
        meta = _job_meta(item)
        labels = meta.get("labels", {})
        if not (_name(meta.get("name")) and _name(meta.get("uid")) and isinstance(labels, dict)):
            raise Refused(f"{what} is malformed: an item without its name, UID or labels")
    return items


def _job_name(job: dict) -> str:
    return _job_meta(job)["name"]


def _job_uid(job: dict) -> str:
    return _job_meta(job)["uid"]


def ended(job: dict) -> bool:
    """Whether the Job shows the condition ``Complete`` or ``Failed`` with status True."""
    status = job.get("status")
    conditions = status.get("conditions") if isinstance(status, dict) else None
    return any(
        isinstance(c, dict) and c.get("type") in ENDED and c.get("status") == "True"
        for c in (conditions if isinstance(conditions, list) else [])
    )


def _job_deadline(job: dict) -> object:
    spec = job.get("spec")
    return spec.get("activeDeadlineSeconds") if isinstance(spec, dict) else None


def status_counts(job: dict) -> dict:
    """``status.active``, ``succeeded`` and ``failed`` of the Job. Kubernetes leaves each count out of the status
    while it is 0 (``omitempty``), so an absent count is 0; a count of another form is refused."""
    status = job.get("status", {})
    if not isinstance(status, dict):
        raise Refused(f"Job {_job_name(job)}: its status is not an object")
    counts = {}
    for key in COUNT_KEYS:
        value = status.get(key, 0)
        if not isinstance(value, int) or isinstance(value, bool) or value < 0:
            raise Refused(f"Job {_job_name(job)}: status.{key} {value!r} is no count")
        counts[key] = value
    return counts


def select_job(text: object, intent_id: str, namespace: str) -> dict:
    """The one manager Job of the intent, from the read by its intent label: refused when the read fails, the Job is
    gone, two Jobs carry the intent (note 2), or it is labelled for another issue."""
    what = f"the manager read of the Job of intent {intent_id} (namespace {namespace})"
    items = job_items(text, what)
    if not items:
        raise Refused(f"the Job of intent {intent_id} is no longer on the manager (namespace {namespace})")
    if len(items) > 1:
        names = ", ".join(sorted(_job_name(job) for job in items))
        raise Refused(f"{len(items)} manager Jobs carry intent {intent_id}: {names} (note 2: one intent, one Job)")
    job = items[0]
    if _labels(job).get(ISSUE_LABEL) != ISSUE:
        raise Refused(f"Job {_job_name(job)} of intent {intent_id} is labelled for {_labels(job).get(ISSUE_LABEL)!r}")
    if _intent_of(job) != intent_id or _job_meta(job).get("namespace") != namespace:
        raise Refused(f"Job {_job_name(job)} is not of intent {intent_id} in namespace {namespace}")
    return job


# --- record-job ---------------------------------------------------------------------------------------------------


def _pods(reports: Mapping, deadline: int, intent_id: str, job: str) -> list[PodHours]:
    return [
        pod_hours(*split_pod(found), deadline, intent=intent_id, pod=pod, job=job)
        for pod, found in sorted(reports.items())
    ]


def _distinct_clusters(pods: list[PodHours]) -> list[str]:
    return sorted({pod.cluster for pod in pods if pod.cluster is not None})


def job_record(
    intent_id: str, *, intent: dict, created: dict | None, job: dict, workload: object, reports: object
) -> tuple[bytes, dict]:
    """``manager-final.json`` (the Job read, kept whole) and the record of an ended Job: each reported pod by
    :func:`pod_hours`, an unseen pod at the deadline for each pod the Job's status counts beyond the reported ones
    (P5), the cluster of the Workload (else the one cluster its pods' ``start.json`` name, note 4), and 0 hours for a
    Job never admitted. ``workload`` and ``reports`` may be :class:`Failed`. :class:`Refused` too for more unseen pods
    than a list holds (``sys.maxsize``), and for hours that no finite float holds (:func:`_deadline_hours`,
    :func:`_sum_hours`)."""
    name, uid = _job_name(job), _job_uid(job)
    if not ended(job):
        raise Refused(f"Job {name} (intent {intent_id}) shows neither Complete nor Failed: it has not ended")
    deadline = _deadline(_job_deadline(job), f"Job {name}")
    if deadline != intent["active_deadline_seconds"]:
        raise Refused(f"Job {name}: its deadline {deadline} s is not its intent's {intent['active_deadline_seconds']} s")
    if created is not None and _job_uid(created) != uid:
        raise Refused(f"Job {name} has UID {uid}; created/{intent_id}.json names {_job_uid(created)} (note 2)")
    if isinstance(workload, Failed):
        raise Refused(f"the manager read of the Workload of Job {name} failed: {workload.error}")
    counts = status_counts(job)
    if isinstance(reports, Failed):
        raise Refused(f"the pod reports of Job {name} cannot be read: {reports.error}")
    pods = _pods(reports, deadline, intent_id, name)
    counted = sum(counts.values())
    # Each counted pod with no start.json is charged its deadline once: by its own P5/P6 entry where a report shows
    # it, else as an unseen pod; a reported pod that the status does not count is still counted. The deadline is
    # turned into hours only when an unseen pod counts it.
    unseen = max(0, counted - len(pods))
    if unseen > sys.maxsize:
        raise Refused(f"Job {name}: its status counts {counts} give more unseen pods than the {sys.maxsize} entries a "
                      "list holds")
    entries = (pods + [unseen_pod(deadline)] * unseen) if unseen else pods
    workload_cluster = _m().multikueue.cluster_name(workload)
    clusters = _distinct_clusters(pods)
    labels = _labels(job)
    record = {
        "format": FORMAT,
        "intent": intent_id,
        "written_by": RECORD_JOB,
        "hand": None,
        "kind": labels.get(KIND_LABEL),
        "job": name,
        "uid": uid,
        "namespace": intent["namespace"],
        "cluster": workload_cluster or (clusters[0] if len(clusters) == 1 else None),
        "queue": labels.get(_m().manifests.QUEUE_LABEL),
        "active_deadline_seconds": deadline,
        "status_counts": counts,
        "run_ids": _run_ids(job),
        "admitted": not (workload_cluster is None and counted == 0 and not pods),
        "start_clusters": clusters,
        "pods": [entry.entry() for entry in entries],
        "hours": _sum_hours((entry.hours for entry in entries), f"the pods of Job {name}"),
        "evidence": None,
    }
    return podreport.dumps(job), record


def _url(name: str) -> str:
    return f"gs://{BUCKET}/{name}"


def _read(bucket: Bucket, name: str, *, required: bool) -> bytes | None:
    try:
        data = bucket.read(name)
    except BucketError as error:
        raise Refused(f"the read of {_url(name)} failed: {error}") from None
    if data is None and required:
        raise Refused(f"{_url(name)} is absent")
    return data


def _read_tree(bucket: Bucket, folder: str, *, without_beats: bool) -> dict | Failed:
    try:
        return bucket.read_all(folder, without_beats=without_beats)
    except BucketError as error:
        return Failed(str(error))


def _add_beats(bucket: Bucket, pods: Mapping[str, dict], what: str) -> Failed | None:
    """The beats of each pod with no ``end.json``: ``pods`` maps a pod's folder (``.../pods/<pod>/``) to its objects
    (by their name in the folder), which gain the beats of ``<folder>beats/``, one read each. A pod with an
    ``end.json`` gets none: ``pod_hours`` reads no beat beside it. A failed read is returned; an object of another name
    there is :class:`Refused`."""
    for folder, found in sorted(pods.items()):
        if podreport.END in found:
            continue
        beats_folder = folder + podreport.BEATS_DIR
        objects = _read_tree(bucket, beats_folder, without_beats=False)
        if isinstance(objects, Failed):
            return Failed(f"the beats of {folder}: {objects.error}")
        for name, value in objects.items():
            rest = podreport.BEATS_DIR + _rest(name, beats_folder, what)
            if podreport.beat_seq(rest) is None:
                raise Refused(f"{what}: {name} is not a pod's beats/<seq>.json")
            found[rest] = value
    return None


def _create(bucket: Bucket, name: str, data: bytes) -> str:
    try:
        result = bucket.create(name, data)
    except BucketError as error:
        raise Refused(f"{_url(name)} was not written: {error}") from None
    if result == "other":
        raise Refused(f"{_url(name)} exists with other content: it is never replaced")
    if result not in ("created", "same"):
        raise Refused(f"{_url(name)}: the bucket answered {result!r} to a create")
    return result


def _intent_and_created(bucket: Bucket, prefix: str, intent_id: str) -> tuple[dict, dict | None]:
    intent = read_intent(_read(bucket, intent_object(prefix, intent_id), required=True), intent_id)
    raw = _read(bucket, created_object(prefix, intent_id), required=False)
    return intent, (None if raw is None else read_created(raw, intent_id))


def _job_reports(bucket: Bucket, prefix: str, intent_id: str) -> dict | Failed:
    """The pod objects of one Job: every object of its pods folder but the beats, then the beats of each pod with no
    ``end.json`` (:func:`_add_beats`)."""
    folder, what = pods_folder(prefix, intent_id), f"the pod reports of {intent_id}"
    objects = _read_tree(bucket, folder, without_beats=True)
    if isinstance(objects, Failed):
        return objects
    reports = split_pods(objects, folder, what)
    failed = _add_beats(bucket, {f"{folder}{pod}/": found for pod, found in reports.items()}, what)
    return reports if failed is None else failed


def _pod_folders(layout: JobsFolder, prefix: str, intent_ids) -> dict[str, dict]:
    """The pods of the Jobs ``intent_ids`` in ``layout`` (:func:`split_jobs`), by their folder, for :func:`_add_beats`."""
    return {
        f"{pods_folder(prefix, intent_id)}{pod}/": found
        for intent_id in sorted(intent_ids)
        for pod, found in layout.reports.get(intent_id, {}).items()
    }


def record_job(intent_id: str, prefix: str, *, bucket: Bucket, manager: Manager, out=None) -> dict:
    """``record-job <id> --reports <prefix>``: read the intent, the read-back, the manager's Job by its intent label
    and its Workload (once each), and the pod reports; keep the Job read as ``<prefix>jobs/<id>/manager-final.json``
    and write ``<prefix>jobs/<id>.json``, both create-only. :class:`Refused` names the Job and the cause."""
    check_intent_id(intent_id)
    check_folder(prefix)
    intent, created = _intent_and_created(bucket, prefix, intent_id)
    namespace = intent["namespace"]
    job = select_job(_manager_read(manager, namespace, f"{INTENT_LABEL}={intent_id}"), intent_id, namespace)
    try:
        workload = manager.workload(namespace, job)
    except ManagerError as error:
        workload = Failed(str(error))
    final, record = job_record(
        intent_id,
        intent=intent,
        created=created,
        job=job,
        workload=workload,
        reports=_job_reports(bucket, prefix, intent_id),
    )
    _create(bucket, manager_final_object(prefix, intent_id), final)
    _create(bucket, record_object(prefix, intent_id), podreport.dumps(record))
    print(
        f"recorded {_url(record_object(prefix, intent_id))}: Job {record['job']} ({namespace}), "
        f"cluster {record['cluster']}, {len(record['pods'])} pods, {record['hours']:.6f} pod-hours",
        file=out or sys.stdout,
    )
    return record


# --- hand records -------------------------------------------------------------------------------------------------


def _hand_job_name(intent: dict, created: dict | None, reports: Mapping) -> str | None:
    """The Job's name for a hand record: the read-back's, the intent's fixed name, else the one name the pods'
    reports give (each report is checked against it by :func:`pod_hours` after)."""
    if created is not None:
        return _job_name(created)
    if intent["name"] is not None:
        return intent["name"]
    names = set()
    for pod, found in reports.items():
        for raw in found.values():
            try:
                doc = json.loads(raw)
            except (TypeError, ValueError):
                continue  # pod_hours refuses this report by its row; it names no Job here
            if isinstance(doc, dict) and _name(doc.get("job")):
                names.add(doc["job"])
    if len(names) > 1:
        raise Refused(f"the reports of intent {intent['intent']} name {len(names)} Jobs: {', '.join(sorted(names))}")
    if reports and not names:
        raise Refused(f"no report of intent {intent['intent']} names its Job")
    return names.pop() if names else None


def start_clusters_disagree(records: Mapping[str, object]) -> str | None:
    """The first record that ``record-job`` wrote whose Workload cluster differs from a cluster its pods'
    ``start.json`` name (architect's note 5), or None."""
    for intent_id, raw in sorted(records.items()):
        doc = _document(raw, f"jobs/{intent_id}.json")
        reason = record_shape(doc)
        if reason is not None:
            raise Refused(f"jobs/{intent_id}.json: {reason}")
        if doc["written_by"] == RECORD_JOB and doc["cluster"] is not None:
            if any(cluster != doc["cluster"] for cluster in doc["start_clusters"]):
                return intent_id
    return None


def hand_record_doc(
    intent_id: str,
    how: str,
    *,
    intent: dict,
    created: dict | None,
    manager_read: object,
    reports: object,
    prior_records: Mapping[str, object],
    evidence: str | None,
) -> dict:
    """A hand record (``written_by: hand``) of a Job that ``record-job`` cannot record: ``never-created`` (0 hours,
    on the create's own output), ``unknown-outcome`` (the Job's whole deadline) or ``ran`` (the larger of its reported
    pods' hours and its whole deadline), by :func:`_record_hours`. Its UID comes from the read-back, its deadline from
    the intent, and its cluster from its pods' ``start.json`` when they name one cluster and no record shows a
    ``start.json`` cluster unlike its Workload's. :class:`Refused` for hours that no finite float holds."""
    if how not in HANDS:
        raise Refused(f"{how!r} is not one of {', '.join(HANDS)}")
    namespace, deadline = intent["namespace"], intent["active_deadline_seconds"]
    what = f"the manager read of the Job of intent {intent_id} (namespace {namespace})"
    if isinstance(manager_read, Failed):
        if how == NEVER_CREATED:
            raise Refused(f"{what} failed, so it cannot show that no Job was made: {manager_read.error}")
    else:
        items = job_items(manager_read, what)
        if items:
            names = ", ".join(sorted(_job_name(job) for job in items))
            raise Refused(f"Job {names} of intent {intent_id} is on the manager: run record-job {intent_id}")
    if isinstance(reports, Failed):
        raise Refused(f"the pod reports of intent {intent_id} cannot be read: {reports.error}")
    if how in (NEVER_CREATED, UNKNOWN_OUTCOME):
        if created is not None:
            raise Refused(f"created/{intent_id}.json shows the create made Job {_job_name(created)}: it ran (--ran)")
        if reports:
            raise Refused(f"pod reports of intent {intent_id} show that its Job ran ({', '.join(sorted(reports))}): --ran")
    if how == NEVER_CREATED and not _name(evidence):
        raise Refused("a never-created record needs the create's own output (--create-output)")
    job = _hand_job_name(intent, created, reports)
    pods = _pods(reports, deadline, intent_id, job) if reports else []
    clusters = _distinct_clusters(pods)
    cluster = None
    if len(clusters) == 1 and start_clusters_disagree(prior_records) is None:
        cluster = clusters[0]
    reported = _sum_hours((pod.hours for pod in pods), f"the pods of intent {intent_id}")
    hours = _record_hours(how, reported, deadline, f"the {how} hours of intent {intent_id}")
    labels = _labels(created) if created is not None else {}
    return {
        "format": FORMAT,
        "intent": intent_id,
        "written_by": HAND,
        "hand": how,
        "kind": labels.get(KIND_LABEL),
        "job": job,
        "uid": None if created is None else _job_uid(created),
        "namespace": namespace,
        "cluster": cluster,
        "queue": labels.get(_m().manifests.QUEUE_LABEL),
        "active_deadline_seconds": deadline,
        "status_counts": None,
        "run_ids": None if created is None else _run_ids(created),
        "admitted": {NEVER_CREATED: False, UNKNOWN_OUTCOME: None, RAN: True}[how],
        "start_clusters": clusters,
        "pods": [pod.entry() for pod in pods],
        "hours": hours,
        "evidence": evidence[:EVIDENCE_CHARS] if how == NEVER_CREATED else None,
    }


def hand_record(
    intent_id: str, prefix: str, how: str, *, bucket: Bucket, manager: Manager, evidence: str | None = None, out=None
) -> dict:
    """``hand-record <id> --reports <prefix> (--never-created | --unknown-outcome | --ran)``: write the hand record
    of :func:`hand_record_doc` create-only from the bucket's reports, the intent and the read-back."""
    check_intent_id(intent_id)
    check_folder(prefix)
    intent, created = _intent_and_created(bucket, prefix, intent_id)
    manager_read = _manager_read(manager, intent["namespace"], f"{INTENT_LABEL}={intent_id}")
    folder = f"{ROOT}{prefix}jobs/"
    objects = _read_tree(bucket, folder, without_beats=True)
    if isinstance(objects, Failed):
        raise Refused(f"the Job records and pod reports of {folder} cannot be read: {objects.error}")
    layout = split_jobs(objects, folder, folder)
    failed = _add_beats(bucket, _pod_folders(layout, prefix, [intent_id]), folder)
    if failed is not None:
        raise Refused(f"the pod reports of intent {intent_id} cannot be read: {failed.error}")
    doc = hand_record_doc(
        intent_id,
        how,
        intent=intent,
        created=created,
        manager_read=manager_read,
        reports=layout.reports.get(intent_id, {}),
        prior_records=layout.records,
        evidence=evidence,
    )
    _create(bucket, record_object(prefix, intent_id), podreport.dumps(doc))
    print(
        f"wrote the hand record {_url(record_object(prefix, intent_id))} ({how}): {doc['hours']:.6f} pod-hours, "
        f"uid {doc['uid']}, cluster {doc['cluster']}",
        file=out or sys.stdout,
    )
    return doc


# --- record-ended -------------------------------------------------------------------------------------------------


def record_ended(prefix: str, *, bucket: Bucket, manager: Manager, out=None) -> int:
    """``record-ended --reports <prefix>``: ``record-job`` for every ended Job of the issue in both namespaces whose
    intent is in ``<prefix>intent/`` and that has no record yet; 0 when each is recorded, else 1."""
    out = out or sys.stdout
    check_folder(prefix)
    try:
        intent_ids = split_ids({n: n for n in bucket.list(f"{ROOT}{prefix}intent/")}, f"{ROOT}{prefix}intent/", "intents")
        recorded = split_jobs({n: n for n in bucket.list(f"{ROOT}{prefix}jobs/")}, f"{ROOT}{prefix}jobs/", "Job records")
    except BucketError as error:
        print(f"refused: the ledger of {ROOT}{prefix} cannot be listed: {error}", file=out)
        return 1
    except Refused as refusal:
        print(f"refused: {refusal}", file=out)
        return 1
    failures = done = 0
    for namespace in NAMESPACES:
        what = f"the manager read of namespace {namespace}"
        try:
            jobs = job_items(_manager_read(manager, namespace, ISSUE_SELECTOR), what)
        except Refused as refusal:
            print(f"refused: {refusal}", file=out)
            failures += 1
            continue
        for job in jobs:
            name, intent_id = f"{namespace}/{_job_name(job)}", _intent_of(job)
            if _labels(job).get(ISSUE_LABEL) != ISSUE or not ended(job):
                continue
            if intent_id is None:
                print(f"skipped {name}: it has no intent label", file=out)
            elif intent_id not in intent_ids:
                print(f"skipped {name}: its intent {intent_id} is not in {ROOT}{prefix}intent/", file=out)
            elif intent_id not in recorded.records:
                try:
                    record_job(intent_id, prefix, bucket=bucket, manager=manager, out=out)
                    done += 1
                except Refused as refusal:
                    print(f"not recorded: {name} (intent {intent_id}): {refusal}", file=out)
                    failures += 1
    print(f"record-ended: {done} recorded, {failures} refused", file=out)
    return 0 if failures == 0 else 1


# --- budget_snapshot (rows 1 to 24) -------------------------------------------------------------------------------


class Proposal(NamedTuple):
    """The Job to create: its intent id, namespace, ``activeDeadlineSeconds`` as its manifest gives it, and the
    sha256 of the rendered manifest."""

    intent: str
    namespace: str
    deadline: object
    manifest_sha256: str


class Reservation(NamedTuple):
    row: str
    job: str
    intent: object
    hours: float


class Snapshot(NamedTuple):
    """``spent``: the pod-hours of the pre-drivers records (None while a refusal other than row 18's stands);
    ``reservations``: the whole deadline of each Job on the manager with no record; ``proposed``: the proposed Job's
    deadline in hours; ``decision``: ``manifests.may_submit``'s, made only with no refusal; ``refusals``."""

    spent: float | None
    reservations: tuple
    proposed: float | None
    decision: object
    refusals: tuple

    @property
    def permitted(self) -> bool:
        return not self.refusals and self.decision is not None and self.decision.submit


def record_shape(doc: dict) -> str | None:
    """Why a Job record (``jobs/<id>.json``) is of another form, or None (row 9, "of the wrong format")."""
    if set(doc) != RECORD_KEYS:
        return f"its keys are {sorted(doc)}, not {sorted(RECORD_KEYS)}"
    written_by, hand = doc["written_by"], doc["hand"]
    if not ((written_by == RECORD_JOB and hand is None) or (written_by == HAND and hand in HANDS)):
        return f"written_by {written_by!r} with hand {hand!r}"
    if not all(_optional_name(doc[key]) for key in ("kind", "job", "uid", "cluster", "queue")):
        return "kind, job, uid, cluster and queue are each null or a name"
    if doc["namespace"] not in NAMESPACES:
        return f"namespace {doc['namespace']!r}"
    if not _positive_int(doc["active_deadline_seconds"]):
        return f"active_deadline_seconds {doc['active_deadline_seconds']!r} is not positive"
    counts = doc["status_counts"]
    if written_by == RECORD_JOB:
        if not isinstance(counts, dict) or set(counts) != set(COUNT_KEYS):
            return "status_counts is not {active, succeeded, failed}"
        if not all(isinstance(v, int) and not isinstance(v, bool) and v >= 0 for v in counts.values()):
            return "a status count is no count"
    elif counts is not None:
        return "a hand record has status_counts"
    run_ids = doc["run_ids"]
    if run_ids is not None and not (isinstance(run_ids, list) and all(_name(r) for r in run_ids)):
        return "run_ids is neither null nor a list of run ids"
    admitted = doc["admitted"]
    expected_admitted = {NEVER_CREATED: (False,), UNKNOWN_OUTCOME: (None,), RAN: (True,), None: (True, False)}[hand]
    if not any(admitted is value for value in expected_admitted):
        return f"admitted {admitted!r} for written_by {written_by} {hand or ''}".rstrip()
    clusters = doc["start_clusters"]
    if not isinstance(clusters, list) or not all(_name(c) for c in clusters) or clusters != sorted(set(clusters)):
        return "start_clusters is not a sorted list of distinct names"
    pods = doc["pods"]
    if not isinstance(pods, list) or not all(isinstance(e, dict) and set(e) == POD_KEYS for e in pods):
        return f"pods is not a list of {sorted(POD_KEYS)}"
    for entry in pods:
        if not (
            _optional_name(entry["name"])
            and all(entry[key] is None or (isinstance(entry[key], str) and podreport.TIME.fullmatch(entry[key])) for key in ("start", "end"))
            and entry["end_source"] in END_SOURCES
            and _hours_value(entry["hours"])
            and entry["node"] is None
            and entry["instance_type"] is None
        ):
            return f"a pod entry of another form: {entry}"
    if not _hours_value(doc["hours"]):
        return f"hours {doc['hours']!r} is no count of hours"
    if (hand == NEVER_CREATED) != _name(doc["evidence"]) or not (doc["evidence"] is None or hand == NEVER_CREATED):
        return "evidence is the create's output of a never-created record, and null for any other"
    if hand in (NEVER_CREATED, UNKNOWN_OUTCOME) and pods:
        return f"a {hand} record has pods"
    if written_by == RECORD_JOB and admitted is False and (pods or doc["cluster"] is not None or any(counts.values())):
        return "a record of a Job never admitted has pods, a cluster or counted pods"
    return None


def check_record(raw: object, intent_id: str, *, intent: dict | None, created: dict | None, manager_jobs: list, reports: Mapping) -> float:
    """The hours of one Job record, or :class:`RecordRefused` by row 9 (empty, unreadable, of the wrong format, of
    another Job, or of a Job the intent inventory lacks) or row 10 (its pods' hours are not ``pod_hours`` over their
    reports, its hours are not :func:`_record_hours` of its pods and deadline, or no finite float holds those hours).
    A record of a Job never admitted counts 0 (row 17)."""

    def refuse(row: str, reason: str):
        raise RecordRefused(row, f"the Job record jobs/{intent_id}.json: {reason}")

    try:
        doc = _document(raw, f"the Job record jobs/{intent_id}.json")
    except Refused as refusal:
        raise RecordRefused("9", str(refusal)) from None
    reason = record_shape(doc)
    if reason is not None:
        refuse("9", f"of the wrong format: {reason}")
    if doc["intent"] != intent_id:
        refuse("9", f"the record of intent {doc['intent']!r}")
    if intent is None:
        refuse("9", "the record of a Job that the intent inventory lacks")
    if doc["namespace"] != intent["namespace"] or doc["active_deadline_seconds"] != intent["active_deadline_seconds"]:
        refuse("9", "its namespace or deadline is not its intent's: the record of another Job")
    uid = doc["uid"]
    if created is not None and uid is not None and uid != _job_uid(created):
        refuse("9", f"UID {uid}, not created/{intent_id}.json's {_job_uid(created)}: the record of another Job")
    for job in manager_jobs:
        if doc["hand"] == NEVER_CREATED:
            refuse("9", f"a never-created record, and Job {_job_name(job)} of its intent is on the manager")
        if uid is not None and uid != _job_uid(job):
            refuse("9", f"UID {uid}, not the manager Job's {_job_uid(job)}: the record of another Job")
    deadline = doc["active_deadline_seconds"]
    named = [entry for entry in doc["pods"] if entry["name"] is not None]
    unseen = [entry for entry in doc["pods"] if entry["name"] is None]
    names = [entry["name"] for entry in named]
    if len(set(names)) != len(names):
        refuse("9", "a pod listed twice")
    if named and doc["job"] is None:
        refuse("9", "pods but no Job name")
    for pod in sorted(set(reports) - set(names)):
        refuse("10", f"pod {pod} has reports that the record does not count")
    for entry in named:
        found = reports.get(entry["name"], {})
        try:
            got = pod_hours(*split_pod(found), deadline, intent=intent_id, pod=entry["name"], job=doc["job"]).entry()
        except Refused as refusal:
            refuse("10", str(refusal))
        if entry != got:
            shown = (json.dumps(e, sort_keys=True) for e in (entry, got))
            refuse("10", "pod {}: the record gives {}, pod_hours gives {}".format(entry["name"], *shown))
    if unseen:
        try:
            expected_unseen = unseen_pod(deadline).entry()
        except Refused as refusal:
            refuse("10", str(refusal))
        if any(entry != expected_unseen for entry in unseen):
            refuse("10", f"an unseen pod entry is not {json.dumps(expected_unseen, sort_keys=True)}")
    counts = doc["status_counts"]
    want_unseen = max(0, sum(counts.values()) - len(named)) if counts is not None else 0
    if len(unseen) != want_unseen:
        refuse("10", f"{len(unseen)} unseen pods; its status counts and reported pods give {want_unseen}")
    try:
        total = _sum_hours((entry["hours"] for entry in doc["pods"]), "its pods")
        expected = _record_hours(doc["hand"], total, deadline, f"its {doc['hand']} hours")
    except Refused as refusal:
        refuse("10", str(refusal))
    if doc["hours"] != expected:
        refuse("10", f"its hours {doc['hours']!r} are not {expected!r}, the hours of its pods")
    return expected


def budget_snapshot(
    job_records: object,
    pod_reports: object,
    manager_jobs: Mapping[str, object],
    intent_inventory: object,
    created_inventory: object,
    canonical_listing: object,
    next_manifest: Proposal | None,
) -> Snapshot:
    """Rows 1 to 24 of plan 5.11 and its note 2 over the pre-drivers ledger. ``job_records``, ``intent_inventory``
    and ``created_inventory`` map each intent id to its object's bytes (or :class:`Failed`), ``pod_reports`` each
    intent id to ``{pod: {report: bytes}}``, ``manager_jobs`` each namespace of ``NAMESPACES`` to the text of its
    manager read, ``canonical_listing`` lists ``results/BET-2428/jobs/``; any of them may be :class:`Failed`. A
    deadline whose hours no finite float holds is row 14's refusal (:func:`_deadline_hours`). A sum of hours beyond the
    float range (the records', the reservations', or their total with the proposed Job) is row 8's refusal, and
    ``manifests.may_submit`` is then not called."""
    refusals: list[str] = []

    def refuse(row: str, reason: str) -> None:
        refusals.append(f"row {row}: {reason}" if row[0].isdigit() else f"{row}: {reason}")

    folder = ROOT + PRE_DRIVERS

    def listing(value: object, row: str, what: str):
        if isinstance(value, Failed):
            refuse(row, f"{what} cannot be read: {value.error}")
            return {}
        return value

    intents_raw = listing(intent_inventory, "19", f"the intent inventory {folder}intent/")
    created_raw = listing(created_inventory, "19", f"the read-back inventory {folder}created/")
    reports = listing(pod_reports, "19", f"the pod-report listing {folder}jobs/*/pods/")
    records_raw = listing(job_records, "11", f"the Job-record listing {folder}jobs/")
    canonical = listing(canonical_listing, "19", f"the drivers' ledger listing {CANONICAL}")

    manager: dict[str, tuple[str, dict]] = {}
    manager_read = True
    for namespace in NAMESPACES:
        what = f"the manager read of namespace {namespace}"
        try:
            items = job_items(manager_jobs.get(namespace, Failed("no read was made")), what)
        except Refused as refusal:
            refuse("12", str(refusal))
            manager_read = False
            continue
        for job in items:
            if _labels(job).get(ISSUE_LABEL) != ISSUE:
                continue  # row 15
            manager.setdefault(_job_uid(job), (namespace, job))  # row 16
    by_intent: dict[object, list] = {}
    for namespace, job in manager.values():
        by_intent.setdefault(_intent_of(job), []).append((namespace, job))
    for intent_id, jobs in sorted(by_intent.items(), key=lambda item: str(item[0])):
        if intent_id is not None and len(jobs) > 1:
            names = ", ".join(sorted(f"{ns}/{_job_name(job)}" for ns, job in jobs))
            refuse("note 2", f"{len(jobs)} manager Jobs carry intent {intent_id}: {names}")

    intents: dict[str, dict] = {}
    for intent_id, raw in sorted(intents_raw.items()):
        if isinstance(raw, Failed):
            refuse("11", f"the read of {folder}intent/{intent_id}.json failed: {raw.error}")
            continue
        try:
            intents[intent_id] = read_intent(raw, intent_id)
        except Refused as refusal:
            refuse("24", str(refusal))
    created: dict[str, dict] = {}
    for intent_id, raw in sorted(created_raw.items()):
        if isinstance(raw, Failed):
            refuse("11", f"the read of {folder}created/{intent_id}.json failed: {raw.error}")
            continue
        try:
            created[intent_id] = read_created(raw, intent_id)
        except Refused as refusal:
            refuse("20", str(refusal))
            continue
        if intent_id not in intents_raw:
            refuse("9", f"created/{intent_id}.json is the read-back of a Job that the intent inventory lacks")

    hours: dict[str, float] = {}
    for intent_id, raw in sorted(records_raw.items()):
        found = reports.get(intent_id, {})
        failed = [(pod, r, v) for pod, rs in sorted(found.items()) for r, v in sorted(rs.items()) if isinstance(v, Failed)]
        if isinstance(raw, Failed) or failed:
            what, error = (
                (f"{folder}jobs/{intent_id}.json", raw.error)
                if isinstance(raw, Failed)
                else (f"{folder}jobs/{intent_id}/pods/{failed[0][0]}/{failed[0][1]}", failed[0][2].error)
            )
            refuse("11", f"the read of {what} failed: {error}")
            continue
        if isinstance(pod_reports, Failed) or (intent_id in intents_raw and intent_id not in intents):
            continue  # the refusal of the pod-report listing (row 19) or of its intent (row 11 or 24) names the cause
        on_manager = [job for _ns, job in by_intent.get(intent_id, [])]
        try:
            hours[intent_id] = check_record(
                raw,
                intent_id,
                intent=intents.get(intent_id),
                created=created.get(intent_id),
                manager_jobs=on_manager,
                reports=found,
            )
        except RecordRefused as refusal:
            refuse(refusal.row, str(refusal))

    reservations = []
    for namespace, job in manager.values():
        intent_id, name = _intent_of(job), f"{namespace}/{_job_name(job)}"
        if intent_id in records_raw:
            continue  # row 5
        if ended(job):
            refuse("5b", f"Job {name} (intent {intent_id}) has ended and has no record yet: run record-job")
            continue
        deadline = _job_deadline(job)
        if not _positive_int(deadline):
            refuse("14", f"Job {name} on the manager has deadline {deadline!r}, not a positive whole number of seconds")
            continue
        row = "21" if intent_id in intents_raw and intent_id not in created_raw else ("4" if namespace == "grade" else "4b")
        try:
            whole = _deadline_hours(deadline, f"Job {name} on the manager")
        except Refused as refusal:
            refuse("14", str(refusal))
            continue
        reservations.append(Reservation(row, name, intent_id, whole))

    if manager_read:
        for intent_id in sorted(intents_raw):
            if intent_id in records_raw or intent_id in by_intent:
                continue
            if intent_id in created_raw:
                refuse("9", f"the Job of created/{intent_id}.json is not on the manager and has no record: hand-record")
            else:
                refuse("22", f"intent {intent_id} has no read-back and no record, and its Job is not on the manager")
    for intent_id in sorted(reports):
        if intent_id not in intents_raw and intent_id not in created_raw and intent_id not in records_raw:
            refuse("23", f"pod reports of Job {intent_id} have no intent, no read-back and no record")
    if canonical:
        refuse("18", f"{CANONICAL} holds {len(canonical)} objects: the drivers' ledger is in use and their budget governs")

    proposed = None
    if next_manifest is not None:
        if _positive_int(next_manifest.deadline):
            try:
                proposed = _deadline_hours(next_manifest.deadline, f"the proposed Job (intent {next_manifest.intent})")
            except Refused as refusal:
                refuse("14", str(refusal))
        else:
            refuse("14", f"the proposed Job (intent {next_manifest.intent}) has deadline {next_manifest.deadline!r}")
        used = set(intents_raw) | set(created_raw) | set(records_raw) | set(reports) | set(by_intent)
        if next_manifest.intent in used:
            refuse("note 2", f"intent {next_manifest.intent} of the proposed Job is in use already")
        twice = sorted(i for i, doc in intents.items() if doc["manifest_sha256"] == next_manifest.manifest_sha256)
        if twice:
            refuse("note 2", f"the proposed manifest (sha256 {next_manifest.manifest_sha256}) is intent/{twice[0]}.json's")

    spent = None
    if not any(not r.startswith("row 18:") for r in refusals):
        try:
            spent = _sum_hours(hours.values(), "the pre-drivers records")
        except Refused as refusal:
            refuse("8", str(refusal))
    decision = None
    if not refusals and proposed is not None:
        try:
            reserved = _sum_hours((r.hours for r in reservations), "the reservations")
        except Refused as refusal:
            refuse("8", str(refusal))
        else:
            # may_submit and describe add these three in this order: a total beyond the float range would be inf there.
            if math.isfinite(spent + reserved + proposed):
                decision = _m().manifests.may_submit(spent + reserved, proposed, CEILING_POD_HOURS)
            else:
                refuse("8", "the spent hours, the reservations and the proposed Job sum to hours outside the finite "
                            "numeric range")
        if refusals:  # a row-8 refusal stands: no spent hours (Snapshot)
            spent = None
    return Snapshot(spent, tuple(reservations), proposed, decision, tuple(refusals))


def gather(bucket: Bucket, manager: Manager) -> dict:
    """The inputs of :func:`budget_snapshot`: the pre-drivers folders ``intent/``, ``created/`` and ``jobs/`` (read
    whole but the beats; an object directly below ``pre-drivers/`` is in none of them), with the beats of each pod with
    no ``end.json`` of each Job that has a record (the only beats ``budget_snapshot`` reads: ``check_record`` runs
    ``pod_hours`` on recorded Jobs alone, and ``pod_hours`` reads no beat beside an ``end.json``), the listing of
    ``results/BET-2428/jobs/``, and both namespaces read by the issue label. A read that fails is a :class:`Failed`
    (a failed read of beats fails the pod-report listing, row 19); an object of another form in one of these folders
    is :class:`Refused`. A pod is seen by its ``start.json`` or ``end.json``: a pod folder holding beats alone, which
    ``podreport`` never writes (its beats start after ``start.json`` is written), is not seen."""
    folder = ROOT + PRE_DRIVERS
    intents = _read_tree(bucket, folder + "intent/", without_beats=False)
    created = _read_tree(bucket, folder + "created/", without_beats=False)
    jobs = _read_tree(bucket, folder + "jobs/", without_beats=True)
    try:
        canonical = bucket.list(CANONICAL)
    except BucketError as error:
        canonical = Failed(str(error))
    if not isinstance(intents, Failed):
        intents = split_ids(intents, folder + "intent/", f"{folder}intent/")
    if not isinstance(created, Failed):
        created = split_ids(created, folder + "created/", f"{folder}created/")
    if isinstance(jobs, Failed):
        records = reports = jobs
    else:
        layout = split_jobs(jobs, folder + "jobs/", f"{folder}jobs/")
        records, reports = layout.records, layout.reports
        failed = _add_beats(bucket, _pod_folders(layout, PRE_DRIVERS, layout.records), f"{folder}jobs/")
        if failed is not None:
            reports = failed
    return {
        "job_records": records,
        "pod_reports": reports,
        "manager_jobs": {namespace: _manager_read(manager, namespace, ISSUE_SELECTOR) for namespace in NAMESPACES},
        "intent_inventory": intents,
        "created_inventory": created,
        "canonical_listing": canonical,
    }


def describe(snapshot: Snapshot) -> str:
    lines = []
    if snapshot.spent is not None:
        lines.append(f"spent: {snapshot.spent:.6f} pod-hours (pre-drivers records)")
    for r in snapshot.reservations:
        lines.append(f"reserved: {r.hours:.6f} pod-hours for {r.job} (intent {r.intent}, row {r.row})")
    if snapshot.proposed is not None:
        lines.append(f"proposed: {snapshot.proposed:.6f} pod-hours")
    lines += [f"refused: {reason}" for reason in snapshot.refusals]
    if snapshot.decision is not None:
        total = snapshot.spent + math.fsum(r.hours for r in snapshot.reservations) + snapshot.proposed
        lines.append(f"total {total:.6f} of {CEILING_POD_HOURS:g} pod-hours: {snapshot.decision.reason}")
    return "\n".join(lines)


# --- manifests and the submission loop ----------------------------------------------------------------------------


def new_intent_id() -> str:
    """A fresh intent id: 12 lower-case hex digits."""
    return secrets.token_hex(6)


def env_reports(folder: str = PRE_DRIVERS) -> dict:
    return {"name": podreport.REPORTS_ENV, "value": ROOT + folder}


def _containers(manifest: object) -> list:
    spec = manifest.get("spec") if isinstance(manifest, dict) else None
    template = spec.get("template") if isinstance(spec, dict) else None
    pod_spec = template.get("spec") if isinstance(template, dict) else None
    containers = pod_spec.get("containers") if isinstance(pod_spec, dict) else None
    if not isinstance(containers, list) or not containers or not all(isinstance(c, dict) for c in containers):
        raise Refused("the manifest has no spec.template.spec.containers")
    return containers


def stamp_intent(manifest: dict, intent_id: str, folder: str = PRE_DRIVERS) -> dict:
    """A copy of a rendered Job manifest with the intent label on the Job and its pod template, and each container's
    ``BET2428_INTENT`` and ``BET2428_JOB_NAME`` (the downward API of the pod's labels) and ``BET2428_REPORTS``."""
    check_intent_id(intent_id)
    check_folder(folder)
    stamped = copy.deepcopy(manifest)
    containers = _containers(stamped)
    for holder in (stamped, stamped["spec"]["template"]):
        metadata = holder.setdefault("metadata", {})
        metadata.setdefault("labels", {})[INTENT_LABEL] = intent_id
    for container in containers:
        env = container.get("env", [])
        if not isinstance(env, list) or not all(isinstance(entry, dict) for entry in env):
            raise Refused(f"container {container.get('name')!r}: its env is not a list of entries")
        kept = [entry for entry in env if entry.get("name") not in POD_ENV_NAMES]
        container["env"] = kept + [copy.deepcopy(ENV_INTENT), copy.deepcopy(ENV_JOB_NAME), env_reports(folder)]
    return stamped


class ManifestFacts(NamedTuple):
    intent: str
    name: str | None
    generate_name: str | None
    deadline: int


def check_manifest(manifest: object, namespace: str, deadline_seconds: object) -> ManifestFacts:
    """What the submission loop takes from a rendered Job manifest, or :class:`Refused`: a Job of this issue for
    ``namespace``, its intent label on the Job and its pod template, each container's ``BET2428_*`` entries as
    :func:`stamp_intent` writes them for ``pre-drivers/``, one of a name and a generateName, and its
    ``activeDeadlineSeconds`` equal to ``deadline_seconds``."""
    if namespace not in NAMESPACES:
        raise Refused(f"namespace {namespace!r} is not one of {', '.join(NAMESPACES)}")
    if not isinstance(manifest, dict) or manifest.get("kind") != "Job" or manifest.get("apiVersion") != "batch/v1":
        raise Refused("the manifest is not a batch/v1 Job")
    metadata = _job_meta(manifest)
    if metadata.get("namespace", namespace) != namespace:
        raise Refused(f"the manifest's namespace {metadata.get('namespace')!r} is not {namespace}")
    if _labels(manifest).get(ISSUE_LABEL) != ISSUE:
        raise Refused(f"the Job's label {ISSUE_LABEL} is {_labels(manifest).get(ISSUE_LABEL)!r}, not {ISSUE}")
    intent_id = _intent_of(manifest)
    try:
        check_intent_id(intent_id)
    except Refused as refusal:
        raise Refused(f"the Job's label {INTENT_LABEL}: {refusal}") from None
    containers = _containers(manifest)
    if _intent_of(manifest["spec"]["template"]) != intent_id:
        raise Refused(f"the pod template's label {INTENT_LABEL} is not the Job's {intent_id}")
    names = [metadata.get(key) for key in ("name", "generateName")]
    if sum(_name(n) for n in names) != 1 or not all(n is None or _name(n) for n in names):
        raise Refused("the manifest names neither one name nor one generateName")
    deadline = _job_deadline(manifest)
    if not _positive_int(deadline):
        raise Refused(f"the Job's activeDeadlineSeconds {deadline!r} is not a positive whole number of seconds")
    if deadline != deadline_seconds:
        raise Refused(f"the Job's activeDeadlineSeconds {deadline} is not --deadline-seconds {deadline_seconds!r}")
    wanted = {e["name"]: e for e in (ENV_INTENT, ENV_JOB_NAME, env_reports(PRE_DRIVERS))}
    for container in containers:
        env = container.get("env")
        found = [e for e in env if isinstance(e, dict) and e.get("name") in POD_ENV_NAMES] if isinstance(env, list) else []
        if sorted(e["name"] for e in found) != sorted(POD_ENV_NAMES) or any(e != wanted[e["name"]] for e in found):
            raise Refused(
                f"container {container.get('name')!r}: its {', '.join(POD_ENV_NAMES)} are not the entries of "
                f"intent {intent_id} for {ROOT}{PRE_DRIVERS} (stamp_intent)"
            )
    return ManifestFacts(intent_id, *names, deadline)


def _say(out, line: str) -> None:
    print(line, file=out, flush=True)


def _release(bucket: Bucket, out) -> None:
    try:
        bucket.delete(LOCK)
        _say(out, f"deleted the lock {_url(LOCK)}")
    except BucketError as error:
        _say(out, f"the lock {_url(LOCK)} was not deleted, and is kept: {error}")


def _load_manifest(path: Path) -> tuple[bytes, dict]:
    try:
        data = path.read_bytes()
    except OSError as error:
        raise Refused(f"the manifest {path} cannot be read: {error}") from None
    try:
        return data, json.loads(data)
    except ValueError as error:
        raise Refused(f"the manifest {path} is not JSON: {error}") from None


def intent_doc(intent_id: str, namespace: str, facts: ManifestFacts, sha256: str, written_at: str, session: str) -> dict:
    """``intent/<id>.json``, written create-only before the create (:func:`read_intent` reads it)."""
    return {
        "format": FORMAT,
        "issue": ISSUE,
        "intent": intent_id,
        "namespace": namespace,
        "name": facts.name,
        "generate_name": facts.generate_name,
        "active_deadline_seconds": facts.deadline,
        "manifest_sha256": sha256,
        "written_at": written_at,
        "written_by": session,
    }


def lock_doc(session: str, host: str | None, at: str, intent_id: str) -> dict:
    """The body of the create lock: the session and host that hold it, since when, and for which intent."""
    return {"format": FORMAT, "writer": session, "host": host, "at": at, "intent": intent_id}



def may_create(manifest_path: Path, namespace: str, deadline_seconds: object, *, bucket: Bucket, manager: Manager):
    """``may-create``: the manifest's facts, its sha256 and its bytes, and a fresh :func:`budget_snapshot` with it as
    the proposed Job."""
    data, manifest = _load_manifest(manifest_path)
    facts = check_manifest(manifest, namespace, deadline_seconds)
    sha256 = hashlib.sha256(data).hexdigest()
    snapshot = budget_snapshot(**gather(bucket, manager), next_manifest=Proposal(facts.intent, namespace, facts.deadline, sha256))
    return facts, sha256, data, snapshot


def create_job(
    manifest_path: Path,
    namespace: str,
    deadline_seconds: object,
    *,
    bucket: Bucket,
    manager: Manager,
    environ: Mapping[str, str],
    clock: Callable[[], str] = podreport.utc_now,
    out=None,
) -> int:
    """``create``: one Job through the submission loop of plan 5.11. In order: check the manifest; take the lock
    (create-only; one found is refused, naming its writer and time); a fresh :func:`budget_snapshot` and
    ``may_submit``; the server dry run (``.spec.managedBy`` must be ``kueue.x-k8s.io/multikueue``); the intent,
    create-only; the create; the Job read back by its intent label and uploaded create-only to ``created/<id>.json``;
    the lock deleted. A failure before the create is sent deletes the lock; a failure of the create or after it keeps
    it (the implementer deletes it once a fresh snapshot shows the Job). 0: created; 1: refused or failed."""
    out = out or sys.stdout
    session = environ.get(SESSION_ENV)
    try:
        if not _name(session):
            raise Refused(f"{SESSION_ENV} is not set: the lock names the session that writes it")
        data, manifest = _load_manifest(Path(manifest_path))
        facts = check_manifest(manifest, namespace, deadline_seconds)
    except Refused as refusal:
        _say(out, f"refused: {refusal}")
        return 1
    intent_id = facts.intent
    lock = lock_doc(session, environ.get("HOSTNAME"), clock(), intent_id)
    try:
        taken = bucket.create(LOCK, podreport.dumps(lock))
    except BucketError as error:
        _say(out, f"refused: the lock {_url(LOCK)} was not taken: {error}")
        return 1
    if taken != "created":
        try:
            held = _document(_read(bucket, LOCK, required=True), "lock")
            holder = f"{held.get('writer')!r} since {held.get('at')!r}"
        except Refused as refusal:
            holder = f"a writer this loop cannot read ({refusal})"
        _say(out, f"refused: the lock {_url(LOCK)} is held by {holder}; no Job is made")
        return 1
    # From here this loop holds the lock.
    try:
        snapshot = budget_snapshot(
            **gather(bucket, manager),
            next_manifest=Proposal(intent_id, namespace, facts.deadline, hashlib.sha256(data).hexdigest()),
        )
    except Refused as refusal:
        _say(out, f"refused: {refusal}")
        _release(bucket, out)
        return 1
    _say(out, describe(snapshot))
    if not snapshot.permitted:
        _say(out, "refused: no Job is made" + (" (tell the architect the measured work)" if snapshot.decision else ""))
        _release(bucket, out)
        return 1
    with tempfile.TemporaryDirectory(prefix="bet2428-create-") as scratch:
        # kubectl reads the bytes that were checked and hashed, never the path again.
        checked = Path(scratch) / "manifest.json"
        checked.write_bytes(data)
        try:
            printed = manager.dry_run(namespace, checked).strip()
        except ManagerError as error:
            printed = f"the dry run failed: {error}"
        if printed != _m().multikueue.MANAGED_BY:
            _say(out, f"refused: the server dry run printed {printed!r}, not {_m().multikueue.MANAGED_BY}")
            _release(bucket, out)
            return 1
        intent = intent_doc(intent_id, namespace, facts, hashlib.sha256(data).hexdigest(), clock(), session)
        try:
            _create(bucket, intent_object(PRE_DRIVERS, intent_id), podreport.dumps(intent))
        except Refused as refusal:
            _keep_create_output(environ, intent_id, f"no create was sent: the intent was not written: {refusal}", out)
            _say(out, f"failed: the intent was not written, and no create was sent: {refusal}")
            _say(out, f"if {_url(intent_object(PRE_DRIVERS, intent_id))} exists, write hand-record {intent_id} "
                 f"--reports {PRE_DRIVERS} --never-created --create-output <the file above>")
            _release(bucket, out)
            return 1
        try:
            created_text = manager.create(namespace, checked)
        except ManagerError as error:
            _keep_create_output(environ, intent_id, str(error), out)
            _say(out, f"failed: the create of intent {intent_id} failed: {error}")
            _say(out, f"the lock is kept: write hand-record {intent_id} --reports {PRE_DRIVERS} with --never-created "
                 f"where this output shows the server refused the Job, else --unknown-outcome; then delete the lock")
            return 1
    _say(out, f"created the Job of intent {intent_id} in {namespace}")
    try:
        job = select_job(_manager_read(manager, namespace, f"{INTENT_LABEL}={intent_id}"), intent_id, namespace)
        created_uid = _created_uid(created_text)
        if created_uid is not None and created_uid != _job_uid(job):
            raise Refused(f"the read-back's UID {_job_uid(job)} is not the create's {created_uid}")
        read_created(podreport.dumps(job), intent_id)
        _create(bucket, created_object(PRE_DRIVERS, intent_id), podreport.dumps(job))
    except Refused as refusal:
        _say(out, f"failed: the read-back of intent {intent_id}: {refusal}")
        _say(out, f"the lock {_url(LOCK)} is kept: delete it by hand once a fresh may-create shows the Job")
        return 1
    _say(out, f"read back Job {_job_name(job)} (UID {_job_uid(job)}) into {_url(created_object(PRE_DRIVERS, intent_id))}")
    try:
        bucket.delete(LOCK)
    except BucketError as error:
        _say(out, f"failed: Job {_job_name(job)} is created and read back, but the lock was not deleted: {error}")
        return 1
    _say(out, f"deleted the lock {_url(LOCK)}")
    return 0


def _created_uid(text: str) -> str | None:
    """The UID that the create's own output names, or None where it names none (the read-back then decides)."""
    try:
        uid = json.loads(text)["metadata"]["uid"]
    except (TypeError, ValueError, KeyError):
        return None
    return uid if _name(uid) else None


def _keep_create_output(environ: Mapping[str, str], intent_id: str, text: str, out) -> None:
    """Keep the output of a create that failed, or that was never sent, for the hand record (``--create-output``)."""
    try:
        directory = Path(environ["TMPDIR"]) / "bet2428-ledger"
        directory.mkdir(parents=True, exist_ok=True)
        path = directory / f"create-output-{intent_id}.txt"
        path.write_text(text + "\n", encoding="utf-8")
        _say(out, f"kept the create's output in {path}")
    except (KeyError, OSError) as error:
        _say(out, f"the create's output was not kept in a file ({error!r}); it is the line below")


# --- the real bucket and manager ----------------------------------------------------------------------------------


class GcloudBucket:
    """The bucket through BET-1402's ``submit.Bucket`` (``gcloud storage ls`` and ``cp``, each bounded by
    ``submit.GCLOUD_SECONDS``, and create-only writes whose MD5 is read back), ``gcloud storage rsync`` from the bucket
    into a local scratch directory for :meth:`read_all` (``--exclude`` :data:`BEATS_EXCLUDE` without the beats), and
    ``gcloud storage rm`` for the lock, both bounded the same."""

    def __init__(self, gcloud: str = "gcloud"):
        self._submit = bet1402.load("submit")
        self._errors = (self._submit.Failed, bet1402.load("grade_stage").StageError, OSError)
        self._bucket = self._submit.Bucket(gcloud)
        self._gcloud = gcloud

    def _call(self, what: str, call):
        try:
            return call()
        except self._errors as error:
            raise BucketError(f"{what}: {error}") from None

    def list(self, prefix: str) -> list[str]:
        urls = self._call(f"ls {_url(prefix)}", lambda: self._bucket.ls(_url(prefix) + "**"))
        head = _url("")
        if not all(url.startswith(head) for url in urls):
            raise BucketError(f"gcloud ls of {_url(prefix)} printed a line that is no object of gs://{BUCKET}/")
        return [url[len(head) :] for url in urls]

    def read_all(self, prefix: str, *, without_beats: bool) -> dict[str, bytes]:
        url = _url(prefix.rstrip("/") + "/")
        exclude = ["--exclude", BEATS_EXCLUDE] if without_beats else []
        with tempfile.TemporaryDirectory(prefix="bet2428-ledger-") as scratch:
            code, stderr = self._gcloud_run("rsync", "-r", *exclude, url, scratch)
            if code != 0:
                if f"{_NO_CONTAINER} {url}" in stderr:
                    return {}
                raise BucketError(f"gcloud storage rsync {url} exited {code}: {_last_line(stderr)}")
            root = Path(scratch)
            return self._call(
                f"the copy of {url}",
                lambda: {
                    prefix + path.relative_to(root).as_posix(): path.read_bytes()
                    for path in sorted(root.rglob("*"))
                    if path.is_file()
                },
            )

    def read(self, name: str) -> bytes | None:
        with tempfile.TemporaryDirectory(prefix="bet2428-ledger-") as scratch:
            if not self._call(f"cp {_url(name)}", lambda: self._bucket.copy(_url(name), Path(scratch))):
                return None
            return self._call(f"the copy of {_url(name)}", lambda: (Path(scratch) / name.rsplit("/", 1)[-1]).read_bytes())

    def create(self, name: str, data: bytes) -> str:
        with tempfile.TemporaryDirectory(prefix="bet2428-ledger-") as scratch:
            local = Path(scratch) / name.rsplit("/", 1)[-1]
            local.write_bytes(data)
            return self._call(f"the create of {_url(name)}", lambda: self._bucket.create(local, _url(name)))

    def delete(self, name: str) -> None:
        code, stderr = self._gcloud_run("rm", _url(name))
        if code != 0:
            raise BucketError(f"gcloud storage rm {_url(name)} exited {code}: {_last_line(stderr)}")

    def _gcloud_run(self, *args: str) -> tuple[int, str]:
        """One ``gcloud storage <args>`` call bounded by ``submit.GCLOUD_SECONDS``: its exit code and stderr."""
        seconds = self._submit.GCLOUD_SECONDS
        try:
            done = subprocess.run(
                [self._gcloud, "storage", *args],
                capture_output=True,
                text=True,
                errors="replace",
                timeout=seconds,
                stdin=subprocess.DEVNULL,
            )
        except subprocess.TimeoutExpired:
            raise BucketError(f"gcloud storage {' '.join(args)}: no answer in {seconds} s") from None
        except OSError as error:
            raise BucketError(f"gcloud did not run: {error}") from None
        return done.returncode, done.stderr


#: What ``gcloud storage rsync`` prints, before the URL, for a source folder that holds no object (measured
#: 2026-12-06, gcloud 594.0.0: exit 1, ``ERROR: (gcloud.storage.rsync) Did not find existing container at: <url>``).
_NO_CONTAINER = "Did not find existing container at:"


def _last_line(text: str) -> str:
    lines = [line for line in text.splitlines() if line.strip()]
    return lines[-1] if lines else "no message"


class KubectlManager:
    """The MultiKueue manager through ``grade_stage.kubectl``: each call names the kubeconfig of its namespace
    (``$TMPDIR/<KUBECONFIGS[namespace]>``) and ``MANAGER_CONTEXT``, bounded by ``grade_stage.READ_SECONDS``."""

    def __init__(self, environ: Mapping[str, str]):
        tmp = environ.get("TMPDIR")
        if not tmp:
            raise Refused("TMPDIR is not set: the kubeconfigs are $TMPDIR/grade-kubeconfig and $TMPDIR/multikueue-kubeconfig")
        self._stage = bet1402.load("grade_stage")
        self._kubectl = bet1402.load("grade_stage.kubectl")
        self._access = {
            ns: self._kubectl.Access(ns, os.path.join(tmp, KUBECONFIGS[ns]), MANAGER_CONTEXT) for ns in NAMESPACES
        }

    def _call(self, namespace: str, *args: str, what: str) -> str:
        what = f"{what} ({MANAGER_CONTEXT}, namespace {namespace})"
        deadline = time.monotonic() + self._stage.READ_SECONDS
        try:
            code, stdout, stderr = self._kubectl.call(self._access[namespace].argv(*args), deadline=deadline, what=what)
        except self._stage.StageError as error:
            raise ManagerError(str(error)) from None
        if code != 0:
            raise ManagerError(str(self._kubectl.failure(what, code, stderr)))
        return stdout.decode("utf-8", "replace")

    def jobs(self, namespace: str, selector: str) -> str:
        return self._call(namespace, "get", "jobs", "-l", selector, "-o", "json", what=f"the Jobs of {selector}")

    def workload(self, namespace: str, job: dict) -> dict | None:
        try:
            return _m().multikueue.workload_of(self._access[namespace], job, timeout_seconds=self._stage.READ_SECONDS)
        except self._stage.StageError as error:
            raise ManagerError(str(error)) from None

    def dry_run(self, namespace: str, path: Path) -> str:
        args = ("create", "--dry-run=server", "-f", str(path), "-o", "jsonpath={.spec.managedBy}")
        return self._call(namespace, *args, what="the server dry run")

    def create(self, namespace: str, path: Path) -> str:
        return self._call(namespace, "create", "-f", str(path), "-o", "json", what="the create")


# --- the command line ---------------------------------------------------------------------------------------------


def _parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(prog="ledger.py", description=__doc__.split("\n\n")[0])
    commands = parser.add_subparsers(dest="command", required=True)
    folders = {"choices": FOLDERS, "required": True, "help": "the report folder below results/BET-2428/"}
    job = commands.add_parser("record-job", help="record an ended Job (Complete or Failed) from the manager and its reports")
    job.add_argument("intent", help="the Job's intent id (12 hex)")
    job.add_argument("--reports", **folders)
    ended_ = commands.add_parser("record-ended", help="record-job for every ended Job of the issue with no record yet")
    ended_.add_argument("--reports", **folders)
    hand = commands.add_parser("hand-record", help="write a hand record of a Job that record-job cannot record")
    hand.add_argument("intent", help="the Job's intent id (12 hex)")
    hand.add_argument("--reports", **folders)
    how = hand.add_mutually_exclusive_group(required=True)
    how.add_argument("--never-created", action="store_true", help="the manager refused the create: 0 hours")
    how.add_argument("--unknown-outcome", action="store_true", help="the create's outcome is unknown: the whole deadline")
    how.add_argument("--ran", action="store_true", help="the Job ran: its reported pods' hours, at least its deadline")
    hand.add_argument("--create-output", type=Path, help="with --never-created: a file holding the create's own output")
    for name, text in (
        ("may-create", "the budget snapshot with this manifest as the next Job: permit or refuse"),
        ("create", "create one Job through the submission loop (lock, snapshot, intent, create, read-back)"),
    ):
        command = commands.add_parser(name, help=text)
        command.add_argument("--manifest", type=Path, required=True, help="the rendered Job manifest, JSON")
        command.add_argument("--namespace", choices=NAMESPACES, required=True)
        command.add_argument("--deadline-seconds", type=int, required=True, help="the manifest's activeDeadlineSeconds")
    return parser


def main(
    argv: list[str] | None = None,
    *,
    bucket: Bucket | None = None,
    manager: Manager | None = None,
    environ: Mapping[str, str] | None = None,
    clock: Callable[[], str] = podreport.utc_now,
    out=None,
) -> int:
    args = _parser().parse_args(argv)
    environ = os.environ if environ is None else environ
    out = out or sys.stdout
    try:
        bucket = bucket or GcloudBucket()
        manager = manager or KubectlManager(environ)
        if args.command == "record-job":
            record_job(args.intent, args.reports, bucket=bucket, manager=manager, out=out)
        elif args.command == "record-ended":
            return record_ended(args.reports, bucket=bucket, manager=manager, out=out)
        elif args.command == "hand-record":
            how = NEVER_CREATED if args.never_created else UNKNOWN_OUTCOME if args.unknown_outcome else RAN
            evidence = None
            if args.create_output is not None:
                if how != NEVER_CREATED:
                    raise Refused("--create-output goes with --never-created only")
                try:
                    evidence = args.create_output.read_text(encoding="utf-8")
                except (OSError, UnicodeDecodeError) as error:
                    raise Refused(f"--create-output {args.create_output} cannot be read: {error}") from None
            hand_record(args.intent, args.reports, how, bucket=bucket, manager=manager, evidence=evidence, out=out)
        elif args.command == "may-create":
            facts, sha256, _data, snapshot = may_create(
                args.manifest, args.namespace, args.deadline_seconds, bucket=bucket, manager=manager
            )
            _say(out, f"the Job of intent {facts.intent} ({args.namespace}, manifest sha256 {sha256}):")
            _say(out, describe(snapshot))
            _say(out, "permit" if snapshot.permitted else "refuse")
            return 0 if snapshot.permitted else 1
        else:
            return create_job(
                args.manifest,
                args.namespace,
                args.deadline_seconds,
                bucket=bucket,
                manager=manager,
                environ=environ,
                clock=clock,
                out=out,
            )
    except (Refused, bet1402.Refused) as refusal:
        _say(out, f"refused: {refusal}")
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
