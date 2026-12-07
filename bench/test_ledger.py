"""Tests of ``ledger.py`` (plan.md v20, 5.11): ``pod_hours`` (rows P1-P12), ``record-job`` (one case per sentence of
its paragraph, with notes 1, 2, 4, 13 and the architect's note 5), ``budget_snapshot`` (rows 1-24, note 2, the stray
object), the round trip into BET-1402's readers (note 11), and the submission loop's steps.

The inputs are built as production builds them: pod reports by ``podreport.Reporter``, intents by
``ledger.intent_doc``, records by ``ledger.record_job`` and ``ledger.hand_record``, manager reads from the captures of
``fixtures/ledger/`` (``SOURCES.md``) and grading-tools' grade-client captures read in place. The bucket and the
manager are the fakes of ``conftest.py``: no test reaches gs:// or a cluster."""

from __future__ import annotations

import copy
import hashlib
import io
import json
import re
import sys
from datetime import datetime, timedelta

import pytest

import bet1402
import ledger
import podreport
from ledger import Failed, PodHours, Reservation, Snapshot

PRE, POST = ledger.PRE_DRIVERS, "bench/post-cutover/"
ROOT = ledger.ROOT
SESSION = "01a24815-5a66-77dc-931c-933d0793a7ed"
T0 = "2026-12-06T10:00:00Z"
CHECK, BUILD = "check", "build"
CHECK_INTENT, BUILD_INTENT = "c2e6b8f1d4a3", "b1d5a7e0c3f2"
CHECK_NAME = "bet2428-bench-check-66799c56d6f7-r4t8w"
BUILD_NAME = "bet2428-bench-build-66799c56d6f7-q7x2m"
CHECK_UID = "9a8b7c6d-5e4f-4a3b-9c2d-1e0f2a3b4c5d"
BUILD_UID = "5f0c1d2e-3a4b-4c5d-8e6f-7a8b9c0d1e2f"
STRAY = ROOT + PRE + ".write-test-1796506116.json"
ERR = "gcloud storage cp -r gs://theorem-build-io/x exited 1: ERROR: (gcloud.storage.cp) HTTPError 403: denied"
KERR = "the Jobs of theorem.dev/issue=BET-2428: kubectl exited 1: error: You must be logged in to the server (Unauthorized)"
PERMIT = (True, "submit: the spent pod-hours and the next Job's bound are within the ceiling")
OVER = (
    False,
    "do not submit: the next Job's bound passes the ceiling; tell the architect what is measured, what is left and its "
    "price",
)
RUNNING = {"active": 1, "startTime": T0, "conditions": [{"type": "Suspended", "status": "False", "reason": "JobResumed"}]}
COMPLETE = {"type": "Complete", "status": "True", "reason": "CompletionsReached"}
FAILED = {"type": "Failed", "status": "True", "reason": "BackoffLimitExceeded"}
#: Integers of the numeric_overflow cases. No float holds OVERSIZED: the float range ends near 1.8e308. A deadline of
#: HUGE_DEADLINE seconds is about 2.8e308 hours, which no float holds. A deadline of LARGE_DEADLINE seconds is about
#: 1.67e308 hours, which a float holds, and two such hours sum beyond the float range.
OVERSIZED = 10 ** 400
HUGE_DEADLINE = 10 ** 312
LARGE_DEADLINE = 6 * 10 ** 311


def at(seconds: int, base: str = T0) -> str:
    moment = datetime.strptime(base, podreport.TIME_FORMAT) + timedelta(seconds=seconds)
    return moment.strftime(podreport.TIME_FORMAT)


def grade_client(name: str) -> dict:
    """A capture of grading-tools' grade-client (``grade-client/tests/fixtures/k8s/``), read in place."""
    doc = json.loads((bet1402.checkout() / "grade-client/tests/fixtures/k8s" / name).read_text())
    doc.pop("_source")
    return doc


def list_text(*items) -> str:
    return json.dumps({"apiVersion": "v1", "items": list(items), "kind": "List", "metadata": {"resourceVersion": ""}})


def intent_of(job):
    return job["metadata"]["labels"][ledger.INTENT_LABEL]


def name_of(job):
    return job["metadata"]["name"]


def uid_of(job):
    return job["metadata"]["uid"]


def proposal(deadline=3600, intent="0123456789ab", sha=None):
    return ledger.Proposal(intent, "grade", deadline, sha or hashlib.sha256(b"proposed").hexdigest())


class World:
    """One test's bucket and manager, filled the way production fills them."""

    def __init__(self, store, bucket, manager, write_reports, fx):
        self.store, self.bucket, self.manager, self.write, self.fx = store, bucket, manager, write_reports, fx
        self.out = io.StringIO()

    def put_intent(self, intent, namespace, deadline, *, prefix=PRE, sha=None, generate_name="bet2428-bench-check-x-"):
        facts = ledger.ManifestFacts(intent, None, generate_name, deadline)
        doc = ledger.intent_doc(intent, namespace, facts, sha or hashlib.sha256(intent.encode()).hexdigest(), T0, SESSION)
        self.store[ledger.intent_object(prefix, intent)] = podreport.dumps(doc)

    def workload(self, kind, job, cluster):
        workload = self.fx.json(f"manager-workload-{kind}.json")
        workload["metadata"]["labels"]["kueue.x-k8s.io/job-uid"] = uid_of(job)
        workload["metadata"]["ownerReferences"][0].update(name=name_of(job), uid=uid_of(job))
        if cluster is None:
            del workload["status"]["clusterName"]
        else:
            workload["status"]["clusterName"] = cluster
        return workload

    def job(
        self,
        kind=CHECK,
        *,
        intent=None,
        name=None,
        uid=None,
        deadline=None,
        status=None,
        cluster="theorem-us-central1",
        created=True,
        intent_doc=True,
        prefix=PRE,
        on_manager=True,
    ):
        job = self.fx.json(f"manager-job-{kind}.json")
        meta = job["metadata"]
        intent = intent or intent_of(job)
        meta["labels"][ledger.INTENT_LABEL] = intent
        job["spec"]["template"]["metadata"]["labels"][ledger.INTENT_LABEL] = intent
        meta["name"] = name or meta["name"]
        meta["uid"] = uid or meta["uid"]
        if deadline is not None:
            job["spec"]["activeDeadlineSeconds"] = deadline
        if status is not None:
            job["status"] = copy.deepcopy(status)
        if intent_doc:
            self.put_intent(intent, meta["namespace"], job["spec"]["activeDeadlineSeconds"], prefix=prefix)
        if created:
            self.store[ledger.created_object(prefix, intent)] = podreport.dumps({**copy.deepcopy(job), "status": {}})
        if on_manager:
            self.manager.add(job, self.workload(kind, job, cluster))
        return job

    def pod(self, job, suffix, **kwargs):
        return self.write(intent_of(job), name_of(job), f"{name_of(job)}-{suffix}", **kwargs)

    def record(self, job, prefix=PRE):
        return ledger.record_job(intent_of(job), prefix, bucket=self.bucket, manager=self.manager, out=self.out)

    def recorded_and_gone(self, job):
        record = self.record(job)
        self.manager.remove(job)
        return record

    def hand(self, intent, how, prefix=PRE, evidence=None):
        return ledger.hand_record(
            intent, prefix, how, bucket=self.bucket, manager=self.manager, evidence=evidence, out=self.out
        )

    def doc(self, intent, prefix=PRE):
        return json.loads(self.store[ledger.record_object(prefix, intent)])

    def inputs(self):
        return ledger.gather(self.bucket, self.manager)

    def snapshot(self, next_manifest=None):
        return ledger.budget_snapshot(**self.inputs(), next_manifest=next_manifest)

    def empty_captures(self):
        self.manager.raw = {
            "grade": self.fx.bytes("manager-grade-empty.json").decode(),
            "builds-bet": self.fx.bytes("manager-builds-bet-empty.json").decode(),
        }


@pytest.fixture
def world(store, bucket, manager, write_reports, fx, bet):
    return World(store, bucket, manager, write_reports, fx)


def entry(pod, start, end, source, hours):
    return {"name": pod, "start": start, "end": end, "end_source": source, "hours": hours, "node": None, "instance_type": None}


def unseen(deadline):
    return entry(None, None, None, "deadline", deadline / 3600)


def _hours_overflow(what, deadline=HUGE_DEADLINE):
    """The refusal of a deadline whose hours no float holds, naming ``what``."""
    return f"{what}: the Job's deadline {deadline} s in hours is outside the finite numeric range"


# --- the loader of BET-1402's modules -----------------------------------------------------------------------------


def test_bet1402_loader_refusals(tmp_path):
    gt = bet1402.checkout()
    with pytest.raises(bet1402.Refused, match=r"^BET2428_GT_E68F is not set: "):
        bet1402.checkout({})
    with pytest.raises(bet1402.Refused, match=r"is not a directory$"):
        bet1402.checkout({bet1402.ENV: str(tmp_path / "absent")})
    broken = tmp_path / "broken"
    broken.mkdir()
    (broken / ".git").write_text("gitdir: /nonexistent-bet2428-gitdir\n")
    with pytest.raises(bet1402.Refused, match=r"rev-parse HEAD exited 128: fatal: not a git repository"):
        bet1402.checkout({bet1402.ENV: str(broken)})
    other = tmp_path / "other"
    (other / ".git" / "objects").mkdir(parents=True)
    (other / ".git" / "refs").mkdir()
    (other / ".git" / "HEAD").write_text("1" * 40 + "\n")
    with pytest.raises(bet1402.Refused, match=f"is a checkout at {'1' * 40}, not {bet1402.COMMIT}$"):
        bet1402.load("records", {bet1402.ENV: str(other)})
    # A second root at the same commit (the same worktree's git directory) is refused once the modules are loaded.
    alias = tmp_path / "alias"
    alias.mkdir()
    git = gt / ".git"
    (alias / ".git").write_text(git.read_text() if git.is_file() else f"gitdir: {git}\n")
    assert bet1402.checkout({bet1402.ENV: str(alias)}) == alias.resolve()
    bet1402.load("records")
    with pytest.raises(bet1402.Refused, match=r"BET-1402's modules are loaded from .* in this process, not from"):
        bet1402.load("records", {bet1402.ENV: str(alias)})


# --- pod_hours: rows P1 to P12 ------------------------------------------------------------------------------------

I, J = "a1b2c3d4e5f6", CHECK_NAME
P = J + "-x9k2p"
OTHER = "ffffffffffff"


B1, B2, B3 = (podreport.beat_name(seq) for seq in (1, 2, 3))


def reports(write, store, intent=I, job=J, pod=P, **kwargs):
    """``(start, beats, end)`` of one pod as ``podreport`` writes them (``ledger.split_pod`` of its objects); the
    objects leave the store again, so each case can write the same pod twice (``pod_hours`` takes the bytes)."""
    before = set(store)
    got = write(intent, job, pod, **kwargs)
    for name in set(store) - before:
        del store[name]
    return ledger.split_pod(got)


def _edit(raw: bytes, old: str, new: str) -> bytes:
    assert old.encode() in raw
    return raw.replace(old.encode(), new.encode())


def _good_start(r):
    return r(start=T0)[0]


def _beat_bytes(seq_at: dict) -> dict:
    """Beats as ``Reporter.beat`` writes them (``podreport.beat_doc``, ``podreport.dumps``), at seqs a test could not
    reach by writing them one by one."""
    pod = podreport.Pod(ROOT + PRE, J, P, I)
    return {podreport.beat_name(seq): podreport.dumps(podreport.beat_doc(pod, at=at)) for seq, at in seq_at.items()}


def _p1(r):
    start, beats, end = r(start=T0, beats=[at(30)], end=at(45))
    assert beats == {B1: beats[B1]}
    return start, beats, end, 3600, PodHours(P, T0, at(45), "runner", 45 / 3600, "theorem-us-central1")


def _p3(r):
    start, beats, end = r(start=T0, beats=[at(30), at(60)])
    assert sorted(beats) == [B1, B2] and end is None
    return start, dict(reversed(beats.items())), end, 3600, PodHours(P, T0, at(120), "beat", 120 / 3600, "theorem-us-central1")


def _p3_by_number(r):
    """The newest beat is the largest <seq> as a number: beats/1000000.json comes after beats/999999.json."""
    beats = _beat_bytes({999999: at(30), 1000000: at(60)})
    return _good_start(r), beats, None, 3600, PodHours(P, T0, at(120), "beat", 120 / 3600, "theorem-us-central1")


def _p8(raw: bytes, reason: str):
    def case(r):
        start, beats, _end = r(start=T0, beats=[at(30)])
        return start, {**beats, B2: raw}, None, 3600, f"pod {P}: {B2}: {reason}"

    return case


def _p8_of_another(field: str, value: str, reason: str):
    def case(r):
        start = _good_start(r)
        _s, other, _e = r(**{field: value}, start=T0, beats=[at(30)])
        return start, other, None, 3600, f"pod {P}: {B1}: {reason}"

    return case


def _p8_legacy(r):
    start, beats, _end = r(start=T0, beats=[at(30)])
    legacy = podreport.dumps(podreport.beat_doc(podreport.Pod(ROOT + PRE, J, P, I), at=at(30)))
    reason = f"pod {P}: beat.json: not a beat of the form beats/<seq>.json, so it gives no hours with no end.json"
    return start, {**beats, podreport.LEGACY_BEAT: legacy}, None, 3600, reason


def _p8_beside_end(r):
    start, beats, end = r(start=T0, beats=[at(30)], end=at(45))
    legacy = podreport.dumps(podreport.beat_doc(podreport.Pod(ROOT + PRE, J, P, I), at=at(30)))
    listed = {**beats, B2: b"", podreport.LEGACY_BEAT: legacy}
    return start, listed, end, 3600, PodHours(P, T0, at(45), "runner", 45 / 3600, "theorem-us-central1")


def _p9_earlier_than_before(r):
    start, beats, end = r(start=T0, beats=[at(60), at(30)])
    reason = f"pod {P}: {B2}: its beat {at(30)} is earlier than the beat before it, {B1} of {at(60)}"
    return start, beats, end, 3600, reason


def _p9_across_a_gap(r):
    start, beats, end = r(start=T0, beats=[at(60), at(90), at(30)], failed_beats={2})
    assert sorted(beats) == [B1, B3]
    reason = f"pod {P}: {B3}: its beat {at(30)} is earlier than the beat before it, {B1} of {at(60)}"
    return start, beats, end, 3600, reason


def _p10_other_keys(r):
    start, _beats, end = r(start=T0, end=at(45))
    return (
        start,
        {},
        _edit(end, '"exit_code"', f'"intent": "{I}", "exit_code"'),
        3600,
        f"pod {P}: end.json: not {{ended_at, exit_code, format, job, pod, started_at}}, with or without setup_error",
    )


def _p10_end_before_start(r):
    start, _beats, end = r(start=T0, end=at(10))
    reason = f"pod {P}: end.json: it ends at {at(10)}, before start.json's start {at(20)}"
    return _edit(start, T0, at(20)), {}, end, 3600, reason


def _p12(r):
    """A beat write failed after the first (its <seq> skipped): the newest beat written counts."""
    start, beats, end = r(start=T0, beats=[at(30), at(60), at(90)], failed_beats={2})
    assert sorted(beats) == [B1, B3]
    return start, beats, end, 3600, PodHours(P, T0, at(150), "beat", 150 / 3600, "theorem-us-central1")


def _p12_last_failed(r):
    start, beats, end = r(start=T0, beats=[at(30), at(60), at(90)], failed_beats={3})
    assert sorted(beats) == [B1, B2]
    return start, beats, end, 3600, PodHours(P, T0, at(120), "beat", 120 / 3600, "theorem-us-central1")


OTHER_JOB = "bet2428-bench-check-66799c56d6f7-aaaaa"
POD_CASES = {
    "P1": _p1,
    "P2": lambda r: (*r(start=T0, end=T0), 3600, PodHours(P, T0, T0, "runner", 0.0, "theorem-us-central1")),
    "P3": _p3,
    "P3 newest by seq number": _p3_by_number,
    "P4": lambda r: (*r(start=T0), 3600, PodHours(P, T0, at(60), "beat", 60 / 3600, "theorem-us-central1")),
    "P4 every beat failed": lambda r: (
        *r(start=T0, beats=[at(30), at(60)], failed_beats={1, 2}), 3600,
        PodHours(P, T0, at(60), "beat", 60 / 3600, "theorem-us-central1"),
    ),
    "P5": lambda r: (None, {}, None, 3600, PodHours(P, None, None, "deadline", 1.0, None)),
    "P5 no deadline": lambda r: (None, {}, None, 0, f"pod {P}: the Job's deadline 0 is not a positive whole number of seconds"),
    "P6": lambda r: (*r(start=T0, start_lost=True, end=at(45)), 7200, PodHours(P, None, None, "deadline", 2.0, None)),
    "P5 a deadline whose hours a float holds": lambda r: (
        None, {}, None, LARGE_DEADLINE, PodHours(P, None, None, "deadline", LARGE_DEADLINE / 3600, None)
    ),
    "P5 numeric_overflow deadline": lambda r: (None, {}, None, HUGE_DEADLINE, _hours_overflow(f"pod {P}")),
    "P6 numeric_overflow deadline": lambda r: (
        *r(start=T0, start_lost=True, end=at(45)), HUGE_DEADLINE, _hours_overflow(f"pod {P}")
    ),
    "P7 empty": lambda r: (b"", {}, None, 3600, f"pod {P}: start.json: empty"),
    "P7 unreadable": lambda r: (b"\xff\xfe", {}, None, 3600, f"pod {P}: start.json: unreadable (not UTF-8)"),
    "P7 malformed": lambda r: (b'{"format": 1', {}, None, 3600, f"pod {P}: start.json: not JSON"),
    "P7 other keys": lambda r: (
        _edit(_good_start(r), '"cluster"', '"worker"'), {}, None, 3600,
        f"pod {P}: start.json: its keys are ['format', 'intent', 'job', 'pod', 'started_at', 'worker'], not "
        "['cluster', 'format', 'intent', 'job', 'pod', 'started_at']",
    ),
    "P7 other intent": lambda r: (
        r(intent=OTHER, start=T0)[0], {}, None, 3600, f"pod {P}: start.json: the report of intent '{OTHER}', not {I}"
    ),
    "P7 other pod": lambda r: (
        r(pod=J + "-zzzzz", start=T0)[0], {}, None, 3600, f"pod {P}: start.json: the report of pod '{J}-zzzzz'"
    ),
    "P7 other Job": lambda r: (
        r(job=OTHER_JOB, start=T0)[0], {}, None, 3600, f"pod {P}: start.json: the report of Job '{OTHER_JOB}', not {J}"
    ),
    "P7 no time": lambda r: (
        _edit(_good_start(r), T0, "2026-13-06T10:00:00Z"), {}, None, 3600,
        f"pod {P}: start.json: started_at '2026-13-06T10:00:00Z' is no time",
    ),
    "P7 bad cluster": lambda r: (
        _edit(_good_start(r), '"theorem-us-central1"', '""'), {}, None, 3600,
        f"pod {P}: start.json: cluster '' is neither null nor a name",
    ),
    "P8 empty": _p8(b"", "empty"),
    "P8 unreadable": _p8(b"\x80", "unreadable (not UTF-8)"),
    "P8 malformed": _p8(b"{]", "not JSON"),
    "P8 other intent": _p8_of_another("intent", OTHER, f"the report of intent '{OTHER}', not {I}"),
    "P8 other pod": _p8_of_another("pod", J + "-zzzzz", f"the report of pod '{J}-zzzzz'"),
    "P8 other Job": _p8_of_another("job", OTHER_JOB, f"the report of Job '{OTHER_JOB}', not {J}"),
    "P8 legacy beat.json": _p8_legacy,
    "P8 not read beside end.json": _p8_beside_end,
    "P9 before start": lambda r: (
        *r(start=T0, beats=[at(-30)]), 3600, f"pod {P}: {B1}: its beat {at(-30)} is before start.json's start {T0}"
    ),
    "P9 earlier than the beat before it": _p9_earlier_than_before,
    "P9 across a gap": _p9_across_a_gap,
    "P10 empty": lambda r: (_good_start(r), {}, b"", 3600, f"pod {P}: end.json: empty"),
    "P10 unreadable": lambda r: (_good_start(r), {}, b"\xc3\x28", 3600, f"pod {P}: end.json: unreadable (not UTF-8)"),
    "P10 malformed": lambda r: (_good_start(r), {}, b"[1, 2]", 3600, f"pod {P}: end.json: not a JSON object"),
    "P10 other keys": _p10_other_keys,
    "P10 other Job": lambda r: (
        _good_start(r), {}, r(job=OTHER_JOB, start=T0, end=at(45))[2], 3600,
        f"pod {P}: end.json: the end of pod {P} of Job {OTHER_JOB}",
    ),
    "P10 other pod": lambda r: (
        _good_start(r), {}, r(pod=J + "-zzzzz", start=T0, end=at(45))[2], 3600,
        f"pod {P}: end.json: the end of pod {J}-zzzzz of Job {J}",
    ),
    "P10 ends before it starts": lambda r: (*r(start=T0, end=at(-10)), 3600, f"pod {P}: end.json: it ends before it starts"),
    "P10 ends before start.json": _p10_end_before_start,
    "P10 without start.json": lambda r: (None, {}, b"", 3600, f"pod {P}: end.json: empty"),
    "P11 start": lambda r: (Failed(ERR), {}, None, 3600, f"pod {P}: the read of start.json failed: {ERR}"),
    "P11 beat": lambda r: (_good_start(r), {B1: Failed(ERR)}, None, 3600, f"pod {P}: the read of {B1} failed: {ERR}"),
    "P11 end timeout": lambda r: (
        _good_start(r), {}, Failed("gcloud cp: no answer in 300 s"), 3600,
        f"pod {P}: the read of end.json failed: gcloud cp: no answer in 300 s",
    ),
    "P12": _p12,
    "P12 the last beat failed": _p12_last_failed,
}


@pytest.mark.parametrize("row", list(POD_CASES))
def test_pod_hours_table(row, write_reports, store, bet):
    start, beats, end, deadline, expected = POD_CASES[row](lambda **kw: reports(write_reports, store, **kw))
    if isinstance(expected, str):
        with pytest.raises(ledger.Refused) as refusal:
            ledger.pod_hours(start, beats, end, deadline, intent=I, pod=P, job=J)
        assert str(refusal.value) == expected
    else:
        assert ledger.pod_hours(start, beats, end, deadline, intent=I, pod=P, job=J) == expected


# --- record-job: one case per sentence of its paragraph -----------------------------------------------------------


def _s1_complete(w):
    job = w.job(BUILD)
    w.pod(job, "a1b2c", start=T0, end=at(900))
    record = w.record(job)
    assert record["status_counts"] == {"active": 0, "succeeded": 1, "failed": 0}
    assert record["pods"] == [entry(f"{BUILD_NAME}-a1b2c", T0, at(900), "runner", 0.25)]
    assert w.doc(BUILD_INTENT) == record


def _s1_failed(w):
    job = w.job(CHECK)
    w.pod(job, "x9k2p", start=T0, end=at(45))
    assert w.record(job)["hours"] == 45 / 3600


def _s1_not_ended(w):
    job = w.job(CHECK, status=RUNNING)
    with pytest.raises(ledger.Refused) as refusal:
        w.record(job)
    assert str(refusal.value) == f"Job {CHECK_NAME} (intent {CHECK_INTENT}) shows neither Complete nor Failed: it has not ended"
    assert ledger.record_object(PRE, CHECK_INTENT) not in w.store
    assert ledger.manager_final_object(PRE, CHECK_INTENT) not in w.store


def _s2_record_ended(w):
    w.store[STRAY] = b'{"written": "by a write test of 2026-12-05"}'
    check = w.job(CHECK)
    w.pod(check, "x9k2p", start=T0, end=at(45))
    build = w.job(BUILD)
    running = w.job(CHECK, intent="0000000000a1", name="bet2428-bench-check-r", uid="u-running", status=RUNNING)
    done = w.job(CHECK, intent="0000000000a2", name="bet2428-bench-check-d", uid="u-done")
    w.record(done)
    post = w.job(CHECK, intent="0000000000a3", name="bet2428-bench-check-p", uid="u-post", prefix=POST)
    bare = w.job(CHECK, intent="0000000000a4", name="bet2428-bench-check-b", uid="u-bare", intent_doc=False, created=False)
    del bare["metadata"]["labels"][ledger.INTENT_LABEL]
    w.out = io.StringIO()
    assert ledger.record_ended(PRE, bucket=w.bucket, manager=w.manager, out=w.out) == 0
    assert w.out.getvalue().splitlines() == [
        f"recorded gs://theorem-build-io/{ROOT}{PRE}jobs/{CHECK_INTENT}.json: Job {CHECK_NAME} (grade), "
        "cluster theorem-us-central1, 1 pods, 0.012500 pod-hours",
        f"skipped grade/{name_of(post)}: its intent 0000000000a3 is not in {ROOT}{PRE}intent/",
        f"skipped grade/{name_of(bare)}: it has no intent label",
        f"recorded gs://theorem-build-io/{ROOT}{PRE}jobs/{BUILD_INTENT}.json: Job {BUILD_NAME} (builds-bet), "
        "cluster theorem-us-central1, 1 pods, 2.000000 pod-hours",
        "record-ended: 2 recorded, 0 refused",
    ]
    assert ledger.record_object(PRE, intent_of(running)) not in w.store
    assert w.doc(BUILD_INTENT)["pods"] == [unseen(7200)]


def _s2_refused(w):
    w.job(CHECK)
    w.manager.workload_fail = "the Workload of Job x: kubectl exited 1: error: the server was unable to return a response"
    assert ledger.record_ended(PRE, bucket=w.bucket, manager=w.manager, out=w.out) == 1
    assert w.out.getvalue().splitlines() == [
        f"not recorded: grade/{CHECK_NAME} (intent {CHECK_INTENT}): the manager read of the Workload of Job {CHECK_NAME} "
        f"failed: {w.manager.workload_fail}",
        "record-ended: 0 recorded, 1 refused",
    ]


def _s3_post_cutover(w):
    job = w.job(CHECK, prefix=POST)
    w.pod(job, "x9k2p", start=T0, end=at(45), prefix=POST)
    record = w.record(job, prefix=POST)
    assert record["pods"] == [entry(f"{CHECK_NAME}-x9k2p", T0, at(45), "runner", 45 / 3600)]
    assert sorted(n for n in w.store if "/jobs/" in n and "/pods/" not in n) == [
        f"{ROOT}{POST}jobs/{CHECK_INTENT}.json",
        f"{ROOT}{POST}jobs/{CHECK_INTENT}/manager-final.json",
    ]


def _s3_other_folder(w):
    with pytest.raises(ledger.Refused) as refusal:
        ledger.record_job(CHECK_INTENT, "jobs/", bucket=w.bucket, manager=w.manager)
    assert str(refusal.value) == "the report folder 'jobs/' is not one of pre-drivers/, bench/post-cutover/"


def _s4_reads_once(w):
    job = w.job(CHECK, cluster="grade-us-west1")
    w.pod(job, "x9k2p", start=T0, end=at(45), cluster="theorem-us-central1")
    record = w.record(job)
    assert w.manager.calls == [("jobs", "grade", f"theorem.dev/bench-intent={CHECK_INTENT}"), ("workload", "grade", CHECK_UID)]
    assert (record["uid"], record["active_deadline_seconds"], record["cluster"]) == (CHECK_UID, 3600, "grade-us-west1")
    assert record["status_counts"] == {"active": 0, "succeeded": 0, "failed": 1}
    assert record["start_clusters"] == ["theorem-us-central1"]


def _s4_deadline_not_the_intents(w):
    job = w.job(CHECK)
    job["spec"]["activeDeadlineSeconds"] = 3601
    with pytest.raises(ledger.Refused) as refusal:
        w.record(job)
    assert str(refusal.value) == f"Job {CHECK_NAME}: its deadline 3601 s is not its intent's 3600 s"


def _s4_counts_malformed(w):
    job = w.job(CHECK)
    job["status"]["failed"] = "1"
    with pytest.raises(ledger.Refused) as refusal:
        w.record(job)
    assert str(refusal.value) == f"Job {CHECK_NAME}: status.failed '1' is no count"


def _s5_pod_hours(w):
    job = w.job(CHECK, status={"failed": 2, "conditions": [FAILED]})
    w.pod(job, "aaaaa", start=T0, end=at(45))
    w.pod(job, "bbbbb", start=at(100), beats=[at(130), at(160)])
    assert w.record(job)["pods"] == [
        entry(f"{CHECK_NAME}-aaaaa", T0, at(45), "runner", 45 / 3600),
        entry(f"{CHECK_NAME}-bbbbb", at(100), at(220), "beat", 120 / 3600),
    ]


def _s6_unseen(w):
    lost = grade_client("spot-preemption-disruptiontarget-other-lane--job-s4-bet980-sgg-356c6280-python-n6tw4.json")
    job = w.job(CHECK, status=lost["status"])
    record = w.record(job)
    assert record["status_counts"] == {"active": 0, "succeeded": 0, "failed": 1}
    assert (record["pods"], record["hours"]) == ([unseen(3600)], 1.0)


def _s6_unseen_beside_reported(w):
    job = w.job(CHECK, status={"failed": 3, "conditions": [FAILED]})
    w.pod(job, "aaaaa", start=T0, end=at(45))
    w.pod(job, "bbbbb", start=T0, start_lost=True, end=at(45))
    record = w.record(job)
    assert record["pods"] == [
        entry(f"{CHECK_NAME}-aaaaa", T0, at(45), "runner", 45 / 3600),
        entry(f"{CHECK_NAME}-bbbbb", None, None, "deadline", 1.0),
        unseen(3600),
    ]


def _s7_uncounted_pod(w):
    job = w.job(BUILD, status={"conditions": [COMPLETE]})
    w.pod(job, "a1b2c", start=T0, end=at(900))
    record = w.record(job)
    assert record["status_counts"] == {"active": 0, "succeeded": 0, "failed": 0}
    assert (record["pods"], record["hours"]) == ([entry(f"{BUILD_NAME}-a1b2c", T0, at(900), "runner", 0.25)], 0.25)


def _s8_manager_final(w):
    job = w.job(CHECK)
    w.record(job)
    assert w.store[ledger.manager_final_object(PRE, CHECK_INTENT)] == podreport.dumps(job)
    w.record(job)  # the same Job read and record again: create-only, the same bytes stand


def _s8_manager_final_other(w):
    job = w.job(CHECK)
    w.store[ledger.manager_final_object(PRE, CHECK_INTENT)] = b"{}"
    with pytest.raises(ledger.Refused) as refusal:
        w.record(job)
    assert str(refusal.value) == (
        f"gs://theorem-build-io/{ROOT}{PRE}jobs/{CHECK_INTENT}/manager-final.json exists with other content: "
        "it is never replaced"
    )
    assert ledger.record_object(PRE, CHECK_INTENT) not in w.store


def _s9_fields(w):
    job = w.job(CHECK)
    w.pod(job, "x9k2p", start=T0, end=at(45))
    w.record(job)
    assert w.doc(CHECK_INTENT) == {
        "format": 1,
        "intent": CHECK_INTENT,
        "written_by": "record-job",
        "hand": None,
        "kind": "bet2428-bench-check",
        "job": CHECK_NAME,
        "uid": CHECK_UID,
        "namespace": "grade",
        "cluster": "theorem-us-central1",
        "queue": "legion",
        "active_deadline_seconds": 3600,
        "status_counts": {"active": 0, "succeeded": 0, "failed": 1},
        "run_ids": None,
        "admitted": True,
        "start_clusters": ["theorem-us-central1"],
        "pods": [entry(f"{CHECK_NAME}-x9k2p", T0, at(45), "runner", 45 / 3600)],
        "hours": 45 / 3600,
        "evidence": None,
    }


def _s9_run_ids(w):
    job = w.job(CHECK)
    job["metadata"]["annotations"] = {ledger.RUN_IDS_ANNOTATION: '["66799c56d6f7-a-object-none-none-cap19780"]'}
    assert w.record(job)["run_ids"] == ["66799c56d6f7-a-object-none-none-cap19780"]


def _s9_run_ids_malformed(w):
    job = w.job(CHECK)
    job["metadata"]["annotations"] = {ledger.RUN_IDS_ANNOTATION: '["", 3]'}
    with pytest.raises(ledger.Refused) as refusal:
        w.record(job)
    assert str(refusal.value) == f"Job {CHECK_NAME}: theorem.dev/bench-run-ids is not a JSON list of run ids"


def _s10_never_admitted(w):
    job = w.job(CHECK, status={"conditions": [FAILED]}, cluster=None)
    record = w.record(job)
    assert (record["admitted"], record["cluster"], record["pods"], record["hours"]) == (False, None, [], 0.0)


def _s11_manager_read_fails(w):
    w.job(CHECK)
    w.manager.fail["grade"] = KERR
    with pytest.raises(ledger.Refused) as refusal:
        ledger.record_job(CHECK_INTENT, PRE, bucket=w.bucket, manager=w.manager)
    assert str(refusal.value) == (
        f"the manager read of the Job of intent {CHECK_INTENT} (namespace grade) failed: {KERR}"
    )
    assert not [n for n in w.store if "/jobs/" in n]


def _s11_job_gone(w):
    w.job(CHECK, on_manager=False)
    with pytest.raises(ledger.Refused) as refusal:
        ledger.record_job(CHECK_INTENT, PRE, bucket=w.bucket, manager=w.manager)
    assert str(refusal.value) == f"the Job of intent {CHECK_INTENT} is no longer on the manager (namespace grade)"


def _s11_workload_read_fails(w):
    job = w.job(CHECK)
    w.manager.workload_fail = "the Workload of Job x: kubectl gave no answer in 120.0 s, and was stopped"
    with pytest.raises(ledger.Refused) as refusal:
        w.record(job)
    assert str(refusal.value) == f"the manager read of the Workload of Job {CHECK_NAME} failed: {w.manager.workload_fail}"


def _s12_hand_from_reports(w):
    w.store[STRAY] = b'{"written": "by a write test of 2026-12-05"}'
    job = w.job(CHECK, on_manager=False)
    w.pod(job, "aaaaa", start=T0, end=at(45))
    w.pod(job, "bbbbb", start=T0, start_lost=True, end=at(45))
    doc = w.hand(CHECK_INTENT, ledger.RAN)
    assert (doc["written_by"], doc["hand"]) == ("hand", "ran")
    assert doc["pods"] == [
        entry(f"{CHECK_NAME}-aaaaa", T0, at(45), "runner", 45 / 3600),
        entry(f"{CHECK_NAME}-bbbbb", None, None, "deadline", 1.0),
    ]
    assert doc["hours"] == 45 / 3600 + 1.0
    assert w.doc(CHECK_INTENT) == doc


def _s13_sources(w):
    job = w.job(CHECK, on_manager=False, deadline=5400)
    w.pod(job, "aaaaa", start=T0, start_lost=True, end=at(45))
    w.pod(job, "bbbbb", start=T0, end=at(45), cluster="theorem-us-central1")
    doc = w.hand(CHECK_INTENT, ledger.RAN)
    assert (doc["uid"], doc["active_deadline_seconds"], doc["cluster"]) == (CHECK_UID, 5400, "theorem-us-central1")
    assert doc["pods"][0] == entry(f"{CHECK_NAME}-aaaaa", None, None, "deadline", 1.5)


def _s13_no_read_back(w):
    job = w.job(CHECK, on_manager=False, created=False)
    w.pod(job, "aaaaa", start=T0, end=at(45))
    doc = w.hand(CHECK_INTENT, ledger.RAN)
    assert (doc["uid"], doc["job"], doc["cluster"]) == (None, CHECK_NAME, "theorem-us-central1")


def _s13_clusters_disagree(w):
    job = w.job(CHECK, on_manager=False)
    w.pod(job, "aaaaa", start=T0, end=at(45), cluster="theorem-us-central1")
    w.pod(job, "bbbbb", start=T0, end=at(45), cluster="grade-us-west1")
    doc = w.hand(CHECK_INTENT, ledger.RAN)
    assert (doc["cluster"], doc["start_clusters"]) == (None, ["grade-us-west1", "theorem-us-central1"])


def _s13_start_json_unlike_workload(w):
    """Architect's note 5: a record-job record shows a start.json cluster unlike its Workload's, so no hand record
    takes its cluster from start.json."""
    first = w.job(BUILD, cluster="dispatch")
    w.pod(first, "a1b2c", start=T0, end=at(900), cluster="theorem-us-central1")
    w.recorded_and_gone(first)
    job = w.job(CHECK, on_manager=False)
    w.pod(job, "aaaaa", start=T0, end=at(45), cluster="theorem-us-central1")
    assert w.hand(CHECK_INTENT, ledger.RAN)["cluster"] is None


def _s14_deadline_larger(w):
    job = w.job(CHECK, on_manager=False)
    w.pod(job, "aaaaa", start=T0, end=at(45))
    assert w.hand(CHECK_INTENT, ledger.RAN)["hours"] == 1.0


def _s14_reported_larger(w):
    job = w.job(CHECK, on_manager=False, deadline=60)
    w.pod(job, "aaaaa", start=T0, end=at(100))
    assert w.hand(CHECK_INTENT, ledger.RAN)["hours"] == 100 / 3600


def _s15_c10_input(w):
    job = w.job(CHECK, on_manager=False, created=False)
    w.pod(job, "aaaaa", start=T0, end=at(45), cluster=OSError("no answer"))
    doc = w.hand(CHECK_INTENT, ledger.RAN)
    assert (doc["uid"], doc["cluster"], doc["start_clusters"]) == (None, None, [])


def _s16_never_created(w):
    w.put_intent(CHECK_INTENT, "grade", 3600)
    text = 'Error from server (Forbidden): error when creating "manifest.json": admission webhook denied the request'
    doc = w.hand(CHECK_INTENT, ledger.NEVER_CREATED, evidence=text)
    assert (doc["hours"], doc["pods"], doc["admitted"], doc["evidence"], doc["uid"]) == (0.0, [], False, text, None)


def _s16_never_created_needs_output(w):
    w.put_intent(CHECK_INTENT, "grade", 3600)
    with pytest.raises(ledger.Refused) as refusal:
        w.hand(CHECK_INTENT, ledger.NEVER_CREATED)
    assert str(refusal.value) == "a never-created record needs the create's own output (--create-output)"


def _s16_never_created_manager_unread(w):
    w.put_intent(CHECK_INTENT, "grade", 3600)
    w.manager.fail["grade"] = KERR
    with pytest.raises(ledger.Refused) as refusal:
        w.hand(CHECK_INTENT, ledger.NEVER_CREATED, evidence="refused")
    assert str(refusal.value) == (
        f"the manager read of the Job of intent {CHECK_INTENT} (namespace grade) failed, so it cannot show that no Job "
        f"was made: {KERR}"
    )


def _s16_job_on_manager(w):
    w.job(CHECK, created=False)
    with pytest.raises(ledger.Refused) as refusal:
        w.hand(CHECK_INTENT, ledger.NEVER_CREATED, evidence="refused")
    assert str(refusal.value) == f"Job {CHECK_NAME} of intent {CHECK_INTENT} is on the manager: run record-job {CHECK_INTENT}"


def _s17_unknown_outcome(w):
    w.put_intent(CHECK_INTENT, "grade", 5400)
    w.manager.fail["grade"] = KERR
    doc = w.hand(CHECK_INTENT, ledger.UNKNOWN_OUTCOME)
    assert (doc["hours"], doc["pods"], doc["admitted"], doc["uid"]) == (1.5, [], None, None)


def _s17_unknown_outcome_but_it_ran(w):
    job = w.job(CHECK, on_manager=False, created=False)
    w.pod(job, "aaaaa", start=T0, end=at(45))
    with pytest.raises(ledger.Refused) as refusal:
        w.hand(CHECK_INTENT, ledger.UNKNOWN_OUTCOME)
    assert str(refusal.value) == f"pod reports of intent {CHECK_INTENT} show that its Job ran ({CHECK_NAME}-aaaaa): --ran"


def _note2_two_jobs(w):
    first = w.job(CHECK)
    second = copy.deepcopy(first)
    second["metadata"].update(name="bet2428-bench-check-again", uid="u-again")
    w.manager.add(second)
    with pytest.raises(ledger.Refused) as refusal:
        ledger.record_job(CHECK_INTENT, PRE, bucket=w.bucket, manager=w.manager)
    assert str(refusal.value) == (
        f"2 manager Jobs carry intent {CHECK_INTENT}: {CHECK_NAME}, bet2428-bench-check-again (note 2: one intent, one Job)"
    )


def _note2_read_back_of_another_job(w):
    job = w.job(CHECK)
    w.store[ledger.created_object(PRE, CHECK_INTENT)] = podreport.dumps(
        {**job, "metadata": {**job["metadata"], "uid": "u-first"}}
    )
    with pytest.raises(ledger.Refused) as refusal:
        w.record(job)
    assert str(refusal.value) == f"Job {CHECK_NAME} has UID {CHECK_UID}; created/{CHECK_INTENT}.json names u-first (note 2)"


def _note4_cluster_from_start_json(w):
    job = w.job(CHECK, cluster=None)
    w.pod(job, "aaaaa", start=T0, end=at(45), cluster="theorem-us-central1")
    w.pod(job, "bbbbb", start=T0, end=at(45), cluster=OSError("no answer"))
    assert w.record(job)["cluster"] == "theorem-us-central1"


def _note4_start_json_clusters_disagree(w):
    job = w.job(CHECK, cluster=None)
    w.pod(job, "aaaaa", start=T0, end=at(45), cluster="theorem-us-central1")
    w.pod(job, "bbbbb", start=T0, end=at(45), cluster="grade-us-west1")
    assert w.record(job)["cluster"] is None


def _note13_cluster_and_no_pods(w):
    job = w.job(CHECK, status={"conditions": [FAILED]})
    record = w.record(job)
    assert (record["admitted"], record["cluster"], record["pods"], record["hours"]) == (True, "theorem-us-central1", [], 0.0)


def _refused_record(w, job, reason):
    """``record-job`` of ``job`` is refused with ``reason``, and writes neither its record nor manager-final.json."""
    with pytest.raises(ledger.Refused) as refusal:
        w.record(job)
    assert str(refusal.value) == reason
    assert ledger.record_object(PRE, intent_of(job)) not in w.store
    assert ledger.manager_final_object(PRE, intent_of(job)) not in w.store


def _refused_hand(w, how, reason):
    """``hand-record`` of CHECK_INTENT is refused with ``reason``, and writes no record."""
    with pytest.raises(ledger.Refused) as refusal:
        w.hand(CHECK_INTENT, how)
    assert str(refusal.value) == reason
    assert ledger.record_object(PRE, CHECK_INTENT) not in w.store


def _s5_numeric_overflow_deadline_pod(w):
    job = w.job(CHECK, deadline=HUGE_DEADLINE)
    w.pod(job, "bbbbb", start=T0, start_lost=True, end=at(45))
    _refused_record(w, job, _hours_overflow(f"pod {CHECK_NAME}-bbbbb"))


def _s5_numeric_overflow_deadline_unused(w):
    """A deadline that no pod of the record counts is never turned into hours: the record and the snapshot keep the
    reported pod's hours."""
    job = w.job(CHECK, deadline=HUGE_DEADLINE)
    w.pod(job, "x9k2p", start=T0, end=at(45))
    record = w.recorded_and_gone(job)
    assert (record["active_deadline_seconds"], record["hours"]) == (HUGE_DEADLINE, 45 / 3600)
    assert w.snapshot() == Snapshot(45 / 3600, (), None, None, ())


def _s6_numeric_overflow_unseen_deadline(w):
    _refused_record(w, w.job(CHECK, deadline=HUGE_DEADLINE), _hours_overflow("an unseen pod"))


def _s6_numeric_overflow_sum(w):
    """Two unseen pods, each of hours that a float holds, whose sum no float holds."""
    job = w.job(CHECK, deadline=LARGE_DEADLINE, status={"failed": 2, "conditions": [FAILED]})
    _refused_record(w, job, f"the pods of Job {CHECK_NAME} sum to hours outside the finite numeric range")


def _s6_numeric_overflow_count(w):
    """A status count that gives more unseen pods than a list holds is refused before the list is made."""
    job = w.job(CHECK, status={"failed": OVERSIZED, "conditions": [FAILED]})
    counts = {"active": 0, "succeeded": 0, "failed": OVERSIZED}
    _refused_record(w, job, f"Job {CHECK_NAME}: its status counts {counts} give more unseen pods than the "
                            f"{sys.maxsize} entries a list holds")


def _s12_numeric_overflow_sum(w):
    """Two deadline pods of a ran Job, each of hours that a float holds, whose sum no float holds."""
    job = w.job(CHECK, on_manager=False, deadline=LARGE_DEADLINE)
    w.pod(job, "aaaaa", start=T0, start_lost=True, end=at(45))
    w.pod(job, "bbbbb", start=T0, start_lost=True, end=at(45))
    _refused_hand(w, ledger.RAN, f"the pods of intent {CHECK_INTENT} sum to hours outside the finite numeric range")


def _s13_numeric_overflow_prior_record(w):
    """A prior record whose hours no float holds is of another form: the hand record that reads it is refused."""
    first = w.job(BUILD)
    w.pod(first, "a1b2c", start=T0, end=at(900))
    w.recorded_and_gone(first)
    name = ledger.record_object(PRE, BUILD_INTENT)
    w.store[name] = podreport.dumps({**json.loads(w.store[name]), "hours": OVERSIZED})
    job = w.job(CHECK, on_manager=False)
    w.pod(job, "aaaaa", start=T0, end=at(45))
    _refused_hand(w, ledger.RAN, f"jobs/{BUILD_INTENT}.json: hours {OVERSIZED!r} is no count of hours")


def _s14_numeric_overflow_ran(w):
    job = w.job(CHECK, on_manager=False, deadline=HUGE_DEADLINE)
    w.pod(job, "aaaaa", start=T0, end=at(45))
    _refused_hand(w, ledger.RAN, _hours_overflow(f"the ran hours of intent {CHECK_INTENT}"))


def _s16_numeric_overflow_never_created(w):
    """A never-created record counts 0 hours: its deadline, whose hours no float holds, is never turned into hours,
    by the writer or by the snapshot."""
    w.put_intent(CHECK_INTENT, "grade", HUGE_DEADLINE)
    doc = w.hand(CHECK_INTENT, ledger.NEVER_CREATED, evidence="Error from server (Forbidden): denied")
    assert (doc["hours"], doc["active_deadline_seconds"]) == (0.0, HUGE_DEADLINE)
    assert w.snapshot() == Snapshot(0.0, (), None, None, ())


def _s17_numeric_overflow_unknown_outcome(w):
    w.put_intent(CHECK_INTENT, "grade", HUGE_DEADLINE)
    _refused_hand(w, ledger.UNKNOWN_OUTCOME, _hours_overflow(f"the unknown-outcome hours of intent {CHECK_INTENT}"))


RECORD_JOB_CASES = {
    "S1 Complete": _s1_complete,
    "S1 Failed": _s1_failed,
    "S1 not ended": _s1_not_ended,
    "S2 record-ended": _s2_record_ended,
    "S2 record-ended refusal": _s2_refused,
    "S3 post-cutover folder (note 1)": _s3_post_cutover,
    "S3 other folder": _s3_other_folder,
    "S4 reads once each": _s4_reads_once,
    "S4 deadline not the intent's": _s4_deadline_not_the_intents,
    "S4 status count malformed": _s4_counts_malformed,
    "S5 pod_hours of each pod": _s5_pod_hours,
    "S5 numeric_overflow deadline pod (P6)": _s5_numeric_overflow_deadline_pod,
    "S5 numeric_overflow deadline that no pod counts": _s5_numeric_overflow_deadline_unused,
    "S6 unseen pod (P5)": _s6_unseen,
    "S6 unseen beside reported": _s6_unseen_beside_reported,
    "S6 numeric_overflow unseen pod deadline": _s6_numeric_overflow_unseen_deadline,
    "S6 numeric_overflow sum of unseen pods": _s6_numeric_overflow_sum,
    "S6 numeric_overflow status count": _s6_numeric_overflow_count,
    "S7 uncounted pod still counted": _s7_uncounted_pod,
    "S8 manager-final.json": _s8_manager_final,
    "S8 manager-final.json other": _s8_manager_final_other,
    "S9 record fields": _s9_fields,
    "S9 run ids": _s9_run_ids,
    "S9 run ids malformed": _s9_run_ids_malformed,
    "S10 never admitted": _s10_never_admitted,
    "S11 manager read fails": _s11_manager_read_fails,
    "S11 Job gone": _s11_job_gone,
    "S11 Workload read fails": _s11_workload_read_fails,
    "S12 hand record from reports": _s12_hand_from_reports,
    "S12 numeric_overflow sum of reported pods": _s12_numeric_overflow_sum,
    "S13 hand record sources": _s13_sources,
    "S13 no read-back": _s13_no_read_back,
    "S13 start.json clusters disagree": _s13_clusters_disagree,
    "S13 start.json unlike Workload (architect note 5)": _s13_start_json_unlike_workload,
    "S13 numeric_overflow prior record": _s13_numeric_overflow_prior_record,
    "S14 deadline larger": _s14_deadline_larger,
    "S14 reported larger": _s14_reported_larger,
    "S14 numeric_overflow ran deadline": _s14_numeric_overflow_ran,
    "S15 C10 input": _s15_c10_input,
    "S16 never created": _s16_never_created,
    "S16 never created needs output": _s16_never_created_needs_output,
    "S16 never created, manager unread": _s16_never_created_manager_unread,
    "S16 Job on the manager": _s16_job_on_manager,
    "S16 numeric_overflow never created": _s16_numeric_overflow_never_created,
    "S17 unknown outcome": _s17_unknown_outcome,
    "S17 unknown outcome but it ran": _s17_unknown_outcome_but_it_ran,
    "S17 numeric_overflow unknown outcome deadline": _s17_numeric_overflow_unknown_outcome,
    "note 2 two Jobs": _note2_two_jobs,
    "note 2 read-back of another Job": _note2_read_back_of_another_job,
    "note 4 cluster from start.json": _note4_cluster_from_start_json,
    "note 4 start.json clusters disagree": _note4_start_json_clusters_disagree,
    "note 13 cluster and no pods": _note13_cluster_and_no_pods,
}


@pytest.mark.parametrize("case", list(RECORD_JOB_CASES))
def test_record_job_table(case, world):
    RECORD_JOB_CASES[case](world)


# --- budget_snapshot: rows 1 to 24 and note 2 ---------------------------------------------------------------------


def _row1(w):
    w.empty_captures()
    assert w.snapshot(proposal()) == Snapshot(0.0, (), 1.0, PERMIT, ())


def _row2(w):
    job = w.job(BUILD, status={"failed": 1, "succeeded": 1, "conditions": [COMPLETE]})
    w.pod(job, "aaaaa", start=T0, end=at(900))
    w.pod(job, "bbbbb", start=at(1000), end=at(2800))
    w.recorded_and_gone(job)
    assert w.snapshot(proposal()) == Snapshot(0.75, (), 1.0, PERMIT, ())


def _row3_unseen(w):
    lost = grade_client("spot-preemption-disruptiontarget-other-lane--job-s4-bet980-sgg-356c6280-python-n6tw4.json")
    w.recorded_and_gone(w.job(CHECK, status=lost["status"]))
    assert w.snapshot(proposal()) == Snapshot(1.0, (), 1.0, PERMIT, ())


def _row3_deadline(w):
    job = w.job(CHECK)
    w.pod(job, "aaaaa", start=T0, start_lost=True, end=at(45))
    w.recorded_and_gone(job)
    assert w.snapshot(proposal()) == Snapshot(1.0, (), 1.0, PERMIT, ())


def _row4(w):
    w.job(CHECK, status=RUNNING)
    w.store[ledger.created_object(PRE, CHECK_INTENT)] = w.fx.bytes("created-check.json")  # the read-back's own shape
    expected = Snapshot(0.0, (Reservation("4", f"grade/{CHECK_NAME}", CHECK_INTENT, 1.0),), 1.0, PERMIT, ())
    assert w.snapshot(proposal()) == expected


def _row4b(w):
    w.job(BUILD, status=RUNNING)
    expected = Snapshot(0.0, (Reservation("4b", f"builds-bet/{BUILD_NAME}", BUILD_INTENT, 2.0),), 1.0, PERMIT, ())
    assert w.snapshot(proposal()) == expected


def _row5(w):
    job = w.job(CHECK)
    w.pod(job, "aaaaa", start=T0, end=at(900))
    w.record(job)
    assert w.snapshot(proposal()) == Snapshot(0.25, (), 1.0, PERMIT, ())


def _row5b(w):
    w.job(CHECK)
    assert w.snapshot(proposal()).refusals == (
        f"row 5b: Job grade/{CHECK_NAME} (intent {CHECK_INTENT}) has ended and has no record yet: run record-job",
    )


def _ceiling(w, proposed_seconds):
    job = w.job(CHECK, deadline=1_620_000)
    w.pod(job, "aaaaa", start=T0, end=at(449 * 3600))
    w.recorded_and_gone(job)
    return w.snapshot(proposal(deadline=proposed_seconds))


def _row6(w):
    assert _ceiling(w, 3596) == Snapshot(449.0, (), 3596 / 3600, PERMIT, ())  # 449.9989 pod-hours


def _row7(w):
    assert _ceiling(w, 3600) == Snapshot(449.0, (), 1.0, PERMIT, ())  # 450.0000 pod-hours


def _row8(w):
    snapshot = _ceiling(w, 3604)  # 450.0011 pod-hours
    assert snapshot == Snapshot(449.0, (), 3604 / 3600, OVER, ()) and not snapshot.permitted


def _refusals(w, next_manifest=None):
    snapshot = w.snapshot(next_manifest)
    assert snapshot.spent is None and snapshot.decision is None
    return snapshot.refusals


def _row9_read_back_gone(w):
    w.job(CHECK, on_manager=False)
    assert _refusals(w) == (
        f"row 9: the Job of created/{CHECK_INTENT}.json is not on the manager and has no record: hand-record",
    )


def _recorded(w):
    job = w.job(CHECK)
    w.pod(job, "aaaaa", start=T0, end=at(900))
    w.recorded_and_gone(job)
    return ledger.record_object(PRE, CHECK_INTENT)


def _row9_empty(w):
    w.store[_recorded(w)] = b""
    assert _refusals(w) == (f"row 9: the Job record jobs/{CHECK_INTENT}.json: empty",)


def _row9_unreadable(w):
    w.store[_recorded(w)] = b"\xff\xfe\x00"
    assert _refusals(w) == (f"row 9: the Job record jobs/{CHECK_INTENT}.json: unreadable (not UTF-8)",)


def _row9_format(w):
    name = _recorded(w)
    w.store[name] = _edit(w.store[name], '"format": 1', '"format": 2')
    assert _refusals(w) == (f"row 9: the Job record jobs/{CHECK_INTENT}.json: format is not 1",)


def _row9_keys(w):
    name = _recorded(w)
    w.store[name] = _edit(w.store[name], '"evidence"', '"note": "x", "evidence"')
    assert _refusals(w) == (
        f"row 9: the Job record jobs/{CHECK_INTENT}.json: of the wrong format: its keys are "
        f"{sorted(ledger.RECORD_KEYS | {'note'})}, not {sorted(ledger.RECORD_KEYS)}",
    )


def _row9_other_job(w):
    name = _recorded(w)
    w.store[name] = _edit(w.store[name], f'"uid": "{CHECK_UID}"', '"uid": "u-another"')
    assert _refusals(w) == (
        f"row 9: the Job record jobs/{CHECK_INTENT}.json: UID u-another, not created/{CHECK_INTENT}.json's {CHECK_UID}: "
        "the record of another Job",
    )


def _row9_no_intent(w):
    _recorded(w)
    del w.store[ledger.intent_object(PRE, CHECK_INTENT)]
    del w.store[ledger.created_object(PRE, CHECK_INTENT)]
    assert _refusals(w) == (
        f"row 9: the Job record jobs/{CHECK_INTENT}.json: the record of a Job that the intent inventory lacks",
    )


def _row9_read_back_without_intent(w):
    w.job(CHECK, status=RUNNING)
    del w.store[ledger.intent_object(PRE, CHECK_INTENT)]
    assert _refusals(w) == (
        f"row 9: created/{CHECK_INTENT}.json is the read-back of a Job that the intent inventory lacks",
    )


def _row10_hours(w):
    name = _recorded(w)
    doc = json.loads(w.store[name])
    doc["pods"][0]["hours"] = 0.2
    w.store[name] = podreport.dumps(doc)
    pod = f"{CHECK_NAME}-aaaaa"
    given = json.dumps(entry(pod, T0, at(900), "runner", 0.2), sort_keys=True)
    got = json.dumps(entry(pod, T0, at(900), "runner", 0.25), sort_keys=True)
    assert _refusals(w) == (
        f"row 10: the Job record jobs/{CHECK_INTENT}.json: pod {pod}: the record gives {given}, pod_hours gives {got}",
    )


def _row10_uncounted(w):
    _recorded(w)
    w.write(CHECK_INTENT, CHECK_NAME, f"{CHECK_NAME}-later", start=at(5000), end=at(5100))
    assert _refusals(w) == (
        f"row 10: the Job record jobs/{CHECK_INTENT}.json: pod {CHECK_NAME}-later has reports that the record does not count",
    )


def _row10_record_hours(w):
    name = _recorded(w)
    doc = json.loads(w.store[name])
    doc["hours"] = 0.0
    w.store[name] = podreport.dumps(doc)
    assert _refusals(w) == (
        f"row 10: the Job record jobs/{CHECK_INTENT}.json: its hours 0.0 are not 0.25, the hours of its pods",
    )


def _row11_listing(w):
    w.bucket.fail["read_all"][ROOT + PRE + "jobs/"] = ERR
    assert _refusals(w) == (
        f"row 19: the pod-report listing {ROOT}{PRE}jobs/*/pods/ cannot be read: {ERR}",
        f"row 11: the Job-record listing {ROOT}{PRE}jobs/ cannot be read: {ERR}",
    )


def _row11_object(w):
    _recorded(w)
    inputs = w.inputs()
    inputs["job_records"][CHECK_INTENT] = Failed(ERR)
    snapshot = ledger.budget_snapshot(**inputs, next_manifest=None)
    assert snapshot.refusals == (f"row 11: the read of {ROOT}{PRE}jobs/{CHECK_INTENT}.json failed: {ERR}",)


def _row11_report(w):
    _recorded(w)
    inputs = w.inputs()
    inputs["pod_reports"][CHECK_INTENT][f"{CHECK_NAME}-aaaaa"]["end.json"] = Failed(ERR)
    snapshot = ledger.budget_snapshot(**inputs, next_manifest=None)
    assert snapshot.refusals == (
        f"row 11: the read of {ROOT}{PRE}jobs/{CHECK_INTENT}/pods/{CHECK_NAME}-aaaaa/end.json failed: {ERR}",
    )


def _row11_intent(w):
    _recorded(w)
    inputs = w.inputs()
    inputs["intent_inventory"][CHECK_INTENT] = Failed(ERR)
    snapshot = ledger.budget_snapshot(**inputs, next_manifest=None)
    assert snapshot.refusals == (f"row 11: the read of {ROOT}{PRE}intent/{CHECK_INTENT}.json failed: {ERR}",)


def _row12(namespace, how, reason):
    def case(w):
        if how == "fail":
            w.manager.fail[namespace] = KERR
        else:
            w.manager.raw[namespace] = how
        assert _refusals(w) == (f"row 12: the manager read of namespace {namespace} {reason}",)

    return case


def _row13(w):
    _recorded(w)
    w.empty_captures()
    assert w.snapshot(proposal()) == Snapshot(0.25, (), 1.0, PERMIT, ())


def _row14(deadline):
    def case(w):
        job = w.job(CHECK, status=RUNNING)
        if deadline == "absent":
            del job["spec"]["activeDeadlineSeconds"]
        else:
            job["spec"]["activeDeadlineSeconds"] = deadline
        shown = None if deadline == "absent" else deadline
        assert _refusals(w) == (
            f"row 14: Job grade/{CHECK_NAME} on the manager has deadline {shown!r}, not a positive whole number of seconds",
        )

    return case


def _row14_proposed(deadline):
    def case(w):
        assert _refusals(w, proposal(deadline=deadline)) == (
            f"row 14: the proposed Job (intent 0123456789ab) has deadline {deadline!r}",
        )

    return case


def _row15(w):
    other = grade_client("deadline-exceeded--job-t1-end-deadline.json")
    other["status"] = RUNNING
    w.manager.raw = {"grade": list_text(other), "builds-bet": w.fx.bytes("manager-builds-bet-empty.json").decode()}
    assert other["metadata"]["labels"]["theorem.dev/issue"] == "BET-983"
    assert w.snapshot(proposal()) == Snapshot(0.0, (), 1.0, PERMIT, ())


def _row16(w):
    job = w.job(CHECK, status=RUNNING)
    w.manager.raw = {"grade": list_text(job), "builds-bet": list_text(job)}
    expected = Snapshot(0.0, (Reservation("4", f"grade/{CHECK_NAME}", CHECK_INTENT, 1.0),), 1.0, PERMIT, ())
    assert w.snapshot(proposal()) == expected


def _row17(w):
    job = w.job(CHECK, status={"conditions": [FAILED]}, cluster=None)
    assert w.recorded_and_gone(job)["admitted"] is False
    assert w.snapshot(proposal()) == Snapshot(0.0, (), 1.0, PERMIT, ())


def _row18(w):
    _recorded(w)
    w.store[ROOT + "jobs/bet2432-check-0a1b2c.json"] = b"{}"
    assert w.snapshot(proposal()) == Snapshot(
        0.25,
        (),
        1.0,
        None,
        (f"row 18: {ROOT}jobs/ holds 1 objects: the drivers' ledger is in use and their budget governs",),
    )


def _row19(folder, what, listing=False):
    def case(w):
        w.bucket.fail["list" if listing else "read_all"][ROOT + folder] = ERR
        assert _refusals(w) == (f"row 19: {what} cannot be read: {ERR}",)

    return case


def _row19_reports(w):
    _recorded(w)
    inputs = w.inputs()
    inputs["pod_reports"] = Failed(ERR)
    snapshot = ledger.budget_snapshot(**inputs, next_manifest=None)
    assert (snapshot.spent, snapshot.refusals) == (
        None,
        (f"row 19: the pod-report listing {ROOT}{PRE}jobs/*/pods/ cannot be read: {ERR}",),
    )


def _row20(change, reason):
    def case(w):
        job = w.job(CHECK, status=RUNNING)
        name = ledger.created_object(PRE, CHECK_INTENT)
        w.store[name] = change(job)
        assert _refusals(w) == (f"row 20: created/{CHECK_INTENT}.json: {reason}",)

    return case


def _without_uid(job):
    job = copy.deepcopy(job)
    del job["metadata"]["uid"]
    return podreport.dumps(job)


def _of_issue(job, issue):
    job = copy.deepcopy(job)
    job["metadata"]["labels"]["theorem.dev/issue"] = issue
    return podreport.dumps(job)


def _row21(w):
    w.job(CHECK, status=RUNNING, created=False)
    expected = Snapshot(0.0, (Reservation("21", f"grade/{CHECK_NAME}", CHECK_INTENT, 1.0),), 1.0, PERMIT, ())
    assert w.snapshot(proposal()) == expected


def _row22(w):
    w.put_intent(CHECK_INTENT, "grade", 3600)
    assert _refusals(w) == (
        f"row 22: intent {CHECK_INTENT} has no read-back and no record, and its Job is not on the manager",
    )


def _row23(w):
    w.write(CHECK_INTENT, CHECK_NAME, f"{CHECK_NAME}-aaaaa", start=T0, end=at(45))
    assert _refusals(w) == (f"row 23: pod reports of Job {CHECK_INTENT} have no intent, no read-back and no record",)


def _row24(raw, reason):
    def case(w):
        w.job(CHECK, status=RUNNING)
        name = ledger.intent_object(PRE, CHECK_INTENT)
        w.store[name] = raw(w.store[name])
        assert _refusals(w) == (f"row 24: intent/{CHECK_INTENT}.json: {reason}",)

    return case


def _note2_two_jobs_budget(w):
    first = w.job(CHECK, status=RUNNING)
    second = copy.deepcopy(first)
    second["metadata"].update(name="bet2428-bench-check-again", uid="u-again")
    w.manager.add(second)
    assert _refusals(w) == (
        f"note 2: 2 manager Jobs carry intent {CHECK_INTENT}: grade/{CHECK_NAME}, grade/bet2428-bench-check-again",
    )


def _note2_manifest_twice(w):
    _recorded(w)
    sha = json.loads(w.store[ledger.intent_object(PRE, CHECK_INTENT)])["manifest_sha256"]
    assert _refusals(w, proposal(sha=sha)) == (
        f"note 2: the proposed manifest (sha256 {sha}) is intent/{CHECK_INTENT}.json's",
    )


def _note2_intent_in_use(w):
    _recorded(w)
    assert _refusals(w, proposal(intent=CHECK_INTENT)) == (
        f"note 2: intent {CHECK_INTENT} of the proposed Job is in use already",
    )


def _stray(w):
    w.store[STRAY] = b'{"written": "by a write test of 2026-12-05"}'
    w.empty_captures()
    inputs = w.inputs()
    assert (inputs["intent_inventory"], inputs["created_inventory"], inputs["job_records"], inputs["pod_reports"]) == (
        {},
        {},
        {},
        {},
    )
    assert w.snapshot(proposal()) == Snapshot(0.0, (), 1.0, PERMIT, ())


def _with_deadline(w, intent, deadline, *, pod_hours=None, hours=None):
    """The stored intent and record of ``intent`` moved to ``deadline`` seconds; with ``pod_hours``, each pod entry's
    hours, and with ``hours``, the record's hours."""
    name = ledger.record_object(PRE, intent)
    doc = json.loads(w.store[name])
    w.put_intent(intent, doc["namespace"], deadline)
    doc["active_deadline_seconds"] = deadline
    if pod_hours is not None:
        for pod in doc["pods"]:
            pod["hours"] = pod_hours
    if hours is not None:
        doc["hours"] = hours
    w.store[name] = podreport.dumps(doc)


def _row8_numeric_overflow_spent(w):
    """Two records, each of hours that a float holds, whose sum no float holds."""
    for kind, intent in ((CHECK, CHECK_INTENT), (BUILD, BUILD_INTENT)):
        w.recorded_and_gone(w.job(kind))
        _with_deadline(w, intent, LARGE_DEADLINE, pod_hours=LARGE_DEADLINE / 3600, hours=LARGE_DEADLINE / 3600)
    reason = "row 8: the pre-drivers records sum to hours outside the finite numeric range"
    assert w.snapshot(proposal()) == Snapshot(None, (), 1.0, None, (reason,))


def _row8_numeric_overflow_reserved(w):
    """Two Jobs on the manager, each reserving hours that a float holds, whose sum no float holds."""
    w.job(CHECK, status=RUNNING, deadline=LARGE_DEADLINE)
    w.job(BUILD, status=RUNNING, deadline=LARGE_DEADLINE)
    reserved = (
        Reservation("4", f"grade/{CHECK_NAME}", CHECK_INTENT, LARGE_DEADLINE / 3600),
        Reservation("4b", f"builds-bet/{BUILD_NAME}", BUILD_INTENT, LARGE_DEADLINE / 3600),
    )
    reason = "row 8: the reservations sum to hours outside the finite numeric range"
    assert w.snapshot(proposal()) == Snapshot(None, reserved, 1.0, None, (reason,))


def _row8_numeric_overflow_total(w):
    """A reservation and the proposed Job, each of hours that a float holds, whose total no float holds: no decision is
    made, and ``describe`` prints no total."""
    w.job(CHECK, status=RUNNING, deadline=LARGE_DEADLINE)
    hours = LARGE_DEADLINE / 3600
    snapshot = w.snapshot(proposal(deadline=LARGE_DEADLINE))
    reason = ("row 8: the spent hours, the reservations and the proposed Job sum to hours outside the finite numeric "
              "range")
    reserved = (Reservation("4", f"grade/{CHECK_NAME}", CHECK_INTENT, hours),)
    assert snapshot == Snapshot(None, reserved, hours, None, (reason,))
    assert not any(line.startswith("total ") for line in ledger.describe(snapshot).splitlines())


def _row9_numeric_overflow_hours(w):
    name = _recorded(w)
    w.store[name] = podreport.dumps({**json.loads(w.store[name]), "hours": OVERSIZED})
    assert _refusals(w) == (
        f"row 9: the Job record jobs/{CHECK_INTENT}.json: of the wrong format: hours {OVERSIZED!r} is no count of "
        "hours",
    )


def _row9_numeric_overflow_pod_hours(w):
    name = _recorded(w)
    doc = json.loads(w.store[name])
    doc["pods"][0]["hours"] = OVERSIZED
    w.store[name] = podreport.dumps(doc)
    assert _refusals(w) == (
        f"row 9: the Job record jobs/{CHECK_INTENT}.json: of the wrong format: a pod entry of another form: "
        f"{doc['pods'][0]}",
    )


def _row10_numeric_overflow_unseen(w):
    w.recorded_and_gone(w.job(CHECK))
    _with_deadline(w, CHECK_INTENT, HUGE_DEADLINE)
    assert _refusals(w) == (f"row 10: the Job record jobs/{CHECK_INTENT}.json: {_hours_overflow('an unseen pod')}",)


def _row10_numeric_overflow_deadline_pod(w):
    job = w.job(CHECK)
    w.pod(job, "aaaaa", start=T0, start_lost=True, end=at(45))
    w.recorded_and_gone(job)
    _with_deadline(w, CHECK_INTENT, HUGE_DEADLINE)
    reason = _hours_overflow(f"pod {CHECK_NAME}-aaaaa")
    assert _refusals(w) == (f"row 10: the Job record jobs/{CHECK_INTENT}.json: {reason}",)


def _row10_numeric_overflow_unknown_outcome(w):
    w.put_intent(CHECK_INTENT, "grade", 3600)
    w.hand(CHECK_INTENT, ledger.UNKNOWN_OUTCOME)
    _with_deadline(w, CHECK_INTENT, HUGE_DEADLINE)
    reason = _hours_overflow("its unknown-outcome hours")
    assert _refusals(w) == (f"row 10: the Job record jobs/{CHECK_INTENT}.json: {reason}",)


def _row10_numeric_overflow_sum(w):
    """Two unseen pods of a record, each of hours that a float holds, whose sum no float holds."""
    w.recorded_and_gone(w.job(CHECK, status={"failed": 2, "conditions": [FAILED]}))
    _with_deadline(w, CHECK_INTENT, LARGE_DEADLINE, pod_hours=LARGE_DEADLINE / 3600)
    assert _refusals(w) == (
        f"row 10: the Job record jobs/{CHECK_INTENT}.json: its pods sum to hours outside the finite numeric range",
    )


def _row14_numeric_overflow(w):
    w.job(CHECK, status=RUNNING, deadline=HUGE_DEADLINE)
    assert _refusals(w) == (f"row 14: {_hours_overflow(f'Job grade/{CHECK_NAME} on the manager')}",)


def _row14_numeric_overflow_proposed(w):
    reason = _hours_overflow("the proposed Job (intent 0123456789ab)")
    assert _refusals(w, proposal(deadline=HUGE_DEADLINE)) == (f"row 14: {reason}",)


BUDGET_CASES = {
    "row 1": _row1,
    "row 2": _row2,
    "row 3 unseen pod": _row3_unseen,
    "row 3 deadline pod": _row3_deadline,
    "row 4": _row4,
    "row 4b": _row4b,
    "row 5": _row5,
    "row 5b": _row5b,
    "row 6": _row6,
    "row 7": _row7,
    "row 8": _row8,
    "row 8 numeric_overflow spent hours": _row8_numeric_overflow_spent,
    "row 8 numeric_overflow reservations": _row8_numeric_overflow_reserved,
    "row 8 numeric_overflow total": _row8_numeric_overflow_total,
    "row 9 read-back not on the manager": _row9_read_back_gone,
    "row 9 empty": _row9_empty,
    "row 9 unreadable": _row9_unreadable,
    "row 9 format": _row9_format,
    "row 9 keys": _row9_keys,
    "row 9 another Job": _row9_other_job,
    "row 9 no intent": _row9_no_intent,
    "row 9 read-back without intent": _row9_read_back_without_intent,
    "row 9 numeric_overflow record hours": _row9_numeric_overflow_hours,
    "row 9 numeric_overflow pod hours": _row9_numeric_overflow_pod_hours,
    "row 10 pod hours": _row10_hours,
    "row 10 uncounted pod": _row10_uncounted,
    "row 10 record hours": _row10_record_hours,
    "row 10 numeric_overflow unseen pod deadline": _row10_numeric_overflow_unseen,
    "row 10 numeric_overflow deadline pod": _row10_numeric_overflow_deadline_pod,
    "row 10 numeric_overflow unknown-outcome deadline": _row10_numeric_overflow_unknown_outcome,
    "row 10 numeric_overflow sum of pod hours": _row10_numeric_overflow_sum,
    "row 11 listing": _row11_listing,
    "row 11 record object": _row11_object,
    "row 11 pod report object": _row11_report,
    "row 11 intent object": _row11_intent,
    "row 12 grade fails": _row12("grade", "fail", f"failed: {KERR}"),
    "row 12 builds-bet fails": _row12("builds-bet", "fail", f"failed: {KERR}"),
    "row 12 empty text": _row12("builds-bet", "", "is empty text"),
    "row 12 malformed": _row12(
        "grade", "{not json", "is not JSON: Expecting property name enclosed in double quotes: line 1 column 2 (char 1)"
    ),
    "row 12 no items list": _row12("grade", '{"kind": "List", "metadata": {}}', "has no items list"),
    "row 12 malformed item": _row12(
        "grade", '{"items": [{"metadata": {"name": "x"}}]}', "is malformed: an item without its name, UID or labels"
    ),
    "row 13": _row13,
    "row 14 absent": _row14("absent"),
    "row 14 zero": _row14(0),
    "row 14 negative": _row14(-60),
    "row 14 nonnumeric": _row14("3600"),
    "row 14 proposed zero": _row14_proposed(0),
    "row 14 proposed absent": _row14_proposed(None),
    "row 14 proposed nonnumeric": _row14_proposed(3600.0),
    "row 14 numeric_overflow manager deadline": _row14_numeric_overflow,
    "row 14 numeric_overflow proposed deadline": _row14_numeric_overflow_proposed,
    "row 15": _row15,
    "row 16": _row16,
    "row 17": _row17,
    "row 18": _row18,
    "row 19 intents": _row19(PRE + "intent/", f"the intent inventory {ROOT}{PRE}intent/"),
    "row 19 read-backs": _row19(PRE + "created/", f"the read-back inventory {ROOT}{PRE}created/"),
    "row 19 drivers' ledger": _row19("jobs/", f"the drivers' ledger listing {ROOT}jobs/", listing=True),
    "row 19 pod reports": _row19_reports,
    "row 20 empty": _row20(lambda job: b"", "empty"),
    "row 20 malformed": _row20(lambda job: b"{", "not JSON"),
    "row 20 another issue": _row20(lambda job: _of_issue(job, "BET-983"), "a Job of issue 'BET-983', not BET-2428"),
    "row 20 no UID": _row20(_without_uid, "a Job without a UID"),
    "row 21": _row21,
    "row 22": _row22,
    "row 23": _row23,
    "row 24 empty": _row24(lambda raw: b"", "empty"),
    "row 24 unreadable": _row24(lambda raw: b"\xff", "unreadable (not UTF-8)"),
    "row 24 malformed": _row24(lambda raw: b"{,}", "not JSON"),
    "row 24 another issue": _row24(
        lambda raw: _edit(raw, '"issue": "BET-2428"', '"issue": "BET-983"'), "the intent of issue 'BET-983', not BET-2428"
    ),
    "note 2 two Jobs": _note2_two_jobs_budget,
    "note 2 manifest twice": _note2_manifest_twice,
    "note 2 intent in use": _note2_intent_in_use,
    "stray object": _stray,
}


@pytest.mark.parametrize("case", list(BUDGET_CASES))
def test_budget_snapshot_table(case, world):
    BUDGET_CASES[case](world)


def test_gather_refuses_an_object_of_another_form(world):
    world.store[ROOT + PRE + "jobs/" + CHECK_INTENT + "/notes.txt"] = b"x"
    with pytest.raises(ledger.Refused) as refusal:
        world.inputs()
    assert str(refusal.value) == (
        f"{ROOT}{PRE}jobs/: {ROOT}{PRE}jobs/{CHECK_INTENT}/notes.txt is no Job record, manager-final.json or pod report"
    )


def _pod_folder(job, suffix, prefix=PRE):
    return f"{ledger.pods_folder(prefix, intent_of(job))}{name_of(job)}-{suffix}/"


def test_snapshot_reads_beats_only_where_pod_hours_reads_them(world):
    """One read of jobs/ without its beats, then the beats of each pod with no end.json of a Job that has a record:
    none of a pod with an end.json, none of a Job with no record (budget_snapshot runs pod_hours on neither). The
    recorded pod with a gap in its beats (P12) checks against its record."""
    w = world
    done = w.job(CHECK, status={"failed": 2, "conditions": [FAILED]})
    w.pod(done, "aaaaa", start=T0, beats=[at(30)], end=at(45))
    w.pod(done, "bbbbb", start=at(100), beats=[at(130), at(160)], failed_beats={1})
    assert w.recorded_and_gone(done)["pods"][1] == entry(f"{CHECK_NAME}-bbbbb", at(100), at(220), "beat", 120 / 3600)
    running = w.job(BUILD, status=RUNNING)
    w.pod(running, "a1b2c", start=T0, beats=[at(30)])
    w.bucket.read_alls.clear()
    expected = Snapshot(45 / 3600 + 120 / 3600, (Reservation("4b", f"builds-bet/{BUILD_NAME}", BUILD_INTENT, 2.0),),
                        1.0, PERMIT, ())
    assert w.snapshot(proposal()) == expected
    assert w.bucket.read_alls == [
        (ROOT + PRE + "intent/", False),
        (ROOT + PRE + "created/", False),
        (ROOT + PRE + "jobs/", True),
        (_pod_folder(done, "bbbbb") + "beats/", False),
    ]


def test_a_failed_read_of_beats_refuses(world):
    """The beats of a pod with no end.json that do not read: record-job, the hand record and the snapshot refuse,
    preserving the service error (the snapshot by row 19: its pod-report listing failed)."""
    w = world
    job = w.job(CHECK)
    w.pod(job, "bbbbb", start=T0, beats=[at(30)])
    folder = _pod_folder(job, "bbbbb")
    w.bucket.fail["read_all"][folder + "beats/"] = ERR
    with pytest.raises(ledger.Refused) as refusal:
        w.record(job)
    assert str(refusal.value) == f"the pod reports of Job {CHECK_NAME} cannot be read: the beats of {folder}: {ERR}"
    w.manager.remove(job)
    with pytest.raises(ledger.Refused) as refusal:
        w.hand(CHECK_INTENT, ledger.RAN)
    assert str(refusal.value) == f"the pod reports of intent {CHECK_INTENT} cannot be read: the beats of {folder}: {ERR}"
    del w.bucket.fail["read_all"][folder + "beats/"]
    w.hand(CHECK_INTENT, ledger.RAN)
    w.bucket.fail["read_all"][folder + "beats/"] = ERR
    assert _refusals(w) == (f"row 19: the pod-report listing {ROOT}{PRE}jobs/*/pods/ cannot be read: the beats of {folder}: {ERR}",)


def test_an_object_of_another_name_in_a_beats_folder_is_refused(world):
    w = world
    job = w.job(CHECK)
    w.pod(job, "bbbbb", start=T0, beats=[at(30)])
    odd = _pod_folder(job, "bbbbb") + "beats/0000002.json"
    w.store[odd] = w.store[_pod_folder(job, "bbbbb") + B1]
    with pytest.raises(ledger.Refused) as refusal:
        w.record(job)
    assert str(refusal.value) == f"the pod reports of {CHECK_INTENT}: {odd} is not a pod's beats/<seq>.json"
    assert ledger.record_ended(PRE, bucket=w.bucket, manager=w.manager, out=w.out) == 1
    assert w.out.getvalue() == f"refused: Job records: {odd} is not a pod's start.json, end.json or beats/<seq>.json\n"


def test_the_legacy_beat_json_of_the_first_two_jobs(world):
    """The first two Jobs of the issue (pre-drivers/jobs/288cf6cbf394/ and 74b4aa05b1f1/) left a rewritten beat.json
    beside each pod's start.json and end.json, which the issue pod cannot delete: the listings take it, the record and
    the snapshot count those pods by start.json and end.json (P1), and with no end.json it gives no hours (P8)."""
    w = world
    job = w.job(BUILD, status={"failed": 1, "conditions": [FAILED]})
    w.pod(job, "a1b2c", start=T0, end=at(31))
    pod = podreport.Pod(ROOT + PRE, BUILD_NAME, f"{BUILD_NAME}-a1b2c", BUILD_INTENT)
    w.store[pod.object(podreport.LEGACY_BEAT)] = podreport.dumps(podreport.beat_doc(pod, at=T0))
    assert w.recorded_and_gone(job)["pods"] == [entry(f"{BUILD_NAME}-a1b2c", T0, at(31), "runner", 31 / 3600)]
    assert w.snapshot(proposal()) == Snapshot(31 / 3600, (), 1.0, PERMIT, ())
    check = w.job(CHECK)
    w.pod(check, "bbbbb", start=T0)
    other = podreport.Pod(ROOT + PRE, CHECK_NAME, f"{CHECK_NAME}-bbbbb", CHECK_INTENT)
    w.store[other.object(podreport.LEGACY_BEAT)] = podreport.dumps(podreport.beat_doc(other, at=at(30)))
    with pytest.raises(ledger.Refused) as refusal:
        w.record(check)
    assert str(refusal.value) == (
        f"pod {CHECK_NAME}-bbbbb: beat.json: not a beat of the form beats/<seq>.json, so it gives no hours with no end.json"
    )


def test_hand_record_reads_the_beats_of_a_pod_with_no_end_json(world):
    w = world
    job = w.job(CHECK, on_manager=False, deadline=60)
    w.pod(job, "bbbbb", start=T0, beats=[at(30), at(60)])
    doc = w.hand(CHECK_INTENT, ledger.RAN)
    assert (doc["pods"], doc["hours"]) == ([entry(f"{CHECK_NAME}-bbbbb", T0, at(120), "beat", 120 / 3600)], 120 / 3600)
    assert w.bucket.read_alls[-1] == (_pod_folder(job, "bbbbb") + "beats/", False)


def test_beats_exclude():
    """The exclude that read_all gives gcloud storage rsync: no leading ^ (gcloud reads ^DELIM^ as a list's delimiter)
    and no comma (its list separator); it leaves out the beats below a jobs/ or a pods folder, nothing else."""
    assert not ledger.BEATS_EXCLUDE.startswith("^") and "," not in ledger.BEATS_EXCLUDE
    left_out = [f"{CHECK_INTENT}/pods/{P}/beats/000001.json", f"{P}/beats/000012.json", f"{P}/beats/0000002.json"]
    kept = [f"{CHECK_INTENT}.json", f"{CHECK_INTENT}/manager-final.json", f"{CHECK_INTENT}/pods/{P}/start.json",
            f"{CHECK_INTENT}/pods/{P}/end.json", f"{CHECK_INTENT}/pods/{P}/beat.json", f"{P}/xbeats/000001.json"]
    assert [bool(re.match(ledger.BEATS_EXCLUDE, rel)) for rel in left_out + kept] == [True] * 3 + [False] * 6


FAKE_GCLOUD = """#!/usr/bin/env python3
import json, os, re, sys
args = sys.argv[1:]
with open({log!r}, "a") as log:
    log.write(json.dumps(args) + "\\n")
url, dest = args[-2], args[-1]
if url.endswith("/absent/"):
    sys.exit(print(f"ERROR: (gcloud.storage.rsync) Did not find existing container at: {{url}}", file=sys.stderr) or 1)
if url.endswith("/denied/"):
    sys.exit(print("ERROR: (gcloud.storage.rsync) HTTPError 403: denied", file=sys.stderr) or 1)
exclude = args[args.index("--exclude") + 1] if "--exclude" in args else None
for rel in ("a/pods/p/start.json", "a/pods/p/beats/000001.json", "a.json"):
    if exclude is None or not re.match(exclude, rel):
        os.makedirs(os.path.join(dest, os.path.dirname(rel)), exist_ok=True)
        open(os.path.join(dest, rel), "w").write(rel)
"""


def test_gcloud_bucket_read_all(tmp_path, bet):
    """GcloudBucket.read_all runs gcloud storage rsync -r (with --exclude BEATS_EXCLUDE without the beats) into a
    scratch directory: the objects by name; a folder that holds none (rsync's own message) is empty; any other failure
    is a BucketError with gcloud's last line."""
    log = tmp_path / "argv.jsonl"
    gcloud = tmp_path / "gcloud"
    gcloud.write_text(FAKE_GCLOUD.format(log=str(log)))
    gcloud.chmod(0o755)
    bucket = ledger.GcloudBucket(str(gcloud))
    base = ROOT + PRE + "jobs/"
    assert bucket.read_all(base, without_beats=True) == {base + "a.json": b"a.json", base + "a/pods/p/start.json": b"a/pods/p/start.json"}
    assert sorted(bucket.read_all(base, without_beats=False)) == [base + "a.json", base + "a/pods/p/beats/000001.json",
                                                                  base + "a/pods/p/start.json"]
    assert bucket.read_all(ROOT + PRE + "absent/", without_beats=False) == {}
    with pytest.raises(ledger.BucketError) as failed:
        bucket.read_all(ROOT + PRE + "denied/", without_beats=True)
    assert str(failed.value) == (
        f"gcloud storage rsync gs://theorem-build-io/{ROOT}{PRE}denied/ exited 1: ERROR: (gcloud.storage.rsync) "
        "HTTPError 403: denied"
    )
    argvs = [json.loads(line) for line in log.read_text().splitlines()]
    assert [argv[:-1] for argv in argvs] == [
        ["storage", "rsync", "-r", "--exclude", ledger.BEATS_EXCLUDE, f"gs://theorem-build-io/{base}"],
        ["storage", "rsync", "-r", f"gs://theorem-build-io/{base}"],
        ["storage", "rsync", "-r", f"gs://theorem-build-io/{ROOT}{PRE}absent/"],
        ["storage", "rsync", "-r", "--exclude", ledger.BEATS_EXCLUDE, f"gs://theorem-build-io/{ROOT}{PRE}denied/"],
    ]



# --- the round trip: record-job writes, budget_snapshot and BET-1402's readers read -------------------------------


def test_ledger_round_trip(world, bet, tmp_path):
    w = world
    build = w.job(BUILD)
    w.pod(build, "a1b2c", start=T0, end=at(900))
    check = w.job(CHECK, status={"failed": 2, "conditions": [FAILED]})
    w.pod(check, "aaaaa", start=T0, end=at(1800))
    w.pod(check, "bbbbb", start=at(2000), beats=[at(2840)])
    records = [w.record(build), w.record(check)]
    total = 0.25 + 0.5 + 0.25
    assert w.snapshot(proposal()) == Snapshot(total, (), 1.0, PERMIT, ())  # row 5: on the manager, with records
    w.manager.remove(build)
    w.manager.remove(check)
    assert w.snapshot(proposal()) == Snapshot(total, (), 1.0, PERMIT, ())
    # Note 11: BET-1402's readers take jobs/<job name>/pods/<pod>/end.json and BET-1402's record form. Each record's
    # runner-ended (P1) pods, re-keyed from jobs/<id>/pods/ and converted into BET-1402's real Job record (its pod
    # entries without the end a poll would read, so records.pod_entries takes the runner's end), give the same hours.
    template = w.fx.json("bet1402-job.json")
    jobs_dir = tmp_path / "jobs"
    texts, ends, p1_hours = {}, {}, []
    for record in records:
        p1 = [pod for pod in record["pods"] if pod["end_source"] == "runner"]
        for pod in p1:
            end = w.store[podreport.POD_REPORT.format(prefix=ROOT + PRE, intent=record["intent"], pod=pod["name"], report="end.json")]
            target = jobs_dir / record["job"] / "pods" / pod["name"] / "end.json"
            target.parent.mkdir(parents=True)
            target.write_bytes(end)
            p1_hours.append(pod["hours"])
        converted = {
            **template,
            "job": record["job"],
            "active_deadline_seconds": record["active_deadline_seconds"],
            "cluster": record["cluster"],
            "namespace": record["namespace"],
            "run_ids": [],
            "pods": [{**template["pods"][0], "name": p["name"], "start": p["start"], "end": None, "end_source": None} for p in p1],
        }
        texts[record["job"]] = json.dumps(converted)
        ends[record["job"]], problems = bet["records"].read_ends(jobs_dir, record["job"])
        assert problems == []
    assert bet["manifests"].spent_pod_hours(texts, ends, ()) == sum(p1_hours) == 0.75


# --- manifests and the submission loop ----------------------------------------------------------------------------

NEW = "0d1e2f3a4b5c"


def rendered(fx, intent=NEW, deadline=3600):
    job = fx.json("manager-job-check.json")
    spec = {k: v for k, v in job["spec"].items() if k not in ("selector", "managedBy", "template")}
    manifest = {
        "apiVersion": "batch/v1",
        "kind": "Job",
        "metadata": {
            "generateName": "bet2428-bench-check-66799c56d6f7-",
            "labels": {"theorem.dev/issue": "BET-2428", "theorem.dev/kind": "bet2428-bench-check", "kueue.x-k8s.io/queue-name": "legion"},
        },
        "spec": {**spec, "activeDeadlineSeconds": deadline, "template": {
            "metadata": {"labels": {"theorem.dev/issue": "BET-2428"}}, "spec": job["spec"]["template"]["spec"]}},
    }
    return ledger.stamp_intent(manifest, intent)


def test_new_intent_id():
    first, second = ledger.new_intent_id(), ledger.new_intent_id()
    assert podreport.INTENT_ID.fullmatch(first) and podreport.INTENT_ID.fullmatch(second) and first != second


def test_stamp_intent_and_check_manifest(fx):
    manifest = rendered(fx)
    assert ledger.check_manifest(manifest, "grade", 3600) == ledger.ManifestFacts(NEW, None, "bet2428-bench-check-66799c56d6f7-", 3600)
    for container in manifest["spec"]["template"]["spec"]["containers"]:
        assert [e for e in container["env"] if e["name"].startswith("BET2428_")] == [
            ledger.ENV_INTENT,
            ledger.ENV_JOB_NAME,
            {"name": "BET2428_REPORTS", "value": "results/BET-2428/pre-drivers/"},
        ]

    def refused(change, reason, namespace="grade", deadline=3600):
        broken = copy.deepcopy(manifest)
        change(broken)
        with pytest.raises(ledger.Refused) as refusal:
            ledger.check_manifest(broken, namespace, deadline)
        assert str(refusal.value) == reason

    containers = lambda m: m["spec"]["template"]["spec"]["containers"]  # noqa: E731
    refused(lambda m: m["metadata"]["labels"].pop(ledger.INTENT_LABEL), "the Job's label theorem.dev/bench-intent: None is not an intent id (12 lower-case hex digits)")
    refused(lambda m: m["spec"]["template"]["metadata"]["labels"].update({ledger.INTENT_LABEL: OTHER}), f"the pod template's label theorem.dev/bench-intent is not the Job's {NEW}")
    env_reason = f"container {containers(manifest)[0]['name']!r}: its BET2428_INTENT, BET2428_JOB_NAME, BET2428_REPORTS are not the entries of intent {NEW} for {ROOT}{PRE} (stamp_intent)"

    def literal_intent(m):
        containers(m)[0]["env"][-3] = {"name": "BET2428_INTENT", "value": NEW}

    refused(literal_intent, env_reason)
    refused(lambda m: containers(m)[0]["env"][-1].update(value=ROOT + POST), env_reason)
    refused(lambda m: containers(m)[0]["env"].pop(), env_reason)
    refused(lambda m: None, "the Job's activeDeadlineSeconds 3600 is not --deadline-seconds 3601", deadline=3601)
    refused(lambda m: m["metadata"].update(namespace="builds-bet"), "the manifest's namespace 'builds-bet' is not grade")
    refused(lambda m: m["metadata"]["labels"].update({"theorem.dev/issue": "BET-1402"}), "the Job's label theorem.dev/issue is 'BET-1402', not BET-2428")
    refused(lambda m: m["metadata"].update(name="fixed"), "the manifest names neither one name nor one generateName")


class Loop:
    def __init__(self, world, tmp_path, fx, manifest=None, deadline=3600):
        self.w, self.tmp = world, tmp_path
        self.path = tmp_path / "manifest.json"
        self.path.write_bytes(json.dumps(manifest or rendered(fx), indent=2).encode())
        self.deadline = deadline
        self.environ = {ledger.SESSION_ENV: SESSION, "HOSTNAME": "bet-2428-implementer", "TMPDIR": str(tmp_path)}
        self.times = iter([f"2026-12-06T12:00:{s:02d}Z" for s in range(60)])

    def run(self):
        out = io.StringIO()
        code = ledger.create_job(
            self.path,
            "grade",
            self.deadline,
            bucket=self.w.bucket,
            manager=self.w.manager,
            environ=self.environ,
            clock=lambda: next(self.times),
            out=out,
        )
        return code, out.getvalue().splitlines()


LOCK_URL = f"gs://theorem-build-io/{ledger.LOCK}"
INTENT_NAME = ledger.intent_object(PRE, NEW)
CREATED_NAME = ledger.created_object(PRE, NEW)


def test_submission_loop_creates_one_job(world, tmp_path, fx):
    loop = Loop(world, tmp_path, fx)
    code, lines = loop.run()
    assert code == 0, lines
    data = loop.path.read_bytes()
    assert ledger.LOCK not in world.store
    assert json.loads(world.store[INTENT_NAME]) == {
        "format": 1,
        "issue": "BET-2428",
        "intent": NEW,
        "namespace": "grade",
        "name": None,
        "generate_name": "bet2428-bench-check-66799c56d6f7-",
        "active_deadline_seconds": 3600,
        "manifest_sha256": hashlib.sha256(data).hexdigest(),
        "written_at": "2026-12-06T12:00:01Z",
        "written_by": SESSION,
    }
    [job] = world.manager.jobs_by_ns["grade"]
    assert world.store[CREATED_NAME] == podreport.dumps(job)
    assert [c[0] for c in world.manager.calls if c[0] in ("dry_run", "create")] == ["dry_run", "create"]
    assert all(c[2] == data for c in world.manager.calls if c[0] in ("dry_run", "create"))
    assert [c for c in world.bucket.writes()] == [
        ("create", ledger.LOCK),
        ("create", INTENT_NAME),
        ("create", CREATED_NAME),
        ("delete", ledger.LOCK),
    ]
    assert lines[-1] == f"deleted the lock {LOCK_URL}"
    # The next snapshot reserves the Job by row 4: it runs on the manager with its read-back and no record.
    assert world.snapshot().reservations == (Reservation("4", f"grade/{name_of(job)}", NEW, 1.0),)


def _no_writes(world):
    return world.bucket.writes() == []


def _step(world, tmp_path, fx, setup, code, last, *, lock, written, manager_writes, manifest=None, deadline=3600):
    loop = Loop(world, tmp_path, fx, manifest=manifest, deadline=deadline)
    setup(world, loop)
    got, lines = loop.run()
    assert (got, lines[-1]) == (code, last), lines
    assert (ledger.LOCK in world.store) == lock
    assert sorted(n for n in (INTENT_NAME, CREATED_NAME) if n in world.store) == sorted(written)
    assert [c[0] for c in world.manager.calls if c[0] in ("dry_run", "create")] == manager_writes
    return world, lines


def _held(world, loop):
    world.store[ledger.LOCK] = podreport.dumps(ledger.lock_doc("01a2-another-session", "pod-x", "2026-12-06T09:00:00Z", OTHER))


STEP_CASES = {
    "manifest refused": dict(
        setup=lambda w, l: l.path.write_bytes(b'{"kind": "Job"}'),
        code=1,
        last="refused: the manifest is not a batch/v1 Job",
        lock=False, written=[], manager_writes=[],
    ),
    "no session": dict(
        setup=lambda w, l: l.environ.pop(ledger.SESSION_ENV),
        code=1,
        last="refused: DISPATCH_SESSION_ID is not set: the lock names the session that writes it",
        lock=False, written=[], manager_writes=[],
    ),
    "lock held": dict(
        setup=_held,
        code=1,
        last=f"refused: the lock {LOCK_URL} is held by '01a2-another-session' since '2026-12-06T09:00:00Z'; no Job is made",
        lock=True, written=[], manager_writes=[],
    ),
    "lock not taken": dict(
        setup=lambda w, l: w.bucket.fail["create"].update({ledger.LOCK: ERR}),
        code=1,
        last=f"refused: the lock {LOCK_URL} was not taken: {ERR}",
        lock=False, written=[], manager_writes=[],
    ),
    "snapshot refuses": dict(
        setup=lambda w, l: w.manager.fail.update({"builds-bet": KERR}),
        code=1,
        last=f"deleted the lock {LOCK_URL}",
        lock=False, written=[], manager_writes=[],
    ),
    "ledger object of another form": dict(
        setup=lambda w, l: w.store.update({ROOT + PRE + "intent/notes.txt": b"x"}),
        code=1,
        last=f"deleted the lock {LOCK_URL}",
        lock=False, written=[], manager_writes=[],
    ),
    "may_submit refuses": dict(
        setup=lambda w, l: None,
        manifest="over", deadline=1_620_004,
        code=1,
        last=f"deleted the lock {LOCK_URL}",
        lock=False, written=[], manager_writes=[],
    ),
    "dry run fails": dict(
        setup=lambda w, l: setattr(w.manager, "dry_run_answer", ledger.ManagerError("the server dry run: kubectl exited 1: error: denied")),
        code=1,
        last=f"deleted the lock {LOCK_URL}",
        lock=False, written=[], manager_writes=["dry_run"],
    ),
    "dry run prints another manager": dict(
        setup=lambda w, l: setattr(w.manager, "dry_run_answer", ""),
        code=1,
        last=f"deleted the lock {LOCK_URL}",
        lock=False, written=[], manager_writes=["dry_run"],
    ),
    "intent not written": dict(
        setup=lambda w, l: w.bucket.fail["create"].update({INTENT_NAME: ERR}),
        code=1,
        last=f"deleted the lock {LOCK_URL}",
        lock=False, written=[], manager_writes=["dry_run"],
    ),
    "create fails": dict(
        setup=lambda w, l: setattr(w.manager, "create_fail", 'Error from server (Forbidden): error when creating "manifest.json": denied'),
        code=1,
        last=f"the lock is kept: write hand-record {NEW} --reports {PRE} with --never-created where this output shows "
        "the server refused the Job, else --unknown-outcome; then delete the lock",
        lock=True, written=[INTENT_NAME], manager_writes=["dry_run", "create"],
    ),
    "read-back fails": dict(
        setup=lambda w, l: w.manager.fail_reads.update({("grade", f"theorem.dev/bench-intent={NEW}"): KERR}),
        code=1,
        last=f"the lock {LOCK_URL} is kept: delete it by hand once a fresh may-create shows the Job",
        lock=True, written=[INTENT_NAME], manager_writes=["dry_run", "create"],
    ),
    "read-back finds no Job": dict(
        setup=lambda w, l: setattr(w.manager, "create_hidden", True),
        code=1,
        last=f"the lock {LOCK_URL} is kept: delete it by hand once a fresh may-create shows the Job",
        lock=True, written=[INTENT_NAME], manager_writes=["dry_run", "create"],
    ),
    "read-back not uploaded": dict(
        setup=lambda w, l: w.bucket.fail["create"].update({CREATED_NAME: ERR}),
        code=1,
        last=f"the lock {LOCK_URL} is kept: delete it by hand once a fresh may-create shows the Job",
        lock=True, written=[INTENT_NAME], manager_writes=["dry_run", "create"],
    ),
    "lock not deleted": dict(
        setup=lambda w, l: w.bucket.fail["delete"].update({ledger.LOCK: ERR}),
        code=1,
        last=f"failed: Job bet2428-bench-check-66799c56d6f7-z9z9z is created and read back, but the lock was not deleted: {ERR}",
        lock=True, written=[INTENT_NAME, CREATED_NAME], manager_writes=["dry_run", "create"],
    ),
    "lock not deleted after a refusal": dict(
        setup=lambda w, l: (w.manager.fail.update({"grade": KERR}), w.bucket.fail["delete"].update({ledger.LOCK: ERR})),
        code=1,
        last=f"the lock {LOCK_URL} was not deleted, and is kept: {ERR}",
        lock=True, written=[], manager_writes=[],
    ),
    "numeric_overflow proposed deadline": dict(
        setup=lambda w, l: None,
        manifest="over", deadline=HUGE_DEADLINE,
        code=1,
        last=f"deleted the lock {LOCK_URL}",
        lock=False, written=[], manager_writes=[],
    ),
}


@pytest.mark.parametrize("step", list(STEP_CASES))
def test_submission_loop_step_failures(step, world, tmp_path, fx):
    case = dict(STEP_CASES[step])
    deadline = case.pop("deadline", 3600)
    manifest = rendered(fx, deadline=deadline) if case.pop("manifest", None) == "over" else None
    w, lines = _step(world, tmp_path, fx, case.pop("setup"), manifest=manifest, deadline=deadline, **case)
    if step == "lock held":
        assert w.bucket.writes() == [("create", ledger.LOCK)]
    if step == "snapshot refuses":
        assert f"refused: row 12: the manager read of namespace builds-bet failed: {KERR}" in lines
    if step == "may_submit refuses":
        assert lines[-3:-1] == [f"total 450.001111 of 450 pod-hours: {OVER[1]}", "refused: no Job is made (tell the architect the measured work)"]
    if step == "dry run fails":
        assert "refused: the server dry run printed 'the dry run failed: the server dry run: kubectl exited 1: error: denied', not kueue.x-k8s.io/multikueue" in lines
    if step == "intent not written":
        kept = tmp_path / "bet2428-ledger" / f"create-output-{NEW}.txt"
        assert kept.read_text() == (
            f"no create was sent: the intent was not written: gs://theorem-build-io/{INTENT_NAME} was not written: {ERR}\n"
        )
    if step == "create fails":
        kept = tmp_path / "bet2428-ledger" / f"create-output-{NEW}.txt"
        assert kept.read_text() == w.manager.create_fail + "\n"
        # The intent stands with no read-back and its Job is not on the manager: row 22 refuses until its hand record.
        assert w.snapshot().refusals == (f"row 22: intent {NEW} has no read-back and no record, and its Job is not on the manager",)
    if step == "read-back fails":
        # The Job is on the manager with its intent and no read-back: the next snapshot reserves it by row 21.
        [job] = w.manager.jobs_by_ns["grade"]
        assert w.snapshot().reservations == (Reservation("21", f"grade/{name_of(job)}", NEW, 1.0),)
    if step == "numeric_overflow proposed deadline":
        assert f"refused: row 14: {_hours_overflow(f'the proposed Job (intent {NEW})')}" in lines


def test_submission_loop_numeric_overflow_record_makes_no_job_and_releases_its_lock(world, tmp_path, fx):
    """A Job record whose hours no float holds is the snapshot's row-9 refusal, never an ``OverflowError``: the loop
    writes no intent, sends no dry run and no create, and deletes the lock it took, its only other write."""
    name = _recorded(world)
    world.store[name] = podreport.dumps({**json.loads(world.store[name]), "hours": OVERSIZED})
    before = len(world.bucket.calls)
    code, lines = Loop(world, tmp_path, fx).run()
    assert (code, lines) == (1, [
        "proposed: 1.000000 pod-hours",
        f"refused: row 9: the Job record jobs/{CHECK_INTENT}.json: of the wrong format: hours {OVERSIZED!r} is no "
        "count of hours",
        "refused: no Job is made",
        f"deleted the lock {LOCK_URL}",
    ])
    writes = [call for call in world.bucket.calls[before:] if call[0] in ("create", "delete")]
    assert writes == [("create", ledger.LOCK), ("delete", ledger.LOCK)]
    assert not {ledger.LOCK, INTENT_NAME, CREATED_NAME} & set(world.store)
    assert not [call for call in world.manager.calls if call[0] in ("dry_run", "create")]


def test_submission_loop_refuses_a_manifest_rendered_twice(world, tmp_path, fx):
    loop = Loop(world, tmp_path, fx)
    sha = hashlib.sha256(loop.path.read_bytes()).hexdigest()
    world.put_intent("00000000beef", "grade", 3600, sha=sha)
    world.manager.add(world.fx.json("manager-job-check.json") | {"status": RUNNING})
    world.manager.jobs_by_ns["grade"][0]["metadata"]["labels"][ledger.INTENT_LABEL] = "00000000beef"
    code, lines = loop.run()
    assert code == 1 and f"refused: note 2: the proposed manifest (sha256 {sha}) is intent/00000000beef.json's" in lines
    assert ledger.LOCK not in world.store and INTENT_NAME not in world.store


def test_may_create_command(world, tmp_path, fx, capsys):
    path = tmp_path / "manifest.json"
    path.write_text(json.dumps(rendered(fx)))
    argv = ["may-create", "--manifest", str(path), "--namespace", "grade", "--deadline-seconds", "3600"]
    out = io.StringIO()
    assert ledger.main(argv, bucket=world.bucket, manager=world.manager, environ={}, out=out) == 0
    sha = hashlib.sha256(path.read_bytes()).hexdigest()
    assert out.getvalue().splitlines() == [
        f"the Job of intent {NEW} (grade, manifest sha256 {sha}):",
        "spent: 0.000000 pod-hours (pre-drivers records)",
        "proposed: 1.000000 pod-hours",
        f"total 1.000000 of 450 pod-hours: {PERMIT[1]}",
        "permit",
    ]
    assert world.bucket.writes() == [] and not [c for c in world.manager.calls if c[0] != "jobs"]


def test_hand_record_command_reads_the_create_output(world, tmp_path):
    world.put_intent(CHECK_INTENT, "grade", 3600)
    output = tmp_path / "create-output.txt"
    output.write_text("Error from server (Forbidden): denied\n")
    argv = ["hand-record", CHECK_INTENT, "--reports", PRE, "--never-created", "--create-output", str(output)]
    assert ledger.main(argv, bucket=world.bucket, manager=world.manager, environ={}, out=io.StringIO()) == 0
    assert world.doc(CHECK_INTENT)["evidence"] == "Error from server (Forbidden): denied\n"
    argv = ["hand-record", CHECK_INTENT, "--reports", PRE, "--ran", "--create-output", str(output)]
    out = io.StringIO()
    assert ledger.main(argv, bucket=world.bucket, manager=world.manager, environ={}, out=out) == 1
    assert out.getvalue() == "refused: --create-output goes with --never-created only\n"


@pytest.mark.parametrize(
    "argv",
    [["--help"], *([command, "--help"] for command in ("record-job", "record-ended", "hand-record", "may-create", "create"))],
)
def test_help_prints_usage(argv, capsys):
    with pytest.raises(SystemExit) as stop:
        ledger.main(argv, environ={})
    assert stop.value.code == 0
    assert capsys.readouterr().out.startswith("usage: ledger.py")
