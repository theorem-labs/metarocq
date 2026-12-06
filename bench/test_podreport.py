"""Tests of ``podreport.py``, the pod's time reports (plan.md v20, 5.11): fake transport, no network."""

from __future__ import annotations

import io
import json
import os
import time

import pytest

import podreport

PREFIX = "results/BET-2428/pre-drivers/"
INTENT = "a1b2c3d4e5f6"
JOB = "bet2428-bench-check-66799c56d6f7-r4t8w"
POD = JOB + "-x9k2p"
ENV = {
    podreport.REPORTS_ENV: PREFIX,
    podreport.INTENT_ENV: INTENT,
    podreport.JOB_NAME_ENV: JOB,
    podreport.POD_ENV: POD,
}
BASE = f"{PREFIX}jobs/{INTENT}/pods/{POD}/"


def clock(*times):
    it = iter(times)
    return lambda: next(it)


def reporter(transport, fake_time, tmp_path, *times, environ=ENV):
    return podreport.Reporter.from_environ(
        environ, transport, clock=clock(*times), monotonic=fake_time.monotonic, sleep=fake_time.sleep, work=str(tmp_path)
    )


def run(argv, transport, fake_time, tmp_path, *times, environ=ENV):
    err = io.StringIO()
    code = podreport.main(
        argv,
        environ,
        transport=transport,
        clock=clock(*times),
        monotonic=fake_time.monotonic,
        sleep=fake_time.sleep,
        work=str(tmp_path),
        err=err,
    )
    return code, err.getvalue()


class Stop(BaseException):
    """Ends a ``beat-loop`` run in a test: ``beat-loop`` runs until it is killed."""


def stop_after(sleeps: int, fake_time):
    """A ``sleep`` that moves ``fake_time`` and raises :class:`Stop` at its ``sleeps``-th call."""

    def sleep(seconds):
        fake_time.sleep(seconds)
        if len(fake_time.slept) == sleeps:
            raise Stop

    return sleep


def beat(seq: int) -> str:
    return BASE + podreport.beat_name(seq)


def test_start_beat_end_shapes(store, transport, fake_time, tmp_path):
    r = reporter(transport, fake_time, tmp_path, "2026-12-06T10:00:00Z", "2026-12-06T10:00:30Z", "2026-12-06T10:01:05Z")
    r.start()
    r.beat()
    r.end(0)
    assert json.loads(store[BASE + "start.json"]) == {
        "format": 1,
        "job": JOB,
        "pod": POD,
        "intent": INTENT,
        "started_at": "2026-12-06T10:00:00Z",
        "cluster": "theorem-us-central1",
    }
    assert json.loads(store[BASE + "beats/000001.json"]) == {
        "format": 1,
        "job": JOB,
        "pod": POD,
        "intent": INTENT,
        "at": "2026-12-06T10:00:30Z",
    }
    assert json.loads(store[BASE + "end.json"]) == {
        "format": 1,
        "job": JOB,
        "pod": POD,
        "started_at": "2026-12-06T10:00:00Z",
        "ended_at": "2026-12-06T10:01:05Z",
        "exit_code": 0,
        "setup_error": None,
    }
    # Every pod object is create-only (ifGenerationMatch=0): the Job accounts cannot rewrite an object.
    assert [(name, match) for _kind, name, match, _t in transport.uploads()] == [
        (BASE + "start.json", "0"),
        (BASE + "beats/000001.json", "0"),
        (BASE + "end.json", "0"),
    ]
    assert all(timeout <= podreport.WRITE_SECONDS for *_rest, timeout in transport.uploads())


def test_beats_are_new_objects_counting_up(store, transport, fake_time, tmp_path):
    times = ["2026-12-06T10:00:00Z", "2026-12-06T10:00:30Z", "2026-12-06T10:01:00Z", "2026-12-06T10:01:30Z"]
    r = reporter(transport, fake_time, tmp_path, *times)
    r.start()
    for _ in range(3):
        r.beat()
    assert {name: json.loads(store[name])["at"] for name in store if "/beats/" in name} == {
        beat(1): "2026-12-06T10:00:30Z",
        beat(2): "2026-12-06T10:01:00Z",
        beat(3): "2026-12-06T10:01:30Z",
    }
    assert [match for _kind, _name, match, _t in transport.uploads()] == ["0"] * 4


def test_beat_names():
    assert [podreport.beat_name(seq) for seq in (1, 42, 999999, 1000000)] == [
        "beats/000001.json",
        "beats/000042.json",
        "beats/999999.json",
        "beats/1000000.json",
    ]
    assert [podreport.beat_seq(name) for name in ("beats/000001.json", "beats/000042.json", "beats/1000000.json")] == [
        1,
        42,
        1000000,
    ]
    for name in ("beats/000000.json", "beats/0000001.json", "beats/00001.json", "beats/1.json", "beat.json",
                 "beats/000001.txt", "beats/x/000001.json", "beats/-00001.json", None):
        assert podreport.beat_seq(name) is None, name
    for seq in (0, -1, True, 1.0):
        with pytest.raises(ValueError):
            podreport.beat_name(seq)


def test_a_beat_that_exists_is_a_failure_and_its_seq_is_skipped(store, transport, fake_time, tmp_path):
    """An Exists answer for a beat means two writers of one pod's beats: a failure, whose seq is not tried again."""
    store[beat(1)] = b"another writer's beat\n"
    r = reporter(transport, fake_time, tmp_path, "2026-12-06T10:00:30Z", "2026-12-06T10:01:00Z")
    with pytest.raises(podreport.BeatFailed) as failed:
        r.beat()
    assert isinstance(failed.value.error, podreport.Exists) and failed.value.seq == 1
    assert str(failed.value) == (
        f"beat beats/000001.json of 2026-12-06T10:00:30Z not written: gs://theorem-build-io/{beat(1)}: exists already: "
        "a create-only report is never replaced"
    )
    assert store[beat(1)] == b"another writer's beat\n"
    r.beat()
    assert json.loads(store[beat(2)])["at"] == "2026-12-06T10:01:00Z"


def test_end_has_the_form_of_bet1402s_real_end_json(bet, store, transport, fake_time, tmp_path, fx):
    """The captured end.json of BET-1402 (fixtures/ledger/bet1402-end.json) and this pod's end.json: the same keys,
    each value of the same type, and both read by records.runner_end."""
    real = json.loads(fx.bytes("bet1402-end.json"))
    r = reporter(transport, fake_time, tmp_path, "2026-12-06T10:00:00Z", "2026-12-06T10:00:45Z")
    r.start()
    ours = r.end(0)
    assert set(real) == set(ours) == podreport.END_KEYS
    assert {k: type(v) for k, v in real.items()} == {k: type(v) for k, v in ours.items()}
    assert bet["records"].runner_end(json.dumps(real), job=real["job"], pod=real["pod"]) is not None


def test_end_is_runner_end_record(bet, store, transport, fake_time, tmp_path):
    """end.json is BET-1402's exact shape: runner.end_record's document for the same values, with no intent."""
    r = reporter(transport, fake_time, tmp_path, "2026-12-06T10:00:00Z", "2026-12-06T11:00:00Z")
    r.start()
    error = {"step": "beat", "message": "beat.json was not written"}
    doc = r.end(3, error)
    assert doc == bet["runner"].end_record(
        job=JOB, pod=POD, started_at="2026-12-06T10:00:00Z", ended_at="2026-12-06T11:00:00Z", exit_code=3, setup_error=error
    )
    assert podreport.END_KEYS == set(doc) and "intent" not in doc


@pytest.mark.parametrize("setup_error", [None, {"step": "beat", "message": "the beat loop exited"}])
def test_end_round_trips_through_records_runner_end(bet, store, transport, fake_time, tmp_path, setup_error):
    r = reporter(transport, fake_time, tmp_path, "2026-12-06T10:00:00Z", "2026-12-06T10:00:45Z")
    r.start()
    r.end(0 if setup_error is None else 1, setup_error)
    read = bet["records"].runner_end(store[BASE + "end.json"].decode(), job=JOB, pod=POD)
    assert read == bet["records"].RunnerEnd("2026-12-06T10:00:00Z", "2026-12-06T10:00:45Z", setup_error)


def test_time_form_and_setup_error_chars_are_bet1402s(bet):
    assert podreport.TIME.pattern == bet["records"]._RUNNER_TIME.pattern
    assert podreport.TIME.fullmatch(podreport.utc_now())
    assert podreport.SETUP_ERROR_CHARS == bet["runner"].SETUP_ERROR_CHARS
    assert podreport.setup_error_of("s", "m" * 5000) == {"step": "s", "message": "m" * podreport.SETUP_ERROR_CHARS}


@pytest.mark.parametrize(
    "answer",
    [OSError("timed out"), (404, b"not found"), (200, b""), (200, b"Not A Cluster!")],
    ids=["no answer", "404", "empty", "garbage"],
)
def test_cluster_is_null_when_the_metadata_server_does_not_name_it(store, fakes, fake_time, tmp_path, answer):
    transport = fakes["FakeTransport"](store, fake_time, cluster=answer)
    doc = reporter(transport, fake_time, tmp_path, "2026-12-06T10:00:00Z").start()
    assert doc["cluster"] is None and json.loads(store[BASE + "start.json"])["cluster"] is None


def test_start_is_create_only(store, transport, fake_time, tmp_path):
    store[BASE + "start.json"] = b"{}"
    code, err = run(["start"], transport, fake_time, tmp_path, "2026-12-06T10:00:00Z")
    assert code == 1
    assert store[BASE + "start.json"] == b"{}"
    assert "start: gs://theorem-build-io/" + BASE + "start.json: exists already" in err


def test_start_twice_in_one_pod_is_refused(store, transport, fake_time, tmp_path):
    r = reporter(transport, fake_time, tmp_path, "2026-12-06T10:00:00Z", "2026-12-06T10:00:01Z")
    r.start()
    with pytest.raises(podreport.Refused, match="this pod has started already"):
        r.start()
    assert len(transport.uploads()) == 1


def test_end_is_create_only(store, transport, fake_time, tmp_path):
    r = reporter(transport, fake_time, tmp_path, "2026-12-06T10:00:00Z", "2026-12-06T10:00:10Z", "2026-12-06T10:00:20Z")
    r.start()
    r.end(0)
    first = store[BASE + "end.json"]
    with pytest.raises(podreport.Exists):
        r.end(1)
    assert store[BASE + "end.json"] == first


def test_end_without_a_start_is_refused(store, transport, fake_time, tmp_path):
    code, err = run(["end", "--exit-code", "0"], transport, fake_time, tmp_path, "2026-12-06T10:00:00Z")
    assert code == 1 and "this pod never started" in err
    assert transport.uploads() == []


def test_end_cli_setup_error(store, transport, fake_time, tmp_path):
    assert run(["start"], transport, fake_time, tmp_path, "2026-12-06T10:00:00Z")[0] == 0
    argv = ["end", "--exit-code", "143", "--setup-error-step", "beat", "--setup-error-message", "beat.json: HTTP 403"]
    assert run(argv, transport, fake_time, tmp_path, "2026-12-06T10:05:00Z")[0] == 0
    assert json.loads(store[BASE + "end.json"])["setup_error"] == {"step": "beat", "message": "beat.json: HTTP 403"}
    assert json.loads(store[BASE + "end.json"])["exit_code"] == 143


def test_end_cli_refuses_half_a_setup_error(store, transport, fake_time, tmp_path):
    code, err = run(["end", "--exit-code", "3", "--setup-error-step", "beat"], transport, fake_time, tmp_path)
    assert code == 2 and "refused before any work" in err and transport.calls == []


@pytest.mark.parametrize(
    "change",
    [
        {podreport.REPORTS_ENV: None},
        {podreport.REPORTS_ENV: "results/BET-2428/jobs/"},
        {podreport.REPORTS_ENV: "results/BET-2428/pre-drivers"},
        {podreport.REPORTS_ENV: "pre-drivers/"},
        {podreport.INTENT_ENV: None},
        {podreport.INTENT_ENV: "A1B2C3D4E5F6"},
        {podreport.JOB_NAME_ENV: None},
        {podreport.POD_ENV: None},
    ],
    ids=[
        "no report folder",
        "the drivers' folder",
        "no last slash",
        "relative folder",
        "no intent",
        "upper-case intent",
        "no Job name",
        "no pod name",
    ],
)
@pytest.mark.parametrize("command", [["start"], ["beat-loop"], ["end", "--exit-code", "0"]], ids=["start", "beat-loop", "end"])
def test_inputs_absent_or_other_stop_before_any_work(store, transport, fake_time, tmp_path, change, command):
    environ = {k: v for k, v in {**ENV, **change}.items() if v is not None}
    code, err = run(command, transport, fake_time, tmp_path, environ=environ)
    assert code == 2 and "refused before any work" in err
    assert transport.calls == [] and store == {} and not os.listdir(tmp_path)


def test_beat_loop_goes_on_after_a_failed_write(store, transport, fake_time, tmp_path):
    """The second beat write fails, the third succeeds, and the loop is still running (the architect's ruling):
    the failed write is logged with its time and error, and its seq is skipped."""
    transport.answers = [None, (403, b'{"error": {"code": 403}}'), None]
    times = ["2026-12-06T10:00:00Z", "2026-12-06T10:00:30Z", "2026-12-06T10:01:00Z", "2026-12-06T10:01:30Z"]
    err = io.StringIO()
    with pytest.raises(Stop):
        podreport.main(["beat-loop"], ENV, transport=transport, clock=clock(*times), monotonic=fake_time.monotonic,
                       sleep=stop_after(3, fake_time), work=str(tmp_path), err=err)
    assert [name for _k, name, _m, _t in transport.uploads()] == [beat(1), beat(2), beat(3)]
    assert fake_time.slept == [podreport.BEAT_SECONDS] * 3
    assert sorted(name for name in store) == [beat(1), beat(3)]
    assert json.loads(store[beat(3)])["at"] == "2026-12-06T10:01:00Z"
    assert err.getvalue() == (
        f"podreport: beat-loop: beat beats/000002.json of 2026-12-06T10:00:30Z not written: "
        f"gs://theorem-build-io/{beat(2)}: HTTP 403: b'{{\"error\": {{\"code\": 403}}}}'; the next beat is tried in 30 s\n"
    )


def test_a_write_is_tried_again_within_20_seconds(store, transport, fake_time, tmp_path):
    transport.answers = [OSError("connection reset"), (503, b"busy")]
    reporter(transport, fake_time, tmp_path, "2026-12-06T10:00:00Z").start()
    assert len(transport.uploads()) == 3 and BASE + "start.json" in store
    assert fake_time.now < podreport.WRITE_SECONDS


def test_a_write_not_made_in_20_seconds_fails(store, transport, fake_time, tmp_path):
    transport.took = 4.0
    transport.answers = [(503, b"busy")] * 50
    with pytest.raises(podreport.BeatFailed, match=r"not written in 20 s: HTTP 503"):
        reporter(transport, fake_time, tmp_path, "2026-12-06T10:00:00Z").beat()
    assert fake_time.now <= podreport.WRITE_SECONDS + 4.0
    assert all(timeout <= podreport.WRITE_SECONDS for *_rest, timeout in transport.uploads())


def test_a_refused_write_is_not_tried_again(store, transport, fake_time, tmp_path):
    transport.refuse[beat(1)] = 403
    with pytest.raises(podreport.BeatFailed, match="HTTP 403"):
        reporter(transport, fake_time, tmp_path, "2026-12-06T10:00:00Z").beat()
    assert len(transport.uploads()) == 1


def test_an_answer_of_other_bytes_fails(store, transport, fake_time, tmp_path):
    transport.answers = [(200, json.dumps({"size": "1", "md5Hash": "AAAA"}).encode())]
    with pytest.raises(podreport.BeatFailed, match="the bucket holds 1 bytes"):
        reporter(transport, fake_time, tmp_path, "2026-12-06T10:00:00Z").beat()


def test_the_token_is_never_logged(store, transport, fake_time, tmp_path, fx):
    """Failed token reads (whose body holds the token), failed uploads until the 20 s pass, and a refused upload:
    no line the pod prints holds the token."""
    transport.token_answers = [(500, fx.TOKEN.encode()), OSError(fx.TOKEN[:4] + " no route")]
    transport.answers = [(500, b"backend error")] * 40
    transport.took = 1.0
    outputs = [run(["start"], transport, fake_time, tmp_path, "2026-12-06T10:00:00Z")[1]]
    transport.answers = []
    transport.refuse[beat(1)] = 401
    err = io.StringIO()
    with pytest.raises(Stop):
        podreport.main(["beat-loop"], ENV, transport=transport, clock=clock("2026-12-06T10:00:30Z"),
                       monotonic=fake_time.monotonic, sleep=stop_after(len(fake_time.slept) + 1, fake_time),
                       work=str(tmp_path), err=err)
    outputs.append(err.getvalue())
    assert "start: gs://theorem-build-io/" + BASE + "start.json: not written in 20 s: HTTP 500" in outputs[0]
    assert f"beat-loop: beat beats/000001.json of 2026-12-06T10:00:30Z not written: gs://theorem-build-io/{beat(1)}: HTTP 401" in outputs[1]
    assert all(fx.TOKEN not in text for text in outputs)


def cycle(*times):
    """A clock for a Beater, which beats until stopped: the times, then the last one again."""
    it = iter(times)
    last = times[-1]
    return lambda: next(it, last)


def wait_for(condition, seconds=10.0):
    """Wait (real time, at most ``seconds``) until ``condition()`` holds; whether it did."""
    deadline = time.monotonic() + seconds
    while not condition():
        if time.monotonic() > deadline:
            return False
        time.sleep(0.005)
    return True


def beater_of(transport, fake_time, tmp_path, times, **kwargs):
    r = podreport.Reporter.from_environ(ENV, transport, clock=cycle(*times), monotonic=fake_time.monotonic,
                                        sleep=fake_time.sleep, work=str(tmp_path))
    return r.beater(**kwargs)


def test_beater_counts_a_failed_write_and_goes_on(store, transport, fake_time, tmp_path):
    """The second beat write fails, the third succeeds, and the thread is still running: the failure is counted in
    failed_writes with last_error, logged with its time and error, and the work is not told to stop."""
    reasons, logged = [], []
    transport.answers = [None, (403, b"denied"), None]
    times = ("2026-12-06T10:00:30Z", "2026-12-06T10:01:00Z", "2026-12-06T10:01:30Z")
    beater = beater_of(transport, fake_time, tmp_path, times, interval=0.001, on_exit=reasons.append, log=logged.append)
    beater.start()
    try:
        assert wait_for(lambda: beat(3) in store)
        assert beater.is_alive() and not beater.exited.is_set() and beater.failure() is None and reasons == []
    finally:
        beater.stop(10)
    error = (f"beat beats/000002.json of 2026-12-06T10:01:00Z not written: gs://theorem-build-io/{beat(2)}: "
             "HTTP 403: b'denied'")
    assert (beater.failed_writes, beater.last_error) == (1, error)
    assert logged == [f"beat thread: {error}; the next beat is tried in 0.001 s"]
    assert beat(1) in store and beat(2) not in store
    assert beater.exited.is_set() and beater.failure() is None and reasons == [None]


class EveryBeat(dict):
    """``FakeTransport.refuse`` that refuses every beat of the pod with ``status``."""

    def __init__(self, status: int):
        super().__init__()
        self.status = status

    def __contains__(self, name):
        return isinstance(name, str) and name.startswith(BASE + podreport.BEATS_DIR)

    def __getitem__(self, name):
        return self.status


def test_beater_keeps_going_while_every_write_fails(store, transport, fake_time, tmp_path):
    """Writes that keep failing never end the thread: it ends only when asked."""
    reasons, logged = [], []
    transport.refuse = EveryBeat(403)
    beater = beater_of(transport, fake_time, tmp_path, ("2026-12-06T10:00:30Z",), interval=0.001,
                       on_exit=reasons.append, log=logged.append)
    beater.start()
    try:
        assert wait_for(lambda: beater.failed_writes >= 5)
        assert not beater.exited.is_set() and reasons == []
    finally:
        beater.stop(10)
    assert not [name for name in store if "/beats/" in name]
    assert beater.failure() is None and reasons == [None]
    assert len(logged) == beater.failed_writes


def test_beater_loop_that_raises_is_observable(store, transport, fake_time, tmp_path):
    """The beat thread dies (its loop raised something other than a failed write): exited, failure() and on_exit."""
    reasons = []
    transport.answers = [RuntimeError("an unexpected end")]
    beater = beater_of(transport, fake_time, tmp_path, ("2026-12-06T10:00:00Z",), interval=0, on_exit=reasons.append)
    beater.start()
    assert beater.exited.wait(10)
    assert beater.failure() == "the beat loop raised RuntimeError: an unexpected end"
    assert reasons == [beater.failure()] and beater.failed_writes == 0


def test_beater_stopped_by_its_caller_reports_no_failure(store, transport, fake_time, tmp_path):
    reasons = []
    beater = beater_of(transport, fake_time, tmp_path, ("2026-12-06T10:00:00Z",), interval=0.01, on_exit=reasons.append)
    beater.start()
    beater.stop(10)
    assert beater.exited.is_set() and beater.failure() is None and reasons == [None]
    assert beat(1) in store


def test_help_prints_usage(capsys):
    for argv in (["--help"], ["start", "--help"], ["beat-loop", "--help"], ["end", "--help"]):
        with pytest.raises(SystemExit) as stop:
            podreport.main(argv, ENV)
        assert stop.value.code == 0
        assert capsys.readouterr().out.startswith("usage: podreport.py")
