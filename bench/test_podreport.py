"""Tests of ``podreport.py``, the pod's time reports (plan.md v20, 5.11): fake transport, no network."""

from __future__ import annotations

import io
import json
import os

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
    assert json.loads(store[BASE + "beat.json"]) == {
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
    # start.json and end.json are create-only (ifGenerationMatch=0); beat.json is rewritten.
    assert [(name, match) for _kind, name, match, _t in transport.uploads()] == [
        (BASE + "start.json", "0"),
        (BASE + "beat.json", None),
        (BASE + "end.json", "0"),
    ]
    assert all(timeout <= podreport.WRITE_SECONDS for *_rest, timeout in transport.uploads())


def test_beat_is_rewritten(store, transport, fake_time, tmp_path):
    r = reporter(transport, fake_time, tmp_path, "2026-12-06T10:00:00Z", "2026-12-06T10:00:30Z", "2026-12-06T10:01:00Z")
    r.start()
    r.beat()
    r.beat()
    assert json.loads(store[BASE + "beat.json"])["at"] == "2026-12-06T10:01:00Z"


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


def test_beat_loop_ends_at_the_first_refused_write(store, transport, fake_time, tmp_path):
    transport.answers = [None, None, (403, b'{"error": {"code": 403}}')]
    times = ["2026-12-06T10:00:00Z", "2026-12-06T10:00:30Z", "2026-12-06T10:01:00Z", "2026-12-06T10:01:30Z"]
    code, err = run(["beat-loop"], transport, fake_time, tmp_path, *times)
    assert code == 1
    assert [name for _k, name, _m, _t in transport.uploads()] == [BASE + "beat.json"] * 3
    assert fake_time.slept == [podreport.BEAT_SECONDS, podreport.BEAT_SECONDS]
    assert "beat-loop: gs://theorem-build-io/" + BASE + "beat.json: HTTP 403" in err
    assert json.loads(store[BASE + "beat.json"])["at"] == "2026-12-06T10:00:30Z"


def test_a_write_is_tried_again_within_20_seconds(store, transport, fake_time, tmp_path):
    transport.answers = [OSError("connection reset"), (503, b"busy")]
    reporter(transport, fake_time, tmp_path, "2026-12-06T10:00:00Z").start()
    assert len(transport.uploads()) == 3 and BASE + "start.json" in store
    assert fake_time.now < podreport.WRITE_SECONDS


def test_a_write_not_made_in_20_seconds_fails(store, transport, fake_time, tmp_path):
    transport.took = 4.0
    transport.answers = [(503, b"busy")] * 50
    with pytest.raises(podreport.WriteFailed, match=r"not written in 20 s: HTTP 503"):
        reporter(transport, fake_time, tmp_path, "2026-12-06T10:00:00Z").beat()
    assert fake_time.now <= podreport.WRITE_SECONDS + 4.0
    assert all(timeout <= podreport.WRITE_SECONDS for *_rest, timeout in transport.uploads())


def test_a_refused_write_is_not_tried_again(store, transport, fake_time, tmp_path):
    transport.refuse[BASE + "beat.json"] = 403
    with pytest.raises(podreport.WriteFailed, match="HTTP 403"):
        reporter(transport, fake_time, tmp_path, "2026-12-06T10:00:00Z").beat()
    assert len(transport.uploads()) == 1


def test_an_answer_of_other_bytes_fails(store, transport, fake_time, tmp_path):
    transport.answers = [(200, json.dumps({"size": "1", "md5Hash": "AAAA"}).encode())]
    with pytest.raises(podreport.WriteFailed, match="the bucket holds 1 bytes"):
        reporter(transport, fake_time, tmp_path, "2026-12-06T10:00:00Z").beat()


def test_the_token_is_never_logged(store, transport, fake_time, tmp_path, fx):
    """Failed token reads (whose body holds the token), failed uploads until the 20 s pass, and a refused upload:
    no line the pod prints holds the token."""
    transport.token_answers = [(500, fx.TOKEN.encode()), OSError(fx.TOKEN[:4] + " no route")]
    transport.answers = [(500, b"backend error")] * 40
    transport.took = 1.0
    outputs = [run(["start"], transport, fake_time, tmp_path, "2026-12-06T10:00:00Z")[1]]
    transport.answers = []
    transport.refuse[BASE + "beat.json"] = 401
    outputs.append(run(["beat-loop"], transport, fake_time, tmp_path, "2026-12-06T10:00:30Z")[1])
    assert "start: gs://theorem-build-io/" + BASE + "start.json: not written in 20 s: HTTP 500" in outputs[0]
    assert "beat-loop: gs://theorem-build-io/" + BASE + "beat.json: HTTP 401" in outputs[1]
    assert all(fx.TOKEN not in text for text in outputs)


def test_beater_failure_is_observable(store, transport, fake_time, tmp_path):
    reasons = []
    times = ["2026-12-06T10:00:00Z", "2026-12-06T10:00:30Z", "2026-12-06T10:01:00Z"]
    r = reporter(transport, fake_time, tmp_path, *times)
    transport.answers = [None, (403, b"denied")]
    beater = r.beater(interval=0, on_exit=reasons.append)
    beater.start()
    assert beater.exited.wait(10)
    beater.join(10)
    assert beater.failure() == f"gs://theorem-build-io/{BASE}beat.json: HTTP 403: b'denied'"
    assert reasons == [beater.failure()]


def test_beater_loop_that_raises_is_observable(store, transport, fake_time, tmp_path):
    reasons = []
    r = reporter(transport, fake_time, tmp_path, "2026-12-06T10:00:00Z")
    transport.answers = [RuntimeError("an unexpected end")]
    beater = r.beater(interval=0, on_exit=reasons.append)
    beater.start()
    assert beater.exited.wait(10)
    assert beater.failure() == "the beat loop raised RuntimeError: an unexpected end"
    assert reasons == [beater.failure()]


def test_beater_stopped_by_its_caller_reports_no_failure(store, transport, fake_time, tmp_path):
    reasons = []
    r = reporter(transport, fake_time, tmp_path, *(["2026-12-06T10:00:00Z"] * 1000))
    beater = r.beater(interval=0.01, on_exit=reasons.append)
    beater.start()
    beater.stop(10)
    assert beater.exited.is_set() and beater.failure() is None and reasons == [None]
    assert BASE + "beat.json" in store


def test_help_prints_usage(capsys):
    for argv in (["--help"], ["start", "--help"], ["beat-loop", "--help"], ["end", "--help"]):
        with pytest.raises(SystemExit) as stop:
            podreport.main(argv, ENV)
        assert stop.value.code == 0
        assert capsys.readouterr().out.startswith("usage: podreport.py")
