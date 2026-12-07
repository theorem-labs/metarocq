"""``capture_diagnostics.py``: the diagnostic-capture gate of plan.md v20, 5.10, one case per row
(``test_diagnostic_presets``), the two Jobs it renders, and ``test_diagnostics_are_not_comparison_rows``.

The renders are the real ones (BET-1402's documents at ``e68f6769c57e`` through ``BET2428_GT_E68F``, this
directory's files); the capture pod runs with fakes of its host (no fork, no cgroup), its bucket and its reporter, and
BET-1402's real ``runner`` for its exit-status and OOM readings. The captures' Rocq output is constructed in the form
Rocq prints an ``Error:`` block: no real capture exists yet (the plugin is unbuilt until its builds-bet Job runs).
"""

from __future__ import annotations

import hashlib
import io
import json
import shlex
import os
import subprocess
import sys
from pathlib import Path
from types import SimpleNamespace

import pytest

import bet1402
import capture_diagnostics as cd
import ledger
import probe_read
import x4_record as xr
from test_probe_read import record_bytes, schedule_captures
from test_x4_record import (FINAL, FORMS, GH_NO, NAMES, OBJECTS, PROBE_BUILD, PROJECT, _check, _inputs,
                            _passing_record, _source_outcome)

SESSION = "01234567-89ab-cdef-0123-456789abcdef"
INTENT = "0123456789ab"
F_BUILD = {"object": "results/BET-1402/builds/H1-F/metarocq.tar.gz",
           "sha256": "a29607a091b449933e78385310f5812dc82271784930c20ce91c3cf80f7e0b6c"}
PLUGIN = {"object": "results/BET-2428/bench/build-outputs/" + "c" * 40 + "-diagnostic-plugin/diagnostic-plugin.tar.gz",
          "sha256": "b" * 64}
POD = "bet2428-bench-diagnostic-0123456789ab-q2w3e"
EVENTS = "low 0\nhigh 0\nmax 0\noom 0\noom_kill 0\noom_group_kill 0\n"
EVENTS_KILLED = "low 0\nhigh 0\nmax 3\noom 1\noom_kill 1\noom_group_kill 0\n"


@pytest.fixture
def plugin_builds(bucket, store):
    bench = Path(__file__).resolve().parent
    store[F_BUILD["object"].rpartition("/")[0] + "/build.json"] = (bench / "build/fixtures/bet1402-H1-F-build.json").read_bytes()
    store[PLUGIN["object"].rpartition("/")[0] + "/plugin.json"] = json.dumps({"commit": "c" * 40}).encode()
    return bucket


def _render(tmp_path, bucket, *args):
    out = io.StringIO()
    path = tmp_path / "job.json"
    code = cd.main(["render", *args, "--session", SESSION, "--out", str(path)], bucket=bucket,
                   new_intent=lambda: INTENT, out=out)
    return code, path, out.getvalue()


def _args(preset):
    return ["--preset", preset, "--build-tarball", F_BUILD["object"], "--build-sha256", F_BUILD["sha256"],
            "--plugin-tarball", PLUGIN["object"], "--plugin-sha256", PLUGIN["sha256"]]


# --- the capture pod, with fakes ---------------------------------------------------------------------------------------


class FakeChild:
    def __init__(self, host, argv, cwd, output):
        self.host, self.argv, self.cwd, self.output, self.ready = host, argv, cwd, output, host.ready

    def run(self, leaf, cap):
        self.host.ran.append((self.argv, cap))
        Path(self.output).write_text(self.host.printed, encoding="utf-8")
        if self.host.stack is not None:
            (Path(self.cwd) / cd.STACK_FILE).write_text(f"{self.host.stack}\n", encoding="utf-8")
        return {"status": self.host.exit_status << 8, "timer_fired": self.host.timer, "usage": None, "wall": 1.0,
                "child_exit_seen_first": not self.host.timer}


class FakeHost:
    """``check_run.PodHost`` for the capture: BET-1402's real ``runner`` for its readings, the child faked."""

    def __init__(self, *, printed="", exit_status=1, stack=None, timer=False, events_after=EVENTS, ready=True,
                 memory_max=str(cd.MEMORY_BYTES) + "\n"):
        self.runner = bet1402.load("runner")
        self.printed, self.exit_status, self.stack, self.timer = printed, exit_status, stack, timer
        self.events_after, self.ready, self.memory_max = events_after, ready, memory_max
        self.ran, self.extracted, self.removed = [], [], []

    def child_environ(self, spec):
        return {"PATH": "/opt/opam-root/harness/bin:/usr/bin"}

    def which(self, name, path):
        return "/opt/opam-root/harness/bin/rocq"

    def extract(self, archive, dest):
        self.extracted.append((Path(archive).name, dest))
        return 1

    def make_leaf(self, memory_max):
        return "/sys/fs/cgroup/leaf", {"made": True, "memory_max": self.memory_max, "memory_swap_max": "0\n",
                                       "memory_events_local": EVENTS}

    def remove_leaf(self, path):
        self.removed.append(path)

    def child(self, argv, cwd, env, leaf, output):
        return FakeChild(self, argv, cwd, output)

    def read(self, path):
        if path.endswith("memory.events.local"):
            return self.events_after
        try:
            return Path(path).read_text(encoding="utf-8")
        except OSError:
            return None


class FakeBucket:
    def __init__(self, inputs, *, wrong=(), fail_put=False):
        self.inputs, self.wrong, self.fail_put, self.store = inputs, set(wrong), fail_put, {}

    def download(self, name, local):
        data = self.inputs[name]
        Path(local).write_bytes(data)
        sha = hashlib.sha256(data).hexdigest()
        return {"download_ok": True, "sha256": "0" * 64 if name in self.wrong else sha, "size": len(data)}

    def put(self, local, name):
        if self.fail_put:
            raise OSError("HTTP 403 storage.objects.create")
        self.store[name] = Path(local).read_bytes()


def _capture(tmp_path, preset, host, *, wrong=(), fail_put=False):
    staged = cd.staged_files(preset)
    build_bytes, plugin_bytes = b"metarocq tarball", b"plugin tarball"
    config = cd.config_doc(preset, build={"object": F_BUILD["object"], "sha256": hashlib.sha256(build_bytes).hexdigest()},
                           plugin={"object": PLUGIN["object"], "sha256": hashlib.sha256(plugin_bytes).hexdigest()},
                           staged=staged)
    inputs = {F_BUILD["object"]: build_bytes, PLUGIN["object"]: plugin_bytes,
              config["source"]["object"]: staged[cd.diagnostic_spec(preset).source]}
    wrong_objects = {{"build": F_BUILD["object"], "plugin": PLUGIN["object"], "source": config["source"]["object"]}[k] for k in wrong}
    bucket = FakeBucket(inputs, wrong=wrong_objects, fail_put=fail_put)
    logged = []
    reporter = SimpleNamespace(pod=SimpleNamespace(job="bet2428-bench-diagnostic-0123456789ab", pod=POD, intent=INTENT))
    capture = cd.Capture(config, host=host, bucket=bucket, reporter=reporter, work=str(tmp_path / "work"),
                         clock=lambda: "2026-12-06T00:00:00Z", log=logged.append)
    code = capture.run()
    prefix = cd.output_prefix(preset, POD)
    doc = json.loads(bucket.store[prefix + cd.CAPTURE]) if prefix + cd.CAPTURE in bucket.store else None
    return code, doc, bucket.store.get(prefix + cd.OUTPUT), logged


FUEL_OUTPUT = f'File "./diagnostic_fuel.v", line 22, characters 0-48:\nError:\n{cd.FUEL_MESSAGE}\n\n'


# --- 5.10, one case per row --------------------------------------------------------------------------------------------


def test_diagnostic_presets_fuel(tmp_path, plugin_builds):
    spec = cd.diagnostic_spec("fuel")
    assert (spec.source, spec.stack_kb, spec.time_seconds, spec.memory_bytes) == ("diagnostic_fuel.v", 16 << 20, 60, 1 << 30)
    assert cd.child_argv(spec, rocq="/r", plugin_root="/p") == [
        "/bin/sh", "-c", 'ulimit -s 16777216 && ulimit -s > stack.txt && exec "$0" "$@"', "/r", "compile",
        "-native-compiler", "no", "-I", "/p/DiagnosticPlugin/src", "-Q", "/p/DiagnosticPlugin/theories",
        "BET2428.Diagnostic", "diagnostic_fuel.v"]
    code, path, said = _render(tmp_path, plugin_builds, *_args("fuel"))
    assert code == 0, said
    job = json.loads(path.read_bytes())
    labels = job["metadata"]["labels"]
    assert labels == {"kueue.x-k8s.io/queue-name": "legion", "theorem.dev/issue": "BET-2428",
                      "theorem.dev/kind": "bet2428-bench-diagnostic", "theorem.dev/omp-session": SESSION,
                      "theorem.dev/planted": "diagnostic", "theorem.dev/bench-intent": INTENT}
    assert job["spec"]["template"]["metadata"]["labels"] == {**{k: v for k, v in labels.items() if k != "kueue.x-k8s.io/queue-name"},
                                                             "theorem.dev/cpu-qos": "guaranteed"}
    assert (job["metadata"]["name"], job["metadata"]["namespace"]) == (f"bet2428-bench-diagnostic-{INTENT}", "grade")
    assert job["spec"]["activeDeadlineSeconds"] == job["spec"]["template"]["spec"]["activeDeadlineSeconds"] == 60 + 1800
    assert ledger.check_manifest(job, "grade", 1860).intent == INTENT
    container = job["spec"]["template"]["spec"]["containers"][0]
    config = json.loads(next(e["value"] for e in container["env"] if e["name"] == cd.CONFIG_ENV))
    assert (config["preset"], config["build"], config["plugin"]) == ("fuel", F_BUILD, PLUGIN)
    assert config["source"]["sha256"] == hashlib.sha256((cd.Path(cd.HERE) / "diagnostic_fuel.v").read_bytes()).hexdigest()
    assert container["resources"]["limits"]["memory"] == str((1 << 30) + bet1402.load("manifests").RUNNER_MARGIN_BYTES)
    assert container["command"][2].endswith(f"exec python3 -I -c {shlex.quote(cd.BOOTSTRAP)}\n")
    assert "--deadline-seconds 1860" in said and "results/BET-2428/bench/diagnostics/" not in said


def test_diagnostic_presets_stack(tmp_path, plugin_builds):
    spec = cd.diagnostic_spec("stack")
    assert (spec.source, spec.stack_kb, spec.time_seconds, spec.memory_bytes) == ("diagnostic_stack.v", 1 << 10, 60, 1 << 30)
    assert cd.child_argv(spec, rocq="/r", plugin_root="/p")[2] == 'ulimit -s 1024 && ulimit -s > stack.txt && exec "$0" "$@"'
    code, path, said = _render(tmp_path, plugin_builds, *_args("stack"))
    assert code == 0, said
    assert cd.output_prefix("stack", POD) == f"results/BET-2428/bench/diagnostics/stack/{POD}/"


@pytest.mark.parametrize("preset", [None, "", "fuel2"], ids=["absent", "empty", "unknown"])
def test_diagnostic_presets_refuse_an_absent_empty_or_unknown_preset_before_any_job(tmp_path, preset, bucket):
    with pytest.raises(cd.Refused, match="is absent or empty|is unknown"):
        cd.diagnostic_spec(preset)
    if preset is not None:
        code, path, said = _render(tmp_path, bucket, *_args(preset))
        assert (code, path.exists()) == (1, False) and said.startswith("refused: the preset")


@pytest.mark.parametrize("extra", [["--source", "x.v"], ["--command", "rocq"], ["--stack", "1"], ["--output-prefix", "results/x/"]],
                         ids=["source", "command", "stack", "output-prefix"])
def test_diagnostic_presets_refuse_a_custom_argument_before_submission(tmp_path, extra, capsys, bucket):
    with pytest.raises(SystemExit) as stopped:
        _render(tmp_path, bucket, *_args("fuel"), *extra)
    assert stopped.value.code == 2 and not (tmp_path / "job.json").exists()
    assert "unrecognized arguments" in capsys.readouterr().err


@pytest.mark.parametrize(("wrong", "reason"), [(("build",), "input build: sha256 "), (("plugin",), "input plugin: sha256 "),
                                               (("source",), "input source: sha256 ")], ids=["build", "plugin", "source"])
def test_diagnostic_presets_an_input_hash_mismatch_fails_the_capture(tmp_path, wrong, reason):
    host = FakeHost()
    code, doc, output, _logged = _capture(tmp_path, "fuel", host, wrong=wrong)
    assert code == cd.EXIT_OK and host.ran == []
    assert (doc["outcome"], doc["purpose"]) == ("failed", "diagnostic") and doc["reason"].startswith(reason)
    with pytest.raises(cd.Refused, match="no parser fixture"):
        cd.read_capture(json.dumps(doc).encode())


def test_diagnostic_presets_a_plugin_load_failure_fails_the_capture(tmp_path):
    printed = ('File "./diagnostic_fuel.v", line 20, characters 0-48:\nError:\nFindlib error: rocq-bet2428-diagnostic.plugin '
               "not found in: /opt/opam-root/harness/lib\n")
    code, doc, output, _logged = _capture(tmp_path, "fuel", FakeHost(printed=printed, stack=16 << 20))
    assert (code, doc["outcome"]) == (cd.EXIT_OK, "failed")
    assert doc["reason"] == "plugin load: Findlib error: rocq-bet2428-diagnostic.plugin not found in: /opt/opam-root/harness/lib"
    assert output == printed.encode()


def test_diagnostic_presets_the_expected_real_error_form_is_the_fixture(tmp_path):
    host = FakeHost(printed=FUEL_OUTPUT, stack=16 << 20)
    code, doc, output, _logged = _capture(tmp_path, "fuel", host)
    assert code == cd.EXIT_OK and output == FUEL_OUTPUT.encode()
    assert (doc["outcome"], doc["reason"], doc["exit_status"], doc["stack_read_back_kb"]) == ("fixture", None, 1, 16 << 20)
    assert doc["output_sha256"] == hashlib.sha256(FUEL_OUTPUT.encode()).hexdigest()
    assert cd.read_capture(json.dumps(doc).encode()) == doc
    argv, cap = host.ran[0]
    assert cap == 60 and argv[2].startswith("ulimit -s 16777216 ") and argv[-1] == "diagnostic_fuel.v"
    stack_out = f'File "./diagnostic_stack.v", line 9, characters 0-34:\nError: {cd.STACK_MESSAGE}\n'
    code, doc, _output, _logged = _capture(tmp_path / "stack", "stack", FakeHost(printed=stack_out, stack=1024))
    assert (doc["outcome"], doc["stack_read_back_kb"]) == ("fixture", 1024)


@pytest.mark.parametrize(
    ("host", "reason"),
    [(lambda: FakeHost(printed="", stack=16 << 20, timer=True, exit_status=0), "cap: the child reached the 60 s cap"),
     (lambda: FakeHost(printed=FUEL_OUTPUT, stack=16 << 20, events_after=EVENTS_KILLED), "memory cap: the leaf's own OOM kill"),
     (lambda: FakeHost(printed="Error:\nRefused: the checker ran out of fuel in reduce_stack\n", stack=16 << 20),
      "another error: exit status 1, Refused: the checker ran out of fuel in reduce_stack"),
     (lambda: FakeHost(printed=FUEL_OUTPUT, stack=8192), "stack: read back 8192 KiB, not 16777216")],
    ids=["cap", "memory-cap", "another-error", "another-stack"],
)
def test_diagnostic_presets_a_cap_or_another_error_fails_and_keeps_the_raw_output(tmp_path, host, reason):
    made = host()
    code, doc, output, _logged = _capture(tmp_path, "fuel", made)
    assert (code, doc["outcome"], doc["reason"]) == (cd.EXIT_OK, "failed", reason)
    assert output == made.printed.encode()


def test_diagnostic_presets_a_failed_upload_reports_the_capture_and_leaves_no_fixture(tmp_path):
    code, doc, output, logged = _capture(tmp_path, "fuel", FakeHost(printed=FUEL_OUTPUT, stack=16 << 20), fail_put=True)
    assert (code, doc, output) == (cd.EXIT_UPLOAD, None, None)
    assert logged[-2].startswith(f"capture: upload of results/BET-2428/bench/diagnostics/fuel/{POD}/output.txt failed")
    assert json.loads(logged[-1])["outcome"] == "fixture"


def test_diagnostic_presets_a_reader_given_a_capture_as_a_comparison_run_refuses(tmp_path):
    _code, doc, output, _logged = _capture(tmp_path, "fuel", FakeHost(printed=FUEL_OUTPUT, stack=16 << 20))
    with pytest.raises(probe_read.Refused, match="^diagnostic capture$"):
        probe_read.read_probe(output.decode(), "", json.dumps(doc).encode())


def test_diagnostic_capture_read_probe_refuses_before_format_3_checks(tmp_path):
    """5.10 comes before every probe-line check (plan.md v27): given a diagnostic capture's record, ``read_probe``
    refuses a real format-3 capture, unchanged or with an unsupported header, as ``diagnostic capture``. The capture is
    the private store's real S7 capture; no record is made for it."""
    _code, doc, _output, _logged = _capture(tmp_path, "fuel", FakeHost(printed=FUEL_OUTPUT, stack=16 << 20))
    path = schedule_captures() / "rows-request25" / "S7-direct-Conv.stderr"
    text = path.read_text(encoding="utf-8")
    for output in (text, text.replace('"format":3', '"format":4', 1)):
        with pytest.raises(probe_read.Refused, match="^diagnostic capture$"):
            probe_read.read_probe(output, "", json.dumps(doc).encode())


# --- the plugin's build Job --------------------------------------------------------------------------------------------


def test_render_plugin_renders_the_builds_bet_job(tmp_path):
    commit = "66799c56d6f73adcaef876c1328b96e2180c5837"
    out = io.StringIO()
    path = tmp_path / "plugin.json"
    code = cd.main(["render-plugin", "--commit", commit, "--session", SESSION, "--out", str(path)],
                   new_intent=lambda: INTENT, out=out)
    assert code == 0, out.getvalue()
    job = json.loads(path.read_bytes())
    assert job["metadata"]["generateName"] == f"bet2428-bench-diagnostic-build-{commit[:12]}-"
    assert (job["metadata"]["namespace"], job["metadata"]["labels"]["theorem.dev/kind"]) == ("builds-bet", "bet2428-bench-diagnostic-build")
    assert "kueue.x-k8s.io/queue-name" not in job["metadata"]["labels"]
    env = {e["name"]: e.get("value") for e in job["spec"]["template"]["spec"]["containers"][0]["env"]}
    assert env["DEST"] == f"gs://theorem-build-io/results/BET-2428/bench/build-outputs/{commit}-diagnostic-plugin"
    assert env["SOURCE"] == f"gs://theorem-build-io/in/bet/bet2428/build-inputs/metarocq-{commit}.tar.gz"
    # F's git archive is BET-1402's staged source tarball byte for byte (build/test_render_build.py, F_SOURCE_SHA256).
    assert env["SOURCE_SHA256"] == "7bf018a1654f981e777ee809a1c65dea9196d9f2e540267cce0140fa731b4d60"
    script = job["spec"]["template"]["spec"]["containers"][0]["args"][0]
    assert script.index("cat > /scratch/gcs.py") < script.index("reports_begin() {") < script.index("make || return 21")
    assert ledger.check_manifest(job, "builds-bet", 1800).intent == INTENT


# --- not comparison rows ----------------------------------------------------------------------------------------------


def test_diagnostics_are_not_comparison_rows(tmp_path):
    """5.10: ``check_record`` and ``row17_evidence`` reject a diagnostic capture, and so does ``read_probe``."""
    _code, doc, output, _logged = _capture(tmp_path, "fuel", FakeHost(printed=FUEL_OUTPUT, stack=16 << 20))
    assert doc["outcome"] == "fixture"
    record = _passing_record()
    name = NAMES[0]
    record["objects"][name]["head_row"] = doc
    refusals = xr.check_record(record, OBJECTS, object_outcome=_source_outcome(), outcome_inputs=_inputs(),
                               drivers_hours=lambda: 250.5, pre_drivers_hours=lambda: 140.25, diff_text="",
                               rocq_project_files=PROJECT)
    assert refusals == (f"{name}: its head row is a diagnostic capture",)
    located = _passing_record()
    located["objects"][name]["head_row"]["run_dir"] = f"gs://theorem-build-io/results/BET-2428/bench/diagnostics/fuel/{POD}/"
    assert _check(located, outcome=_source_outcome()) == (f"{name}: its head row is a diagnostic capture",)
    form = sorted(FORMS)[0]
    assert xr.row17_evidence(form, doc, None, PROBE_BUILD, "2" * 40, ancestry=GH_NO, forms=FORMS) == xr.Row17(None, "diagnostic capture")
    read = {"declarations": [], "object": form, "run_dir": f"results/BET-2428/bench/diagnostics/fuel/{POD}/"}
    assert xr.row17_evidence(form, FINAL, read, PROBE_BUILD, "2" * 40, ancestry=GH_NO, forms=FORMS) == xr.Row17(None, "diagnostic capture")
    with pytest.raises(probe_read.Refused, match="^diagnostic capture$"):
        probe_read.read_probe(output.decode(), "", json.dumps(doc).encode())
    assert not cd.is_diagnostic_capture(json.loads(record_bytes()))


def test_capture_cli_renders_without_sibling_renderers(tmp_path):
    from test_publication import minimal_checkout

    checkout = minimal_checkout(tmp_path, "capture_diagnostics.py")
    path = tmp_path / "job.json"
    source = Path(__file__).resolve().parent
    store = {F_BUILD["object"].rpartition("/")[0] + "/build.json":
             (source / "build/fixtures/bet1402-H1-F-build.json").read_bytes(),
             PLUGIN["object"].rpartition("/")[0] + "/plugin.json": json.dumps({"commit": "c" * 40}).encode()}
    argv = ["render", *_args("fuel"), "--session", SESSION, "--out", str(path)]
    program = (
        "import capture_diagnostics, sys\n"
        f"store = {store!r}\n"
        "class Bucket:\n"
        " def read(self, name): return store.get(name)\n"
        " def list(self, prefix): return [name for name in store if name.startswith(prefix)]\n"
        f"sys.exit(capture_diagnostics.main({argv!r}, bucket=Bucket()))\n"
    )
    done = subprocess.run([sys.executable, "-c", program], capture_output=True, text=True, timeout=120,
                          stdin=subprocess.DEVNULL, cwd=tmp_path, env={**os.environ, "PYTHONPATH": str(checkout)})
    assert (done.returncode, done.stderr) == (0, ""), done.stdout
    job = json.loads(path.read_bytes())
    assert job["metadata"]["labels"]["theorem.dev/kind"] == cd.KIND


def test_capture_resolves_plugin_attempt_before_pinning(tmp_path, plugin_builds):
    import publication
    from test_publication import Store, files

    prefix = PLUGIN["object"].rpartition("/")[0]
    artifacts = files(tmp_path, "plugin", "plugin.json")
    record = json.loads(artifacts["plugin.json"].read_bytes())
    artifacts["plugin.json"].write_text(json.dumps({**record, "commit": "c" * 40}))
    winner = publication.publish(Store(plugin_builds), prefix, "plugin.json", "c" * 40, artifacts, attempt="winner")
    code, path, said = _render(tmp_path, plugin_builds, *_args("fuel"))
    assert code == 0, said
    job = json.loads(path.read_bytes())
    config = json.loads(next(e["value"] for e in job["spec"]["template"]["spec"]["containers"][0]["env"]
                             if e["name"] == cd.CONFIG_ENV))
    assert config["plugin"] == {**PLUGIN, "object": winner + "/diagnostic-plugin.tar.gz"}


@pytest.mark.parametrize("publish_rc", [0, 2])
def test_plugin_work_uses_the_shared_publisher(tmp_path, publish_rc):
    text = (Path(cd.HERE) / "DiagnosticPlugin/build_job.sh").read_text()
    work = text[text.index("work() {\n"):text.index("\nreports_begin\n")]
    out = tmp_path / "out"
    out.mkdir()
    program = (
        "set -uo pipefail\n"
        'python3() { echo "$*" >> "$OUT/calls"; [ "$2" = resolve ] && return 1; '
        f'[ "$2" = publish ] && return {publish_rc}; return 0; }}\n'
        'main() { touch "$OUT/ok"; }\n'
        + work + "\n" + f"OUT={shlex.quote(str(out))} DEST=gs://b/plugin COMMIT={'c' * 40} HOSTNAME=pod\nwork\n"
    )
    done = subprocess.run(["bash", "-c", program], capture_output=True, text=True, timeout=30,
                          stdin=subprocess.DEVNULL)
    assert done.returncode == (0 if publish_rc == 0 else 4), done.stdout + done.stderr
    calls = [line.split() for line in (out / "calls").read_text().splitlines()]
    assert calls[-1] == ["/scratch/publication.py", "publish", "gs://b/plugin", "plugin.json", "c" * 40,
                         "diagnostic-plugin.tar.gz=/scratch/diagnostic-plugin.tar.gz",
                         f"diagnostic-plugin.tar.gz.sha256={out}/diagnostic-plugin.tar.gz.sha256",
                         f"build.log={out}/build.log", f"plugin.json={out}/plugin.json"]


@pytest.mark.parametrize("capture,suffix", [("schedule_capture", "-schedule-capture"),
                                            ("preforce_capture", "-preforce-capture")])
@pytest.mark.parametrize("suite", [False, True])
@pytest.mark.parametrize("layout", ["legacy", "reference"])
def test_diagnostic_build_resolution_accepts_capture_paths_and_binds_commit(tmp_path, bucket, store, suite, layout,
                                                                            capture, suffix):
    """A build tarball below a schedule capture's or a pre-force census capture's folder (plan.md v31, G1, row B8),
    with or without the test-suite, resolves to its complete same-commit attempt, and its folder binds the commit."""
    import host_ops
    import publication
    from test_publication import COMMIT, Store, files

    prefix = host_ops.build_output(COMMIT, suite, **{capture: True})
    assert prefix == f"results/BET-2428/bench/build-outputs/{COMMIT}" + ("-test-suite" if suite else "") + suffix
    artifacts = files(tmp_path, "capture-build")
    if layout == "legacy":
        store[prefix + "/build.json"] = artifacts["build.json"].read_bytes()
        winner = prefix
    else:
        winner = publication.publish(Store(bucket), prefix, "build.json", COMMIT, artifacts, attempt="winner")
    assert cd.resolved_tarball(bucket, prefix + "/metarocq.tar.gz", "build.json") == winner + "/metarocq.tar.gz"
    assert cd.resolved_tarball(bucket, winner + "/metarocq.tar.gz", "build.json") == winner + "/metarocq.tar.gz"
    store[winner + "/build.json"] = json.dumps({"commit": "2" * 40}).encode()
    with pytest.raises(publication.Refused) as refused:
        cd.resolved_tarball(bucket, prefix + "/metarocq.tar.gz", "build.json")
    assert str(refused.value) == f"build.json: completion record is not of commit {COMMIT}"
