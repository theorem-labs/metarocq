#!/usr/bin/env python3
"""BET-2428's two diagnostic captures (plan.md v20, T3d, 5.10): Rocq's own output for the checker's fuel error and for
``Stack overflow``, captured in two fixed Jobs. Never comparison runs: a capture writes no ``record.json`` of
``check_run``, no ``done.json`` of a comparison run and no outcome-table row, and every comparison reader refuses one
(:func:`is_diagnostic_capture`: ``x4_record.check_record``, ``x4_record.row17_evidence``, ``probe_read.read_probe``).

The two presets (:func:`diagnostic_spec`, 5.10's table) are fixed: nothing on the command line chooses a source, a
command, a stack or an output prefix.

- ``fuel``: ``bench/diagnostic_fuel.v``, which computes ``SafeTemplateCheckerEta.print_env_error`` on
  ``IllFormedDecl "diagnostic" (NotEnoughFuel "isconv_full")`` (as ``test-suite/eta_fuel.v:100-105`` does) and gives
  the string to the diagnostic plugin's ``BET2428 Diagnostic Error``, which passes it to Rocq's error reporter
  (``CErrors.user_err``); 16 GiB stack.
- ``stack``: ``bench/diagnostic_stack.v``, whose ``BET2428 Diagnostic Stack Overflow`` recurses in OCaml, not in tail
  position, until the runtime raises ``Stack_overflow``; 1 MiB stack.

Both: 60 s time cap, 1 GiB memory cap, the plugin ``bench/DiagnosticPlugin`` (built by its own ``builds-bet`` Job,
:func:`plugin_build_manifest`; never linked into the checker, never loaded by a comparison run), F's MetaRocq build,
H1's image. The child is ``rocq compile -native-compiler no`` with the plugin's load paths, run by ``/bin/sh`` after
``ulimit -s <the preset's stack>`` (the stack read back into ``stack.txt``), in a leaf cgroup of the memory cap,
under the time cap (BET-1402's ``runner._make_leaf`` and ``runner.Child`` through ``check_run.PodHost``).

Host side (Python 3.13, ``BET2428_GT_E68F`` set):

- ``render --preset fuel|stack --build-tarball <object> --build-sha256 <sha256> --plugin-tarball <object>
  --plugin-sha256 <sha256> --session <omp session id> [--stage] --out job.json``: the capture Job in namespace
  ``grade`` (``bet2428-bench-diagnostic-<intent id>``; labels ``theorem.dev/planted: diagnostic``,
  ``theorem.dev/issue: BET-2428``, ``theorem.dev/bench-intent``, ``theorem.dev/kind: bet2428-bench-diagnostic``,
  ``theorem.dev/omp-session``; ``activeDeadlineSeconds`` the 60 s cap plus 1,800 s, plan note 7), stamped by
  ``ledger.stamp_intent``; ``--stage`` writes its driver files, create-only, to ``in/bet/bet2428/driver/<sha256>/``.
- ``render-plugin --commit <40 hex of bet-2428/probe> --session <id> [--stage] --out job.json``: the plugin's build
  Job in ``builds-bet`` (``bet2428-bench-diagnostic-build-<12 hex>-``), which writes
  ``results/BET-2428/bench/build-outputs/<commit>-diagnostic-plugin/``. The shared publisher uploads
  ``diagnostic-plugin.tar.gz``, its sha256, ``build.log`` and the unchanged ``plugin.json`` into one immutable attempt,
  then creates the completion reference. Host operations (``git_archive``, ``source_tarball``, ``gcs_block``,
  ``stage``, ``write_out``) come directly from ``host_ops``, never a sibling renderer.

Each prints the manifest's sha256 and the ``ledger.py create`` command, and never submits. Exit 0: written; 1:
refused (``refused: <reason>``); 2: a usage error, which includes any argument this file does not define (a custom
source, command, stack or output prefix).

Pod side (``pod``, the image's ``python3``, standard library, the staged ``check_run.py``, ``podreport.py`` and
BET-1402's ``runner.py`` beside this file): ``start.json``, a beat, the inputs downloaded and checked by sha256, F's
build extracted over ``/``, the plugin into the work directory, the child, then ``output.txt`` (the raw output) and
``capture.json`` (:func:`capture_doc`, ``purpose: diagnostic``), each create-only, into
``results/BET-2428/bench/diagnostics/<preset>/<pod>/``; ``end.json`` last. The capture's outcome
(:func:`classify`): ``fixture`` only for the expected real error form, else ``failed`` with its reason, the raw output
kept and never relabelled. Exit 0: both objects uploaded (whatever the outcome); 1: ``start.json`` not written; 2:
the config refused; 3: an upload failed (``capture.json`` printed to the pod's log); 6: the beat thread ended.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import posixpath
import re
import sys
from collections.abc import Callable, Mapping
from pathlib import Path
from typing import NamedTuple

HERE = os.path.dirname(os.path.abspath(__file__))
if HERE not in sys.path:  # run as a script, or with ``python3 -I`` in the pod: its siblings are beside it
    sys.path.insert(1, HERE)

FORMAT = 1
PURPOSE = "diagnostic"
NAMESPACE = "grade"
KIND = "bet2428-bench-diagnostic"
PLUGIN_KIND = "bet2428-bench-diagnostic-build"
NAME_PREFIX = "bet2428-bench-diagnostic-"
PLANTED_LABEL, PLANTED = "theorem.dev/planted", "diagnostic"
SESSION_LABEL = "theorem.dev/omp-session"
SESSION_TITLE_ANNOTATION, SESSION_TITLE = "theorem.dev/omp-session-title", "BET-2428 implementer"
CPU_QOS_LABEL, CPU_QOS = "theorem.dev/cpu-qos", "guaranteed"
BUCKET = "theorem-build-io"
ISSUE_ROOT = "results/BET-2428/"
#: Where each capture writes, by preset and pod: ``<DIAGNOSTICS><preset>/<pod>/``.
DIAGNOSTICS = ISSUE_ROOT + "bench/diagnostics/"
PLUGIN_OUTPUT_SUFFIX = "-diagnostic-plugin"
CAP_SECONDS = 60
MEMORY_BYTES = 1 << 30
#: The deadline of a capture Job: its cap plus 1,800 s (``manifests.DEADLINE_MARGIN_SECONDS``; plan note 7).
DEADLINE_SECONDS = CAP_SECONDS + 1_800
PLUGIN_DEADLINE_SECONDS = 1_800
CONFIG_ENV = "BET2428_DIAGNOSTIC"
CONTAINER = "capture"
#: The plugin (``bench/DiagnosticPlugin``): its findlib package and the logical name of its ``theories``.
PLUGIN_PACKAGE = "rocq-bet2428-diagnostic.plugin"
PLUGIN_LOGICAL = "BET2428.Diagnostic"
PLUGIN_DIR = "DiagnosticPlugin"
#: ``print_env_error``'s text for ``IllFormedDecl "diagnostic" (NotEnoughFuel "isconv_full")``
#: (``test-suite/eta_fuel.v``: ``fuel_message "isconv_full" "diagnostic"``).
FUEL_MESSAGE = ("Refused: the checker ran out of fuel in isconv_full (a refusal for lack of fuel, not a type error), "
                "while checking diagnostic")
#: Rocq's message for ``Stack_overflow``. Not yet seen from this plugin: a capture that prints another text fails and
#: keeps its raw output, and the first real capture settles it.
STACK_MESSAGE = "Stack overflow."
STACK_FILE = "stack.txt"
OUTPUT, CAPTURE = "output.txt", "capture.json"
WORK = "/tmp/bet2428-diagnostic"
DRIVER_DIR = "/tmp/bet2428-driver"
CODE_FILES = ("capture_diagnostics.py", "check_run.py", "podreport.py")
BET1402_FILES = ("runner.py", "setup_gate.py")
DRIVER_FILES = CODE_FILES + BET1402_FILES
EXIT_OK, EXIT_FAILED, EXIT_REFUSED, EXIT_UPLOAD, EXIT_BEAT = 0, 1, 2, 3, 6
_SHA256 = re.compile(r"[0-9a-f]{64}")
_COMMIT = re.compile(r"[0-9a-f]{40}")
_SESSION = re.compile(r"[0-9a-f]{8}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{12}")


class Refused(ValueError):
    """A preset, an input or a config is absent or of another form: the message names it."""


class DiagnosticSpec(NamedTuple):
    """5.10: one preset's fixed procedure."""

    preset: str
    source: str
    stack_kb: int
    time_seconds: int
    memory_bytes: int
    expected: str
    purpose: str


PRESETS = {
    "fuel": DiagnosticSpec("fuel", "diagnostic_fuel.v", 16 << 20, CAP_SECONDS, MEMORY_BYTES, FUEL_MESSAGE, PURPOSE),
    "stack": DiagnosticSpec("stack", "diagnostic_stack.v", 1 << 10, CAP_SECONDS, MEMORY_BYTES, STACK_MESSAGE, PURPOSE),
}


def diagnostic_spec(preset: object) -> DiagnosticSpec:
    """5.10's procedure of ``preset``; :class:`Refused` for an absent, empty or unknown preset, before any Job."""
    if not isinstance(preset, str) or not preset:
        raise Refused(f"the preset {preset!r} is absent or empty: it is one of {', '.join(PRESETS)}")
    if preset not in PRESETS:
        raise Refused(f"the preset {preset!r} is unknown: it is one of {', '.join(PRESETS)}")
    return PRESETS[preset]


def output_prefix(preset: str, pod: str) -> str:
    """The folder of one capture: ``results/BET-2428/bench/diagnostics/<preset>/<pod>/``."""
    return f"{DIAGNOSTICS}{diagnostic_spec(preset).preset}/{pod}/"


def child_argv(spec: DiagnosticSpec, *, rocq: str, plugin_root: str) -> list:
    """The capture's command: ``/bin/sh`` sets the preset's stack (soft and hard), writes it back into ``stack.txt``
    and execs ``rocq compile -native-compiler no`` with the plugin's ``src`` on the ML path and its ``theories`` as
    ``BET2428.Diagnostic``, on the preset's file in the child's directory."""
    script = f'ulimit -s {spec.stack_kb} && ulimit -s > {STACK_FILE} && exec "$0" "$@"'
    plugin = posixpath.join(plugin_root, PLUGIN_DIR)
    return ["/bin/sh", "-c", script, rocq, "compile", "-native-compiler", "no", "-I", posixpath.join(plugin, "src"),
            "-Q", posixpath.join(plugin, "theories"), PLUGIN_LOGICAL, spec.source]


# --- what the comparison readers refuse -------------------------------------------------------------------------------

#: The fields of a row, a read or a record that name a run's location.
LOCATION_KEYS = ("run_dir", "output_location", "location")


def _below_diagnostics(value: str) -> bool:
    name = value[len(f"gs://{BUCKET}/") :] if value.startswith(f"gs://{BUCKET}/") else value
    return (posixpath.normpath(name) + "/").startswith(DIAGNOSTICS)


def is_diagnostic_capture(doc: object) -> bool:
    """5.10's last row: whether ``doc`` (a row, a read, a record) is a diagnostic capture: its ``purpose`` is
    ``diagnostic``, or a location field names an object below ``results/BET-2428/bench/diagnostics/``. Each
    comparison reader refuses one, ``diagnostic capture``."""
    if not isinstance(doc, Mapping):
        return False
    if doc.get("purpose") == PURPOSE:
        return True
    return any(isinstance(doc.get(key), str) and _below_diagnostics(doc[key]) for key in LOCATION_KEYS)


# --- the capture's outcome --------------------------------------------------------------------------------------------


class Outcome(NamedTuple):
    """``fixture`` (the expected real error form: the raw output and exit status are the parser fixture) or
    ``failed`` with its reason."""

    outcome: str
    reason: str | None


def error_messages(output: str) -> list[str]:
    """The message of each ``Error:`` block of a Rocq output: the text after ``Error: `` on its line, or the next
    line when ``Error:`` ends its line (Rocq breaks there when the message does not fit)."""
    lines = output.split("\n")
    found = []
    for index, line in enumerate(lines):
        if line == "Error:":
            found.append(lines[index + 1] if index + 1 < len(lines) else "")
        elif line.startswith("Error: "):
            found.append(line[len("Error: ") :])
    return found


def classify(spec: DiagnosticSpec, observed: Mapping) -> Outcome:
    """5.10's rows for one capture, in this order: an input of another sha256 or not downloaded, or a setup step that
    failed (no child ran); a stack read back other than the preset's; the time cap; the memory cap; the expected form
    (exit status 1 and exactly one ``Error:`` block, whose message is the preset's text): ``fixture``; a plugin that
    did not load (its package or ``BET2428.Diagnostic`` in an error); any other output: ``failed``, never relabelled.
    ``observed``: ``{"refusal", "stack_kb", "exit_status", "timer_fired", "oom_killed", "output"}``."""
    if observed.get("refusal") is not None:
        return Outcome("failed", str(observed["refusal"]))
    if observed.get("stack_kb") != spec.stack_kb:
        return Outcome("failed", f"stack: read back {observed.get('stack_kb')!r} KiB, not {spec.stack_kb}")
    if observed.get("timer_fired") is True:
        return Outcome("failed", f"cap: the child reached the {spec.time_seconds} s cap")
    if observed.get("oom_killed") is True:
        return Outcome("failed", "memory cap: the leaf's own OOM kill")
    output = observed.get("output")
    if not isinstance(output, str):
        return Outcome("failed", "no output")
    messages = error_messages(output)
    if observed.get("exit_status") == 1 and messages == [spec.expected]:
        return Outcome("fixture", None)
    if any(PLUGIN_PACKAGE in message or PLUGIN_LOGICAL in message for message in messages) or PLUGIN_PACKAGE in output:
        return Outcome("failed", "plugin load: " + (messages[0] if messages else "no Error: block"))
    shown = messages[0] if messages else "no Error: block"
    return Outcome("failed", f"another error: exit status {observed.get('exit_status')!r}, {shown}")


CAPTURE_KEYS = frozenset((
    "format", "purpose", "preset", "kind", "job", "pod", "intent", "image_digest", "source", "build", "plugin",
    "command", "stack_kb", "stack_read_back_kb", "time_seconds", "memory_bytes", "exit_status", "timer_fired",
    "oom_killed", "output_sha256", "outcome", "reason", "started_at", "ended_at",
))


def capture_doc(**fields) -> dict:
    """``capture.json``: every key of :data:`CAPTURE_KEYS`, ``purpose: diagnostic`` (never a comparison record)."""
    doc = {"format": FORMAT, "purpose": PURPOSE, "kind": KIND, **fields}
    if set(doc) != CAPTURE_KEYS:
        raise TypeError(f"capture fields {sorted(set(doc) ^ CAPTURE_KEYS)} missing or extra")
    return doc


def read_capture(data: object) -> dict:
    """``capture.json`` (:func:`capture_doc`), the one reader of its form, for the parser-fixture tests: a capture
    whose outcome is ``fixture``. :class:`Refused` names why another is not."""
    try:
        doc = json.loads(data) if isinstance(data, bytes) and data else None
    except ValueError:
        doc = None
    if not isinstance(doc, dict) or set(doc) != CAPTURE_KEYS or doc["format"] != FORMAT or doc["purpose"] != PURPOSE:
        raise Refused("not a capture.json of this file's form")
    spec = diagnostic_spec(doc["preset"])
    if doc["outcome"] != "fixture" or doc["reason"] is not None:
        raise Refused(f"the capture failed ({doc['reason']}): no parser fixture")
    if (doc["stack_kb"], doc["time_seconds"], doc["memory_bytes"]) != (spec.stack_kb, spec.time_seconds, spec.memory_bytes):
        raise Refused("the capture's stack or caps are not its preset's")
    return doc


# --- the pod ----------------------------------------------------------------------------------------------------------

CONFIG_KEYS = frozenset(("format", "bucket", "preset", "image_digest", "child_env", "build", "plugin", "source", "driver"))
_PINNED_KEYS = frozenset(("object", "sha256"))


def _pinned(value: object, what: str) -> dict:
    if not isinstance(value, dict) or set(value) != _PINNED_KEYS or not isinstance(value["object"], str) \
            or not value["object"] or not isinstance(value["sha256"], str) or not _SHA256.fullmatch(value["sha256"]):
        raise Refused(f"{what} is not {{object, sha256}}")
    return value


def parse_config(text: object) -> dict:
    """``BET2428_DIAGNOSTIC`` (:func:`config_doc`), every field of its form; the preset's own procedure (a source of
    another name is refused: no config chooses a file, a command, a stack or a prefix)."""
    try:
        doc = json.loads(text) if isinstance(text, str) else None
    except ValueError:
        doc = None
    if not isinstance(doc, dict) or set(doc) != CONFIG_KEYS or doc["format"] != FORMAT or doc["bucket"] != BUCKET:
        raise Refused(f"{CONFIG_ENV} is not a config of this file's form")
    spec = diagnostic_spec(doc["preset"])
    for key in ("build", "plugin", "source"):
        _pinned(doc[key], key)
    if posixpath.basename(doc["source"]["object"]) != spec.source:
        raise Refused(f"the source {doc['source']['object']} is not the preset's {spec.source}")
    if not isinstance(doc["driver"], dict) or set(doc["driver"]) != set(DRIVER_FILES):
        raise Refused(f"the driver files are not {', '.join(DRIVER_FILES)}")
    for name, entry in doc["driver"].items():
        _pinned(entry, f"driver file {name}")
    if not isinstance(doc["child_env"], dict) or not isinstance(doc["image_digest"], str):
        raise Refused("child_env or image_digest is not of its form")
    return doc


class Capture:
    """One capture pod. ``host``: ``check_run.PodHost`` (BET-1402's runner); ``bucket``: ``check_run.GcsBucket``;
    ``reporter``: ``podreport.Reporter``; the tests replace each."""

    def __init__(self, config: dict, *, host, bucket, reporter, work: str = WORK, clock: Callable[[], str],
                 log: Callable[[str], None] = print):
        self.config, self.host, self.bucket, self.reporter = config, host, bucket, reporter
        self.work, self.clock, self.log = work, clock, log
        self.spec = diagnostic_spec(config["preset"])

    def _download(self, key: str, local: str) -> str | None:
        """The input ``key`` into ``local``: None, or its refusal (not downloaded, or another sha256)."""
        entry = self.config[key]
        try:
            got = self.bucket.download(entry["object"], local)
        except Exception as error:  # noqa: BLE001 - any failure of a download is this input's refusal
            return f"input {key}: download: {type(error).__name__}: {error}"
        if not got.get("download_ok"):
            return f"input {key}: download: not downloaded"
        if got.get("sha256") != entry["sha256"]:
            return f"input {key}: sha256 {got.get('sha256')}, not {entry['sha256']}"
        return None

    def observe(self, run_dir: str) -> tuple[dict, list | None]:
        """The inputs, the setup and the child: ``(observed, argv)``, ``observed`` as :func:`classify` reads it."""
        os.makedirs(run_dir, exist_ok=True)
        inputs = os.path.join(self.work, "inputs")
        os.makedirs(inputs, exist_ok=True)
        observed = {"refusal": None, "stack_kb": None, "exit_status": None, "timer_fired": None, "oom_killed": None,
                    "output": None}
        local = {"build": os.path.join(inputs, "metarocq.tar.gz"), "plugin": os.path.join(inputs, "diagnostic-plugin.tar.gz"),
                 "source": os.path.join(run_dir, self.spec.source)}
        for key in ("build", "plugin", "source"):
            refusal = self._download(key, local[key])
            if refusal is not None:
                observed["refusal"] = refusal
                return observed, None
        step = "child environment"
        try:
            env = self.host.child_environ(self.config["child_env"])
            rocq = self.host.which("rocq", env.get("PATH"))
            if rocq is None:
                raise RuntimeError("no rocq on the child's PATH")
            step = "build extraction"
            self.host.extract(local["build"], "/")
            step = "plugin extraction"
            plugin_root = os.path.join(self.work, "plugin")
            os.makedirs(plugin_root, exist_ok=True)
            self.host.extract(local["plugin"], plugin_root)
        except Exception as error:  # noqa: BLE001 - each failed setup step fails the capture, never a traceback
            observed["refusal"] = f"setup: {step}: {type(error).__name__}: {error}"
            return observed, None
        argv = child_argv(self.spec, rocq=rocq, plugin_root=plugin_root)
        leaf, cgroup = self.host.make_leaf(self.spec.memory_bytes)
        read = cgroup.get("memory_max") if isinstance(cgroup, Mapping) else None
        if not leaf or not isinstance(read, str) or read.strip() != str(self.spec.memory_bytes):
            observed["refusal"] = f"setup: cgroup: memory.max reads {read!r}"
            if leaf:
                self.host.remove_leaf(leaf)
            return observed, argv
        output = os.path.join(run_dir, OUTPUT)
        try:
            child = self.host.child(argv, run_dir, env, leaf, output)
            if not child.ready:
                observed["refusal"] = "setup: the child did not join the leaf cgroup"
                return observed, argv
            facts = child.run(leaf, self.spec.time_seconds)
            after = self.host.read(f"{leaf}/memory.events.local")
        finally:
            self.host.remove_leaf(leaf)
        gate = self.host.runner.setup_gate
        counts = [gate.local_oom_counts(t) if isinstance(t, str) else None for t in (cgroup.get("memory_events_local"), after)]
        observed["oom_killed"] = None if None in counts else counts[1]["oom_kill"] > counts[0]["oom_kill"]
        observed["exit_status"] = self.host.runner.exit_status(facts["status"])
        observed["timer_fired"] = facts["timer_fired"]
        stack = self.host.read(os.path.join(run_dir, STACK_FILE))
        observed["stack_kb"] = int(stack.strip()) if isinstance(stack, str) and stack.strip().isdigit() else None
        text = self.host.read(output)
        observed["output"] = text
        return observed, argv

    def run(self) -> int:
        pod = self.reporter.pod
        started = self.clock()
        run_dir = os.path.join(self.work, "run")
        observed, argv = self.observe(run_dir)
        outcome = classify(self.spec, observed)
        output = observed["output"] if isinstance(observed["output"], str) else ""
        doc = capture_doc(
            preset=self.spec.preset, job=pod.job, pod=pod.pod, intent=pod.intent, image_digest=self.config["image_digest"],
            source=self.config["source"], build=self.config["build"], plugin=self.config["plugin"], command=argv,
            stack_kb=self.spec.stack_kb, stack_read_back_kb=observed["stack_kb"], time_seconds=self.spec.time_seconds,
            memory_bytes=self.spec.memory_bytes, exit_status=observed["exit_status"], timer_fired=observed["timer_fired"],
            oom_killed=observed["oom_killed"], output_sha256=hashlib.sha256(output.encode("utf-8")).hexdigest(),
            outcome=outcome.outcome, reason=outcome.reason, started_at=started, ended_at=self.clock(),
        )
        self.log(f"capture {self.spec.preset}: {outcome.outcome}" + (f" ({outcome.reason})" if outcome.reason else ""))
        prefix = output_prefix(self.spec.preset, pod.pod)
        local = os.path.join(self.work, CAPTURE)
        with open(local, "w", encoding="utf-8") as handle:
            handle.write(json.dumps(doc, indent=2, sort_keys=True) + "\n")
        out_local = os.path.join(run_dir, OUTPUT)
        if not os.path.exists(out_local):
            with open(out_local, "w", encoding="utf-8") as handle:
                handle.write(output)
        for name, path in ((OUTPUT, out_local), (CAPTURE, local)):
            try:
                self.bucket.put(path, prefix + name)
            except Exception as error:  # noqa: BLE001 - a failed upload is the capture's failure, reported
                self.log(f"capture: upload of {prefix}{name} failed: {error}; no fixture; capture.json follows")
                self.log(json.dumps(doc, sort_keys=True))
                return EXIT_UPLOAD
        return EXIT_OK


#: The pod's bootstrap (the image's ``python3 -I``): every file of the config's ``driver`` and its ``source``
#: downloaded with the metadata server's token into ``/tmp/bet2428-driver``, each of its sha256 (4: not downloaded,
#: 5: another sha256; nothing can record a capture without them), then ``capture_diagnostics.py pod``.
BOOTSTRAP = """\
import hashlib, http.client, json, os, sys, time, urllib.parse

DEST = "/tmp/bet2428-driver"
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


config = json.loads(os.environ["BET2428_DIAGNOSTIC"])
os.makedirs(DEST, exist_ok=True)
for name, entry in sorted(config["driver"].items()):
    status, body, error = None, None, None
    for attempt in (1, 2, 3):
        try:
            status, body = fetch(config["bucket"], entry["object"])
            error = None
        except (OSError, http.client.HTTPException, RuntimeError, ValueError, KeyError) as caught:
            status, error = None, "%s: %s" % (type(caught).__name__, caught)
        if status == 200:
            break
        print("bootstrap: %s attempt %d: %s" % (name, attempt, error or "HTTP %s" % status), flush=True)
        time.sleep(10 * attempt)
    if status != 200:
        print("bootstrap: %s not downloaded: %s" % (name, error or "HTTP %s" % status), flush=True)
        sys.exit(4)
    if hashlib.sha256(body).hexdigest() != entry["sha256"]:
        print("bootstrap: %s has sha256 %s, not %s" % (name, hashlib.sha256(body).hexdigest(), entry["sha256"]), flush=True)
        sys.exit(5)
    with open(os.path.join(DEST, name), "wb") as out:
        out.write(body)
    print("bootstrap: %s: sha256 %s" % (name, entry["sha256"]), flush=True)
os.execv(sys.executable, [sys.executable, "-I", os.path.join(DEST, "capture_diagnostics.py"), "pod"])
"""


def pod_main(environ: Mapping[str, str], *, transport=None, directory: str = DRIVER_DIR, work: str = WORK) -> int:
    """The capture pod: the module docstring's steps and exit codes."""
    import check_run
    import podreport

    transport = transport or podreport.HttpTransport()
    try:
        reporter = podreport.Reporter.from_environ(environ, transport=transport)
    except podreport.Refused as refusal:
        print(f"[capture] refused: {refusal}", flush=True)
        return EXIT_REFUSED
    try:
        reporter.start()
    except (podreport.WriteFailed, podreport.Refused, OSError) as error:
        print(f"[capture] start.json was not written: {error}", flush=True)
        return EXIT_FAILED
    died: list[str] = []
    beater = reporter.beater(on_exit=lambda reason: died.append(reason) if reason else None)
    beater.start()
    code, setup_error = EXIT_OK, None
    try:
        config = parse_config(environ.get(CONFIG_ENV))
        try:
            runner = check_run.load_runner(directory)
        except Exception as error:  # noqa: BLE001 - any failure of the import is the setup's, named in end.json
            raise Refused(f"runner.py does not import: {type(error).__name__}: {error}") from None
        capture = Capture(config, host=check_run.PodHost(runner), bucket=check_run.GcsBucket(runner, reporter.client),
                          reporter=reporter, work=work, clock=podreport.utc_now)
        code = capture.run()
    except Refused as refusal:
        code, setup_error = EXIT_REFUSED, podreport.setup_error_of("config", str(refusal))
    finally:
        beater.stop()
    if died and code == EXIT_OK:
        code, setup_error = EXIT_BEAT, podreport.setup_error_of("beat", str(died[0]))
    try:
        reporter.end(code, setup_error)
    except (podreport.WriteFailed, podreport.Refused, OSError) as error:
        print(f"[capture] end.json was not written: {error}", flush=True)
    return code


# --- the host: the Jobs -----------------------------------------------------------------------------------------------


def driver_object(sha256: str, name: str) -> str:
    import check_run

    return check_run.driver_object(sha256, name)


def staged_files(preset: str) -> dict:
    """The files a capture pod downloads: this directory's ``capture_diagnostics.py``, ``check_run.py``,
    ``podreport.py`` and the preset's ``.v`` file, and BET-1402's ``runner.py`` and ``setup_gate.py`` at
    ``bet1402.COMMIT`` (``git show``)."""
    import bet1402

    spec = diagnostic_spec(preset)
    files = {}
    for name in (*CODE_FILES, spec.source):
        try:
            files[name] = (Path(HERE) / name).read_bytes()
        except OSError as error:
            raise Refused(f"{name} cannot be read: {error}") from None
    submit = bet1402.load("submit")
    for name in BET1402_FILES:
        try:
            files[name] = submit.read_at_commit(bet1402.COMMIT, f"scripts/metarocq_measurement/{name}")
        except submit.Failed as error:
            raise Refused(str(error)) from None
    return files


def _pin(name: str, data: bytes) -> dict:
    sha = hashlib.sha256(data).hexdigest()
    return {"object": driver_object(sha, name), "sha256": sha}


def config_doc(preset: str, *, build: Mapping, plugin: Mapping, staged: Mapping[str, bytes]) -> dict:
    """``BET2428_DIAGNOSTIC``: the preset, H1's image digest and child environment (``submit.HOSTS["H1"]``), F's
    build, the plugin's build, the preset's source and the five driver files."""
    import bet1402
    import h1

    spec = diagnostic_spec(preset)
    doc = {
        "format": FORMAT, "bucket": BUCKET, "preset": spec.preset, "image_digest": h1.IMAGE_DIGEST,
        "child_env": dict(bet1402.load("submit").HOSTS["H1"]["child_env"]),
        "build": _pinned(dict(build), "the build"), "plugin": _pinned(dict(plugin), "the plugin"),
        "source": _pin(spec.source, staged[spec.source]),
        "driver": {name: _pin(name, staged[name]) for name in DRIVER_FILES},
    }
    parse_config(json.dumps(doc))
    return doc


def container_command() -> list:
    """BET-1402's strict cgroup prelude with the diagnostic bootstrap."""
    import bet1402
    import host_ops

    submit = bet1402.load("submit")
    try:
        prelude = submit.read_at_commit(bet1402.COMMIT, submit.PRELUDE_PATH).decode("utf-8")
    except submit.Failed as error:
        raise Refused(str(error)) from None
    return host_ops.container_command(prelude, BOOTSTRAP)


def render(config: dict, *, name: str, session: str, command: list) -> dict:
    """The capture Job of ``config`` before its intent stamp: ``render_job.render``'s shape (BET-1402's check Job)
    with the diagnostic labels, its 60 s cap plus 1,800 s as the deadline, the cap's memory plus the runner's margin,
    no retry (``backoffLimit`` 0: a capture that fails is read, not run again)."""
    import bet1402
    import h1
    import ledger

    manifests, submit, grade_stage = bet1402.load("manifests"), bet1402.load("submit"), bet1402.load("grade_stage")
    spec = diagnostic_spec(config["preset"])
    labels = {ledger.ISSUE_LABEL: ledger.ISSUE, ledger.KIND_LABEL: KIND, SESSION_LABEL: session, PLANTED_LABEL: PLANTED}
    resources = {"cpu": submit.CPU, "memory": str(spec.memory_bytes + manifests.RUNNER_MARGIN_BYTES),
                 "ephemeral-storage": submit.EPHEMERAL["tree"]}
    pod = {
        "restartPolicy": "Never",
        "serviceAccountName": grade_stage.GRADE_JOBS,
        "automountServiceAccountToken": False,
        "enableServiceLinks": False,
        "hostUsers": False,
        "activeDeadlineSeconds": DEADLINE_SECONDS,
        "securityContext": {"appArmorProfile": {"type": "Unconfined"}, "seccompProfile": {"type": "Unconfined"}},
        "nodeSelector": {"cloud.google.com/compute-class": "grade"},
        "tolerations": [{"key": "grade", "operator": "Equal", "value": "true", "effect": "NoSchedule"}],
        "containers": [{
            "name": CONTAINER,
            "image": h1.image(),
            "command": list(command),
            "env": [{"name": CONFIG_ENV, "value": json.dumps(config, sort_keys=True)},
                    {"name": "NODE_NAME", "valueFrom": {"fieldRef": {"fieldPath": "spec.nodeName"}}}],
            "resources": {"requests": dict(resources), "limits": dict(resources)},
            "securityContext": {"privileged": False, "allowPrivilegeEscalation": False, "procMount": "Unmasked",
                                "runAsUser": 0, "runAsGroup": 0, "capabilities": {"add": []}},
        }],
    }
    return {
        "apiVersion": "batch/v1",
        "kind": "Job",
        "metadata": {"name": name, "namespace": NAMESPACE, "labels": {manifests.QUEUE_LABEL: manifests.QUEUE, **labels},
                     "annotations": {SESSION_TITLE_ANNOTATION: SESSION_TITLE}},
        "spec": {
            "suspend": True, "backoffLimit": 0, "completions": 1, "parallelism": 1,
            "activeDeadlineSeconds": DEADLINE_SECONDS, "ttlSecondsAfterFinished": manifests.TTL_SECONDS,
            "podReplacementPolicy": "Failed",
            "podFailurePolicy": {"rules": [{"action": "Ignore", "onPodConditions": [{"type": "DisruptionTarget", "status": "True"}]}]},
            "template": {
                "metadata": {
                    "labels": {**labels, CPU_QOS_LABEL: CPU_QOS},
                    "annotations": {"cluster-autoscaler.kubernetes.io/safe-to-evict": "false",
                                    f"node.gke.io/enable-writable-cgroups.{CONTAINER}": "true",
                                    SESSION_TITLE_ANNOTATION: SESSION_TITLE},
                },
                "spec": pod,
            },
        },
    }


def resolved_tarball(bucket, tarball: str, marker: str) -> str:
    """Resolve a build or plugin output once, before the capture pins its tarball."""
    import host_ops

    prefix, slash, name = tarball.rpartition("/")
    expected = "metarocq.tar.gz" if marker == "build.json" else "diagnostic-plugin.tar.gz"
    if not slash or name != expected or tarball.startswith("gs://"):
        raise Refused(f"tarball {tarball!r} is not an object .../{expected} of gs://{BUCKET}")
    folder = host_ops.resolve_output(bucket, prefix, marker)
    if folder is None:
        raise Refused(f"{host_ops.gs(prefix)}/{marker} is absent: that build is not done")
    return folder + "/" + name


def plugin_output(commit: str) -> str:
    """The plugin build's folder, without its final slash: ``results/BET-2428/bench/build-outputs/<commit>
    -diagnostic-plugin``."""
    import host_ops

    return host_ops.build_output(commit, False) + PLUGIN_OUTPUT_SUFFIX


def plugin_build_script() -> str:
    """The plugin build's container script: build.sh's GCS client block, ``reports.sh``, then
    ``DiagnosticPlugin/build_job.sh``."""
    import host_ops

    try:
        build = (host_ops.BUILD_DIR / "build.sh").read_text(encoding="utf-8")
        reports = (host_ops.BUILD_DIR / "reports.sh").read_text(encoding="utf-8")
        job = (Path(HERE) / PLUGIN_DIR / "build_job.sh").read_text(encoding="utf-8")
    except (OSError, UnicodeDecodeError) as error:
        raise Refused(f"a script of the plugin build cannot be read: {error}") from None
    return host_ops.gcs_block(build) + "\n" + reports + "\n" + job


def plugin_build_manifest(commit: str, *, source_sha256: str, podreport_sha256: str, session: str) -> dict:
    """The plugin's build Job in ``builds-bet``, before its intent stamp: the shape of ``render_build``'s Jobs
    (BET-1402's ``H1-F.yaml``) with its own kind, ``generateName`` ``bet2428-bench-diagnostic-build-<12 hex>-``, 2
    CPUs and 8 GiB (it compiles one plugin, no MetaRocq), and a deadline of 1,800 s."""
    import h1
    import ledger

    import host_ops
    labels = {ledger.ISSUE_LABEL: ledger.ISSUE, ledger.KIND_LABEL: PLUGIN_KIND, SESSION_LABEL: session}
    title = {SESSION_TITLE_ANNOTATION: SESSION_TITLE}
    resources = {"cpu": "2", "memory": "8Gi", "ephemeral-storage": "16Gi"}
    env = [
        {"name": "BASH_ENV", "value": ""},
        {"name": "COMMIT", "value": commit},
        {"name": "IMAGE_DIGEST", "value": h1.IMAGE_DIGEST},
        {"name": "SOURCE", "value": host_ops.gs(host_ops.source_tarball(commit))},
        {"name": "SOURCE_SHA256", "value": source_sha256},
        {"name": "DEST", "value": host_ops.gs(plugin_output(commit))},
        {"name": "NODE_NAME", "valueFrom": {"fieldRef": {"fieldPath": "spec.nodeName"}}},
        {"name": "PODREPORT", "value": host_ops.gs(host_ops.podreport_object(podreport_sha256))},
        {"name": "PODREPORT_SHA256", "value": podreport_sha256},
        *host_ops.helper_env("publication.py", "PUBLICATION"),
    ]
    container = {
        "name": "build", "image": h1.image(), "command": ["/bin/bash", "-c"], "args": [plugin_build_script()],
        "env": env, "resources": {"requests": dict(resources), "limits": dict(resources)},
        "volumeMounts": [{"name": "scratch", "mountPath": "/scratch"}],
    }
    return {
        "apiVersion": "batch/v1",
        "kind": "Job",
        "metadata": {"generateName": f"{NAME_PREFIX}build-{commit[:12]}-", "namespace": host_ops.BUILD_NAMESPACE,
                     "labels": labels, "annotations": title},
        "spec": {
            "backoffLimit": 1,
            "podReplacementPolicy": "Failed",
            "ttlSecondsAfterFinished": host_ops.TTL_SECONDS,
            "activeDeadlineSeconds": PLUGIN_DEADLINE_SECONDS,
            "podFailurePolicy": {"rules": [{"action": "Count", "onPodConditions": [{"type": "DisruptionTarget"}]}]},
            "template": {
                "metadata": {"labels": {**labels, CPU_QOS_LABEL: CPU_QOS},
                             "annotations": {**title, "size.theorem.dev/source": "placeholder"}},
                "spec": {
                    "restartPolicy": "Never", "automountServiceAccountToken": False,
                    "activeDeadlineSeconds": PLUGIN_DEADLINE_SECONDS, "terminationGracePeriodSeconds": 25,
                    "nodeSelector": {"cloud.google.com/compute-class": "spot"}, "containers": [container],
                    "volumes": [{"name": "scratch", "emptyDir": {"sizeLimit": "12Gi"}}],
                },
            },
        },
    }


def _parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(prog="capture_diagnostics.py", description=__doc__.split("\n\n")[0], allow_abbrev=False)
    commands = parser.add_subparsers(dest="command", required=True)
    capture = commands.add_parser("render", allow_abbrev=False, help="the capture Job of a preset (grade)")
    capture.add_argument("--preset", required=True, help=f"one of {', '.join(PRESETS)}")
    capture.add_argument("--build-tarball", required=True, help="F's build: its metarocq.tar.gz, an object of the bucket")
    capture.add_argument("--build-sha256", required=True)
    capture.add_argument("--plugin-tarball", required=True, help="the plugin build's diagnostic-plugin.tar.gz")
    capture.add_argument("--plugin-sha256", required=True)
    plugin = commands.add_parser("render-plugin", allow_abbrev=False, help="the plugin's build Job (builds-bet)")
    plugin.add_argument("--commit", required=True, help="the commit of bet-2428/probe whose bench/DiagnosticPlugin it builds")
    for sub in (capture, plugin):
        sub.add_argument("--session", required=True, help="the omp session id that makes the Job (the label's value)")
        sub.add_argument("--stage", action="store_true", help="write the Job's inputs first, create-only")
        sub.add_argument("--out", type=Path, required=True, help="the manifest to write, JSON (never over a file)")
    commands.add_parser("pod", help="run in the capture Job's pod")
    return parser


def main(argv: list[str] | None = None, *, bucket=None, new_intent: Callable[[], str] | None = None, out=None) -> int:
    args = _parser().parse_args(argv)
    if args.command == "pod":
        return pod_main(os.environ)
    import bet1402
    import h1
    import ledger
    import podreport

    out = out or sys.stdout
    new_intent = new_intent or ledger.new_intent_id

    def say(line: str) -> None:
        print(line, file=out, flush=True)

    import host_ops
    import publication
    try:
        if not _SESSION.fullmatch(args.session):
            raise Refused(f"--session {args.session!r} is not an omp session id")
        intent = new_intent()
        if args.command == "render":
            staged = staged_files(args.preset)
            bucket = bucket or ledger.GcloudBucket()
            build = resolved_tarball(bucket, args.build_tarball, "build.json")
            plugin = resolved_tarball(bucket, args.plugin_tarball, "plugin.json")
            config = config_doc(args.preset, build={"object": build, "sha256": args.build_sha256},
                                plugin={"object": plugin, "sha256": args.plugin_sha256}, staged=staged)
            manifest = render(config, name=f"{NAME_PREFIX}{intent}", session=args.session, command=container_command())
            deadline, namespace = DEADLINE_SECONDS, NAMESPACE
            objects = [(entry["object"], staged[name]) for name, entry in config["driver"].items()]
            objects.append((config["source"]["object"], staged[diagnostic_spec(args.preset).source]))
        else:
            if not _COMMIT.fullmatch(args.commit):
                raise Refused(f"--commit {args.commit!r} is not 40 hex")
            source = host_ops.git_archive(args.commit)
            podreport_bytes = (Path(HERE) / "podreport.py").read_bytes()
            podreport_sha = hashlib.sha256(podreport_bytes).hexdigest()
            manifest = plugin_build_manifest(args.commit, source_sha256=hashlib.sha256(source).hexdigest(),
                                             podreport_sha256=podreport_sha, session=args.session)
            deadline, namespace = PLUGIN_DEADLINE_SECONDS, host_ops.BUILD_NAMESPACE
            objects = [(host_ops.source_tarball(args.commit), source),
                       (host_ops.podreport_object(podreport_sha), podreport_bytes),
                       host_ops.helper_input("publication.py")]
        manifest = ledger.stamp_intent(manifest, intent, ledger.PRE_DRIVERS)
        ledger.check_manifest(manifest, namespace, deadline)
        data = podreport.dumps(manifest)
        if args.stage:
            host_ops.stage(bucket or ledger.GcloudBucket(), objects, say)
        host_ops.write_out(args.out, data)
    except (Refused, host_ops.Refused, publication.Refused, ledger.Refused, bet1402.Refused, h1.Refused) as refusal:
        say(f"refused: {refusal}")
        return 1
    out_path = args.out.resolve()
    kind = KIND if args.command == "render" else PLUGIN_KIND
    say(f"{kind} Job, intent {intent}, namespace {namespace}, activeDeadlineSeconds {deadline}")
    say("inputs: " + "; ".join(f"{host_ops.gs(name)} sha256 {hashlib.sha256(body).hexdigest()}" for name, body in objects)
        + ("" if args.stage else " (not staged here: --stage writes them, create-only)"))
    say(f"wrote {out_path} ({len(data)} bytes): sha256 {hashlib.sha256(data).hexdigest()}")
    say(f"submit: python3 {Path(ledger.__file__).resolve()} create --manifest {out_path} --namespace {namespace} "
        f"--deadline-seconds {deadline}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
