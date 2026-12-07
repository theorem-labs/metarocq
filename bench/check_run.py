#!/usr/bin/env python3
"""The pod side of BET-2428's check Jobs (plan.md v20, T3, 5.2, 5.3): the runs of one Job, in turn, each one ``rocq``
process with its own inputs, caps, run directory and record.

The Job's container runs the strict cgroup prelude, then ``render_job.BOOTSTRAP``, which downloads the four staged
driver files of ``BET2428_CONFIG`` (this file, ``podreport.py``, and BET-1402's ``runner.py`` and ``setup_gate.py`` at
grading-tools ``e68f6769c57e``) into :data:`DRIVER_DIR` and runs this file with ``python3 -I``. Standard library only,
for the ``python3`` (3.12) of H1's image.

The inputs of the pod:

- ``BET2428_CONFIG`` (:data:`CONFIG_ENV`, :func:`parse_config`): the Job's runs and inputs, written by
  ``render_job.py``, each run with its sample index (config format 2; format 1 has none and means sample 1). A config
  of another form ends the pod before any run (exit 2, ``end.json`` naming it).
- ``BET2428_PLANTED`` (:data:`PLANTED_ENV`): the pod template's label ``theorem.dev/planted`` through the downward
  API, empty without it; ``BET2428_PROBE`` (:data:`PROBE_ENV`): ``1`` for a probe build, which the ``rocq`` child
  inherits; ``NODE_NAME``: ``spec.nodeName``; and ``podreport``'s inputs (``BET2428_REPORTS``, ``BET2428_INTENT``,
  ``BET2428_JOB_NAME``, ``HOSTNAME``).

Each run (:meth:`CheckJob.run_one`) takes the steps of 5.3 in order:

1. Earlier pods (:func:`earlier_state`): a pod of the run directory with ``done.json`` whose ``record.json`` of this
   run id shows that ``rocq`` ran ends the run here (nothing run, nothing written); one whose record holds
   ``input_refused`` or ``setup_failed`` does not; one whose record is absent, does not read or is another run id's
   refuses the run (``earlier pod unreadable``, exit 4).
2. The inputs (:func:`check_inputs`, 5.2's table): a refusal writes ``record.json`` with ``input_refused`` and
   ``done.json``; ``rocq`` never starts.
3. The leaf cgroup (BET-1402's ``runner._make_leaf``) with ``memory.max`` at the run's memory cap and
   ``memory.swap.max`` 0, both read back; 4. the child (``runner.Child``) with its stack at 16 GiB, read back. A
   failure of either writes ``record.json`` with ``setup_failed`` and ``done.json``.
5. ``rocq`` runs (:func:`make_invocation`), under the time cap (``runner.Child.run``: ``cgroup.kill`` on the leaf);
   6. the sampler (:class:`Sampler`) reads ``/proc/<pid>/status`` of each process of the leaf and its
   ``memory.current`` every 30 s into ``samples.jsonl``, a failed read leaving a line with the gap and its time, and
   uploads the lines since its last upload every 15 minutes as ``samples-<n>.jsonl``.
7. The uploads, each object create-only, ``done.json`` last; an upload that fails 3 times prints the record to the
   pod's log and leaves no ``done.json`` (exit 3, the Job's retry runs the run again).

The run directory of a run is ``gs://theorem-build-io/results/BET-2428/bench/run-dirs/<run id>/<pod>/``
(:data:`RUN_DIRS`, :func:`run_id`). Each independent sample of a run has its own run id, and so its own directory:
sample 1's has no suffix (every run before the sample index), sample 2 and above end in ``-sample<N>``; a retry keeps
its sample's run id. The pod's time reports go through ``podreport``: ``start.json`` before the first
run (a pod that cannot write it stops), a ``Beater`` beside the runs, and ``end.json`` after the last. A failed beat
write stops nothing (the architect's ruling, dispatch://BET-2428/comment/066ad4eb-dcb3-461d-b4fa-8612b74584f6); a
beat thread that ends while the pod works stops the rocq child (``cgroup.kill`` on the leaf), leaves that run without
``done.json``, runs no further run, and writes ``end.json`` with ``setup_error`` ``{"step": "beat"}`` (exit 6).

Exit codes: 0 every run recorded; 1 ``start.json`` not written, or a run that failed without its records; 2 an input
of the pod refused before any run; 3 an upload failed; 4 an earlier pod unreadable; 6 the beat thread ended. With
several, the first of 6, 3, 1, 4.
"""

from __future__ import annotations

import hashlib
import http.client
import importlib.util
import json
import math
import os
import re
import shutil
import subprocess
import sys
import threading
import time
import traceback
import urllib.parse
from collections.abc import Callable, Mapping
from typing import NamedTuple

HERE = os.path.dirname(os.path.abspath(__file__))
if HERE not in sys.path:  # ``python3 -I`` puts no script directory on sys.path; podreport.py is staged beside this file
    sys.path.insert(0, HERE)

import podreport  # noqa: E402

#: The format of ``f_rows.json`` (``make_f_rows.make``, :func:`read_f_rows`) and of ``done.json``: unchanged by the
#: sample index (plan.md v23, note 1), since a run id already names its sample.
FORMAT = 1
#: The format of ``BET2428_CONFIG`` (:func:`parse_config`): 2 gives each run its ``sample``; format 1 (every Job before
#: the sample index) gives none, and :func:`parse_config` reads its runs as sample 1.
CONFIG_FORMAT = 2
BUCKET = podreport.BUCKET
CONFIG_ENV = "BET2428_CONFIG"
PLANTED_ENV = "BET2428_PLANTED"
PLANTED_LABEL = "theorem.dev/planted"
#: A planted failure (plan Section 9, 5.12 D10 and D11, 5.2's cap row): ``deadline``, a Job deadline below its runs'
#: time; ``cap``, a test time cap of 1 to 19,779 s; ``no-end``, a pod that writes no ``end.json``.
PLANTED_MODES = ("deadline", "cap", "no-end")
PROBE_ENV = "BET2428_PROBE"
NODE_ENV = "NODE_NAME"
#: H1's image (``bench/h1.py``'s ``IMAGE_DIGEST``; this file is staged alone, so ``test_check_run`` holds the two
#: equal), the sha256 of ``answers/r188/objects.json`` of BET-1402 at ``e68f6769c57e`` and of the r188 tree it names
#: (5.2's table).
H1_IMAGE_DIGEST = "sha256:e2c2afa52c0930f4c9ca148ebc41d5d8ec25b7929788baadaf62fae2b551bbad"
OBJECTS_SHA256 = "a0954407d920dc3c18f8bf03ee8a568d8ebec12311c6fcda6b995be6d3a63c10"
TREE_SHA256 = "c8d5adb501885fda72f008559896ce4ef51bc909c88340aa546115d5a6472a73"
OBJECT, DECLARATION = "object", "declaration"
KINDS = (OBJECT, DECLARATION)
NONE, PERF = "none", "perf"
PROFILES = (NONE, PERF)
#: The time caps of 5.2: an object's (spec v4), a declaration run's (T4).
TIME_CAP_SECONDS = 19_780
DECLARATION_CAP_SECONDS = 7_200
RUN_DIRS = podreport.ISSUE_ROOT + "bench/run-dirs/"
#: Where ``render_job.py --stage`` writes each staged file, by its sha256: ``<DRIVER_PREFIX><sha256>/<name>``.
DRIVER_PREFIX = "in/bet/bet2428/driver/"
CODE_FILES = ("check_run.py", "podreport.py")
BET1402_FILES = ("runner.py", "setup_gate.py")
DRIVER_FILES = CODE_FILES + BET1402_FILES
#: The bootstrap's directory of the driver files, and its answer for each of ``BET1402_FILES`` (``fetched.json``:
#: ``{name: {"status": <HTTP status>} or {"error": <text>}}``).
DRIVER_DIR = "/tmp/bet2428-driver"
FETCHED = "fetched.json"
WORK = "/tmp/bet2428-check"
RECORD, DONE, OUTPUT, SAMPLES, POD_LOG = "record.json", "done.json", "output.txt", "samples.jsonl", "pod.log"
PERF_DATA, PERF_REPORT = "perf.data", "perf-report.txt"
#: The probe lines of the probe build (``bench/PROBE.md``): ``BET2428-PROBE {json}``; a ``decl-start`` line names each
#: declaration that ``check_wf_decls`` checks (``name``).
PROBE_PREFIX = "BET2428-PROBE "
PROBE_DECL_START = "decl-start"
PERF_PROBE = ("perf", "stat", "-e", "cpu-clock", "true")
PERF_RECORD = ("perf", "record", "-F", "99", "-g", "--")
PERF_PROBE_SECONDS = 60
PERF_REPORT_SECONDS = 900
SAMPLE_SECONDS = 30
#: Samples between two uploads of ``samples-<n>.jsonl``: 15 minutes.
SAMPLES_PER_PART = 900 // SAMPLE_SECONDS
UPLOAD_TRIES = 3
UPLOAD_BACKOFF_SECONDS = (5, 15)
BUCKET_SECONDS = 120
METADATA_SECONDS = 5
_MACHINE_TYPE_PATH = "/computeMetadata/v1/instance/machine-type"
NOT_SERVED = "not served"
EXIT_OK, EXIT_FAILED, EXIT_REFUSED, EXIT_UPLOAD, EXIT_EARLIER, EXIT_BEAT = 0, 1, 2, 3, 4, 6
_EXIT_ORDER = (EXIT_BEAT, EXIT_UPLOAD, EXIT_FAILED, EXIT_EARLIER)
_SHA256 = re.compile(r"[0-9a-f]{64}")
_COMMIT = re.compile(r"[0-9a-f]{40}")
_OBJECT_NAME = re.compile(r"[A-Za-z0-9][A-Za-z0-9._/-]*")
#: A run directory's name is at most this many bytes (``_SEGMENT``).
SEGMENT_BYTES = 200
#: A run id that can name a run directory (a config whose run carries another stops the pod: no directory can hold
#: its refusal).
_SEGMENT = re.compile(rf"[A-Za-z0-9][A-Za-z0-9._-]{{0,{SEGMENT_BYTES - 1}}}")
#: The suffix of the run id of sample 2 and above: ``-sample<N>``, N without a leading zero (sample 1, every run
#: before the sample index, has none).
SAMPLE_SUFFIX = "-sample"
#: The form :func:`run_id` gives: six identity fields, then the suffix of a sample of 2 or more.
_RUN_ID = re.compile(r"([0-9a-f]{12})-([A-Za-z0-9_]+)-(object|declaration)-([0-9a-f]{12}|none)-(none|perf)-cap([1-9][0-9]*)"
                     rf"(?:{re.escape(SAMPLE_SUFFIX)}([A-Za-z0-9._-]*))?")
_SAMPLE_DIGITS = re.compile(r"[1-9][0-9]*")
_MACHINE = re.compile(r"[a-z0-9][a-z0-9-]*")
CONFIG_KEYS = frozenset(("format", "bucket", "image_digest", "child_env", "build", "tree", "objects", "f_rows", "driver", "runs"))
#: The keys of a run of config format 1, and of format 2 (:data:`CONFIG_FORMAT`), which adds ``sample``.
RUN_KEYS_V1 = frozenset(("run_id", "object", "object_entry", "kind", "profile", "declaration", "probe_run", "caps"))
RUN_KEYS = RUN_KEYS_V1 | {"sample"}
RUN_KEYS_BY_CONFIG_FORMAT = {1: RUN_KEYS_V1, CONFIG_FORMAT: RUN_KEYS}
_BUILD_KEYS = frozenset(("object", "sha256", "build_json_object", "build_json_sha256", "commit"))
_PINNED_KEYS = frozenset(("object", "sha256"))
F_ROW_KEYS = frozenset(
    (
        "object",
        "run_id",
        "job",
        "pod",
        "verdict",
        "wall_seconds",
        "cpu_seconds",
        "memory_peak_bytes",
        "caps",
        "exit_status",
        "timer_fired",
        "node",
        "instance_type",
        "check_file_sha256",
        "object_entry",
        "record_sha256",
    )
)
F_ROWS_SOURCE_KEYS = frozenset(
    ("answer", "checker", "host", "commit", "build_tarball_sha256", "tree_sha256", "objects_json_sha256", "driver_commit", "runs", "jobs")
)
#: ``record.json``'s format 1 (every T2, T3 and T4 run until 2026-12-06), format 2, which adds ``node_cpu`` (the
#: architect's ruling, dispatch://BET-2428/comment/d14334bd-abf8-4840-8592-59717c600ec8), and format 3, which adds
#: ``sample`` (plan.md v23, "Independent samples and historical records"). The runner writes format 3;
#: :func:`read_record` reads the three, formats 1 and 2 as sample 1, and no other.
RECORD_FORMAT = 3
RECORD_KEYS_V1 = frozenset(
    (
        "format",
        "run_id",
        "pod",
        "job",
        "intent",
        "object",
        "kind",
        "declaration",
        "declaration_probe_run",
        "profile",
        "perf",
        "probe",
        "planted",
        "build_commit",
        "build_sha256",
        "tree_sha256",
        "objects_sha256",
        "f_rows_sha256",
        "image_digest",
        "driver",
        "caps",
        "node",
        "instance_type",
        "check_file_sha256",
        "argv",
        "executable",
        "input_refused",
        "setup_failed",
        "exit_status",
        "time_cap",
        "oom_killed",
        "wall_seconds",
        "cpu_seconds",
        "memory_peak_bytes",
        "facts",
        "started_at",
        "ended_at",
    )
)
RECORD_KEYS_V2 = RECORD_KEYS_V1 | {"node_cpu"}
RECORD_KEYS = RECORD_KEYS_V2 | {"sample"}
RECORD_KEYS_BY_FORMAT = {1: RECORD_KEYS_V1, 2: RECORD_KEYS_V2, RECORD_FORMAT: RECORD_KEYS}
#: ``node_cpu``: the node's CPU model (the first ``model name`` of ``/proc/cpuinfo``), ``os.cpu_count()`` (the node's,
#: as BET-1402's W5 probe measured: a container sees every CPU of its node) and ``MemTotal`` of ``/proc/meminfo`` in
#: kB, each null where it did not read, with the reason under ``errors``.
NODE_CPU_FIELDS = ("model", "cpus", "mem_total_kb")
NODE_CPU_KEYS = frozenset((*NODE_CPU_FIELDS, "errors"))
CPUINFO, MEMINFO = "/proc/cpuinfo", "/proc/meminfo"
_MODEL_NAME = re.compile(r"model name\s*:(.*)")
_MEM_TOTAL = re.compile(r"MemTotal:\s*([0-9]+) kB")


class ConfigRefused(ValueError):
    """An input of the pod is absent or of another form: no run starts; the message names it."""


class BucketError(Exception):
    """A bucket call that failed; the message says which and why."""


def _now() -> str:
    return podreport.utc_now()


def _whole(value: object) -> bool:
    return isinstance(value, int) and not isinstance(value, bool)


def _matches(pattern: re.Pattern, value: object) -> bool:
    return isinstance(value, str) and pattern.fullmatch(value) is not None


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def driver_object(sha256: str, name: str) -> str:
    """The staged object of a driver file or an input file: ``<DRIVER_PREFIX><sha256>/<name>``."""
    return f"{DRIVER_PREFIX}{sha256}/{name}"


# --- the run id and the pure rules of 5.2 ------------------------------------------------------------------------


class RunIdentity(NamedTuple):
    """A run id read by :func:`read_run_id`: the six fields of T3's run id, then the sample index (1 for a run id with
    no ``-sample<N>`` suffix)."""

    commit12: str
    object: str
    kind: str
    declaration12: str
    profile: str
    cap: int
    sample: int


def sample_problem(value: object) -> str | None:
    """Why ``value`` is not a sample index, or None: a sample is a whole number of 1 or more, never a bool, null,
    text, fraction, NaN or infinity. :func:`run_id`, ``render_job.make_runs``, :func:`parse_config`,
    :func:`record_doc` and :func:`read_record` all ask it."""
    if _whole(value) and value >= 1:
        return None
    return f"sample {value!r} is not a whole number of 1 or more"


def read_run_id(text: object) -> RunIdentity:
    """The identity of a run id of :func:`run_id`'s form; ``ValueError`` names the cause: not a run directory's name
    (another character, or more than :data:`SEGMENT_BYTES` bytes), not of the form, a suffix that is not
    ``-sample<N>`` of a whole number without leading zeros, or ``-sample1``, which is not sample 1's spelling (sample 1
    has no suffix)."""
    if not isinstance(text, str):
        raise ValueError(f"run id {text!r} is not text")
    if not _matches(_SEGMENT, text):
        raise ValueError(f"run id {text!r} ({len(text.encode('utf-8'))} bytes) is not a run directory's name of at most "
                         f"{SEGMENT_BYTES} bytes")
    match = _RUN_ID.fullmatch(text)
    if match is None:
        raise ValueError(f"run id {text!r} is not of run_id's form")
    suffix = match.group(7)
    if suffix is None:
        sample = 1
    elif not _SAMPLE_DIGITS.fullmatch(suffix):
        raise ValueError(f"run id {text!r}: its suffix {SAMPLE_SUFFIX}{suffix} is not {SAMPLE_SUFFIX}<N> of a whole "
                         "number N without leading zeros")
    elif suffix == "1":
        raise ValueError(f"run id {text!r}: sample 1's run id has no suffix, never {SAMPLE_SUFFIX}1")
    else:
        sample = int(suffix)
    return RunIdentity(*match.groups()[:5], int(match.group(6)), sample)


def parse_run_id(text: object) -> RunIdentity | None:
    """:func:`read_run_id`'s identity, or None for a run id of another form."""
    try:
        return read_run_id(text)
    except ValueError:
        return None


def run_id(commit: str, object_name: str, kind: str, declaration: str | None, profile: str, time_cap: int, *,
           sample: int) -> str:
    """T3's run id: ``<first 12 hex of the build commit>-<object>-<kind>-<first 12 hex of the declaration's sha256, or
    none>-<profile>-cap<time cap seconds>``, then ``-sample<N>`` for sample 2 and above. Sample 1 has no suffix: its
    run id, and so its run directory, is the one every run had before the sample index. ``ValueError`` for a sample
    of :func:`sample_problem` and for a run id that :func:`read_run_id` refuses (above all one of more than
    :data:`SEGMENT_BYTES` bytes)."""
    problem = sample_problem(sample)
    if problem is not None:
        raise ValueError(problem)
    decl = "none" if declaration is None else sha256_bytes(declaration.encode("utf-8"))[:12]
    text = f"{commit[:12]}-{object_name}-{kind}-{decl}-{profile}-cap{time_cap}"
    if sample != 1:
        text += f"{SAMPLE_SUFFIX}{sample}"
    read_run_id(text)
    return text


def check_identity(run: object, sample: object) -> RunIdentity:
    """A run id and the sample index given beside it (a config's run, a record), which must agree: ``ValueError``
    names the sample (:func:`sample_problem`), the run id (:func:`read_run_id`), or their disagreement."""
    problem = sample_problem(sample)
    if problem is not None:
        raise ValueError(problem)
    identity = read_run_id(run)
    if identity.sample != sample:
        raise ValueError(f"sample {sample} disagrees with run id {run!r}, whose sample is {identity.sample}")
    return identity


def run_dir(run: str) -> str:
    """The run directory of a run id, with its final slash."""
    return f"{RUN_DIRS}{run}/"


def standard_cap(kind: str) -> int:
    """The time cap of a run of ``kind`` that plants none (5.2)."""
    return DECLARATION_CAP_SECONDS if kind == DECLARATION else TIME_CAP_SECONDS


def caps_refusal(kind: str, caps: object, planted: str | None, f_row: Mapping | None) -> str | None:
    """5.2's rows of the time and memory caps: ``caps``, or None. An object's time cap is 19,780 s, or 1 to 19,779 s
    with the planted mode ``cap``; a declaration run's is 7,200 s; the memory cap is F's row's for the object."""
    if not isinstance(caps, dict) or set(caps) != {"time_seconds", "memory_bytes"}:
        return "caps"
    seconds, memory = caps["time_seconds"], caps["memory_bytes"]
    if not _whole(seconds) or not _whole(memory):
        return "caps"
    if kind == DECLARATION:
        timed = seconds == DECLARATION_CAP_SECONDS
    else:
        timed = seconds == TIME_CAP_SECONDS or (planted == "cap" and 1 <= seconds < TIME_CAP_SECONDS)
    if not timed or f_row is None or memory != f_row["caps"]["memory_bytes"]:
        return "caps"
    return None


def declaration_refusal(
    kind: str, declaration: object, probe_run: object, qualid: re.Pattern, *, commit: str, object_name: str
) -> str | None:
    """5.2's declaration rows, the part that needs no probe read: ``declaration``, or None. A declaration run names a
    qualified name (two identifiers or more) and the probe run of the same object at the same build that names it (a
    ``kind=object``, ``profile=none`` or ``perf`` run id of :func:`run_id`'s form) of any sample: same build and
    object are required, the same sample is not (plan.md v23: a declaration run of sample 2 or 3 names the
    full-object probe of sample 1); an object run names neither."""
    if kind == OBJECT:
        return None if declaration is None and probe_run is None else "declaration"
    if not _matches(qualid, declaration) or "." not in declaration:
        return "declaration"
    parsed = parse_run_id(probe_run)
    if parsed is None or (parsed.commit12, parsed.object, parsed.kind, parsed.declaration12) != (
            commit[:12], object_name, OBJECT, "none"):
        return "declaration"
    return None


class Fetched(NamedTuple):
    """One input read for the gate: ``refusal`` (5.2's word, or another reason) or None, and what it holds."""

    refusal: str | None
    data: object = None


#: An input not read, since the driver that reads it was refused (the driver row decides first).
NOT_READ = Fetched("not read: the driver is refused")


class JobFacts(NamedTuple):
    """What the pod read once for every run of the Job: the image digest of its config, the driver's refusal (or
    None), ``objects.json`` (``data``: name to entry), ``f_rows.json`` (name to row), the build (``data``: its
    ``build.json`` commit), the tree, the planted mode, and BET-1402's ``runner.QUALID``."""

    image_digest: object
    driver: str | None
    objects: Fetched
    f_rows: Fetched
    build: Fetched
    tree: Fetched
    planted: str | None
    qualid: re.Pattern | None


def check_inputs(run: Mapping, facts: JobFacts, probe: Fetched | None) -> str | None:
    """5.2's gate of one run of a config that :func:`parse_config` read (its ``sample`` agrees with its run id): the
    refusal (``input_refused``), or None. ``probe`` is the probe read of a declaration run (``data``: the declarations
    it names), None for an object run. The order, which decides the refusal reported when several hold: the image; the
    driver (``runner.py`` reads every input below); ``objects.json``; the object; the build; the tree; the kind; the
    profile; the declaration; the caps; the run id (:func:`run_id` of the run's inputs and its sample)."""
    if facts.image_digest != H1_IMAGE_DIGEST:
        return "image"
    if facts.driver is not None:
        return f"driver: {facts.driver}"
    if facts.objects.refusal is not None:
        return f"objects: {facts.objects.refusal}"
    name = run.get("object")
    entries = facts.objects.data
    if not isinstance(name, str) or name not in entries or run.get("object_entry") != entries[name]:
        return "object"
    if facts.build.refusal is not None:
        return f"build: {facts.build.refusal}"
    if facts.tree.refusal is not None:
        return f"tree: {facts.tree.refusal}"
    kind, profile = run.get("kind"), run.get("profile")
    if kind not in KINDS:
        return "kind"
    if profile not in PROFILES:
        return "profile"
    commit = facts.build.data["commit"]
    declaration = run.get("declaration")
    if declaration_refusal(kind, declaration, run.get("probe_run"), facts.qualid, commit=commit, object_name=name):
        return "declaration"
    if kind == DECLARATION and (probe is None or probe.refusal is not None or declaration not in probe.data):
        return "declaration"
    if facts.f_rows.refusal is not None:
        return f"caps: f_rows.json: {facts.f_rows.refusal}"
    caps = run.get("caps")
    if caps_refusal(kind, caps, facts.planted, facts.f_rows.data.get(name)):
        return "caps"
    try:
        wanted = run_id(commit, name, kind, declaration, profile, caps["time_seconds"], sample=run["sample"])
    except ValueError:
        return "run id"
    if run["run_id"] != wanted:
        return "run id"
    return None


# --- the check file and the command (5.2's last paragraph) -------------------------------------------------------


class Invocation(NamedTuple):
    """A run's check file (its name, text and sha256) and the command: ``argv``, perf's wrapper around the Rocq
    command where ``perf`` is true."""

    check_name: str
    check_text: str
    check_file_sha256: str
    argv: list
    perf: bool


def declaration_check_file(require: str, declaration: str) -> str:
    """The check file of a declaration run: ``Require <require>.`` and ``MetaRocq SafeCheck @<declaration>.``."""
    return f"Require {require}.\nMetaRocq SafeCheck @{declaration}.\n"


def make_invocation(
    kind: str, profile: str, object_entry: Mapping, declaration: str | None, *, runner, rocq: str, tree: str
) -> Invocation:
    """The run's check file and command: for ``kind=object`` BET-1402's ``runner.answer_check_file`` of the object's
    entry (F's check file, byte for byte), for ``kind=declaration`` :func:`declaration_check_file`; then
    ``runner.compile_argv`` with the object's ``-Q`` mappings below the extracted tree ``tree`` and BET-64's load
    flags; then, for ``profile=perf`` only, ``perf record -F 99 -g --`` before that whole command. The caller gives
    ``profile=none`` where the pod refused perf: the file and the Rocq command stay the same. ``ValueError`` for a
    kind or profile of another value."""
    if kind == OBJECT:
        text = runner.answer_check_file(object_entry["require"], object_entry["roots"], object_entry["checker_prefix"])
    elif kind == DECLARATION:
        text = declaration_check_file(object_entry["require"], declaration)
    else:
        raise ValueError(f"kind {kind!r} is not object or declaration")
    if profile not in PROFILES:
        raise ValueError(f"profile {profile!r} is not none or perf")
    qmaps = [[os.path.join(tree, directory), logical] for directory, logical in object_entry["qmaps"]]
    argv = runner.compile_argv(rocq, qmaps, runner.CHECK_FILE, guard_checking_off=False)
    if profile == PERF:
        argv = [*PERF_RECORD, *argv]
    return Invocation(runner.CHECK_FILE, text, runner.sha256_text(text), argv, profile == PERF)


# --- the documents the pod reads -----------------------------------------------------------------------------------


def _pinned(value: object, what: str) -> dict:
    if not isinstance(value, dict) or set(value) != _PINNED_KEYS:
        raise ConfigRefused(f"{what} is not {{object, sha256}}")
    if not _matches(_OBJECT_NAME, value["object"]) or not _matches(_SHA256, value["sha256"]):
        raise ConfigRefused(f"{what} names no object and sha256")
    return value


def parse_config(text: object) -> dict:
    """``BET2428_CONFIG``, every field of its form (``render_job.py`` writes it); :class:`ConfigRefused` names the
    first that is not. Its format is :data:`CONFIG_FORMAT`, or 1 (every Job before the sample index). A run carries
    ``run_id`` (a name a directory can take, of :func:`run_id`'s form) and only keys of its format's
    :data:`RUN_KEYS_BY_CONFIG_FORMAT`; a run of format 2 carries ``sample`` too, never defaulted, and the two must
    agree (:func:`check_identity`). The result gives each run its ``sample``: format 2's own, 1 for format 1 (its raw
    JSON holds none). The values of a run's other keys are 5.2's inputs, which :func:`check_inputs` reads and refuses
    one run at a time."""
    if not isinstance(text, str) or not text.strip():
        raise ConfigRefused(f"{CONFIG_ENV} is absent")
    try:
        config = json.loads(text)
    except ValueError:
        raise ConfigRefused(f"{CONFIG_ENV} is not JSON") from None
    if not isinstance(config, dict) or set(config) != CONFIG_KEYS:
        raise ConfigRefused(f"{CONFIG_ENV}'s keys are not {', '.join(sorted(CONFIG_KEYS))}")
    form = config["format"]
    if not _whole(form) or form not in RUN_KEYS_BY_CONFIG_FORMAT:
        raise ConfigRefused(f"{CONFIG_ENV}'s format {form!r} is not "
                            f"{' or '.join(map(str, sorted(RUN_KEYS_BY_CONFIG_FORMAT)))}")
    if config["bucket"] != BUCKET:
        raise ConfigRefused(f"{CONFIG_ENV}'s bucket is not {BUCKET}")
    child = config["child_env"]
    shaped = isinstance(child, dict) and set(child) == {"kind", "root", "switch"} and child["kind"] == "opam"
    if not shaped or not all(isinstance(child[key], str) and child[key] for key in ("root", "switch")):
        raise ConfigRefused("child_env is not BET-1402's opam form {kind: opam, root, switch}")
    build = config["build"]
    if not isinstance(build, dict) or set(build) != _BUILD_KEYS:
        raise ConfigRefused(f"build is not {{{', '.join(sorted(_BUILD_KEYS))}}}")
    if not all(_matches(_OBJECT_NAME, build[key]) for key in ("object", "build_json_object")):
        raise ConfigRefused("build names no tarball or build.json object")
    if not all(_matches(_SHA256, build[key]) for key in ("sha256", "build_json_sha256")) or not _matches(_COMMIT, build["commit"]):
        raise ConfigRefused("build has no sha256, build.json sha256 or commit")
    for key in ("tree", "objects", "f_rows"):
        _pinned(config[key], key)
    driver = config["driver"]
    if not isinstance(driver, dict) or set(driver) != set(DRIVER_FILES):
        raise ConfigRefused(f"driver is not {', '.join(DRIVER_FILES)}")
    for name, entry in driver.items():
        _pinned(entry, f"driver {name}")
        if entry["object"] != driver_object(entry["sha256"], name):
            raise ConfigRefused(f"driver {name} is not staged at {driver_object(entry['sha256'], name)}")
    runs = config["runs"]
    if not isinstance(runs, list) or not runs:
        raise ConfigRefused("runs is no list of runs")
    keys, seen, decoded = RUN_KEYS_BY_CONFIG_FORMAT[form], set(), []
    for index, run in enumerate(runs):
        if not isinstance(run, dict) or not set(run) <= keys:
            raise ConfigRefused(f"run {index} is not a mapping of {', '.join(sorted(keys))}")
        if form == CONFIG_FORMAT and "sample" not in run:
            raise ConfigRefused(f"run {index} has no sample: each run of config format {CONFIG_FORMAT} gives its own")
        sample = run["sample"] if form == CONFIG_FORMAT else 1
        try:
            check_identity(run.get("run_id"), sample)
        except ValueError as error:
            raise ConfigRefused(f"run {index}: {error}") from None
        if run["run_id"] in seen:
            raise ConfigRefused(f"run {index}: run id {run['run_id']!r} is another run's too: one run directory each")
        seen.add(run["run_id"])
        decoded.append(run if form == CONFIG_FORMAT else {**run, "sample": 1})
    return {**config, "runs": decoded}


def planted_mode(environ: Mapping[str, str]) -> str | None:
    """The pod's planted mode, from its label through the downward API (empty: none); :class:`ConfigRefused` for an
    absent variable or another value."""
    value = environ.get(PLANTED_ENV)
    if value is None:
        raise ConfigRefused(f"{PLANTED_ENV} is not set: the Job gives its label {PLANTED_LABEL} through the downward API")
    if value == "":
        return None
    if value not in PLANTED_MODES:
        raise ConfigRefused(f"{PLANTED_ENV} is {value!r}, not one of {', '.join(PLANTED_MODES)}")
    return value


def probe_build(environ: Mapping[str, str]) -> bool:
    """Whether the build is a probe build (``BET2428_PROBE=1``); :class:`ConfigRefused` for another value, which the
    probe's hooks would read as set."""
    value = environ.get(PROBE_ENV)
    if value is not None and value != "1":
        raise ConfigRefused(f"{PROBE_ENV} is {value!r}: absent, or 1")
    return value == "1"


def read_objects(data: bytes) -> dict:
    """``answers/r188/objects.json`` (sha256 :data:`OBJECTS_SHA256`): each object's name to its entry."""
    doc = json.loads(data)
    return {entry["name"]: entry for entry in doc["objects"]}


def read_f_rows(data: bytes) -> dict:
    """``f_rows.json`` (``make_f_rows.py``): each object's name to its F row; ``ValueError`` for a document of
    another form."""
    try:
        doc = json.loads(data)
    except ValueError as error:
        raise ValueError(f"not JSON: {error}") from None
    if not isinstance(doc, dict) or set(doc) != {"format", "source", "objects"} or doc["format"] != FORMAT:
        raise ValueError("not {format: 1, source, objects}")
    if not isinstance(doc["source"], dict) or set(doc["source"]) != F_ROWS_SOURCE_KEYS:
        raise ValueError(f"its source is not {{{', '.join(sorted(F_ROWS_SOURCE_KEYS))}}}")
    rows = {}
    for row in doc["objects"] if isinstance(doc["objects"], list) else [None]:
        if not isinstance(row, dict) or set(row) != F_ROW_KEYS or row["object"] in rows:
            raise ValueError("a row is not of F's row form, or names its object twice")
        caps = row["caps"]
        if not isinstance(caps, dict) or set(caps) != {"time_seconds", "memory_bytes"} or not all(_whole(v) for v in caps.values()):
            raise ValueError(f"row {row['object']}: caps are not two whole numbers")
        rows[row["object"]] = row
    return rows


def read_build_json(data: bytes, commit: str) -> str:
    """The commit of a build's ``build.json`` (its ``commit``, never its ``checker``), which must be the config's;
    ``ValueError`` otherwise."""
    record = json.loads(data)
    if not isinstance(record, dict) or not _matches(_COMMIT, record.get("commit")) or record["commit"] != commit:
        raise ValueError(f"names no commit {commit}")
    return record["commit"]


def probe_declarations(output: str) -> frozenset:
    """The declarations that a probe run's output names in its ``decl-start`` lines; ``ValueError`` for a probe line
    that does not read (a read of part of the lines would pass a declaration it never saw)."""
    names = set()
    for number, line in enumerate(output.splitlines(), 1):
        if not line.startswith(PROBE_PREFIX):
            continue
        try:
            event = json.loads(line[len(PROBE_PREFIX) :])
        except ValueError:
            raise ValueError(f"probe line {number} is not JSON") from None
        if not isinstance(event, dict) or not isinstance(event.get("ev"), str):
            raise ValueError(f"probe line {number} has no ev")
        if event["ev"] == PROBE_DECL_START:
            if not isinstance(event.get("name"), str):
                raise ValueError(f"probe line {number}: decl-start without a name")
            names.add(event["name"])
    return frozenset(names)


# --- the run record ------------------------------------------------------------------------------------------------


def read_node_cpu(read_text: Callable[[str], str] | None = None, cpu_count: Callable[[], int | None] = os.cpu_count) -> dict:
    """``node_cpu`` of the node this pod runs on (:data:`NODE_CPU_FIELDS`): the first ``model name`` of
    ``/proc/cpuinfo`` as the file spells it, ``os.cpu_count()``, and ``MemTotal`` of ``/proc/meminfo`` in kB. A value
    that does not read is null, and ``errors`` names why (the file's ``OSError``, no such line, a line of another
    form, ``os.cpu_count()`` answering None); it is never a default. ``read_text`` reads a file (``OSError`` when it
    cannot)."""
    if read_text is None:
        def read_text(path: str) -> str:
            with open(path, encoding="utf-8", errors="replace") as handle:
                return handle.read()
    values: dict = {field: None for field in NODE_CPU_FIELDS}
    errors: dict = {}
    try:
        lines = read_text(CPUINFO).splitlines()
        found = next((m for m in map(_MODEL_NAME.match, lines) if m is not None), None)
        if found is None:
            errors["model"] = f"{CPUINFO} has no 'model name' line"
        elif not found.group(1).strip():
            errors["model"] = f"{CPUINFO}'s first 'model name' line is empty"
        else:
            values["model"] = found.group(1).strip()
    except OSError as error:
        errors["model"] = f"{CPUINFO}: {type(error).__name__}: {error}"
    try:
        cpus = cpu_count()
    except Exception as error:  # noqa: BLE001 - any failure of the call is this field's error, never a default
        cpus, errors["cpus"] = None, f"os.cpu_count() raised {type(error).__name__}: {error}"
    if "cpus" not in errors:
        if _whole(cpus) and cpus > 0:
            values["cpus"] = cpus
        else:
            errors["cpus"] = f"os.cpu_count() answered {cpus!r}"
    try:
        lines = read_text(MEMINFO).splitlines()
        total = [line for line in lines if line.startswith("MemTotal:")]
        match = _MEM_TOTAL.fullmatch(total[0].strip()) if len(total) == 1 else None
        if not total:
            errors["mem_total_kb"] = f"{MEMINFO} has no MemTotal line"
        elif match is None or int(match.group(1)) <= 0:
            errors["mem_total_kb"] = f"{MEMINFO}: MemTotal is not one line '<kB> kB' above 0: {total}"
        else:
            values["mem_total_kb"] = int(match.group(1))
    except OSError as error:
        errors["mem_total_kb"] = f"{MEMINFO}: {type(error).__name__}: {error}"
    return {**values, "errors": errors}


def node_cpu_problem(value: object) -> str | None:
    """Why ``value`` is not a ``node_cpu`` of :func:`read_node_cpu`'s form, or None: the four keys; ``model`` a text,
    ``cpus`` and ``mem_total_kb`` whole numbers above 0; and each field null exactly when ``errors`` names it, with a
    text. The writer (:func:`record_doc`) and the reader (:func:`read_record`) both ask it."""
    if not isinstance(value, dict) or set(value) != NODE_CPU_KEYS:
        return f"node_cpu is not {{{', '.join(sorted(NODE_CPU_KEYS))}}}"
    errors = value["errors"]
    if not isinstance(errors, dict) or not set(errors) <= set(NODE_CPU_FIELDS):
        return "node_cpu's errors is not a mapping of its fields"
    if not all(isinstance(text, str) and text.strip() for text in errors.values()):
        return "node_cpu's errors are not texts"
    for field in NODE_CPU_FIELDS:
        given = value[field]
        if (given is None) != (field in errors):
            return f"node_cpu's {field} is null without its error, or given with one"
        if given is None:
            continue
        shaped = (isinstance(given, str) and bool(given.strip())) if field == "model" else (_whole(given) and given > 0)
        if not shaped:
            return f"node_cpu's {field} {given!r} is not of its form"
    return None


def record_doc(**fields) -> dict:
    """A run's ``record.json``, format :data:`RECORD_FORMAT`: every key of :data:`RECORD_KEYS` (``TypeError`` for a
    missing or extra one), its ``node_cpu`` of :func:`read_node_cpu`'s form and its ``sample`` that of its run id
    (:func:`check_identity`) (``ValueError``)."""
    if set(fields) != RECORD_KEYS - {"format"}:
        raise TypeError(f"record fields {sorted(set(fields) ^ (RECORD_KEYS - {'format'}))} missing or extra")
    problem = node_cpu_problem(fields["node_cpu"])
    if problem is not None:
        raise ValueError(problem)
    check_identity(fields["run_id"], fields["sample"])
    return {"format": RECORD_FORMAT, **fields}


def _number(value: object) -> bool:
    """Whether ``value`` is a finite number of 0 or more: an int or a float, not a bool, that a float holds as a finite
    value. An int beyond the float range is not one (``math.isfinite`` raises for it)."""
    if isinstance(value, bool) or not isinstance(value, (int, float)):
        return False
    try:
        finite = math.isfinite(value)
    except OverflowError:
        return False
    return finite and value >= 0


def read_record(data: object) -> dict:
    """A run's ``record.json`` (:func:`record_doc`), the one reader of its form: ``ValueError`` names why it does not
    read. It reads format 1 (no ``node_cpu``), format 2 (``node_cpu`` of :func:`node_cpu_problem`'s form) and format 3
    (``node_cpu`` and ``sample``), each with exactly its keys, and no other format. Its run id is of :func:`run_id`'s
    form and agrees with its sample (:func:`check_identity`): format 3's ``sample``, 1 for formats 1 and 2, which hold
    none. The record it gives is decoded: the raw record with ``sample`` set to that index (the bytes are never
    changed). A record holds ``input_refused`` or ``setup_failed`` (``rocq`` did not run) or neither (it ran). A record
    of a run that ran holds wall and CPU seconds of :func:`_number`'s form, so an int beyond the float range there is a
    ``ValueError`` too."""
    if not isinstance(data, bytes) or not data:
        raise ValueError("absent or empty")
    try:
        doc = json.loads(data)
    except ValueError:
        raise ValueError("not JSON") from None
    if not isinstance(doc, dict) or not _whole(doc.get("format")) or doc["format"] not in RECORD_KEYS_BY_FORMAT:
        raise ValueError(f"not a record of check_run's form: format {doc.get('format') if isinstance(doc, dict) else None!r} "
                         f"is not {' or '.join(map(str, sorted(RECORD_KEYS_BY_FORMAT)))}")
    want = RECORD_KEYS_BY_FORMAT[doc["format"]]
    if set(doc) != want:
        raise ValueError(f"not a record of check_run's form: its keys are not those of format {doc['format']}: missing "
                         f"{sorted(want - set(doc))}, extra {sorted(set(doc) - want)}")
    if doc["format"] >= 2 and node_cpu_problem(doc["node_cpu"]) is not None:
        raise ValueError(node_cpu_problem(doc["node_cpu"]))
    if not all(isinstance(doc[key], str) and doc[key] for key in ("run_id", "pod", "started_at", "ended_at")):
        raise ValueError("no run id, pod or times")
    sample = doc["sample"] if doc["format"] == RECORD_FORMAT else 1
    check_identity(doc["run_id"], sample)
    doc = {**doc, "sample": sample}
    refusals = [doc[key] for key in ("input_refused", "setup_failed") if doc[key] is not None]
    if not all(isinstance(value, str) and value for value in refusals) or len(refusals) > 1:
        raise ValueError("input_refused and setup_failed are not one text or none")
    if refusals:
        return doc
    if doc["exit_status"] is not None and not _whole(doc["exit_status"]):
        raise ValueError("exit_status is not a whole number or null")
    if not isinstance(doc["time_cap"], bool) or (doc["oom_killed"] is not None and not isinstance(doc["oom_killed"], bool)):
        raise ValueError("time_cap is not a bool, or oom_killed not a bool or null")
    if doc["exit_status"] is None and not doc["time_cap"] and doc["oom_killed"] is not True:
        raise ValueError("a run with no refusal, no exit status, no time cap and no OOM kill")
    if not all(_number(doc[key]) for key in ("wall_seconds", "cpu_seconds")):
        raise ValueError("a run that ran without its wall and CPU seconds")
    if doc["memory_peak_bytes"] is not None and not _whole(doc["memory_peak_bytes"]):
        raise ValueError("memory_peak_bytes is not a whole number or null")
    return doc


def rocq_ran(doc: Mapping) -> bool:
    """Whether a record that :func:`read_record` read shows that ``rocq`` ran."""
    return doc["input_refused"] is None and doc["setup_failed"] is None


FINISHED, UNREADABLE, AGAIN = "finished", "unreadable", "again"


# Not BET-1402's ``runner.finished``: it keeps a pod whose record does not read as finished, and 5.3 refuses such a
# pod (``earlier pod unreadable``, exit 4) rather than counting it as the run's end.
def earlier_state(records: Mapping[str, bytes | None], run: str) -> tuple[str, str | None]:
    """5.3's step 1 over the pods with ``done.json`` of the run directory of the run id ``run`` (each pod's
    ``record.json`` bytes, or None): ``(finished, pod)`` when a pod's record of this run shows that ``rocq`` ran (a
    finished run never runs again, whatever else the directory holds); else ``(unreadable, pod)`` for the first pod
    whose record is absent, does not read, or is another run's (another run id, so another sample: it neither ends
    nor reruns this one); else ``(again, None)``: each earlier pod refused its inputs or failed its setup, and the run
    starts in a new pod directory."""
    unreadable = None
    for pod, data in sorted(records.items()):
        try:
            doc = read_record(data)
        except ValueError:
            unreadable = unreadable or pod
            continue
        if doc["run_id"] != run:
            unreadable = unreadable or pod
            continue
        if rocq_ran(doc):
            return FINISHED, pod
    return (UNREADABLE, unreadable) if unreadable is not None else (AGAIN, None)


def done_pods(names: list, prefix: str) -> list:
    """The pods whose ``<prefix><pod>/done.json`` the listing ``names`` holds; an object directly below the run
    directory, or deeper than one pod folder, is no pod's."""
    pods = set()
    for name in names:
        parts = name[len(prefix) :].split("/") if name.startswith(prefix) else []
        if len(parts) == 2 and parts[0] and parts[1] == DONE:
            pods.add(parts[0])
    return sorted(pods)


# --- the bucket ----------------------------------------------------------------------------------------------------


class GcsBucket:
    """The pod's bucket: BET-1402's ``runner`` GCS client (a fresh metadata token for each request: ``_request``,
    ``download``, ``upload``), and, for a pod whose ``runner.py`` was refused, ``podreport``'s ``Client.write`` for
    the small create-only writes of its refusal records. Every write is create-only."""

    def __init__(self, runner, client, bucket: str = BUCKET):
        self.runner, self.client, self.bucket = runner, client, bucket

    def _get(self, path: str) -> tuple:
        if self.runner is None:
            raise BucketError("no reads without BET-1402's runner.py")
        try:
            status, _headers, body = self.runner._request("GET", path, timeout=BUCKET_SECONDS)
        except (OSError, RuntimeError, ValueError, KeyError, http.client.HTTPException) as error:
            raise BucketError(f"GET {path}: {type(error).__name__}: {error}") from None
        return status, body

    def _object_path(self, name: str) -> str:
        return f"/storage/v1/b/{self.bucket}/o/{urllib.parse.quote(name, safe='')}"

    def list(self, prefix: str) -> list:
        names, token = [], None
        while True:
            query = {"prefix": prefix, "fields": "items/name,nextPageToken"}
            if token:
                query["pageToken"] = token
            status, body = self._get(f"/storage/v1/b/{self.bucket}/o?{urllib.parse.urlencode(query)}")
            if status != 200:
                raise BucketError(f"list gs://{self.bucket}/{prefix}: HTTP {status}: {body[:300]!r}")
            try:
                page = json.loads(body)
                names += [item["name"] for item in page.get("items", [])]
            except (ValueError, KeyError, TypeError, AttributeError):
                raise BucketError(f"list gs://{self.bucket}/{prefix}: an answer of another form") from None
            token = page.get("nextPageToken")
            if not token:
                return names

    def read(self, name: str) -> bytes | None:
        status, body = self._get(self._object_path(name) + "?alt=media")
        if status == 404:
            return None
        if status != 200:
            raise BucketError(f"read gs://{self.bucket}/{name}: HTTP {status}: {body[:300]!r}")
        return body

    def stat(self, name: str) -> dict | None:
        status, body = self._get(self._object_path(name))
        if status == 404:
            return None
        if status != 200:
            raise BucketError(f"stat gs://{self.bucket}/{name}: HTTP {status}: {body[:300]!r}")
        try:
            meta = json.loads(body)
            return {"size": int(meta["size"]), "md5Hash": meta.get("md5Hash")}
        except (ValueError, KeyError, TypeError):
            raise BucketError(f"stat gs://{self.bucket}/{name}: an answer of another form") from None

    def download(self, name: str, dest: str) -> dict:
        if self.runner is None:
            raise BucketError("no downloads without BET-1402's runner.py")
        return self.runner.download(self.bucket, name, dest)

    def put(self, local: str, name: str) -> None:
        """Create ``name`` from ``local``. A create that raised whose object then holds these bytes (an answer lost
        after the bucket made it) is made."""
        if self.runner is None:
            try:
                with open(local, "rb") as handle:
                    self.client.write(name, handle.read(), create_only=True)
            except (OSError, podreport.WriteFailed) as error:
                raise BucketError(f"upload {name}: {error}") from None
            return
        try:
            self.runner.upload(self.bucket, local, name)
            return
        except (OSError, RuntimeError, ValueError, KeyError, http.client.HTTPException) as error:
            failure = f"upload {name}: {type(error).__name__}: {error}"
        try:
            meta = self.stat(name)
            same = meta is not None and meta["size"] == os.path.getsize(local) and meta["md5Hash"] == self.runner._md5_b64(local)
        except (BucketError, OSError):
            same = False
        if not same:
            raise BucketError(failure)


# --- the pod's own machine: BET-1402's runner, behind one seam ------------------------------------------------------


class PodHost:
    """The pod's cgroups, processes and files through BET-1402's ``runner`` (its leaf cgroup, ``Child``, extraction,
    child environment); the tests replace it."""

    def __init__(self, runner):
        self.runner = runner

    def child_environ(self, spec: dict) -> dict:
        return self.runner.child_environ(spec)

    def which(self, name: str, path: str | None) -> str | None:
        return shutil.which(name, path=path)

    def extract(self, archive: str, dest: str) -> int:
        return self.runner._extract(archive, dest)

    def make_leaf(self, memory_max: int) -> tuple:
        return self.runner._make_leaf(memory_max)

    def remove_leaf(self, path: str) -> None:
        self.runner._remove_leaf(path)

    def child(self, argv: list, cwd: str, env: dict, leaf: str, output: str):
        return self.runner.Child(argv, cwd, env, leaf, output)

    def read(self, path: str) -> str | None:
        return self.runner._read(path)

    def kill_leaf(self, leaf: str) -> None:
        with open(f"{leaf}/cgroup.kill", "w", encoding="utf-8") as handle:
            handle.write("1")

    def run(self, argv: list, *, cwd: str, env: dict, timeout: float) -> tuple:
        """``(exit code, stdout, stderr)`` of a short command; ``OSError`` when it does not start,
        ``subprocess.TimeoutExpired`` when it does not end in ``timeout``."""
        done = subprocess.run(argv, cwd=cwd, env=env, capture_output=True, timeout=timeout, stdin=subprocess.DEVNULL)
        return done.returncode, done.stdout, done.stderr


def machine_type(metadata: Callable[[str, float], tuple]) -> str:
    """The node's instance type from the metadata server's ``instance/machine-type``
    (``projects/<n>/machineTypes/<type>``), or :data:`NOT_SERVED` where it does not answer it."""
    try:
        status, body = metadata(_MACHINE_TYPE_PATH, METADATA_SECONDS)
    except (OSError, http.client.HTTPException):
        return NOT_SERVED
    name = body.decode("utf-8", "replace").strip().rsplit("/", 1)[-1] if status == 200 else ""
    return name if _MACHINE.fullmatch(name) else NOT_SERVED


# --- the driver ----------------------------------------------------------------------------------------------------


def driver_refusal(directory: str, driver: Mapping) -> str | None:
    """5.2's driver row over the bootstrap's copies of BET-1402's ``runner.py`` and ``setup_gate.py`` in
    ``directory`` and its answers (``fetched.json``): ``<file>: absent`` (HTTP 404), ``download`` (any other failure,
    or no answer), ``empty``, ``sha256`` (not the config's), or None."""
    try:
        with open(os.path.join(directory, FETCHED), "rb") as handle:
            fetched = json.loads(handle.read())
    except (OSError, ValueError):
        fetched = {}
    for name in BET1402_FILES:
        answer = fetched.get(name) if isinstance(fetched, dict) else None
        if isinstance(answer, dict) and answer.get("status") == 404:
            return f"{name}: absent"
        if not isinstance(answer, dict) or answer.get("status") != 200:
            return f"{name}: download"
        try:
            with open(os.path.join(directory, name), "rb") as handle:
                data = handle.read()
        except OSError:
            return f"{name}: download"
        if not data:
            return f"{name}: empty"
        if sha256_bytes(data) != driver[name]["sha256"]:
            return f"{name}: sha256"
    return None


def load_runner(directory: str):
    """BET-1402's ``runner`` from ``directory`` (it loads ``setup_gate.py`` beside it), under a name of this module's
    own; any exception of its import is raised."""
    spec = importlib.util.spec_from_file_location("bet2428_bet1402_runner", os.path.join(directory, "runner.py"))
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def driver(directory: str, config: Mapping) -> tuple:
    """``(runner, None)``, or ``(None, refusal)`` by :func:`driver_refusal` or ``runner.py: import``."""
    refusal = driver_refusal(directory, config["driver"])
    if refusal is not None:
        return None, refusal
    try:
        return load_runner(directory), None
    except Exception as error:  # noqa: BLE001 - any failure of the import is the row's "an import that fails"
        print(f"[check_run {_now()}] runner.py did not import: {type(error).__name__}: {error}", flush=True)
        return None, "runner.py: import"


# --- the sampler (5.3 step 6) --------------------------------------------------------------------------------------

_STATUS_FIELDS = ("Name", "State", "Threads", "VmPeak", "VmSize", "VmHWM", "VmRSS", "VmStk")


def status_fields(text: str) -> dict:
    """The fields of :data:`_STATUS_FIELDS` of one ``/proc/<pid>/status`` text."""
    found = {}
    for line in text.splitlines():
        key, sep, value = line.partition(":")
        if sep and key in _STATUS_FIELDS:
            found[key] = value.strip()
    return found


class Sampler:
    """Every :data:`SAMPLE_SECONDS`, one JSON line into ``path``: the time, the seconds since the start, the leaf's
    ``memory.current`` and each of its processes' ``/proc/<pid>/status`` fields; a read that fails leaves its value
    null and names itself in ``gaps``, and the run goes on. Every ``per_part`` lines, the lines since the last part go
    to ``upload_part(n, text)`` (``samples-<n>.jsonl``, create-only); a part that fails is retried with the next."""

    def __init__(self, host, leaf: str, path: str, *, upload_part, clock=_now, monotonic=time.monotonic,
                 interval: float = SAMPLE_SECONDS, per_part: int = SAMPLES_PER_PART, log=print):
        self.host, self.leaf, self.path, self.upload_part = host, leaf, path, upload_part
        self.clock, self.monotonic, self.interval, self.per_part, self.log = clock, monotonic, interval, per_part, log
        self.t0 = monotonic()
        self.pending: list = []
        self.parts = 0
        self.count = 0

    def sample(self) -> dict:
        line = {"at": self.clock(), "seconds": round(self.monotonic() - self.t0, 3), "memory_current": None,
                "procs": None, "gaps": []}
        current = self.host.read(f"{self.leaf}/memory.current")
        if current is not None and current.strip().isdigit():
            line["memory_current"] = int(current.strip())
        else:
            line["gaps"].append("memory.current")
        procs = self.host.read(f"{self.leaf}/cgroup.procs")
        if procs is None:
            line["gaps"].append("cgroup.procs")
        else:
            line["procs"] = []
            for pid in procs.split():
                status = self.host.read(f"/proc/{pid}/status")
                if status is None:
                    line["gaps"].append(f"/proc/{pid}/status")
                line["procs"].append({"pid": int(pid) if pid.isdigit() else pid,
                                      "status": None if status is None else status_fields(status)})
        text = json.dumps(line, sort_keys=True) + "\n"
        try:
            with open(self.path, "a", encoding="utf-8") as handle:
                handle.write(text)
        except OSError as error:
            self.log(f"samples: {self.path} not written: {error}")
        self.pending.append(text)
        self.count += 1
        if self.count % self.per_part == 0:
            self.flush()
        return line

    def flush(self) -> None:
        if not self.pending:
            return
        try:
            self.upload_part(self.parts + 1, "".join(self.pending))
        except BucketError as error:
            self.log(f"samples part {self.parts + 1} not uploaded, its lines go with the next: {error}")
            return
        self.parts += 1
        self.pending = []

    def loop(self, stop: threading.Event) -> None:
        while True:
            try:
                self.sample()
            except Exception as error:  # noqa: BLE001 - a sampler failure leaves a gap, never ends the run
                self.log(f"samples: {type(error).__name__}: {error}")
            if stop.wait(self.interval):
                return


# --- the Job -------------------------------------------------------------------------------------------------------


class Outcome(NamedTuple):
    """How one run ended for the pod's exit code: ``skipped``, ``recorded``, ``unreadable``, ``upload``, ``lost``
    (the beat thread ended while it ran)."""

    kind: str
    detail: str | None = None


class CheckJob:
    """The runs of one Job. ``reporter`` is ``podreport.Reporter``; ``bucket`` :class:`GcsBucket`; ``host``
    :class:`PodHost`; ``runner`` BET-1402's module, or None when it was refused (``driver_refused`` then names
    why)."""

    def __init__(self, config: dict, *, environ: Mapping[str, str], reporter, bucket, host, runner, driver_refused,
                 metadata, work: str = WORK, clock=_now, monotonic=time.monotonic, sleep=time.sleep,
                 make_beater=None, planted: str | None, probe: bool, node_cpu: Callable[[], dict] = read_node_cpu):
        self.config, self.environ, self.reporter, self.bucket, self.host = config, environ, reporter, bucket, host
        self.runner, self.driver_refused, self.metadata, self.work = runner, driver_refused, metadata, work
        self.clock, self.monotonic, self.sleep = clock, monotonic, sleep
        self.make_beater = make_beater or (lambda on_exit: reporter.beater(on_exit=on_exit))
        self.planted, self.probe = planted, probe
        self.pod = reporter.pod.pod
        self.node = environ.get(NODE_ENV)
        self._lock = threading.Lock()
        self._leaf: str | None = None
        self._stopping = False
        self.beat_died = threading.Event()
        self.beat_reason: str | None = None
        self._facts: JobFacts | None = None
        self._setup: tuple | None = None
        self._perf: tuple | None = None
        self._instance_type: str | None = None
        self._read_node_cpu = node_cpu
        self._node_cpu: dict | None = None
        self._log_file = None
        self._started_at: str | None = None

    # --- logs and the beat --------------------------------------------------------------------------------------

    def log(self, text: str) -> None:
        line = f"[check_run {self.clock()}] {text}"
        print(line, flush=True)
        handle = self._log_file
        if handle is not None:
            handle.write(line + "\n")
            handle.flush()

    def beat_ended(self, reason: str | None) -> None:
        """The beat thread's ``on_exit``: when it ends while the pod works, stop the rocq child at once."""
        with self._lock:
            if self._stopping:
                return
            self.beat_reason = reason or "the beat loop exited"
            self.beat_died.set()
            leaf = self._leaf
        if leaf is not None:
            try:
                self.host.kill_leaf(leaf)
            except OSError as error:
                self.log(f"the beat thread ended; cgroup.kill of {leaf} failed: {error}")

    # --- what the Job reads once --------------------------------------------------------------------------------

    def _fetch(self, name: str, pinned: str, dest: str, *, expect: str | None = None) -> Fetched:
        """5.2's reading of one input: absent (404), empty, download (any other failure), sha256 (not ``pinned``, or a
        ``pinned`` that is not ``expect``), else ``Fetched(None, dest)``."""
        if expect is not None and pinned != expect:
            return Fetched("sha256")
        try:
            meta = self.bucket.stat(name)
        except BucketError as error:
            self.log(f"stat {name}: {error}")
            return Fetched("download")
        if meta is None:
            return Fetched("absent")
        if meta["size"] == 0:
            return Fetched("empty")
        try:
            got = self.bucket.download(name, dest)
        except BucketError as error:
            self.log(f"download {name}: {error}")
            return Fetched("download")
        if not got.get("download_ok"):
            return Fetched("download")
        if got.get("size") == 0:
            return Fetched("empty")
        if got.get("sha256") != pinned:
            return Fetched("sha256")
        return Fetched(None, dest)

    def _read_with(self, fetched: Fetched, reader, what: str) -> Fetched:
        if fetched.refusal is not None:
            return fetched
        try:
            with open(fetched.data, "rb") as handle:
                return Fetched(None, reader(handle.read()))
        except (OSError, ValueError, KeyError, TypeError) as error:
            self.log(f"{what} does not read: {error}")
            return Fetched("unreadable")

    def facts(self) -> JobFacts:
        if self._facts is not None:
            return self._facts
        config = self.config
        if self.runner is None:
            self._facts = JobFacts(config["image_digest"], self.driver_refused, NOT_READ, NOT_READ, NOT_READ, NOT_READ,
                                   self.planted, None)
            return self._facts
        inputs = os.path.join(self.work, "inputs")
        os.makedirs(inputs, exist_ok=True)
        objects = self._read_with(
            self._fetch(config["objects"]["object"], config["objects"]["sha256"], os.path.join(inputs, "objects.json"),
                        expect=OBJECTS_SHA256),
            read_objects, "objects.json")
        f_rows = self._read_with(
            self._fetch(config["f_rows"]["object"], config["f_rows"]["sha256"], os.path.join(inputs, "f_rows.json")),
            read_f_rows, "f_rows.json")
        build = config["build"]
        # Not ``runner.install_metarocq``: it downloads through ``runner.download``, which cannot tell a 404 (5.2's
        # ``absent``) from another failure, so the tarball is read here like every input; ``setup`` extracts it over
        # ``/`` only at its pinned sha256, install_metarocq's own rule.
        tarball = self._fetch(build["object"], build["sha256"], os.path.join(inputs, "metarocq.tar.gz"))
        if tarball.refusal is None:
            build_json = self._fetch(build["build_json_object"], build["build_json_sha256"], os.path.join(inputs, "build.json"))
            if build_json.refusal is not None:
                tarball = Fetched(f"build.json: {build_json.refusal}")
            else:
                commit = self._read_with(build_json, lambda data: read_build_json(data, build["commit"]), "build.json")
                tarball = Fetched("build.json: commit") if commit.refusal else Fetched(None, {"commit": commit.data, "tarball": tarball.data})
        tree = self._fetch(config["tree"]["object"], config["tree"]["sha256"], os.path.join(inputs, "tree.tar.gz"),
                           expect=TREE_SHA256)
        self._facts = JobFacts(config["image_digest"], None, objects, f_rows, tarball, tree, self.planted, self.runner.QUALID)
        return self._facts

    def probe_names(self, run: Mapping) -> Fetched:
        """The declarations that the probe run of a declaration run names: its run directory's pods with ``done.json``
        whose record is that probe run's (its run id, so its sample) and shows that ``rocq`` ran on a probe build of
        the same object and build; ``absent`` with none. The probe may be of any sample (:func:`declaration_refusal`):
        a declaration run of sample 2 or 3 reads the full-object probe of sample 1."""
        probe_run = run.get("probe_run")
        if parse_run_id(probe_run) is None:
            return Fetched("absent")
        prefix = run_dir(probe_run)
        try:
            names = self.bucket.list(prefix)
            for pod in done_pods(names, prefix):
                doc = read_record(self.bucket.read(f"{prefix}{pod}/{RECORD}"))
                same = (doc["run_id"], doc["object"], doc["kind"], doc["build_commit"], doc["probe"]) == (
                    probe_run, run.get("object"), OBJECT, self.config["build"]["commit"], True)
                if not (rocq_ran(doc) and same):
                    continue
                output = self.bucket.read(f"{prefix}{pod}/{OUTPUT}")
                if output is None:
                    continue
                return Fetched(None, probe_declarations(output.decode("utf-8", "replace")))
        except (BucketError, ValueError) as error:
            self.log(f"the probe read of {probe_run}: {error}")
            return Fetched("unreadable")
        return Fetched("absent")

    # The tree is extracted once a Job, not into each run's directory as ``runner._prepare`` does: a Job of 15 runs
    # would extract it 15 times into its 32 GiB of disk.
    def setup(self) -> tuple:
        """``(env, rocq, tree, None)`` once a Job, or ``(None, None, None, setup_failed)``: the child's environment
        (H1's ``opam env`` through ``runner.child_environ``), its ``rocq``, the build extracted over ``/`` and the
        tree into the work directory, each only at its pinned sha256 (5.2 checked both)."""
        if self._setup is not None:
            return self._setup
        step = "child environment"
        try:
            env = self.host.child_environ(self.config["child_env"])
            step = "rocq"
            rocq = self.host.which("rocq", env.get("PATH"))
            if rocq is None:
                raise RuntimeError(f"no rocq on the child's PATH {env.get('PATH')!r}")
            facts = self.facts()
            step = "build extraction"
            self.log(f"extracted {self.host.extract(facts.build.data['tarball'], '/')} members of the build over /")
            step = "tree extraction"
            tree = os.path.join(self.work, "tree")
            os.makedirs(tree, exist_ok=True)
            self.log(f"extracted {self.host.extract(facts.tree.data, tree)} members of the tree into {tree}")
        except Exception as error:  # noqa: BLE001 - each failure of a setup step is that step's record, never a traceback
            self._setup = (None, None, None, f"{step}: {type(error).__name__}: {error}"[: podreport.SETUP_ERROR_CHARS])
            return self._setup
        self._setup = (env, rocq, tree, None)
        return self._setup

    def perf_probe(self, env: dict) -> tuple:
        """``(perf's path, None)`` when ``perf stat -e cpu-clock true`` succeeds, else ``(None, refusal)``: a missing
        executable, a refused ``perf_event_open`` or another non-zero answer, as perf gave it."""
        if self._perf is not None:
            return self._perf
        try:
            code, _out, err = self.host.run(list(PERF_PROBE), cwd=self.work, env=env, timeout=PERF_PROBE_SECONDS)
        except FileNotFoundError as error:
            self._perf = (None, f"missing executable: {error}")
            return self._perf
        except (OSError, subprocess.TimeoutExpired) as error:
            self._perf = (None, f"{type(error).__name__}: {error}")
            return self._perf
        lines = [line for line in err.decode("utf-8", "replace").splitlines() if line.strip()]
        path = self.host.which("perf", env.get("PATH")) if code == 0 else None
        if code != 0:
            self._perf = (None, f"exit {code}: {' | '.join(lines[-3:]) or 'no message'}")
        elif path is None:
            self._perf = (None, "missing executable: perf is not on the child's PATH")
        else:
            self._perf = (path, None)
        return self._perf

    def instance_type(self) -> str:
        if self._instance_type is None:
            self._instance_type = machine_type(self.metadata)
        return self._instance_type

    def node_cpu(self) -> dict:
        """``node_cpu`` (:func:`read_node_cpu`), read once a pod: every run of the Job runs on its node."""
        if self._node_cpu is None:
            self._node_cpu = self._read_node_cpu()
        return self._node_cpu

    # --- one run --------------------------------------------------------------------------------------------------

    def _record(self, run: Mapping, **fields) -> dict:
        facts = self._facts
        build = facts.build.data if facts is not None and facts.build.refusal is None else None
        base = dict(
            run_id=run["run_id"],
            sample=run["sample"],
            pod=self.pod,
            job=self.reporter.pod.job,
            intent=self.reporter.pod.intent,
            object=run.get("object"),
            kind=run.get("kind"),
            declaration=run.get("declaration"),
            declaration_probe_run=run.get("probe_run"),
            profile=run.get("profile"),
            perf=None,
            probe=self.probe,
            planted=self.planted,
            build_commit=None if build is None else build["commit"],
            build_sha256=self.config["build"]["sha256"],
            tree_sha256=self.config["tree"]["sha256"],
            objects_sha256=self.config["objects"]["sha256"],
            f_rows_sha256=self.config["f_rows"]["sha256"],
            image_digest=self.config["image_digest"],
            driver={name: entry["sha256"] for name, entry in self.config["driver"].items()},
            caps=run.get("caps"),
            node=self.node,
            instance_type=self.instance_type(),
            node_cpu=self.node_cpu(),
            check_file_sha256=None,
            argv=None,
            executable=None,
            input_refused=None,
            setup_failed=None,
            exit_status=None,
            time_cap=None,
            oom_killed=None,
            wall_seconds=None,
            cpu_seconds=None,
            memory_peak_bytes=None,
            facts=None,
            started_at=self._started_at,
            ended_at=None,
        )
        base.update(fields)
        return base

    def _write(self, pod_dir: str, record: dict) -> None:
        record["ended_at"] = self.clock()
        doc = record_doc(**record)
        for name, body in ((RECORD, doc), (DONE, {"format": FORMAT, "run_id": record["run_id"], "pod": self.pod})):
            with open(os.path.join(pod_dir, name), "xb") as handle:
                handle.write(podreport.dumps(body))

    # Not ``runner.upload``'s retries alone: each call of it tries a failed request up to 6 times, and 5.3 counts 3
    # tries of the whole upload, with backoff, before it leaves the run without done.json.
    def _put(self, local: str, name: str) -> bool:
        for attempt in range(1, UPLOAD_TRIES + 1):
            try:
                self.bucket.put(local, name)
                return True
            except BucketError as error:
                self.log(f"upload {name} attempt {attempt} of {UPLOAD_TRIES}: {error}")
            if attempt < UPLOAD_TRIES:
                self.sleep(UPLOAD_BACKOFF_SECONDS[attempt - 1])
        return False

    def _upload(self, pod_dir: str, prefix: str) -> Outcome:
        """Step 7: every file of the pod directory, each create-only, ``done.json`` last; an upload that fails
        :data:`UPLOAD_TRIES` times prints the record and stops, leaving no ``done.json``."""
        handle, self._log_file = self._log_file, None
        if handle is not None:
            handle.close()
        names = sorted(name for name in os.listdir(pod_dir) if name != DONE) + [DONE]
        for name in names:
            if not self._put(os.path.join(pod_dir, name), f"{prefix}{self.pod}/{name}"):
                try:
                    with open(os.path.join(pod_dir, RECORD), encoding="utf-8") as record:
                        text = record.read()
                except OSError as error:
                    text = f"(record.json unread: {error})"
                self.log(f"run {prefix}: {name} not uploaded after {UPLOAD_TRIES} tries; no done.json; the record:\n{text}")
                return Outcome("upload", name)
        self.log(f"uploaded {len(names)} files to gs://{BUCKET}/{prefix}{self.pod}/, done.json last")
        return Outcome("recorded")

    def run_one(self, run: Mapping) -> Outcome:
        """5.3's steps for one run (the module docstring)."""
        self._started_at = self.clock()
        rid = run["run_id"]
        prefix = run_dir(rid)
        if self.runner is not None:
            try:
                names = self.bucket.list(prefix)
                earlier = {pod: self.bucket.read(f"{prefix}{pod}/{RECORD}") for pod in done_pods(names, prefix)}
            except BucketError as error:
                self.log(f"run {rid}: step 1 could not read {prefix}: {error}")
                return Outcome("failed", f"step 1 could not read {prefix}: {error}")
            state, pod = earlier_state(earlier, rid)
            if state == FINISHED:
                self.log(f"run {rid} (sample {run['sample']}): pod {pod} finished it; nothing run")
                return Outcome("skipped", pod)
            if state == UNREADABLE:
                self.log(f"run {rid}: refused: earlier pod unreadable: {pod}; nothing run")
                return Outcome("unreadable", pod)
        else:
            # Step 1 reads the run directory through runner.py, which the driver row refused: the refusal goes into
            # this pod's own new directory, so no earlier pod's files change.
            self.log(f"run {rid}: step 1 not run: {self.driver_refused}")
        pod_dir = os.path.join(self.work, "out", rid, self.pod)
        run_work = os.path.join(self.work, "runs", rid)
        os.makedirs(pod_dir, exist_ok=False)
        os.makedirs(run_work, exist_ok=True)
        self._log_file = open(os.path.join(pod_dir, POD_LOG), "w", encoding="utf-8")
        facts = self.facts()
        probe = self.probe_names(run) if run.get("kind") == DECLARATION and self.runner is not None else None
        refusal = check_inputs(run, facts, probe)
        if refusal is not None:
            self.log(f"run {rid}: input refused: {refusal}")
            self._write(pod_dir, self._record(run, input_refused=refusal))
            return self._upload(pod_dir, prefix)
        return self._run_checked(run, pod_dir, run_work, prefix)

    def _run_checked(self, run: Mapping, pod_dir: str, run_work: str, prefix: str) -> Outcome:
        rid, caps = run["run_id"], run["caps"]
        env, rocq, tree, failed = self.setup()
        if failed is not None:
            self.log(f"run {rid}: setup failed: {failed}")
            self._write(pod_dir, self._record(run, setup_failed=failed))
            return self._upload(pod_dir, prefix)
        profile, perf = run["profile"], None
        executable = rocq
        if profile == PERF:
            path, refused = self.perf_probe(env)
            perf = {"probe": "ok" if refused is None else refused, "used": refused is None, "report": None}
            if refused is None:
                executable = path
            else:
                self.log(f"run {rid}: perf refused ({refused}); the same kind runs with profile=none")
        entry = self.facts().objects.data[run["object"]]
        invocation = make_invocation(run["kind"], PERF if perf and perf["used"] else NONE, entry, run.get("declaration"),
                                     runner=self.runner, rocq=rocq, tree=tree)
        for directory in (run_work, pod_dir):
            with open(os.path.join(directory, invocation.check_name), "w", encoding="utf-8") as handle:
                handle.write(invocation.check_text)
        self.log(f"run {rid}: check file {invocation.check_name} sha256 {invocation.check_file_sha256}; "
                 f"command {' '.join(invocation.argv)}")
        known = dict(perf=perf, check_file_sha256=invocation.check_file_sha256, argv=invocation.argv, executable=executable)
        leaf, cgroup = self.host.make_leaf(caps["memory_bytes"])
        failed = self._leaf_refusal(leaf, cgroup, caps["memory_bytes"])
        if failed is not None:
            if leaf:
                self.host.remove_leaf(leaf)
            self.log(f"run {rid}: setup failed: {failed}")
            self._write(pod_dir, self._record(run, setup_failed=failed, facts={"cgroup": cgroup}, **known))
            return self._upload(pod_dir, prefix)
        output = os.path.join(pod_dir, OUTPUT)
        argv_exec = [executable, *invocation.argv[1:]]
        child = self.host.child(argv_exec, run_work, env, leaf, output)
        soft, hard = self.runner.stack_limits_kb(child.limits or "") if child.ready else (None, None)
        stack_kb = self.runner.STACK_BYTES // 1024
        if not child.ready or soft != stack_kb or hard != stack_kb:
            child.abort()
            self.host.remove_leaf(leaf)
            failed = f"stack: {json.dumps(soft)}/{json.dumps(hard)}" if child.ready else "stack: the child did not set its stack or join the leaf"
            self.log(f"run {rid}: setup failed: {failed}")
            self._write(pod_dir, self._record(run, setup_failed=failed, facts={"cgroup": cgroup, "stack_soft_kb": soft,
                                                                                 "stack_hard_kb": hard}, **known))
            return self._upload(pod_dir, prefix)
        sampler = Sampler(self.host, leaf, os.path.join(pod_dir, SAMPLES), clock=self.clock, monotonic=self.monotonic,
                          upload_part=lambda n, text: self._put_part(prefix, run_work, n, text), log=self.log)
        stop = threading.Event()
        sampling = threading.Thread(target=sampler.loop, args=(stop,), name="bet2428-sampler", daemon=True)
        with self._lock:
            self._leaf = leaf
            died = self.beat_died.is_set()
        if died:
            child.abort()
            self.host.remove_leaf(leaf)
            return Outcome("lost", "the beat thread ended before rocq started")
        sampling.start()
        try:
            facts = child.run(leaf, caps["time_seconds"])
        except BaseException:
            self.host.remove_leaf(leaf)
            raise
        finally:
            with self._lock:
                self._leaf = None
            stop.set()
            sampling.join()
        step = self.runner._step_facts(facts, output)
        peak = (self.host.read(f"{leaf}/memory.peak") or "").strip()
        after = self.host.read(f"{leaf}/memory.events.local")
        self.host.remove_leaf(leaf)
        if self.beat_died.is_set():
            self.log(f"run {rid}: the beat thread ended ({self.beat_reason}); rocq stopped; no record, no done.json")
            return Outcome("lost", self.beat_reason)
        if perf and perf["used"]:
            perf["report"] = self._perf_report(run_work, pod_dir, env)
        counts = [self.runner.setup_gate.local_oom_counts(text) if isinstance(text, str) else None
                  for text in (cgroup["memory_events_local"], after)]
        oom = None if None in counts else counts[1]["oom_kill"] > counts[0]["oom_kill"]
        record = self._record(
            run,
            exit_status=step["exit_status"],
            time_cap=step["timer_fired"],
            oom_killed=oom,
            wall_seconds=step["wall_seconds"],
            cpu_seconds=step["cpu_seconds"],
            memory_peak_bytes=int(peak) if peak.isdigit() else None,
            facts={
                "output_chars": step["output_chars"],
                "output_sha256": step["output_sha256"],
                "timer_fired": step["timer_fired"],
                "child_exit_seen_first": step["child_exit_seen_first"],
                "peak_rss_kb": step["peak_rss_kb"],
                "memory_events_local_before": cgroup["memory_events_local"],
                "memory_events_local_after": after,
                "stack_soft_kb": soft,
                "stack_hard_kb": hard,
                "cgroup": cgroup,
                "samples": sampler.count,
                "sample_parts": sampler.parts,
            },
            **known,
        )
        self.log(f"run {rid}: exit status {step['exit_status']}, time cap {step['timer_fired']}, oom {oom}, wall "
                 f"{step['wall_seconds']} s, cpu {step['cpu_seconds']} s, memory.peak {record['memory_peak_bytes']}")
        self._write(pod_dir, record)
        return self._upload(pod_dir, prefix)

    def _leaf_refusal(self, leaf: str | None, cgroup: Mapping, memory: int) -> str | None:
        """5.3's step 3: the leaf made, ``memory.max`` read back as the cap, ``memory.swap.max`` as 0, and its
        ``memory.events.local`` counters readable (the OOM kill is read from them)."""
        if not leaf or not cgroup.get("made"):
            return "cgroup: not made"
        for key, want in (("memory_max", str(memory)), ("memory_swap_max", "0")):
            read = cgroup.get(key)
            shown = read.strip() if isinstance(read, str) else None
            if shown != want:
                return f"cgroup: {key.replace('_', '.')} reads {json.dumps(shown)}"
        events = cgroup.get("memory_events_local")
        if not isinstance(events, str) or self.runner.setup_gate.local_oom_counts(events) is None:
            return "cgroup: no counters"
        return None

    def _put_part(self, prefix: str, run_work: str, number: int, text: str) -> None:
        local = os.path.join(run_work, f"samples-{number:06d}.jsonl")
        with open(local, "w", encoding="utf-8") as handle:
            handle.write(text)
        self.bucket.put(local, f"{prefix}{self.pod}/samples-{number:06d}.jsonl")

    def _perf_report(self, run_work: str, pod_dir: str, env: dict) -> str:
        data = os.path.join(run_work, PERF_DATA)
        if not os.path.isfile(data):
            return "failed: no perf.data"
        shutil.move(data, os.path.join(pod_dir, PERF_DATA))
        argv = ["perf", "report", "--stdio", "-i", os.path.join(pod_dir, PERF_DATA)]
        try:
            code, out, err = self.host.run(argv, cwd=run_work, env=env, timeout=PERF_REPORT_SECONDS)
        except (OSError, subprocess.TimeoutExpired) as error:
            return f"failed: {type(error).__name__}: {error}"
        with open(os.path.join(pod_dir, PERF_REPORT), "wb") as handle:
            handle.write(out)
        if code != 0:
            lines = [line for line in err.decode("utf-8", "replace").splitlines() if line.strip()]
            return f"failed: exit {code}: {' | '.join(lines[-3:]) or 'no message'}"
        return "ok"

    # --- the Job ----------------------------------------------------------------------------------------------------

    def run(self) -> tuple:
        """Every run in turn: ``(exit code, setup_error)`` for ``end.json``."""
        beater = self.make_beater(self.beat_ended)
        beater.start()
        codes = []
        try:
            for run in self.config["runs"]:
                if self.beat_died.is_set():
                    break
                try:
                    outcome = self.run_one(run)
                except Exception:  # noqa: BLE001 - one run's failure does not stop the next; it has no done.json
                    self.log(f"run {run['run_id']}: failed without its records:\n{traceback.format_exc()}")
                    outcome = Outcome("failed")
                finally:
                    handle, self._log_file = self._log_file, None
                    if handle is not None:
                        handle.close()
                codes.append({"upload": EXIT_UPLOAD, "unreadable": EXIT_EARLIER, "failed": EXIT_FAILED,
                              "lost": EXIT_BEAT}.get(outcome.kind, EXIT_OK))
        finally:
            with self._lock:
                self._stopping = True
            beater.stop()
        if self.beat_died.is_set():
            self.log(f"the beat thread ended: {self.beat_reason}; no further run")
            return EXIT_BEAT, {"step": "beat", "message": self.beat_reason}
        return next((code for code in _EXIT_ORDER if code in codes), EXIT_OK), None


def main(environ: Mapping[str, str] | None = None, *, transport=None, directory: str = DRIVER_DIR, work: str = WORK,
         reports_work: str = podreport.WORK) -> int:
    environ = os.environ if environ is None else environ
    transport = transport or podreport.HttpTransport()

    def say(text: str) -> None:
        print(f"[check_run {_now()}] {text}", flush=True)

    try:
        reporter = podreport.Reporter.from_environ(environ, transport, work=reports_work)
    except podreport.Refused as refusal:
        say(f"refused before any work: {refusal}")
        return EXIT_REFUSED
    try:
        reporter.start()
    except (podreport.Refused, podreport.WriteFailed) as failure:
        say(f"start.json not written, so no run starts: {failure}")
        return EXIT_FAILED
    try:
        config = parse_config(environ.get(CONFIG_ENV))
        planted, probe = planted_mode(environ), probe_build(environ)
    except ConfigRefused as refusal:
        say(f"refused: {refusal}; no run starts")
        reporter.end(EXIT_REFUSED, {"step": "config", "message": str(refusal)})
        return EXIT_REFUSED
    runner, refused = driver(directory, config)
    job = CheckJob(config, environ=environ, reporter=reporter, bucket=GcsBucket(runner, reporter.client),
                   host=PodHost(runner) if runner is not None else None, runner=runner, driver_refused=refused,
                   metadata=transport.metadata, work=work, planted=planted, probe=probe)
    code, setup_error = job.run()
    if planted == "no-end":
        say(f"planted no-end: no end.json (exit {code})")
        return code
    try:
        reporter.end(code, setup_error)
    except (podreport.Refused, podreport.WriteFailed) as failure:
        say(f"end.json not written: {failure}")
    return code


if __name__ == "__main__":
    sys.exit(main())
