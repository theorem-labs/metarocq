#!/usr/bin/env python3
"""The reading of the pre-force census (plan v31, G1 census, rows V1 to V10; plan v35, V4's same-day calibration,
rows C1 to C15; ``bench/PROBE.md``, "The pre-force census"): :func:`summary` gives each run's census counts and what
is unknown about them, :func:`compare_control` compares a DIAG run with F's runs of the same object, and the command
writes both from two explicit run indexes:

```sh
python3 bench/preforce_read.py --input DIAG_INDEX --baseline F_INDEX --out NEW_DIR
```

Both read ``probe_read``'s normalized reads (``read_probe``, or ``read_native_capture`` for a native capture), never
the probe lines themselves. A count is used only from a valid snapshot: not pending, no fault, no overflow, its totals
held (``probe_read`` refuses a line whose totals do not hold without a fault or an overflow). Everything else is
listed as unknown with its cause, and nothing missing is filled with a zero.

**Run index.** A JSON object of format 1, ``{"format": 1, "f_rows": <null or {"path", "sha256"}>, "runs": [...]}``,
or of format 2, ``{"format": 2, "f_rows", "node_facts": [{"path", "sha256"}, ...], "runs": [...]}``, with exactly
those keys. It lists each run explicitly; the command never finds a run by a directory glob, so the index is the
whole denominator, missing runs included. Each run has a role (:data:`ROLES`), and is one of:

- ``{"run_id", "sample", "dir", "files"}``, role ``probe``: a check run's pod directory. ``files`` names each file to
  read with its sha256: ``record.json`` and ``output.txt``, and the samples, either ``samples.jsonl`` or the parts
  ``samples-<n>.jsonl`` (read in the order of ``n``), or none. The read is ``probe_read.read_or_refusal``'s, and a
  read must name the run id and sample the index gives; ``check_run.read_record`` of the same record bytes is kept
  as its ``record``.
- ``{"f_run", "dir", "files"}``, role ``f_plain``: F's historical run of an object (BET-1402's, the private store's
  ``f-runs/``): ``files`` is ``output.txt`` alone, and the index's ``f_rows`` file (``check_run.read_f_rows``) gives
  F's row, whose run id is ``f_run`` and whose pod is the directory's name.
- ``{"f_control_run", "sample", "dir", "files"}``, role ``f_control``, format 2 only: a same-day run of F's build
  without the probe, V4's wall reference. ``f_control_run`` is its canonical run id; ``files`` is exactly
  ``record.json`` and ``output.txt``. The record is checked first as a JSON object of a format and key set of
  ``check_run.RECORD_KEYS_BY_FORMAT``, of the index's run id, sample and pod, of F's build and tarball, probe false,
  and naming the run id's object, kind, profile and cap; its output must hold no probe line. It is never given to
  ``probe_read``. A wall that ``check_run._number`` does not take (null, a bool, text, negative, not finite) leaves it
  unknown with that cause (C9); else ``check_run.read_record`` of the same bytes is its validated value, and its
  verdict is BET-1402's T1 rule's.
- ``{"run_id", "sample", "missing"}``, ``{"f_run", "missing"}`` or ``{"f_control_run", "sample", "missing"}``: a run of
  the denominator with no directory, ``missing`` saying why (skipped, lost, or two finished pods not settled: C8).

``node_facts`` pins the sources of the nodes' instance types, ``node_types``' JSONL snapshots or its hand TSV (no
default), each read by its sha256 and its syntax checked by ``node_types.entries``. A format-1 index has none, so it
can supply no V4 wall. A path is the index file's folder's when relative. Refused (:class:`Refused`, C7), so that the
command reads nothing: an index of another form, a file whose bytes are not of the index's sha256 or that does not
read, a malformed node source or two of one name with other bytes (across the two indexes too), a run listed twice, a
read or record that names another run, an F row of another run, a control that is not F's plain control. A read that
``probe_read`` refuses, or an output that is not UTF-8, stays in the result as that run's unknown cause.

**Summary** (:func:`summary`, rows V5 to V10). One entry per run, in the index's order, each with its own identity
(V10: runs, samples and conversions are never added together, and heap addresses and code IDs are no identity of an
input). A run's scopes count each visit once: each declaration's latest snapshot (its end line, else its last
``convert`` or ``gc`` line), and the outside counts of each ``checking`` phase (its end line, or for a phase still
open the last outside snapshot after the last phase end). ``observed`` sums the valid scopes; ``unknown`` lists every
other scope with its cause: no snapshot, a pending snapshot, an observer fault, a counter overflow (V8, V9). The
classes that are not positive (``unknown_code``, ``unknown_environment``, ``invalid_environment``,
``inspection_limit``) and the abnormal cell pairs are listed apart, as counted, never extrapolated to missed visits
(V9). ``finding`` is ``positive`` with its ``free_same_id`` count; ``zero`` only for a complete run (every
declaration ended, no phase open, no lost line) whose every scope is valid, and then for the narrow class in the
observed scope alone (V5); else ``unknown``, with the causes (V8). ``positives`` gives the printed or open
conversions and the declarations with ``free_same_id`` visits, with their seconds, stage and machine answer, and no
saved time or steps (V6). ``open`` gives each open declaration and its open conversion with their counts through the
last captured snapshot, its line and its timing basis (V7).

**Comparison** (:func:`compare_control`, rows V1 to V4). Each declaration is matched by name, position and
occurrence. One complete in both runs is compared on its logical counters (V1): conversions, decisions per stage,
refusals and fuel refusals, machine answers and reasons, steps sum, max and unknown, and stuck heads. Any difference
makes the control invalid, naming both runs and each difference (V2). A declaration complete in only one run, open in
either or absent from one gets no equality claim; it is listed with its state in each run, beside each run's captured
prefix (V3). V4 (:func:`_v4`, its one owner): for an object whose F row is accepted, the DIAG run's output without its
probe lines must be F's historical output byte for byte and its verdict F's (a failure fails V4 whatever the
timing). Its wall D is compared with the wall C of each same-day F control: every control is reported, and one is
eligible only with the same inputs, both arms accepted, and one known UTC date, resolved instance type (from the two
indexes' node sources together, each source named with its kind and age), CPU model and CPU count; 0.9C <= D <= 1.1C
passes, D > 1.1C fails, D < 0.9C is unknown. All eligible controls must pass, none is chosen; with none the wall is
unknown. BET-1402's historical F wall is reported beside it and never enters the predicate. Wall, CPU and memory are
otherwise kept as diagnostic overhead, never required to equal F's.

**Command.** ``--input`` indexes the DIAG runs, ``--baseline`` F's probe runs, historical plain runs and same-day
controls. ``NEW_DIR`` must not exist; the command writes ``summary.json`` (:func:`summary` of the input runs) and
``comparison.json`` (:func:`compare_control` of each input run with each F probe run of its object, F's plain run of
it and every same-day control, or the coverage gap when the baseline has none; ``v4_objects``, each object the input
index names with its V4 statuses; and ``baseline_unread``, each baseline run with no read and its cause), each naming
both indexes and their sha256. Exit 2 and the reason on standard error for a refusal.
"""

from __future__ import annotations

import argparse
import datetime
import hashlib
import json
import re
import sys
from collections import Counter
from collections.abc import Mapping, Sequence
from decimal import Decimal
from pathlib import Path
from typing import NamedTuple

BENCH = Path(__file__).resolve().parent
if __name__ == "__main__":  # run as a script: its siblings are in bench/
    sys.path.insert(1, str(BENCH))

import bet1402  # noqa: E402
import check_run  # noqa: E402
import make_f_rows  # noqa: E402
import node_types  # noqa: E402
import podreport  # noqa: E402
import probe_read as pr  # noqa: E402

#: The index formats and their keys: format 1 (probe runs and F's historical plain runs) and format 2 (also F's
#: same-day plain controls, and the pinned node sources they need).
INDEX_KEYS = {1: frozenset(("format", "f_rows", "runs")), 2: frozenset(("format", "f_rows", "node_facts", "runs"))}
PROBE_RUN_KEYS = frozenset(("run_id", "sample", "dir", "files"))
F_RUN_KEYS = frozenset(("f_run", "dir", "files"))
CONTROL_RUN_KEYS = frozenset(("f_control_run", "sample", "dir", "files"))
#: The roles of a run: a probe run (DIAG's, or F's probe of V1 to V3), a native fold (no record, made by a caller), F's
#: historical plain run (BET-1402's row and output) and F's same-day plain control (V4's wall reference).
ROLES = ("probe", "native", "f_plain", "f_control")
#: F's build, the only build of a plain control (plan v35, V4 fact 2).
F_COMMIT, F_BUILD_SHA256 = make_f_rows.F_COMMIT, make_f_rows.F_BUILD_SHA256
#: V4 fact 1: the record fields both arms of a pair must share, and the four staged driver hashes.
INPUT_FACTS = ("object", "kind", "check_file_sha256", "image_digest", "tree_sha256", "objects_sha256", "argv",
               "profile", "caps", "driver")
DRIVERS = frozenset(("check_run.py", "podreport.py", "runner.py", "setup_gate.py"))
#: V4's two-sided tolerance around the same-day control's wall C: 0.9C <= DIAG <= 1.1C.
LOW, HIGH = Decimal("0.9"), Decimal("1.1")
UNRECORDED = "load, concurrent work and cache state: unknown, no record holds them"
_SHA256 = re.compile(r"[0-9a-f]{64}")
_SAMPLE_PART = re.compile(r"samples-([0-9]+)\.jsonl")
#: The time a node source holds in its name (``node_types``' snapshot names and its hand TSV's).
_SOURCE_TIMES = ((re.compile(r"([0-9]{8}T[0-9]{6}Z)\.jsonl"), "%Y%m%dT%H%M%SZ", "snapshot"),
                 (re.compile(r"node-types-([0-9]{8}T[0-9]{4}Z)\.tsv"), "%Y%m%dT%H%MZ", "hand TSV"))
#: V5: what a zero means.
ZERO_SCOPE = ("zero only for the narrow class free_same_id in the observed scope: no structural code equality across "
              "different IDs, unused variables, convertible environment slots, inline slots, other conversion sites or "
              "unobserved tails is excluded, and no general lost-sharing rejection follows")
#: V9: the classes of a suspension pair that are not the positive class and not a definite mismatch, and the cell
#: kinds that are abnormal states (P2), never a match.
UNKNOWN_CLASSES = ("unknown_code", "unknown_environment", "invalid_environment", "inspection_limit")
ABNORMAL_CELLS = ("busy", "fwd", "missing")
#: V1: the logical counters of a completed declaration.
LOGICAL = ("n", "decided", "refused", "refused_fuel", "answers", "why", "steps_sum", "steps_max", "steps_unknown",
           "stuck")


class Refused(ValueError):
    """An index or a comparison that cannot be read: the message names the input."""


class Run(NamedTuple):
    """One run of an index, of one of :data:`ROLES`: ``identity`` as its index names it; ``read``, ``probe_read``'s
    read or native fold (probe and native runs), or None; ``row``, F's historical row (``f_plain``), else None;
    ``record``, ``check_run.read_record`` of the run's ``record.json`` bytes (probe runs with a record that reads, and
    ``f_control``, the validated plain-control value), else None; ``cause``, why it has no read or no usable record
    (``missing: ...``, ``refused: ...``, ``unknown: ...``), else None; ``output``, its raw output text, or None."""

    role: str
    identity: dict
    read: dict | None = None
    row: dict | None = None
    record: dict | None = None
    cause: str | None = None
    output: str | None = None


class Index(NamedTuple):
    """A read index: its runs in order, its sha256, its format, and its pinned node sources (format 2), each source's
    bytes by its file name, their syntax checked by ``node_types.entries``."""

    runs: list
    sha256: str
    format: int
    node_facts: dict


# --- the index --------------------------------------------------------------------------------------------------------


def _sha256(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def _file(path: Path, sha256: str) -> bytes:
    try:
        data = path.read_bytes()
    except OSError as error:
        raise Refused(f"{path}: unreadable: {error.strerror or error}") from None
    if _sha256(data) != sha256:
        raise Refused(f"{path}: sha256 {_sha256(data)}, not the index's {sha256}")
    return data


def _files(entry: Mapping, where: str, role: str) -> dict:
    if not isinstance(entry["dir"], str) or not entry["dir"]:
        raise Refused(f"{where}: dir is not a path")
    files = entry["files"]
    if not isinstance(files, dict) or not all(isinstance(name, str) and isinstance(digest, str)
                                              and _SHA256.fullmatch(digest) for name, digest in files.items()):
        raise Refused(f"{where}: files is not an object of file names and sha256")
    names = set(files)
    fixed = {"f_plain": {check_run.OUTPUT}, "f_control": {check_run.RECORD, check_run.OUTPUT}}.get(role)
    if fixed is not None:
        if names != fixed:
            raise Refused(f"{where}: files are {sorted(names)}, not {sorted(fixed)}")
        return files
    if not {check_run.RECORD, check_run.OUTPUT} <= names:
        raise Refused(f"{where}: files lack {check_run.RECORD} or {check_run.OUTPUT}")
    samples = names - {check_run.RECORD, check_run.OUTPUT}
    if not (samples <= {"samples.jsonl"} or all(_SAMPLE_PART.fullmatch(name) for name in samples)):
        raise Refused(f"{where}: files {sorted(samples)} are not samples.jsonl alone or samples-<n>.jsonl parts")
    return files


def _text(data: bytes) -> str | None:
    try:
        return data.decode("utf-8")
    except UnicodeDecodeError:
        return None


def _record(data: bytes) -> dict | None:
    """``check_run.read_record`` of a probe run's record bytes, or None when they do not read (``read_probe`` gives
    the cause)."""
    try:
        return check_run.read_record(data)
    except ValueError:
        return None


def _probe_run(entry: Mapping, folder: Path, where: str) -> Run:
    if not isinstance(entry["run_id"], str) or check_run.parse_run_id(entry["run_id"]) is None:
        raise Refused(f"{where}: run_id {entry['run_id']!r} is not a check run's")
    try:
        check_run.check_identity(entry["run_id"], entry["sample"])
    except ValueError as error:
        raise Refused(f"{where}: {error}") from None
    identity = {"run_id": entry["run_id"], "sample": entry["sample"]}
    if "missing" in entry:
        return Run("probe", identity, cause=f"missing: {entry['missing']}")
    files = _files(entry, where, "probe")
    directory = folder / entry["dir"]
    identity.update(dir=str(directory), files=files)
    data = {name: _file(directory / name, digest) for name, digest in files.items()}
    record = _record(data[check_run.RECORD])
    output = _text(data[check_run.OUTPUT])
    if output is None:
        return Run("probe", identity, record=record, cause=f"refused: {check_run.OUTPUT} is not UTF-8")
    parts = sorted((name for name in data if _SAMPLE_PART.fullmatch(name)),
                   key=lambda name: int(_SAMPLE_PART.fullmatch(name).group(1)))
    samples = [_text(data[name]) for name in ([name for name in data if name == "samples.jsonl"] or parts)]
    if None in samples:
        return Run("probe", identity, record=record, cause="refused: the samples are not UTF-8", output=output)
    read = pr.read_or_refusal(output, "".join(samples), data[check_run.RECORD])
    if "refused" in read:
        return Run("probe", identity, record=record, cause=f"refused: {read['refused']}", output=output)
    if (read["run_id"], read["sample"]) != (entry["run_id"], entry["sample"]):
        raise Refused(f"{where}: its record is of run {read['run_id']} sample {read['sample']}, not the index's")
    return Run("probe", identity, read, record=record, output=output)


def _f_run(entry: Mapping, folder: Path, where: str, rows: Mapping | None) -> Run:
    if not isinstance(entry["f_run"], str) or not entry["f_run"]:
        raise Refused(f"{where}: f_run is not a run id")
    identity = {"f_run": entry["f_run"]}
    if "missing" in entry:
        return Run("f_plain", identity, cause=f"missing: {entry['missing']}")
    files = _files(entry, where, "f_plain")
    directory = folder / entry["dir"]
    identity.update(dir=str(directory), files=files)
    if rows is None:
        raise Refused(f"{where}: an F run, and the index names no f_rows")
    row = next((row for row in rows.values() if row["run_id"] == entry["f_run"]), None)
    if row is None or row["pod"] != directory.name:
        raise Refused(f"{where}: f_rows has no row of run {entry['f_run']} in pod {directory.name}")
    output = _text(_file(directory / check_run.OUTPUT, files[check_run.OUTPUT]))
    if output is None:
        return Run("f_plain", identity, row=row, cause=f"refused: {check_run.OUTPUT} is not UTF-8")
    return Run("f_plain", identity, row=row, output=output)


def _control_doc(data: bytes, where: str) -> dict:
    """A plain control's record decoded, as a JSON object of a format ``check_run.read_record`` reads with exactly
    that format's keys (C7 otherwise)."""
    try:
        doc = json.loads(data)
    except ValueError:
        raise Refused(f"{where}: record.json is not JSON") from None
    if not isinstance(doc, dict):
        raise Refused(f"{where}: record.json is not a JSON object")
    fmt = doc.get("format")
    if type(fmt) is not int or fmt not in check_run.RECORD_KEYS_BY_FORMAT:
        raise Refused(f"{where}: record.json is not a record of check_run's form: format {fmt!r}")
    want = check_run.RECORD_KEYS_BY_FORMAT[fmt]
    if set(doc) != want:
        raise Refused(f"{where}: record.json's keys are not those of format {fmt}: missing {sorted(want - set(doc))}, "
                      f"extra {sorted(set(doc) - want)}")
    return doc


def _control_run(entry: Mapping, folder: Path, where: str) -> Run:
    """F's same-day plain control (the module docstring, "Run index"): its identity, build and probe role checked
    first and refused when they are not F's plain control's (C7); then a wall that ``check_run._number`` does not take
    leaves it unknown (C9); then ``check_run.read_record`` of the same bytes is its validated value."""
    run_id, sample = entry["f_control_run"], entry["sample"]
    try:
        parsed = check_run.check_identity(run_id, sample)
    except ValueError as error:
        raise Refused(f"{where}: {error}") from None
    identity = {"f_control_run": run_id, "sample": sample}
    if "missing" in entry:
        return Run("f_control", identity, cause=f"missing: {entry['missing']}")
    files = _files(entry, where, "f_control")
    directory = folder / entry["dir"]
    identity.update(dir=str(directory), files=files)
    data = _file(directory / check_run.RECORD, files[check_run.RECORD])
    output = _text(_file(directory / check_run.OUTPUT, files[check_run.OUTPUT]))
    if output is None:
        raise Refused(f"{where}: {check_run.OUTPUT} is not UTF-8")
    if any(line.startswith(pr.PREFIX) for line in output.split("\n")):
        raise Refused(f"{where}: probe lines in a plain control's {check_run.OUTPUT}")
    doc = _control_doc(data, where)
    recorded = (doc["run_id"], doc["sample"] if doc["format"] == check_run.RECORD_FORMAT else 1)
    if recorded != (run_id, sample):
        raise Refused(f"{where}: its record is of run {recorded[0]} sample {recorded[1]}, not the index's")
    if doc["pod"] != directory.name:
        raise Refused(f"{where}: its record is of pod {doc['pod']!r}, not of its folder {directory.name}")
    if (doc["build_commit"], doc["build_sha256"]) != (F_COMMIT, F_BUILD_SHA256):
        raise Refused(f"{where}: build {doc['build_commit']!r} with tarball {doc['build_sha256']!r} is not F's build "
                      f"({F_COMMIT}, {F_BUILD_SHA256})")
    if doc["probe"] is not False:
        raise Refused(f"{where}: probe is {json.dumps(doc['probe'])}: a plain control runs without the probe")
    caps = doc["caps"] if isinstance(doc["caps"], dict) else {}
    for field, named, given in (("commit", parsed.commit12, str(doc["build_commit"])[:12]),
                                ("object", parsed.object, doc["object"]), ("kind", parsed.kind, doc["kind"]),
                                ("declaration", "none", "none" if doc["declaration"] is None else doc["declaration"]),
                                ("profile", parsed.profile, doc["profile"]),
                                ("time cap", parsed.cap, caps.get("time_seconds"))):
        if named != given:
            raise Refused(f"{where}: its record's {field} {given!r} contradicts its run id {run_id}")
    if check_run.rocq_ran(doc) and not check_run._number(doc["wall_seconds"]):
        return Run("f_control", identity, cause=f"unknown: wall_seconds {doc['wall_seconds']!r} is not a number of 0 "
                                                "or more", output=output)
    try:
        record = check_run.read_record(data)
    except ValueError as error:
        raise Refused(f"{where}: record.json does not read: {error}") from None
    return Run("f_control", identity, record=record, output=output)


def _node_facts(index: Mapping, folder: Path, path: Path) -> dict:
    """A format-2 index's node sources (``{path, sha256}`` each), by file name, their syntax checked (C7)."""
    sources = index["node_facts"]
    if not isinstance(sources, list):
        raise Refused(f"{path}: node_facts is not a list")
    found: dict = {}
    for number, source in enumerate(sources, 1):
        if not isinstance(source, dict) or set(source) != {"path", "sha256"} or not isinstance(source["path"], str) \
                or not isinstance(source["sha256"], str) or not _SHA256.fullmatch(source["sha256"]):
            raise Refused(f"{path}: node_facts {number} is not {{path, sha256}}")
        _add_source(found, Path(source["path"]).name, _file(folder / source["path"], source["sha256"]))
    try:
        node_types.entries(found)
    except node_types.Refused as error:
        raise Refused(f"{path}: node_facts: {error}") from None
    return found


def _add_source(found: dict, name: str, data: bytes) -> None:
    if found.setdefault(name, data) != data:
        raise Refused(f"two node sources named {name} hold other bytes")


def read_index(path: Path) -> Index:
    """The index at ``path`` (the module docstring): its runs in order, its sha256, format and node sources."""
    try:
        data = path.read_bytes()
        index = json.loads(data)
    except (OSError, ValueError) as error:
        raise Refused(f"{path}: not a readable JSON index: {error}") from None
    fmt = index.get("format") if isinstance(index, dict) else None
    if type(fmt) is not int or fmt not in INDEX_KEYS or set(index) != INDEX_KEYS[fmt] \
            or not isinstance(index["runs"], list):
        raise Refused(f"{path}: not an index {{format: 1, f_rows, runs: [...]}} or {{format: 2, f_rows, node_facts, "
                      "runs: [...]}")
    folder = path.parent
    rows = None
    if index["f_rows"] is not None:
        source = index["f_rows"]
        if not isinstance(source, dict) or set(source) != {"path", "sha256"} or not isinstance(source["path"], str) \
                or not isinstance(source["sha256"], str):
            raise Refused(f"{path}: f_rows is not null or {{path, sha256}}")
        try:
            rows = check_run.read_f_rows(_file(folder / source["path"], source["sha256"]))
        except ValueError as error:
            raise Refused(f"{path}: f_rows does not read: {error}") from None
    node_facts = _node_facts(index, folder, path) if fmt == 2 else {}
    runs, seen = [], set()
    for number, entry in enumerate(index["runs"], 1):
        where = f"{path}: run {number}"
        keys = set(entry) if isinstance(entry, dict) else set()
        if "missing" in keys and (not isinstance(entry["missing"], str) or not entry["missing"].strip()):
            raise Refused(f"{where}: missing does not say why")
        if keys in (PROBE_RUN_KEYS, {"run_id", "sample", "missing"}):
            run = _probe_run(entry, folder, where)
        elif keys in (F_RUN_KEYS, {"f_run", "missing"}):
            run = _f_run(entry, folder, where, rows)
        elif fmt == 2 and keys in (CONTROL_RUN_KEYS, {"f_control_run", "sample", "missing"}):
            run = _control_run(entry, folder, where)
        else:
            raise Refused(f"{where}: keys {sorted(keys)} are not a run's, an F run's, a missing run's or (format 2) "
                          "a plain control's")
        key = (run.role, *(run.identity.get(name) for name in ("run_id", "f_run", "f_control_run", "sample")))
        if key in seen:
            raise Refused(f"{where}: the index lists this run twice")
        seen.add(key)
        runs.append(run)
    return Index(runs, _sha256(data), fmt, node_facts)


def node_union(*indexes: Index) -> dict:
    """The node sources of several indexes together, by file name; :class:`Refused` for two of one name that hold
    other bytes."""
    found: dict = {}
    for index in indexes:
        for name, data in index.node_facts.items():
            _add_source(found, name, data)
    return found


# --- the summary (V5 to V10) ------------------------------------------------------------------------------------------


def _invalid(counts: Mapping) -> str | None:
    """Why a counter object is no valid evidence (a fault or an overflow), or None."""
    causes = []
    if counts["faults"]:
        causes.append(f"observer fault: {counts['faults']} of its {counts['visits']} visits")
    if counts["overflow"]:
        causes.append("counter overflow")
    return "; ".join(causes) or None


def _cause(envelope: Mapping | None, scope: str) -> str | None:
    """Why the ``scope`` counts of a snapshot are unknown or invalid, or None for a valid one."""
    if envelope is None:
        return "no census snapshot"
    if envelope["pending"]:
        return "pending snapshot: the observer's update was running"
    return _invalid(envelope[scope])


def _scopes(read: Mapping) -> list[dict]:
    """The scopes of a format-4 read that count each visit once (the module docstring), each with where it is, its
    snapshot's envelope and the scope's key in it."""
    scopes = [{"where": {"scope": "declaration", "name": d["name"], "pos": d["pos"], "start_line": d["start_line"],
                         "line": d["preforce_line"], "complete": d["end_line"] is not None},
               "envelope": d["preforce"], "key": "declaration"} for d in read["declarations"]]
    for phase in read["phases"]:
        if phase["phase"] == "checking":
            scopes.append({"where": {"scope": "outside", "phase_start_line": phase["start_line"],
                                     "line": phase["end_line"], "complete": True},
                           "envelope": phase["preforce"], "key": "outside"})
    if "checking" in read["open_phases"]:
        last_end = max((phase["end_line"] for phase in read["phases"]), default=0)
        outside = read["preforce"]["outside"]
        snapshot = outside if outside is not None and outside["line"] > last_end else None
        scopes.append({"where": {"scope": "outside", "phase_start_line": None,
                                 "line": None if snapshot is None else snapshot["line"], "complete": False},
                       "envelope": None if snapshot is None else snapshot["envelope"], "key": "outside"})
    return scopes


def _add(total: dict | None, counts: Mapping) -> dict:
    if total is None:
        total = {"visits": 0, "cell_pairs": dict.fromkeys(pr.CELL_PAIRS, 0), "classes": dict.fromkeys(pr.CLASSES, 0)}
    total["visits"] += counts["visits"]
    for pair in pr.CELL_PAIRS:
        total["cell_pairs"][pair] += counts["cell_pairs"][pair]
    for name in pr.CLASSES:
        total["classes"][name] += counts["classes"][name]
    return total


def _free(counts: Mapping | None) -> int:
    return counts["classes"]["free_same_id"] if counts else 0


def _valid(envelope: Mapping | None, scope: str) -> Mapping | None:
    """The ``scope`` counts of a snapshot when they are valid evidence, else None."""
    return None if _cause(envelope, scope) is not None else envelope[scope]


def _open_conversion(declaration: Mapping) -> dict | None:
    """The conversion that was running at an open declaration's last captured event, when that event is its last
    ``gc`` line (V7), with that line's counts of it."""
    gc = declaration["last_gc"]
    if declaration["end_line"] is not None or gc is None or gc["conv_stage"] is None \
            or gc["line"] != declaration["timing_line"]:
        return None
    envelope = gc["preforce"]
    return {"line": gc["line"], "conversion_index": envelope["conversion_index"], "conv_stage": gc["conv_stage"],
            "conv_s": gc["conv_s"], "conv_steps": gc["conv_steps"], "counts": _valid(envelope, "conversion"),
            "cause": _cause(envelope, "conversion")}


def _identity(run: Run) -> dict:
    """A run's role and identity as its index names it, and as its read, row or record names it (object, run
    directory, output sha256)."""
    named = {"role": run.role, **run.identity}
    if run.read is not None and "run_id" in run.read:
        named.update({key: run.read[key] for key in ("object", "run_dir", "output_sha256")})
    if run.row is not None:
        named["object"] = run.row["object"]
    if run.role == "f_control" and run.record is not None:
        named["object"] = run.record["object"]
    return named


def _where(scope: Mapping) -> str:
    if scope["scope"] == "declaration":
        return f"declaration {scope['name']} at {scope['pos']} (snapshot line {scope['line']})"
    return f"outside counts of a checking phase (snapshot line {scope['line']})"


def _positives(declarations: Sequence[Mapping]) -> dict:
    """V6: the declarations, and the printed or open conversions, whose valid counts hold ``free_same_id`` visits."""
    positives = {"declarations": [], "conversions": []}
    for d in declarations:
        counts = _valid(d["preforce"], "declaration")
        if _free(counts):
            positives["declarations"].append({
                "name": d["name"], "pos": d["pos"], "line": d["preforce_line"], "complete": d["end_line"] is not None,
                "free_same_id": _free(counts), "visits": counts["visits"], "wall_s": d["wall_s"],
                "timing_basis": d["timing_basis"]})
        for conversion in d["conversions"]:
            counts = _valid(conversion["preforce"], "conversion")
            if _free(counts):
                positives["conversions"].append({
                    "declaration": d["name"], "pos": d["pos"], "line": conversion["line"], "open": False,
                    "conversion_index": conversion["preforce"]["conversion_index"], "s": conversion["s"],
                    "stage": conversion["stage"], "result": conversion["result"],
                    "machine_answer": conversion["machine_answer"], "machine_why": conversion["machine_why"],
                    "steps": conversion["steps"], "free_same_id": _free(counts), "visits": counts["visits"]})
        running = _open_conversion(d)
        if running is not None and _free(running["counts"]):
            positives["conversions"].append({"declaration": d["name"], "pos": d["pos"], "open": True, **running,
                                             "free_same_id": _free(running["counts"])})
    return positives


def _run_summary(run: Run) -> dict:
    out = {"identity": _identity(run), "observed": None, "unknown": [], "unknown_coverage": None,
           "abnormal_cell_pairs": None, "positives": None, "open": None}
    if run.read is None:
        return {**out, "finding": {"kind": "unknown",
                                   "causes": [run.cause or f"no probe lines: a run of role {run.role}"]}}
    read = run.read
    if "preforce" not in read:
        return {**out, "finding": {"kind": "unknown",
                                   "causes": ["no census: a probe format without the pre-force census"]}}
    causes = []
    if read["lost_lines"]:
        causes.append(f"sequence gap: {read['lost_lines']} probe lines lost")
    if read["open_phases"]:
        causes.append(f"phases open at the end: {', '.join(read['open_phases'])}")
    opened = [d for d in read["declarations"] if d["end_line"] is None]
    if opened:
        causes.append(f"declarations open at the end: {len(opened)}")
    observed = None
    for scope in _scopes(read):
        envelope, key = scope["envelope"], scope["key"]
        cause = _cause(envelope, key)
        if cause is None:
            observed = _add(observed, envelope[key])
            continue
        out["unknown"].append({**scope["where"], "cause": cause,
                               "counts": None if envelope is None or envelope["pending"] else envelope[key]})
        causes.append(f"{_where(scope['where'])}: {cause}")
    out.update(observed=observed, positives=_positives(read["declarations"]), open=[{
        "name": d["name"], "pos": d["pos"], "start_line": d["start_line"], "snapshot_line": d["preforce_line"],
        "timing_basis": d["timing_basis"], "timing_line": d["timing_line"], "wall_s": d["wall_s"],
        "counts": _valid(d["preforce"], "declaration"), "cause": _cause(d["preforce"], "declaration"),
        "conversion": _open_conversion(d)} for d in opened])
    if observed is not None:
        out["unknown_coverage"] = {name: observed["classes"][name] for name in UNKNOWN_CLASSES}
        out["abnormal_cell_pairs"] = {pair: count for pair, count in observed["cell_pairs"].items()
                                      if count and set(pair.split("/")) & set(ABNORMAL_CELLS)}
    if _free(observed):
        finding = {"kind": "positive", "free_same_id": _free(observed), "complete": not causes, "causes": causes}
    elif observed is not None and not causes:
        finding = {"kind": "zero", "free_same_id": 0, "scope": ZERO_SCOPE}
    else:
        finding = {"kind": "unknown", "causes": causes or ["no census scope observed"]}
    return {**out, "finding": finding}


def summary(runs: Sequence[Run]) -> dict:
    """V5 to V10 (the module docstring): one entry per run, in order, each with its own identity."""
    return {"runs": [_run_summary(run) for run in runs]}


# --- the comparison (V1 to V4) ----------------------------------------------------------------------------------------


def _by_occurrence(read: Mapping) -> dict:
    """A read's declarations by (name, position, occurrence), the occurrence counting from 1 in the run's order."""
    seen, out = Counter(), {}
    for d in read["declarations"]:
        seen[(d["name"], d["pos"])] += 1
        out[(d["name"], d["pos"], seen[(d["name"], d["pos"])])] = d
    return out


def _logical(declaration: Mapping) -> dict:
    conv, machine = declaration["conv"], declaration["conv"]["machine"]
    return {"n": conv["n"], "decided": {stage: entry["n"] for stage, entry in conv["decided"].items()},
            "refused": conv["refused"], "refused_fuel": conv["refused_fuel"], "answers": machine["answers"],
            "why": machine["why"], "steps_sum": machine["steps_sum"], "steps_max": machine["steps_max"],
            "steps_unknown": machine["steps_unknown"],
            "stuck": sorted([e["name"], e["by"], e["n"]] for e in declaration["stuck"])}


def _state(declaration: Mapping | None) -> str:
    return "absent" if declaration is None else "complete" if declaration["end_line"] is not None else "open"


def _prefix(read: Mapping) -> dict:
    """A run's captured prefix: its completed declarations, the last one, and the open one with its timing basis."""
    done = [d for d in read["declarations"] if d["end_line"] is not None]
    opened = next((d for d in read["declarations"] if d["end_line"] is None), None)
    return {"completed": len(done),
            "last_completed": None if not done else {"name": done[-1]["name"], "pos": done[-1]["pos"],
                                                     "end_line": done[-1]["end_line"]},
            "open": None if opened is None else {"name": opened["name"], "pos": opened["pos"],
                                                 "timing_basis": opened["timing_basis"],
                                                 "timing_line": opened["timing_line"], "wall_s": opened["wall_s"]}}


def _rocq_text(output: str) -> str:
    """An output without its probe lines: what the run printed apart from the probe."""
    return "\n".join(line for line in output.split("\n") if not line.startswith(pr.PREFIX))


def _first_difference(left: str, right: str) -> int | None:
    a, b = left.split("\n"), right.split("\n")
    return next((number for number, (x, y) in enumerate(zip(a, b), 1) if x != y),
                None if len(a) == len(b) else min(len(a), len(b)) + 1)


def _decimal(seconds: float | int) -> Decimal:
    """Seconds as the decimal the record holds: the shortest text that reads back to the same float."""
    return Decimal(repr(seconds))


def _within(wall: float | int, reference: float | int) -> bool:
    """Whether ``wall`` is within the two-sided 10% of a positive ``reference``: 0.9R <= wall <= 1.1R."""
    return LOW * _decimal(reference) <= _decimal(wall) <= HIGH * _decimal(reference)


def _utc(text: object) -> datetime.datetime | None:
    if not isinstance(text, str) or not podreport.TIME.fullmatch(text):
        return None
    try:
        return datetime.datetime.strptime(text, podreport.TIME_FORMAT)
    except ValueError:
        return None


def _source_time(name: str) -> tuple[datetime.datetime | None, str]:
    """The time a node source's name gives, and its kind: ``node_types``' snapshot or the hand TSV."""
    for pattern, form, kind in _SOURCE_TIMES:
        match = pattern.fullmatch(name)
        if match:
            return datetime.datetime.strptime(match.group(1), form), kind
    return None, "source"


def _instance_type(node: object, nodes: Mapping[str, bytes], started, ended) -> dict:
    """A run's node type by ``node_types.lookup`` over the pinned sources (syntax checked by :func:`read_index`):
    ``type``, or None with the lookup's ``cause`` (no source, or conflicting sources: C5), and the ``evidence`` of
    each source that names the node, with its kind, its time and whether it was taken before, during or after the
    run (older evidence is named so)."""
    if not isinstance(node, str) or not node:
        return {"type": None, "cause": "the record names no node", "evidence": []}
    by_source: dict = {}
    for entry in node_types.entries(nodes):
        if entry.node == node:
            by_source.setdefault(entry.snapshot, []).append(entry)
    evidence = []
    for name, entries in by_source.items():
        when, kind = _source_time(name)
        relation = ("unknown" if when is None or started is None or ended is None else "before the run"
                    if when < started else "after the run" if when > ended else "during the run")
        evidence.append({"source": name, "sha256": _sha256(nodes[name]), "kind": kind,
                         "time": None if when is None else when.strftime(podreport.TIME_FORMAT), "relation": relation,
                         "lines": [entry.line for entry in entries],
                         "types": sorted({entry.instance_type for entry in entries if entry.instance_type}),
                         "errors": [entry.error for entry in entries if entry.error]})
    try:
        return {"type": node_types.lookup(node, nodes), "cause": None, "evidence": evidence}
    except node_types.Refused as error:
        return {"type": None, "cause": str(error), "evidence": evidence}


def _t1(doc: Mapping, output: str) -> str | None:
    """A plain control's verdict by BET-1402's T1 (``outcome.run_verdict``, as ``probe_read`` reads a run's), None
    when ``rocq`` did not run."""
    if not check_run.rocq_ran(doc):
        return None
    return bet1402.load("outcome").run_verdict(doc["exit_status"], output, doc["time_cap"], doc["oom_killed"] is True,
                                               True).verdict


def _facts(run: Run, nodes: Mapping[str, bytes], verdict: str | None) -> dict | None:
    """The calibration facts of a run's record (``Run.record``), or None without one: its identity, build and probe
    role, UTC date, node, CPU, resolved instance type, wall, verdict, outcome, inputs and source hashes."""
    doc = run.record
    if doc is None:
        return None
    started, ended = _utc(doc["started_at"]), _utc(doc["ended_at"])
    if started is None or ended is None:
        date, date_cause = None, (f"started_at {doc['started_at']!r} or ended_at {doc['ended_at']!r} is no UTC time "
                                  f"of the form {podreport.TIME_FORMAT}")
    elif started.date() != ended.date():
        date, date_cause = None, f"it runs across UTC midnight, {doc['started_at']} to {doc['ended_at']}"
    else:
        date, date_cause = started.date().isoformat(), None
    cpu = doc.get("node_cpu") or {}
    return {"run_id": doc["run_id"], "sample": doc["sample"], "pod": doc["pod"], "object": doc["object"],
            "build": {"commit": doc["build_commit"], "tarball_sha256": doc["build_sha256"]}, "probe": doc["probe"],
            "started_at": doc["started_at"], "ended_at": doc["ended_at"], "date": date, "date_cause": date_cause,
            "node": doc["node"], "node_cpu": {"model": cpu.get("model"), "cpus": cpu.get("cpus")},
            "instance_type": _instance_type(doc["node"], nodes, started, ended),
            "record_instance_type": doc["instance_type"], "wall_seconds": doc["wall_seconds"], "verdict": verdict,
            "outcome": {key: doc[key] for key in ("exit_status", "time_cap", "oom_killed", "input_refused",
                                                  "setup_failed")},
            "inputs": {key: doc[key] for key in INPUT_FACTS}, "sources": run.identity.get("files")}


def _unknown_or_differs(fact: str, control, diag, cause_control=None, cause_diag=None) -> list[str]:
    """One rejection naming ``fact`` when either arm's value is unknown or the two differ, else none."""
    if control is None or diag is None:
        unknown = [f"the {arm}'s is unknown{f' ({cause})' if cause else ''}" for arm, value, cause in (
            ("control", control, cause_control), ("DIAG run", diag, cause_diag)) if value is None]
        return [f"{fact}: {'; '.join(unknown)}"]
    return [] if control == diag else [f"{fact}: the control's {control!r}, the DIAG run's {diag!r}"]


HISTORICAL_NOTE = "BET-1402's historical F wall: reported beside the calibration, never its timing predicate"


def _v4(diag: Run, f_plain: Run | None, controls: Sequence[Run], nodes: Mapping[str, bytes]) -> dict:
    """V4 (plan v35, "V4: same-day calibration", rows C1 to C15), the one owner of the calibration rule. The output
    and verdict checks stay against BET-1402's historical plain run (its output byte for byte without the probe
    lines, its verdict), and a failure there fails V4 whatever the timing. The timing compares the DIAG wall D with the
    wall C of each same-day F control: a control is eligible only when both arms ran and were accepted, their inputs
    (:data:`INPUT_FACTS`) are equal, and their UTC date, resolved instance type, CPU model and CPU count are known and
    equal; each rejection names its fact. Every eligible control is evaluated, none chosen: 0.9C <= D <= 1.1C passes,
    at both boundaries (the recorded decimals are compared); D > 1.1C fails; D < 0.9C is an unmatched calibration,
    unknown. Timing passes only when there are eligible controls and all pass; any eligible failure fails; else it is
    unknown and the run is held. The historical F wall is reported beside it and never enters the predicate."""
    row = None if f_plain is None else f_plain.row
    if row is not None and row["verdict"]["verdict"] != "accepted":
        return {"applies": False, "status": None, "reason": f"F's row is {row['verdict']['verdict']!r}, not accepted"}
    wall = diag.read["wall_seconds"]
    out: dict = {"applies": True}
    failed: list = []
    if row is None or f_plain.output is None:
        correct = None
        out.update(output=None, verdict=None, historical=None,
                   correctness=f"unknown: {(f_plain.cause if f_plain else None) or 'no historical F row and output'}")
    else:
        rocq = _rocq_text(diag.output)
        out["output"] = {"identical": rocq == f_plain.output,
                         "first_differing_line": _first_difference(f_plain.output, rocq)}
        out["verdict"] = {"f": row["verdict"]["verdict"], "diag": diag.read["ended"]["verdict"]}
        failed = [name for name, ok in (("output", out["output"]["identical"]),
                                         ("verdict", out["verdict"]["f"] == out["verdict"]["diag"])) if not ok]
        correct = not failed
        out["historical"] = {"f_run": row["run_id"], "f_wall_seconds": row["wall_seconds"], "diag_wall_seconds": wall,
                             "within_10_percent": _within(wall, row["wall_seconds"]), "note": HISTORICAL_NOTE}
        out["correctness"] = "pass" if correct else "fail"
    mine = _facts(diag, nodes, diag.read["ended"]["verdict"])
    problems = []
    if mine is None:
        problems.append("diag: the DIAG run's record does not read")
    else:
        if mine["build"]["commit"] == F_COMMIT or mine["probe"] is not True:
            problems.append("diag: the DIAG run is no probe run of its own build")
        if mine["verdict"] != "accepted":
            problems.append(f"diag: the DIAG run's verdict is {mine['verdict']!r}, not accepted")
        if not wall > 0:
            problems.append(f"diag: the DIAG run's wall {wall} s is not positive")
    rows = []
    for control in controls:
        doc = control.record
        facts = None if doc is None else _facts(control, nodes, _t1(doc, control.output))
        rejected = list(problems)
        if facts is None:
            rejected.append(f"unusable: {control.cause}")
        elif not check_run.rocq_ran(doc):
            rejected.append(f"unusable: rocq did not run: {doc['input_refused'] or doc['setup_failed']}")
        elif doc["time_cap"]:
            rejected.append("unusable: it ran to its time cap")
        elif doc["oom_killed"] is True:
            rejected.append("unusable: it was killed out of memory")
        elif facts["verdict"] != "accepted":
            rejected.append(f"unusable: its verdict is {facts['verdict']!r}, not accepted")
        elif not doc["wall_seconds"] > 0:
            rejected.append(f"wall: the control's wall {doc['wall_seconds']} s is not positive")
        if facts is not None and mine is not None:
            for field in INPUT_FACTS:
                rejected += _unknown_or_differs(field, facts["inputs"][field], mine["inputs"][field])
            if not all(isinstance(arm["inputs"]["driver"], dict) and set(arm["inputs"]["driver"]) == DRIVERS
                       for arm in (facts, mine)) and not any(reason.startswith("driver:") for reason in rejected):
                rejected.append("driver: the four staged driver hashes are not both recorded")
            rejected += _unknown_or_differs("date", facts["date"], mine["date"], facts["date_cause"],
                                            mine["date_cause"])
            rejected += _unknown_or_differs("instance type", facts["instance_type"]["type"],
                                            mine["instance_type"]["type"], facts["instance_type"]["cause"],
                                            mine["instance_type"]["cause"])
            rejected += _unknown_or_differs("cpu model", facts["node_cpu"]["model"], mine["node_cpu"]["model"])
            rejected += _unknown_or_differs("cpus", facts["node_cpu"]["cpus"], mine["node_cpu"]["cpus"])
        status = reason = bounds = None
        if not rejected:
            reference, measured = _decimal(doc["wall_seconds"]), _decimal(wall)
            low, high = LOW * reference, HIGH * reference
            bounds = {"low": str(low), "high": str(high)}
            if measured > high:
                status, reason = "fail", (f"the DIAG wall {measured} s is above 1.1 times the control's {reference} s: "
                                          "hold and diagnose; no cause is assigned")
            elif measured < low:
                status, reason = "unknown", (f"the DIAG wall {measured} s is below 0.9 times the control's {reference} "
                                             "s: an unmatched calibration, held; never an optimization success")
            else:
                status, reason = "pass", f"the DIAG wall {measured} s is within {low} to {high} s"
        rows.append({"control": _identity(control), "eligible": not rejected, "rejected": rejected, "facts": facts,
                     "node_names": None if facts is None or mine is None else {
                         "control": facts["node"], "diag": mine["node"], "same": facts["node"] == mine["node"]},
                     "unrecorded": UNRECORDED, "bounds": bounds, "status": status, "reason": reason})
    eligible = [entry["status"] for entry in rows if entry["eligible"]]
    if "fail" in eligible:
        timing = ("fail", "an eligible same-day F control fails: hold and diagnose")
    elif not eligible:
        timing = ("unknown", ("no eligible same-day F control" if rows else "no same-day F control named")
                  + ": the wall is unknown, hold")
    elif "unknown" in eligible:
        timing = ("unknown", "an eligible same-day F control gives an unmatched calibration: hold")
    else:
        timing = ("pass", f"every eligible same-day F control passes ({len(eligible)})")
    if timing[0] == "fail":
        failed.append("wall_seconds")
    out["timing"] = {"status": timing[0], "reason": timing[1], "controls": rows}
    out.update(diag=mine, failed=failed,
               node_sources=[{"name": name, "sha256": _sha256(data)} for name, data in sorted(nodes.items())],
               status="fail" if failed else "pass" if correct and timing[0] == "pass" else "unknown")
    return out


def _three_stages(read: Mapping, who: str) -> None:
    """V1 compares decisions per stage: both runs must have F's three stages (formats 2 and 4), never format 3's."""
    for d in read["declarations"]:
        if d["conv"] is not None and set(d["conv"]["decided"]) != set(pr.STAGES_BY_FORMAT[2]):
            raise Refused(f"{who}'s declaration {d['name']} at {d['pos']} has the stages {sorted(d['conv']['decided'])}, "
                          f"not F's {list(pr.STAGES_BY_FORMAT[2])}")


def compare_control(diag: Run, f_probe: Run | None = None, f_plain: Run | None = None, controls: Sequence[Run] = (),
                    nodes: Mapping[str, bytes] | None = None) -> dict:
    """V1 to V4 (the module docstring): the DIAG run ``diag`` against F's probe run of the same object ``f_probe``
    (V1 to V3), F's historical plain run of it ``f_plain`` and the same-day F controls ``controls`` (V4, :func:`_v4`),
    their node types resolved from ``nodes`` (:func:`node_union`). :class:`Refused` for a control that is not a plain
    F control (C7), a DIAG read that is not a format-4 run's (a native capture names no run or object), F runs of
    another object, or a run of stages other than F's three."""
    for control in controls:
        if control.role != "f_control":
            raise Refused(f"a {control.role} run is not a plain F control: V4's wall reference is F's unprobed "
                          "same-day run")
    out = {"diag": _identity(diag), "f_probe": None if f_probe is None else _identity(f_probe),
           "f_plain": None if f_plain is None else _identity(f_plain), "V1": None, "V2": None, "V3": None, "V4": None,
           "overhead": None}
    if diag.read is None:
        return {**out, "unknown": diag.cause}
    if "preforce" not in diag.read or "run_id" not in diag.read:
        raise Refused("the DIAG read is not a format-4 run's: a native capture names no run or object to compare")
    obj = diag.read["object"]
    _three_stages(diag.read, "the DIAG run")
    if f_plain is not None:
        if f_plain.role != "f_plain":
            raise Refused(f"a {f_plain.role} run is not F's historical plain run")
        if f_plain.row is not None and f_plain.row["object"] != obj:
            raise Refused(f"F's plain run is of {f_plain.row['object']}, not of the DIAG run's object")
    if f_plain is not None or controls:
        out["V4"] = _v4(diag, f_plain, controls, {} if nodes is None else nodes)
    if f_probe is None:
        return out
    if f_probe.read is None:
        return {**out, "V3": {"unknown": f_probe.cause, "prefix": {"f": None, "diag": _prefix(diag.read)}}}
    if f_probe.read.get("object") != obj:
        raise Refused(f"F's probe run is of {f_probe.read.get('object')}, not of the DIAG run's object")
    _three_stages(f_probe.read, "F's run")
    f_decls, diag_decls = _by_occurrence(f_probe.read), _by_occurrence(diag.read)
    compared, differences, coverage = 0, [], []
    for key in [*f_decls, *(key for key in diag_decls if key not in f_decls)]:
        left, right = f_decls.get(key), diag_decls.get(key)
        states = (_state(left), _state(right))
        where = {"name": key[0], "pos": key[1], "occurrence": key[2]}
        if states != ("complete", "complete"):
            coverage.append({**where, "f": states[0], "diag": states[1]})
            continue
        compared += 1
        a, b = _logical(left), _logical(right)
        differences += [{**where, "field": field, "f": a[field], "diag": b[field]} for field in LOGICAL if a[field] != b[field]]
    differing = {(d["name"], d["pos"], d["occurrence"]) for d in differences}
    out["V1"] = {"compared": compared, "equal": compared - len(differing)}
    out["V2"] = {"status": "invalid control" if differences else "valid control" if compared
                 else "no common completed declaration",
                 "differences": differences,
                 "runs": {"f": _identity(f_probe), "diag": _identity(diag)}}
    out["V3"] = {"coverage": coverage, "prefix": {"f": _prefix(f_probe.read), "diag": _prefix(diag.read)}}
    common = [(f_decls[k], diag_decls[k]) for k in f_decls if k in diag_decls
              and _state(f_decls[k]) == _state(diag_decls[k]) == "complete"]
    out["overhead"] = {
        "note": "diagnostic overhead, never required to equal F's, never an A/B measurement",
        **{key: {"f": f_probe.read[key], "diag": diag.read[key]} for key in ("wall_seconds", "cpu_seconds",
                                                                             "memory_peak_bytes")},
        "common_declaration_wall_s": {"f": sum(a["wall_s"] for a, _ in common),
                                      "diag": sum(b["wall_s"] for _, b in common)},
    }
    return out


# --- the command ------------------------------------------------------------------------------------------------------


def _object(run: Run) -> str | None:
    """The object of a run: its row's, read's or record's, else its index run id's."""
    if run.row is not None:
        return run.row["object"]
    for doc in (run.read, run.record):
        if doc is not None and doc.get("object") is not None:
            return doc["object"]
    parsed = check_run.parse_run_id(run.identity.get("run_id") or run.identity.get("f_control_run"))
    return None if parsed is None else parsed.object


def comparisons(inputs: Index, baseline: Index) -> list[dict]:
    """:func:`compare_control` of each probe run of the input index with each F probe run of its object, F's
    historical plain run of it and every same-day F control of the baseline, by role (each control is reported, the
    ones of other objects rejected as such), their node types resolved from the two indexes' sources together; a run
    that has no read, whose object the baseline lacks, or that is no probe run gets its coverage gap."""
    nodes = node_union(inputs, baseline)
    controls = [run for run in baseline.runs if run.role == "f_control"]
    out = []
    for diag in inputs.runs:
        if diag.role != "probe":
            out.append({"diag": _identity(diag), "coverage": f"a run of role {diag.role} is no DIAG run to compare"})
            continue
        obj = _object(diag)
        probes = [run for run in baseline.runs if run.role == "probe" and run.read is not None and _object(run) == obj]
        # The index refuses a repeated identity, and F's rows name one run per object: one plain run at most.
        plains = [run for run in baseline.runs if run.role == "f_plain" and _object(run) == obj]
        if diag.read is None or not (probes or plains or controls):
            out.append({"diag": _identity(diag), "coverage": diag.cause or "no F run of this object in the baseline"})
            continue
        for probe in probes or [None]:
            out.append(compare_control(diag, probe, plains[0] if plains else None, controls, nodes))
    return out


def v4_objects(inputs: Index, results: Sequence[Mapping]) -> list[dict]:
    """Each object the input index names (its explicit inventory, missing runs included), in the index's order, with
    the V4 status of each of its comparisons and its own: ``fail`` when one fails, ``pass`` when all pass, ``missing``
    when a named run is absent, ``not applicable`` when F's row takes no V4, else ``unknown``. A summary to read, not a
    gate."""
    found: dict = {}
    for run in inputs.runs:
        found.setdefault(_object(run), [])
    for entry in results:
        diag = entry["diag"]
        obj = diag.get("object")
        if obj is None:
            parsed = check_run.parse_run_id(diag.get("run_id"))
            obj = None if parsed is None else parsed.object
        v4 = entry.get("V4")
        if v4 is not None:
            status = v4["status"] if v4["applies"] else "not applicable"
        else:
            status = "missing" if str(entry.get("coverage") or "").startswith("missing:") else "unknown"
        found.setdefault(obj, []).append({"diag": diag, "status": status})
    out = []
    for obj, runs in found.items():
        statuses = [run["status"] for run in runs]
        overall = ("fail" if "fail" in statuses else "pass" if statuses and set(statuses) == {"pass"} else
                   "missing" if "missing" in statuses else "not applicable"
                   if statuses and set(statuses) == {"not applicable"} else "unknown")
        out.append({"object": obj, "status": overall, "runs": runs})
    return out


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(prog="preforce_read.py", description=__doc__.split("\n\n")[0])
    parser.add_argument("--input", type=Path, required=True, help="the index of the DIAG runs")
    parser.add_argument("--baseline", type=Path, required=True, help="the index of F's runs")
    parser.add_argument("--out", type=Path, required=True, help="a new directory for summary.json and comparison.json")
    args = parser.parse_args(argv)
    try:
        inputs, baseline = read_index(args.input), read_index(args.baseline)
        indexes = {"input_index": {"path": str(args.input), "sha256": inputs.sha256},
                   "baseline_index": {"path": str(args.baseline), "sha256": baseline.sha256}}
        results = comparisons(inputs, baseline)
        documents = {"summary.json": {**indexes, **summary(inputs.runs)},
                     "comparison.json": {**indexes, "comparisons": results, "v4_objects": v4_objects(inputs, results),
                                         "baseline_unread": [{"identity": _identity(run), "cause": run.cause}
                                                             for run in baseline.runs if run.cause is not None]}}
        args.out.mkdir(parents=True)
    except FileExistsError:
        print(f"preforce_read.py: {args.out} exists: give a new directory", file=sys.stderr)
        return 2
    except Refused as refusal:
        print(f"preforce_read.py: {refusal}", file=sys.stderr)
        return 2
    for name, doc in documents.items():
        with open(args.out / name, "xb") as handle:
            handle.write(podreport.dumps(doc))
        print(args.out / name)
    return 0


if __name__ == "__main__":
    sys.exit(main())
