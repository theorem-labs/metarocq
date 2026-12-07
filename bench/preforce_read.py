#!/usr/bin/env python3
"""The reading of the pre-force census (plan v31, G1 census, rows V1 to V10; ``bench/PROBE.md``, "The pre-force
census"): :func:`summary` gives each run's census counts and what is unknown about them, :func:`compare_control`
compares a DIAG run with F's run of the same object, and the command writes both from two explicit run indexes:

```sh
python3 bench/preforce_read.py --input DIAG_INDEX --baseline F_INDEX --out NEW_DIR
```

Both read ``probe_read``'s normalized reads (``read_probe``, or ``read_native_capture`` for a native capture), never
the probe lines themselves. A count is used only from a valid snapshot: not pending, no fault, no overflow, its totals
held (``probe_read`` refuses a line whose totals do not hold without a fault or an overflow). Everything else is
listed as unknown with its cause, and nothing missing is filled with a zero.

**Run index.** A JSON object ``{"format": 1, "f_rows": <null or {"path", "sha256"}>, "runs": [...]}``. It lists each
run explicitly; the command never finds a run by a directory glob, so the index is the whole denominator, missing
runs included. A run is one of:

- ``{"run_id", "sample", "dir", "files"}``: a check run's pod directory. ``files`` names each file to read with its
  sha256: ``record.json`` and ``output.txt``, and the samples, either ``samples.jsonl`` or the parts
  ``samples-<n>.jsonl`` (read in the order of ``n``), or none. The read is ``probe_read.read_or_refusal``'s, and a
  read must name the run id and sample the index gives.
- ``{"f_run", "dir", "files"}``: F's own run of an object (BET-1402's, the private store's ``f-runs/``): ``files`` is
  ``output.txt`` alone, and the index's ``f_rows`` file (``check_run.read_f_rows``) gives F's row, whose run id is
  ``f_run`` and whose pod is the directory's name.
- ``{"run_id", "sample", "missing"}`` or ``{"f_run", "missing"}``: a run of the denominator with no directory,
  ``missing`` saying why.

A path is the index file's folder's when relative. A file whose bytes are not of the index's sha256, an index of
another form, a read that names another run, or an F row of another run is refused (:class:`Refused`): the command
reads nothing then. A read that ``probe_read`` refuses, or an output that is not UTF-8, stays in the result as that
run's unknown cause.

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
prefix (V3). For F's plain run of an object whose row is accepted, the DIAG run's output without its probe lines must
be F's output byte for byte, its verdict F's, and its wall within 10% of F's row (T2's check; V4). Wall, CPU and
memory are kept as diagnostic overhead, never required to equal F's.

**Command.** ``--input`` indexes the DIAG runs, ``--baseline`` F's. ``NEW_DIR`` must not exist; the command writes
``summary.json`` (:func:`summary` of the input runs) and ``comparison.json`` (:func:`compare_control` of each input
run with each F probe run of its object, and F's plain run of it, or the coverage gap when the baseline has none, and
``baseline_unread``, each baseline run with no read and its cause), each naming both indexes and their sha256. Exit 2
and the reason on standard error for a refusal.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import re
import sys
from collections import Counter
from collections.abc import Mapping, Sequence
from pathlib import Path
from typing import NamedTuple

BENCH = Path(__file__).resolve().parent
if __name__ == "__main__":  # run as a script: its siblings are in bench/
    sys.path.insert(1, str(BENCH))

import check_run  # noqa: E402
import podreport  # noqa: E402
import probe_read as pr  # noqa: E402

INDEX_FORMAT = 1
INDEX_KEYS = frozenset(("format", "f_rows", "runs"))
PROBE_RUN_KEYS = frozenset(("run_id", "sample", "dir", "files"))
F_RUN_KEYS = frozenset(("f_run", "dir", "files"))
_SHA256 = re.compile(r"[0-9a-f]{64}")
_SAMPLE_PART = re.compile(r"samples-([0-9]+)\.jsonl")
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
    """One run: ``identity`` as its index names it; ``read``, ``probe_read``'s read or native fold, or None; ``row``,
    F's row for F's plain run, else None; ``cause``, why it has no read (``missing: ...``, ``refused: ...``), else
    None; ``output``, its raw output text, or None."""

    identity: dict
    read: dict | None
    row: dict | None
    cause: str | None
    output: str | None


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


def _files(entry: Mapping, where: str, *, plain: bool) -> dict:
    if not isinstance(entry["dir"], str) or not entry["dir"]:
        raise Refused(f"{where}: dir is not a path")
    files = entry["files"]
    if not isinstance(files, dict) or not all(isinstance(name, str) and isinstance(digest, str)
                                              and _SHA256.fullmatch(digest) for name, digest in files.items()):
        raise Refused(f"{where}: files is not an object of file names and sha256")
    names = set(files)
    if plain:
        if names != {check_run.OUTPUT}:
            raise Refused(f"{where}: files are {sorted(names)}, not [{check_run.OUTPUT!r}]")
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


def _probe_run(entry: Mapping, folder: Path, where: str) -> Run:
    if not isinstance(entry["run_id"], str) or check_run.parse_run_id(entry["run_id"]) is None:
        raise Refused(f"{where}: run_id {entry['run_id']!r} is not a check run's")
    try:
        check_run.check_identity(entry["run_id"], entry["sample"])
    except ValueError as error:
        raise Refused(f"{where}: {error}") from None
    identity = {"run_id": entry["run_id"], "sample": entry["sample"]}
    if "missing" in entry:
        return Run(identity, None, None, f"missing: {entry['missing']}", None)
    files = _files(entry, where, plain=False)
    directory = folder / entry["dir"]
    identity.update(dir=str(directory), files=files)
    data = {name: _file(directory / name, digest) for name, digest in files.items()}
    output = _text(data[check_run.OUTPUT])
    if output is None:
        return Run(identity, None, None, f"refused: {check_run.OUTPUT} is not UTF-8", None)
    parts = sorted((name for name in data if _SAMPLE_PART.fullmatch(name)),
                   key=lambda name: int(_SAMPLE_PART.fullmatch(name).group(1)))
    samples = [_text(data[name]) for name in ([name for name in data if name == "samples.jsonl"] or parts)]
    if None in samples:
        return Run(identity, None, None, "refused: the samples are not UTF-8", output)
    read = pr.read_or_refusal(output, "".join(samples), data[check_run.RECORD])
    if "refused" in read:
        return Run(identity, None, None, f"refused: {read['refused']}", output)
    if (read["run_id"], read["sample"]) != (entry["run_id"], entry["sample"]):
        raise Refused(f"{where}: its record is of run {read['run_id']} sample {read['sample']}, not the index's")
    return Run(identity, read, None, None, output)


def _f_run(entry: Mapping, folder: Path, where: str, rows: Mapping | None) -> Run:
    if not isinstance(entry["f_run"], str) or not entry["f_run"]:
        raise Refused(f"{where}: f_run is not a run id")
    identity = {"f_run": entry["f_run"]}
    if "missing" in entry:
        return Run(identity, None, None, f"missing: {entry['missing']}", None)
    files = _files(entry, where, plain=True)
    directory = folder / entry["dir"]
    identity.update(dir=str(directory), files=files)
    if rows is None:
        raise Refused(f"{where}: an F run, and the index names no f_rows")
    row = next((row for row in rows.values() if row["run_id"] == entry["f_run"]), None)
    if row is None or row["pod"] != directory.name:
        raise Refused(f"{where}: f_rows has no row of run {entry['f_run']} in pod {directory.name}")
    output = _text(_file(directory / check_run.OUTPUT, files[check_run.OUTPUT]))
    if output is None:
        return Run(identity, None, row, f"refused: {check_run.OUTPUT} is not UTF-8", None)
    return Run(identity, None, row, None, output)


def read_index(path: Path) -> tuple[list[Run], str]:
    """The runs of the index at ``path`` (the module docstring), in its order, and the index's sha256."""
    try:
        data = path.read_bytes()
        index = json.loads(data)
    except (OSError, ValueError) as error:
        raise Refused(f"{path}: not a readable JSON index: {error}") from None
    if not isinstance(index, dict) or set(index) != INDEX_KEYS or index["format"] != INDEX_FORMAT \
            or not isinstance(index["runs"], list):
        raise Refused(f"{path}: not an index {{format: {INDEX_FORMAT}, f_rows, runs: [...]}}")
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
        else:
            raise Refused(f"{where}: keys {sorted(keys)} are not a run's, an F run's or a missing run's")
        key = (run.identity.get("run_id"), run.identity.get("sample"), run.identity.get("f_run"))
        if key in seen:
            raise Refused(f"{where}: the index lists this run twice")
        seen.add(key)
        runs.append(run)
    return runs, _sha256(data)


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
    """A run's identity as its index names it, and as its read names it (run id, sample, object, output sha256)."""
    named = dict(run.identity)
    if run.read is not None and "run_id" in run.read:
        named.update({key: run.read[key] for key in ("object", "run_dir", "output_sha256")})
    if run.row is not None:
        named["object"] = run.row["object"]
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
        return {**out, "finding": {"kind": "unknown", "causes": [run.cause or "no probe lines: F's plain run"]}}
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


def _v4(diag: Run, f_plain: Run) -> dict:
    """V4: F's plain run of a fast accepted object against the DIAG run."""
    row = f_plain.row
    if row["verdict"]["verdict"] != "accepted":
        return {"applies": False, "status": None, "reason": f"F's row is {row['verdict']['verdict']!r}, not accepted"}
    if f_plain.output is None or diag.output is None:
        return {"applies": True, "status": "unknown", "reason": f_plain.cause or diag.cause}
    rocq = _rocq_text(diag.output)
    f_wall, wall = row["wall_seconds"], diag.read["wall_seconds"]
    checks = {
        "output": {"identical": rocq == f_plain.output,
                   "first_differing_line": _first_difference(f_plain.output, rocq)},
        "verdict": {"f": row["verdict"]["verdict"], "diag": diag.read["ended"]["verdict"]},
        "wall_seconds": {"f": f_wall, "diag": wall, "within_10_percent": abs(wall - f_wall) * 10 <= f_wall},
    }
    failed = [name for name, ok in (("output", checks["output"]["identical"]),
                                     ("verdict", checks["verdict"]["f"] == checks["verdict"]["diag"]),
                                     ("wall_seconds", checks["wall_seconds"]["within_10_percent"])) if not ok]
    return {"applies": True, "status": "fail" if failed else "pass", "failed": failed, **checks}


def _three_stages(read: Mapping, who: str) -> None:
    """V1 compares decisions per stage: both runs must have F's three stages (formats 2 and 4), never format 3's."""
    for d in read["declarations"]:
        if d["conv"] is not None and set(d["conv"]["decided"]) != set(pr.STAGES_BY_FORMAT[2]):
            raise Refused(f"{who}'s declaration {d['name']} at {d['pos']} has the stages {sorted(d['conv']['decided'])}, "
                          f"not F's {list(pr.STAGES_BY_FORMAT[2])}")


def compare_control(diag: Run, f_probe: Run | None = None, f_plain: Run | None = None) -> dict:
    """V1 to V4 (the module docstring): the DIAG run ``diag`` against F's probe run of the same object ``f_probe``
    (V1 to V3) and F's plain run of it ``f_plain`` (V4). :class:`Refused` for a DIAG read that is not a format-4 run's
    (a native capture names no run or object), F runs of another object, or a run of stages other than F's three."""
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
        if f_plain.row is not None and f_plain.row["object"] != obj:
            raise Refused(f"F's plain run is of {f_plain.row['object']}, not of the DIAG run's object")
        out["V4"] = {"applies": True, "status": "unknown", "reason": f_plain.cause} if f_plain.row is None \
            else _v4(diag, f_plain)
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
    if run.row is not None:
        return run.row["object"]
    return run.read.get("object") if run.read is not None else None


def comparisons(inputs: Sequence[Run], baseline: Sequence[Run]) -> list[dict]:
    """:func:`compare_control` of each input run with each F probe run of its object and F's plain run of it; a run
    whose object the baseline lacks, or that has no read, gets its coverage gap."""
    out = []
    for diag in inputs:
        obj = _object(diag)
        probes = [run for run in baseline if run.row is None and run.read is not None and _object(run) == obj]
        plains = [run for run in baseline if run.row is not None and _object(run) == obj]
        if diag.read is None or (not probes and not plains):
            out.append({"diag": _identity(diag), "coverage": diag.cause or "no F run of this object in the baseline"})
            continue
        for probe in probes or [None]:
            out.append(compare_control(diag, probe, plains[0] if plains else None))
    return out


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(prog="preforce_read.py", description=__doc__.split("\n\n")[0])
    parser.add_argument("--input", type=Path, required=True, help="the index of the DIAG runs")
    parser.add_argument("--baseline", type=Path, required=True, help="the index of F's runs")
    parser.add_argument("--out", type=Path, required=True, help="a new directory for summary.json and comparison.json")
    args = parser.parse_args(argv)
    try:
        inputs, input_sha = read_index(args.input)
        baseline, baseline_sha = read_index(args.baseline)
        indexes = {"input_index": {"path": str(args.input), "sha256": input_sha},
                   "baseline_index": {"path": str(args.baseline), "sha256": baseline_sha}}
        documents = {"summary.json": {**indexes, **summary(inputs)},
                     "comparison.json": {**indexes, "comparisons": comparisons(inputs, baseline),
                                         "baseline_unread": [{"identity": run.identity, "cause": run.cause}
                                                             for run in baseline if run.cause is not None]}}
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
