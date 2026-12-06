"""The reading of a probe run (plan.md v20, 5.4, R1, k1): :func:`read_probe` over a run's ``output.txt``, its samples
and its ``record.json``; :func:`profile_md`, the ``profile.md`` table of T4 from a list of reads.

The probe lines are ``bench/PROBE.md``'s, format 2: ``BET2428-PROBE `` and one JSON object. The reader follows that
file exactly and refuses every probe line it does not describe: an event of another name, a key absent or extra, a
value of another type or out of its list, ``null`` where the table allows none. Lines of Rocq (any line that does not
start with the prefix) are the base's output: the verdict is BET-1402's T1 (``outcome.run_verdict``) over them and
the record. The samples are ``check_run``'s sampler's (``samples.jsonl``, or the parts ``samples-<n>.jsonl`` joined
in order); the record is ``check_run``'s ``record.json``, read by ``check_run.read_record``, its one reader.

A read (plain data, the shape ``x4_record.row17_evidence`` takes): the run (id, sample index, pod, Job, run directory,
object, kind, build commit, how it ended), each declaration that ``check_wf_decls`` started (its seconds, words,
collections, heap, stack, stuck constants and conversions; censored when the cap stopped it, ``ended by`` the verdict
or error when the run ended without a cap, its counters then from its last ``gc`` line). Open declaration times
cover only the last captured observation, not the process's unobserved tail; absent observations remain unknown.
The read also gives the slowest measured declaration and
its share of the run's wall, the declaration the run stopped in, the phases, the samples (or ``no samples``), and the
lost probe lines (gaps of ``seq``). The sample index is the record's (``check_run.read_record``: format 3's own, 1 for
formats 1 and 2), so the read, its run directory and output location, and its rows in :func:`profile_md` each name
one sample.
"""

from __future__ import annotations

import hashlib
import json
import math
import re
from collections.abc import Mapping, Sequence

import bet1402
import capture_diagnostics
import check_run

PREFIX = check_run.PROBE_PREFIX
FORMAT = 2
PHASES = ("quoting", "glue-checking", "translation", "checking")
STAGES = ("syntactic", "machine", "oracle")
STEPS = ("check_fresh", "make_abstract_env_ext", "check_wf_decl", "check_prim_op_decl")
ANSWERS = ("CbnYes", "CbnNoRule", "CbnFail")
WHYS = ("CbnWDepth", "CbnWSteps", "CbnWDangling", "CbnWBusy", "CbnWShape", "CbnWCtx", "CbnWDelta", "CbnWGcDangling",
        "CbnWGcFuel", "CbnWRoots")
STUCK_BY = ("machine", "reducer-axiom", "reducer-prim-partial", "reducer-prim-no-denotation", "reducer-prim-not-literal")
HEAD_KINDS = ("tConst", "tInd", "tConstruct", "tRel", "tVar", "tEvar", "tSort", "tProd", "tLambda", "tLetIn", "tCase",
              "tProj", "tFix", "tCoFix", "tPrim")
SAMPLE_KEYS = frozenset(("at", "seconds", "memory_current", "procs", "gaps"))
#: The private fixture store's member that holds T2's first real probe run (plan 6.2), once the implementer adds it.
REAL_FIXTURE = "probe/first-run/"
_COMMIT = re.compile(r"[0-9a-f]{40}")


class Refused(ValueError):
    """The run cannot be read: the message names the line or the input (5.4's refusals)."""


# --- the form of a probe line (bench/PROBE.md) ------------------------------------------------------------------------


class _Bad(Exception):
    pass


def _int(value: object, *, null: bool = False, positive: bool = False) -> None:
    if value is None and null:
        return
    if isinstance(value, bool) or not isinstance(value, int) or value < (1 if positive else 0):
        raise _Bad(f"{value!r} is not a{' positive' if positive else ''} whole number")


def _num(value: object, *, null: bool = False) -> None:
    if value is None and null:
        return
    if isinstance(value, bool) or not isinstance(value, (int, float)) or not math.isfinite(value):
        raise _Bad(f"{value!r} is not a number")


def _str(value: object, *, null: bool = False, among: Sequence[str] | None = None) -> None:
    if value is None and null:
        return
    if not isinstance(value, str) or (among is not None and value not in among):
        raise _Bad(f"{value!r} is not {'one of ' + ', '.join(among) if among else 'text'}")


def _keys(doc: object, keys: Sequence[str], what: str) -> dict:
    if not isinstance(doc, dict) or set(doc) != set(keys):
        got = sorted(doc) if isinstance(doc, dict) else type(doc).__name__
        raise _Bad(f"{what} has the keys {got}, not {sorted(keys)}")
    return doc


def _head(value: object, *, null: bool) -> None:
    if value is None and null:
        return
    if not isinstance(value, dict) or "kind" not in value:
        raise _Bad(f"a head {value!r} is not {{kind, ...}}")
    kind = value["kind"]
    _str(kind, among=HEAD_KINDS)
    extra = {"tConst": ("name",), "tInd": ("name", "index"), "tConstruct": ("name", "index", "ctor")}.get(kind, ())
    _keys(value, ("kind", *extra), f"a {kind} head")
    if extra:
        _str(value["name"])
    for key in extra[1:]:
        _int(value[key])


def _stuck(value: object, *, null: bool = False) -> None:
    if value is None and null:
        return
    if not isinstance(value, list):
        raise _Bad("stuck is not a list")
    for entry in value:
        _keys(entry, ("name", "by", "n"), "a stuck entry")
        _str(entry["name"])
        _str(entry["by"], among=STUCK_BY)
        _int(entry["n"], positive=True)


def _conv(value: object, *, null: bool = False) -> None:
    if value is None and null:
        return
    conv = _keys(value, ("n", "decided", "refused", "refused_fuel", "stage_s", "machine", "longest"), "conv")
    for key in ("n", "refused", "refused_fuel"):
        _int(conv[key])
    for stage, entry in _keys(conv["decided"], STAGES, "conv.decided").items():
        _keys(entry, ("n", "s"), f"conv.decided.{stage}")
        _int(entry["n"])
        _num(entry["s"])
    for entry in _keys(conv["stage_s"], STAGES, "conv.stage_s").values():
        _num(entry)
    machine = _keys(conv["machine"], ("runs", "answers", "why", "steps_sum", "steps_max", "steps_unknown"), "conv.machine")
    for key in ("runs", "steps_sum", "steps_unknown"):
        _int(machine[key])
    _int(machine["steps_max"], null=True)
    for entry in _keys(machine["answers"], ANSWERS, "conv.machine.answers").values():
        _int(entry)
    if not isinstance(machine["why"], dict):
        raise _Bad("conv.machine.why is not an object")
    for reason, count in machine["why"].items():
        _str(reason, among=WHYS)
        _int(count, positive=True)
    if conv["longest"] is None:
        if conv["n"] != 0:
            raise _Bad("conv.longest is null with n above 0")
    else:
        _keys(conv["longest"], ("s", "stage"), "conv.longest")
        _num(conv["longest"]["s"])
        _str(conv["longest"]["stage"], among=STAGES)


def _proc(doc: dict) -> None:
    _str(doc["proc_error"], null=True)
    for key in ("vm_rss_kb", "vm_hwm_kb", "vm_stk_kb"):
        if doc["proc_error"] is None:
            _int(doc[key])
        elif doc[key] is not None:
            raise _Bad(f"{key} is not null beside proc_error")


_COMMON = ("ev", "seq", "t")
_WORDS = ("minor_words", "major_words", "minor_collections", "major_collections", "heap_words", "top_heap_words")
_PROC = ("vm_rss_kb", "vm_hwm_kb", "vm_stk_kb", "proc_error")
EVENT_KEYS = {
    "probe": (*_COMMON, "format", "pid", "ocaml"),
    "phase-start": (*_COMMON, "phase", "edge", "cpu"),
    "phase-end": (*_COMMON, "phase", "edge", "cpu", "wall_s", "cpu_s", "exn", "outside"),
    "decl-start": (*_COMMON, "name", "pos", "cpu"),
    "decl-end": (*_COMMON, "name", "pos", "result", "failed_at", "wall_s", "cpu_s", "fresh_s", *_WORDS, *_PROC, "stuck",
                 "conv"),
    "convert": (*_COMMON, "decl", "pos", "stage", "result", "fuel", "s", "syntactic_s", "machine_s", "oracle_s",
                "machine_answer", "machine_why", "steps", "lhs_head", "rhs_head", "lhs_whnf_head", "rhs_whnf_head"),
    "gc": (*_COMMON, "phase", "decl", "pos", "decl_s", "decl_conv", "decl_steps", "decl_stuck", "conv_stage", "conv_s",
           "conv_stage_s", "conv_steps", "conv_lhs_head", "conv_rhs_head", *_WORDS, *_PROC),
}


def parse_line(text: str) -> dict:
    """One probe line's object, every field of its event checked against ``bench/PROBE.md``; :class:`_Bad` names the
    first that is not."""
    try:
        doc = json.loads(text[len(PREFIX) :])
    except ValueError as error:
        raise _Bad(f"not JSON: {error}") from None
    if not isinstance(doc, dict) or not isinstance(doc.get("ev"), str):
        raise _Bad("not an object with an ev")
    ev = doc["ev"]
    key = f"phase-{doc.get('edge')}" if ev == "phase" else ev
    if key not in EVENT_KEYS:
        raise _Bad(f"the event {ev!r} (edge {doc.get('edge')!r}) is not one PROBE.md describes")
    _keys(doc, EVENT_KEYS[key], f"a {ev} line")
    _int(doc["seq"])
    _num(doc["t"])
    if ev == "probe":
        _int(doc["format"])
        _int(doc["pid"])
        _str(doc["ocaml"])
    elif ev == "phase":
        _str(doc["phase"], among=PHASES)
        _num(doc["cpu"])
        if key == "phase-end":
            _num(doc["wall_s"])
            _num(doc["cpu_s"])
            _str(doc["exn"], null=True)
            outside = _keys(doc["outside"], ("stuck", "conv"), "outside")
            _stuck(outside["stuck"])
            _conv(outside["conv"])
    elif ev == "decl-start":
        _str(doc["name"])
        _int(doc["pos"])
        _num(doc["cpu"])
    elif ev == "decl-end":
        _str(doc["name"])
        _int(doc["pos"])
        _str(doc["result"], among=("ok", "error"))
        if doc["result"] == "ok":
            if doc["failed_at"] is not None:
                raise _Bad("failed_at is not null for result ok")
        else:
            _str(doc["failed_at"], among=STEPS)
        _num(doc["wall_s"])
        _num(doc["cpu_s"])
        _num(doc["fresh_s"], null=True)
        for word in _WORDS:
            _int(doc[word])
        _proc(doc)
        _stuck(doc["stuck"])
        _conv(doc["conv"])
    elif ev == "convert":
        _str(doc["decl"], null=True)
        _int(doc["pos"], null=True)
        if (doc["decl"] is None) != (doc["pos"] is None):
            raise _Bad("decl and pos are not both null or both set")
        _str(doc["stage"], among=STAGES)
        _str(doc["result"], among=("ok", "refused"))
        if not isinstance(doc["fuel"], bool):
            raise _Bad("fuel is not a bool")
        _num(doc["s"])
        _num(doc["syntactic_s"])
        _num(doc["machine_s"], null=True)
        _num(doc["oracle_s"], null=True)
        _str(doc["machine_answer"], null=True, among=ANSWERS)
        _str(doc["machine_why"], null=True, among=WHYS)
        if doc["machine_why"] is not None and doc["machine_answer"] != "CbnFail":
            raise _Bad("machine_why is set for an answer other than CbnFail")
        _int(doc["steps"], null=True)
        refused = doc["result"] == "refused"
        for side in ("lhs_head", "rhs_head", "lhs_whnf_head", "rhs_whnf_head"):
            _head(doc[side], null=True)
        if refused != (doc["lhs_head"] is not None and doc["rhs_head"] is not None):
            raise _Bad("lhs_head and rhs_head are not set exactly for a refusal")
    else:  # gc
        _str(doc["phase"], null=True, among=PHASES)
        _str(doc["decl"], null=True)
        _int(doc["pos"], null=True)
        _num(doc["decl_s"], null=True)
        _conv(doc["decl_conv"], null=True)
        _int(doc["decl_steps"], null=True)
        _stuck(doc["decl_stuck"], null=True)
        open_decl = doc["decl"] is not None
        for field in ("pos", "decl_s", "decl_conv", "decl_steps", "decl_stuck"):
            if (doc[field] is not None) != open_decl:
                raise _Bad(f"{field} is not set exactly while a declaration is open")
        _str(doc["conv_stage"], null=True, among=STAGES)
        for field in ("conv_s", "conv_stage_s"):
            _num(doc[field], null=True)
        _int(doc["conv_steps"], null=True)
        for side in ("conv_lhs_head", "conv_rhs_head"):
            _head(doc[side], null=True)
        running = doc["conv_stage"] is not None
        for field in ("conv_s", "conv_stage_s", "conv_lhs_head", "conv_rhs_head"):
            if (doc[field] is not None) != running:
                raise _Bad(f"{field} is not set exactly while a conversion runs")
        for word in _WORDS:
            _int(doc[word])
        _proc(doc)
    return doc


# --- the samples ------------------------------------------------------------------------------------------------------


def _kb(value: object) -> int | None:
    """A ``/proc/<pid>/status`` field such as ``1234 kB``: its kB, or None."""
    if isinstance(value, str) and value.endswith(" kB") and value[:-3].strip().isdigit():
        return int(value[:-3].strip())
    return None


def read_samples(samples_text: object) -> dict | str:
    """``no samples`` for absent or empty samples (5.4 row 7); else the count, the gaps, and the largest
    ``memory.current``, ``VmHWM`` and ``VmStk`` of any process. :class:`Refused` names a line of another form."""
    if samples_text is None or (isinstance(samples_text, str) and not samples_text.strip()):
        return "no samples"
    if not isinstance(samples_text, str):
        raise Refused("the samples are not text")
    count, gaps, current, hwm, stk = 0, 0, None, None, None
    for number, line in enumerate(samples_text.splitlines(), 1):
        try:
            doc = json.loads(line)
            _keys(doc, SAMPLE_KEYS, "a sample")
            _str(doc["at"])
            _num(doc["seconds"])
            _int(doc["memory_current"], null=True)
            if not isinstance(doc["gaps"], list) or not all(isinstance(gap, str) for gap in doc["gaps"]):
                raise _Bad("gaps is not a list of text")
            if doc["procs"] is not None and not isinstance(doc["procs"], list):
                raise _Bad("procs is not a list or null")
        except (ValueError, _Bad) as error:
            raise Refused(f"samples line {number} does not read: {error}") from None
        count += 1
        gaps += len(doc["gaps"])
        if doc["memory_current"] is not None:
            current = max(current or 0, doc["memory_current"])
        for proc in doc["procs"] or ():
            status = proc.get("status") if isinstance(proc, dict) else None
            if isinstance(status, dict):
                for key, best in (("VmHWM", "hwm"), ("VmStk", "stk")):
                    value = _kb(status.get(key))
                    if value is not None:
                        if best == "hwm":
                            hwm = max(hwm or 0, value)
                        else:
                            stk = max(stk or 0, value)
    return {"count": count, "gaps": gaps, "memory_current_max": current, "vm_hwm_kb_max": hwm, "vm_stk_kb_max": stk}


# --- the read ---------------------------------------------------------------------------------------------------------


def _record(record: object) -> dict:
    """5.4 row 10: the run's ``record.json`` (``check_run.read_record``), which must name its build commit and show
    that ``rocq`` ran. A diagnostic capture is refused (5.10)."""
    try:
        parsed = json.loads(record) if isinstance(record, bytes) and record else None
    except ValueError:
        parsed = None
    if capture_diagnostics.is_diagnostic_capture(parsed):
        raise Refused("diagnostic capture")
    if record is None or record == b"":
        raise Refused("no record")
    try:
        doc = check_run.read_record(record)
    except ValueError as error:
        raise Refused(f"no record: {error}") from None
    if not isinstance(doc["build_commit"], str) or not _COMMIT.fullmatch(doc["build_commit"]):
        raise Refused("no record: it names no build commit")
    if not check_run.rocq_ran(doc):
        raise Refused(f"no record: rocq did not run ({doc['input_refused'] or doc['setup_failed']})")
    return doc


def _verdict(doc: Mapping, rocq_lines: list[str]):
    """BET-1402's T1 over the run's Rocq lines (the output without its probe lines) and its record."""
    outcome = bet1402.load("outcome")
    return outcome.run_verdict(doc["exit_status"], "\n".join(rocq_lines) + ("\n" if rocq_lines else ""),
                               doc["time_cap"], doc["oom_killed"] is True, True)


def _declaration(start: dict, line: int) -> dict:
    return {"name": start["name"], "pos": start["pos"], "start_line": line, "start_t": start["t"], "end_line": None,
            "result": None, "failed_at": None, "wall_s": None, "cpu_s": None, "fresh_s": None,
            "words": None, "proc": None, "stuck": None, "conv": None, "conversions": [],
            "censored": False, "ended_by": None, "last_gc": None,
            "timing_basis": "no usable timing observation", "timing_line": None, "timing_t": None}


def read_probe(output_text: object, samples_text: object, record: object) -> dict:
    """5.4: the read of one probe run (the module docstring); :class:`Refused` for 5.4's refusals: ``no record`` (row
    10), ``not a probe run`` (row 3), a probe line that does not parse (row 4, naming its line number), an end line
    with no start line or a second start line while one is open (row 5, naming both lines), a conversion line before
    any declaration's start line (row 9), and a diagnostic capture (5.10)."""
    doc = _record(record)
    if not isinstance(output_text, str):
        raise Refused("the output is not text")
    lines = output_text.split("\n")
    probe_lines = [(number, line) for number, line in enumerate(lines, 1) if line.startswith(PREFIX)]
    if not probe_lines:
        raise Refused("not a probe run")
    if doc["probe"] is not True:
        raise Refused("probe lines in a run whose record says it is no probe build")
    rocq_lines = [line for line in lines if not line.startswith(PREFIX)]
    events = []
    for number, line in probe_lines:
        try:
            events.append((number, parse_line(line)))
        except _Bad as error:
            raise Refused(f"probe line {number} does not parse: {error}") from None
    first_number, first = events[0]
    if first["ev"] != "probe" or first["seq"] != 0 or first["format"] != FORMAT:
        raise Refused(f"probe line {first_number} is not the probe line of format {FORMAT} at seq 0")
    declarations, phases, gc_lines, lost = [], [], 0, 0
    open_decl: dict | None = None
    open_phases: dict[str, tuple[int, dict]] = {}
    seen_start = False
    previous_seq = -1
    for number, event in events:
        if event["seq"] <= previous_seq:
            raise Refused(f"probe line {number}: seq {event['seq']} after {previous_seq}")
        lost += event["seq"] - previous_seq - 1
        previous_seq = event["seq"]
        ev = event["ev"]
        if open_decl is not None and ev not in ("probe", "decl-start"):
            elapsed = event["decl_s"] if ev == "gc" and event["decl"] is not None else round(
                event["t"] - open_decl["start_t"], 6)
            if elapsed >= 0:
                open_decl.update(wall_s=elapsed, timing_basis="through last captured event",
                                 timing_line=number, timing_t=event["t"])
        if ev == "probe":
            if number != first_number:
                raise Refused(f"probe line {number}: a second probe line (the first at line {first_number})")
        elif ev == "decl-start":
            if open_decl is not None:
                raise Refused(f"probe lines {open_decl['start_line']} and {number}: two start lines open")
            open_decl = _declaration(event, number)
            declarations.append(open_decl)
            seen_start = True
        elif ev == "decl-end":
            if open_decl is None or (open_decl["name"], open_decl["pos"]) != (event["name"], event["pos"]):
                opened = f"line {open_decl['start_line']}" if open_decl else "no start line"
                raise Refused(f"probe line {number}: an end line of {event['name']} at {event['pos']} with {opened} open")
            open_decl.update(
                end_line=number, result=event["result"], failed_at=event["failed_at"], wall_s=event["wall_s"],
                cpu_s=event["cpu_s"], fresh_s=event["fresh_s"], words={w: event[w] for w in _WORDS},
                proc={p: event[p] for p in _PROC}, stuck=event["stuck"], conv=event["conv"],
                timing_basis="decl-end", timing_line=number, timing_t=event["t"],
            )
            open_decl = None
        elif ev == "convert":
            if not seen_start:
                raise Refused(f"probe line {number}: a conversion line before any declaration's start line")
            if event["decl"] is None:
                if open_decl is not None:
                    raise Refused(f"probe line {number}: a conversion of no declaration while line {open_decl['start_line']} is open")
            elif open_decl is None or (open_decl["name"], open_decl["pos"]) != (event["decl"], event["pos"]):
                raise Refused(f"probe line {number}: a conversion of {event['decl']} at {event['pos']}, not of the open declaration")
            target = open_decl if open_decl is not None else None
            conversion = {key: event[key] for key in EVENT_KEYS["convert"] if key not in _COMMON}
            conversion["line"] = number
            if target is not None:
                target["conversions"].append(conversion)
        elif ev == "gc":
            gc_lines += 1
            if event["decl"] is not None:
                if open_decl is None or (open_decl["name"], open_decl["pos"]) != (event["decl"], event["pos"]):
                    raise Refused(f"probe line {number}: a gc line of {event['decl']} at {event['pos']}, not of the open declaration")
                open_decl["last_gc"] = {key: event[key] for key in EVENT_KEYS["gc"] if key not in ("ev", "seq")} | {"line": number}
        else:  # phase
            if event["edge"] == "start":
                if event["phase"] in open_phases:
                    raise Refused(f"probe line {number}: phase {event['phase']} starts again while open")
                open_phases[event["phase"]] = (number, event)
            else:
                if event["phase"] not in open_phases:
                    raise Refused(f"probe line {number}: phase {event['phase']} ends with no start line")
                started = open_phases.pop(event["phase"])[0]
                phases.append({"phase": event["phase"], "start_line": started, "end_line": number,
                               "wall_s": event["wall_s"], "cpu_s": event["cpu_s"], "exn": event["exn"]})
    verdict = _verdict(doc, rocq_lines)
    capped = doc["time_cap"] is True or doc["oom_killed"] is True
    stopped = None
    if open_decl is not None:
        gc = open_decl["last_gc"]
        if gc is not None:
            open_decl.update(
                words={w: gc[w] for w in _WORDS}, proc={p: gc[p] for p in _PROC}, stuck=gc["decl_stuck"],
                conv=gc["decl_conv"],
            )
        if capped:
            open_decl["censored"] = True
            open_decl["ended_by"] = "time cap" if doc["time_cap"] is True else "memory cap"
        else:
            messages = capture_diagnostics.error_messages("\n".join(rocq_lines))
            open_decl["ended_by"] = f"{verdict.verdict}: {messages[0]}" if messages else verdict.verdict
        stopped = open_decl
    elif declarations and declarations[-1]["result"] == "error":
        stopped = declarations[-1]
    run_wall = doc["wall_seconds"]
    measured = [d for d in declarations if d["wall_s"] is not None]
    slowest = max(measured, key=lambda d: (d["wall_s"], -d["start_line"])) if measured else None
    output_bytes = output_text.encode("utf-8")
    run_dir = check_run.run_dir(doc["run_id"]) + doc["pod"] + "/"
    return {
        "run_id": doc["run_id"], "sample": doc["sample"], "pod": doc["pod"], "job": doc["job"], "object": doc["object"],
        "kind": doc["kind"], "declaration": doc["declaration"], "build_commit": doc["build_commit"], "run_dir": run_dir,
        "output_location": f"gs://{check_run.BUCKET}/{run_dir}{check_run.OUTPUT}",
        "output_sha256": hashlib.sha256(output_bytes).hexdigest(),
        "wall_seconds": run_wall, "cpu_seconds": doc["cpu_seconds"], "memory_peak_bytes": doc["memory_peak_bytes"],
        "node": doc["node"], "instance_type": doc["instance_type"],
        "ended": {"time_cap": doc["time_cap"], "oom_killed": doc["oom_killed"], "exit_status": doc["exit_status"],
                  "verdict": verdict.verdict, "row": verdict.row, "lines": list(verdict.lines)},
        "declarations": declarations,
        "slowest": None if slowest is None else {
            "name": slowest["name"], "pos": slowest["pos"], "wall_s": slowest["wall_s"], "censored": slowest["censored"],
            "share": None if not run_wall else round(slowest["wall_s"] / run_wall, 6),
        },
        "stopped_in": None if stopped is None else {
            "name": stopped["name"], "pos": stopped["pos"], "stuck": stopped["stuck"] or [],
            "censored": stopped["censored"], "ended_by": stopped["ended_by"], "result": stopped["result"],
            "timing_basis": stopped["timing_basis"],
            "quoted": _quoted(lines, stopped),
        },
        "phases": phases, "open_phases": sorted(open_phases), "gc_lines": gc_lines, "lost_lines": lost,
        "samples": read_samples(samples_text),
    }


def _quoted(lines: list[str], declaration: Mapping) -> str:
    """The probe line that holds a stopped declaration's stuck constants: its end line, else its last gc line."""
    number = declaration["end_line"] or (declaration["last_gc"] or {}).get("line")
    return lines[number - 1] if number else ""


def read_or_refusal(output_text: object, samples_text: object, record: object) -> dict:
    """:func:`read_probe`'s read, or ``{"refused": <reason>}`` (``x4_record.row17_evidence`` reads either)."""
    try:
        return read_probe(output_text, samples_text, record)
    except Refused as refusal:
        return {"refused": str(refusal)}


# --- profile.md -------------------------------------------------------------------------------------------------------


def _s(value: object) -> str:
    return "-" if value is None else f"{value:,.3f}"


def _n(value: object) -> str:
    return "-" if value is None else f"{value:,}"


def _stage_of(conv: Mapping | None) -> str:
    """The stage that spent the most seconds of a declaration's conversions, with its seconds."""
    if not conv:
        return "hypothesis: no counters measured"
    stage = max(STAGES, key=lambda name: (conv["stage_s"][name], -STAGES.index(name)))
    return f"{stage} {conv['stage_s'][stage]:,.3f} s"


def _whys(conv: Mapping | None) -> str:
    if not conv:
        return "hypothesis: no counters measured"
    why = conv["machine"]["why"]
    return ", ".join(f"{reason} {count:,}" for reason, count in sorted(why.items(), key=lambda kv: (-kv[1], kv[0]))) or "none"


def _stuck_text(stuck: Sequence | None, limit: int = 5) -> str:
    if stuck is None:
        return "hypothesis: no counters measured"
    return ", ".join(f"{e['name']} ({e['by']}) {e['n']:,}" for e in list(stuck)[:limit]) or "none"


def profile_md(reads: Sequence[Mapping], *, top: int = 10) -> str:
    """T4's ``profile.md`` from reads of :func:`read_probe`: one summary row per run (its object, its sample index, Job
    and run directory, how it ended, the slowest declaration and its share, a censored declaration in progress, the
    stage that spent the most of the slowest declaration's conversions, the machine's failure reasons, its GC
    counters, the peak and the stack, its stuck constants), then per run, under a title that names its run id and
    sample, its ``top`` slowest declarations. Two samples of one run are two rows and two sections, never one. A cause
    with no counters measured is marked ``hypothesis``."""
    out = ["# Profile of the probe runs (plan.md v20, T4, R1)", "",
           "| Object | Sample | Run directory | Job | Ended | Wall s | Declarations | Slowest measured | Seconds | Observed share | Censored "
           "in progress | Stage | Machine reasons | GC (minor/major words, collections, top heap words) | Peak B | "
           "Stack kB | Stuck constants |",
           "| --- | ---: | --- | --- | --- | ---: | ---: | --- | ---: | ---: | --- | --- | --- | --- | ---: | ---: | --- |"]
    for read in reads:
        slow = read["slowest"]
        decl = next((d for d in read["declarations"] if slow and d["name"] == slow["name"] and d["pos"] == slow["pos"]), None)
        censored = next((d for d in read["declarations"] if d["censored"]), None)
        words = decl["words"] if decl else None
        gc = ("hypothesis: no counters measured" if not words else
              f"{words['minor_words']:,} / {words['major_words']:,}, {words['minor_collections']:,} / "
              f"{words['major_collections']:,}, {words['top_heap_words']:,}")
        stack = (decl["proc"] or {}).get("vm_stk_kb") if decl else None
        samples = read["samples"]
        if stack is None and isinstance(samples, Mapping):
            stack = samples["vm_stk_kb_max"]
        ended = read["ended"]["verdict"] + (" (time cap)" if read["ended"]["time_cap"] else "")
        progress = "-" if censored is None else (
            f"{censored['name']}, {_s(censored['wall_s'])} s, censored, {censored['timing_basis']}")
        out.append(" | ".join([
            f"| {read['object']}", str(read["sample"]), read["run_dir"], read["job"], ended, _s(read["wall_seconds"]),
            _n(len(read["declarations"])), "-" if slow is None else slow["name"] + (" (censored)" if slow["censored"] else ""),
            "-" if slow is None else _s(slow["wall_s"]) + (
                f" ({decl['timing_basis']})" if decl["timing_basis"] != "decl-end" else ""),
            "-" if slow is None or slow["share"] is None else f"{slow['share']:.1%}" + (
                f" ({decl['timing_basis']})" if decl["timing_basis"] != "decl-end" else ""),
            progress, _stage_of(decl["conv"] if decl else None), _whys(decl["conv"] if decl else None), gc,
            _n(read["memory_peak_bytes"]), _n(stack), _stuck_text(decl["stuck"] if decl else None) + " |",
        ]))
    for read in reads:
        out += ["", f"## {read['object']}: {read['run_id']}, sample {read['sample']}", "",
                f"Job `{read['job']}`, run directory `gs://{check_run.BUCKET}/{read['run_dir']}`, build "
                f"`{read['build_commit']}`, samples: "
                + (read["samples"] if isinstance(read["samples"], str) else f"{read['samples']['count']} (gaps "
                   f"{read['samples']['gaps']})") + f", lost probe lines: {read['lost_lines']}.", "",
                "| Declaration | Position | Wall s | CPU s | check_fresh s | Ended | Stage | Steps | Stuck constants |",
                "| --- | ---: | ---: | ---: | ---: | --- | --- | ---: | --- |"]
        ranked = sorted(read["declarations"], key=lambda d: (
            d["wall_s"] is None, -d["wall_s"] if d["wall_s"] is not None else 0, d["start_line"]))[:top]
        for d in ranked:
            how = ("censored (" + d["ended_by"] + ")" if d["censored"] else f"ended by {d['ended_by']}" if d["ended_by"]
                   else d["result"] + (f" at {d['failed_at']}" if d["failed_at"] else ""))
            if d["timing_basis"] != "decl-end":
                how += f"; {d['timing_basis']}"
            steps = None
            if d["last_gc"] is not None and d["end_line"] is None:
                steps = d["last_gc"]["decl_steps"]
            elif d["conv"]:
                steps = d["conv"]["machine"]["steps_sum"]
            out.append(f"| {d['name']} | {d['pos']} | {_s(d['wall_s'])} | {_s(d['cpu_s'])} | {_s(d['fresh_s'])} | {how} | "
                       f"{_stage_of(d['conv'])} | {_n(steps)} | {_stuck_text(d['stuck'])} |")
        gc = next((d["last_gc"] for d in read["declarations"] if d["censored"] and d["last_gc"]), None)
        if gc is not None and gc["conv_stage"] is not None:
            out += ["", f"The conversion in progress at the last gc line (probe line {gc['line']}): stage "
                        f"{gc['conv_stage']}, {_s(gc['conv_s'])} s, machine steps {_n(gc['conv_steps'])}, heads "
                        f"{json.dumps(gc['conv_lhs_head'], sort_keys=True)} and {json.dumps(gc['conv_rhs_head'], sort_keys=True)} "
                        "(censored)."]
    return "\n".join(out) + "\n"
