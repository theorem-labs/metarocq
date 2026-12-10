"""The reading of a probe run (plan.md v20, 5.4, R1, k1; format 3: plan.md v27): :func:`read_probe` over a run's
``output.txt``, its samples and its ``record.json``; :func:`read_native_capture` over the probe lines of a native
capture, which has no record; :func:`read_capture_limits`, the recorded native stack and stack cuts of a format-6
capture folder, and :func:`write_stack_cuts`, the core's record of both folders' stack cuts; :func:`profile_md`, the
``profile.md`` table of T4 from a list of reads.

The probe lines are ``bench/PROBE.md``'s: ``BET2428-PROBE `` and one JSON object. A run's first probe line declares
its probe format: historical 2/3, pre-force census 4, shadow diagnostics 5, or finite-fuel portfolio 6. :func:`_fold` binds that
format, and every probe line is read against it alone. The reader refuses every line the format does not describe: an
event of another name, a key absent or extra (so a line of the other format), a value of another type, out of its
list or beyond the float range, ``null`` where the table allows none, and in format 3 an attempt path, total, fuel
flag, result or step count that the line's own attempts contradict. Format 2's events, values and reads are
unchanged, and no budget is invented for its single machine. The probe format is not the format of ``check_run``'s
record, a separate number. Lines of Rocq (any line that does not start with the prefix) are the base's output: the
verdict is BET-1402's T1 (``outcome.run_verdict``) over them and the record. The samples are ``check_run``'s
sampler's (``samples.jsonl``, or the parts ``samples-<n>.jsonl`` joined in order); the record is ``check_run``'s
``record.json``, read by ``check_run.read_record``, its one reader.

Formats 2/3 retain exact historical result shapes. Format 4 retains the frozen PTOOLS census
envelopes. Format 5 retains the header as ``probe``, measured normal/shadow attempts, declaration-local
indices/keys, outside flush epochs and capture-only fuel samples; faults or lost lines refuse its
diagnostic evidence. Format 6 retains five ordered portfolio stages and capture-only bounded entries,
without shadow work or sticky cuts. Native folds, including non-capture ones, still have no grade identity.

Both readers share the fold of the probe lines (:func:`_fold`), which needs no record: each declaration that
``check_wf_decls`` started (its seconds, words, collections, heap, stack, stuck constants and conversions; an open one
takes its counters from its last ``gc`` line), the phases, the ``gc`` lines and the lost probe lines (gaps of
``seq``). Open declaration times cover only the last captured observation, not the process's unobserved tail; absent
observations remain unknown. :func:`read_native_capture` gives the fold alone: no run id, sample, verdict, run
directory or censoring, so ``x4_record.row17_evidence`` takes it for no evidence.

A read of :func:`read_probe` (plain data, the shape ``x4_record.row17_evidence`` takes) adds the run (id, sample
index, pod, Job, run directory, object, kind, build commit, how it ended), each declaration's censoring (censored when
the cap stopped it, ``ended by`` the verdict or error when the run ended without a cap), the slowest measured
declaration and its share of the run's wall, the declaration the run stopped in, and the samples (or ``no samples``).
The sample index is the record's (``check_run.read_record``: format 3's own, 1 for formats 1 and 2), so the read, its
run directory and output location, and its rows in :func:`profile_md` each name one sample.
"""

from __future__ import annotations

import hashlib
import json
import math
import re
from collections.abc import Mapping, Sequence
from dataclasses import dataclass, field
from pathlib import Path
from typing import NamedTuple

import bet1402
import capture_diagnostics
import check_run

PREFIX = check_run.PROBE_PREFIX
#: Formats 2/3 retain their historical output, 4 adds only the frozen pre-force census,
#: 5 adds separately measured shadow diagnostics, and 6 observes the finite-fuel portfolio.
FORMATS = (2, 3, 4, 5, 6)
PHASES = ("quoting", "glue-checking", "translation", "checking")
#: Each format's stages, in the order a conversion runs them: the keys of a conversion aggregate's ``decided`` and
#: ``stage_s``, a ``convert`` line's ``stage``, a ``gc`` line's ``conv_stage``. Format 2 has one machine, whose budget
#: no line records; format 3 has a short and a full machine pass, each with the starting budget it printed.
STAGES_BY_FORMAT = {2: ("syntactic", "machine", "oracle"), 3: ("syntactic", "short-machine", "oracle", "full-machine")}
STAGES_BY_FORMAT[4] = STAGES_BY_FORMAT[2]
STAGES_BY_FORMAT[5] = STAGES_BY_FORMAT[3]
STAGES_BY_FORMAT[6] = ("syntactic", "short-machine", "bounded-oracle", "full-machine", "full-oracle")
MACHINE_STAGES = ("short-machine", "full-machine")
STEPS = ("check_fresh", "make_abstract_env_ext", "check_wf_decl", "check_prim_op_decl")
ANSWERS = ("CbnYes", "CbnNoRule", "CbnFail")
WHYS = ("CbnWDepth", "CbnWSteps", "CbnWDangling", "CbnWBusy", "CbnWShape", "CbnWCtx", "CbnWDelta", "CbnWGcDangling",
        "CbnWGcFuel", "CbnWRoots")
#: Format 3's attempts (PROBE.md, ``convert``): their keys, each stage's answers, the answers on which the schedule goes
#: on to the next stage, and the answers that end a conversion ``ok``. Any other last answer is the full machine's,
#: after which the conversion is refused.
ATTEMPT_KEYS = ("stage", "budget", "answer", "why", "seconds", "steps")
ATTEMPT_ANSWERS = {"syntactic": ("equal", "different"), "short-machine": ANSWERS, "oracle": ("accepted", "error", "fuel"),
                   "full-machine": ANSWERS}
GO_ON = {"syntactic": ("different",), "short-machine": ("CbnNoRule", "CbnFail"), "oracle": ("error", "fuel")}
GO_ON[6] = {"syntactic": ("different",), "short-machine": ("CbnNoRule", "CbnFail"),
            "bounded-oracle": ("error", "fuel"), "full-machine": ("CbnNoRule", "CbnFail"), "full-oracle": ()}
ACCEPTED = ("equal", "CbnYes", "accepted")
_HEADS = ("lhs_head", "rhs_head", "lhs_whnf_head", "rhs_whnf_head")
STUCK_BY = ("machine", "reducer-axiom", "reducer-prim-partial", "reducer-prim-no-denotation", "reducer-prim-not-literal")
HEAD_KINDS = ("tConst", "tInd", "tConstruct", "tRel", "tVar", "tEvar", "tSort", "tProd", "tLambda", "tLetIn", "tCase",
              "tProj", "tFix", "tCoFix", "tPrim")
SAMPLE_KEYS = frozenset(("at", "seconds", "memory_current", "procs", "gaps"))
# Frozen PTOOLS bccb1456 census schema; do not reinterpret its historical observations.
PREFORCE_HEADER = ("preforce_schema", "preforce_env_limit", "preforce_counter_max")
PREFORCE_SCHEMA, PREFORCE_ENV_LIMIT = 1, 256
CELLS = ("susp", "done", "busy", "fwd", "missing")
CELL_PAIRS = tuple(f"{first}/{second}" for first in CELLS for second in CELLS)
CLASSES = ("shape_mismatch", "unknown_code", "free_same_id", "unknown_environment",
           "invalid_environment", "inspection_limit")
COUNTER_KEYS = ("visits", "cell_pairs", "classes", "faults", "overflow")
SCOPES = ("declaration", "conversion", "outside")
ENVELOPE_KEYS = (*SCOPES, "conversion_index", "pending")
PROBE5_KEYS = ("capture", "all", "short_steps", "oracle_cut_s", "shadow_threshold_s",
               "shadow_cut_s", "timer_interval", "idx_base", "key_meaningful", "key_total")
ORACLE5_KEYS = ("limit_s", "conversion_depth", "reduction_depth", "conversion_units",
                "reduction_units", "timer_checks")
ATTEMPT5_KEYS = (*ATTEMPT_KEYS, "cpu_s", "minor_words", "major_words", *ORACLE5_KEYS, "cut")
ORACLE5_STAGES = ("oracle", "shadow-oracle", "capture-oracle")
PROBE6_KEYS = ("capture", "all", "short_steps", "bounded_conv_fuel", "bounded_red_fuel",
               "full_steps", "full_conv_fuel", "full_red_fuel", "idx_base", "key_meaningful", "key_total")
ORACLE6_KEYS = ("conv_fuel_bound", "red_fuel_bound", "conversion_depth", "reduction_depth",
                "conversion_units", "reduction_units", "conv_fuel_o_hits", "red_fuel_o_hits",
                "red_entry_resets", "nested_fuel", "caught_exhaustion")
ATTEMPT6_KEYS = (*ATTEMPT_KEYS, "cpu_s", "minor_words", "major_words", *ORACLE6_KEYS)
ORACLE6_STAGES = ("bounded-oracle", "full-oracle", "bounded-entry")
_PREFORCE_EVENTS = ("phase-end", "decl-end", "convert", "gc")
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
    """The finite-number rule: ``value`` is an int or a float, not a bool, that a float holds as a finite value; with
    ``null``, None too. :class:`_Bad` otherwise: an int beyond the float range is refused, never raised as an
    ``OverflowError``."""
    if value is None and null:
        return
    if isinstance(value, bool) or not isinstance(value, (int, float)):
        raise _Bad(f"{value!r} is not a number")
    try:
        finite = math.isfinite(value)
    except OverflowError:
        raise _Bad("seconds is outside the finite numeric range") from None
    if not finite:
        raise _Bad(f"{value!r} is not a number")


def _finite(value: float, what: str) -> float:
    """``value``, a number the reader computed, when it is :func:`_num`'s; else :class:`Refused`, naming ``what``."""
    try:
        _num(value)
    except _Bad as error:
        raise Refused(f"{what}: {error}") from None
    return value


def _secs(value: object, *, null: bool = False) -> None:
    """Format 3's seconds: :func:`_num`'s, and 0 or more."""
    _num(value, null=null)
    if value is not None and value < 0:
        raise _Bad(f"{value!r} is not a nonnegative number")


def _sums_to(total: float, parts: Sequence[float]) -> bool:
    """Whether ``total`` is the sum of ``parts``. The writer prints each of them with 6 decimals, rounded from its own
    unrounded seconds, so each printed value is within half a microsecond of its own: the two sides differ by at most
    that much for each printed value, plus 1 ns for the binary fractions of the reading."""
    try:
        expected = math.fsum(parts)
    except OverflowError:
        raise _Bad("attempt seconds sum is outside the finite numeric range") from None
    return abs(total - expected) <= 5e-7 * (len(parts) + 1) + 1e-9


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


def _head(value: object, fmt: int, *, null: bool) -> None:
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
        (_int5 if fmt == 5 else _int)(value[key])


def _stuck(value: object, fmt: int, *, null: bool = False) -> None:
    if value is None and null:
        return
    if not isinstance(value, list):
        raise _Bad("stuck is not a list")
    for entry in value:
        _keys(entry, ("name", "by", "n"), "a stuck entry")
        _str(entry["name"])
        _str(entry["by"], among=STUCK_BY)
        (_int5 if fmt == 5 else _int)(entry["n"], positive=True)


def _conv(value: object, fmt: int, *, null: bool = False) -> None:
    if value is None and null:
        return
    stages = STAGES_BY_FORMAT[fmt]
    integer = _int5 if fmt == 5 else _int
    seconds = _secs if fmt in (3, 5, 6) else _num
    conv = _keys(value, ("n", "decided", "refused", "refused_fuel", "stage_s", "machine", "longest"), "conv")
    for key in ("n", "refused", "refused_fuel"):
        integer(conv[key])
    for stage, entry in _keys(conv["decided"], stages, "conv.decided").items():
        _keys(entry, ("n", "s"), f"conv.decided.{stage}")
        integer(entry["n"])
        seconds(entry["s"])
    for entry in _keys(conv["stage_s"], stages, "conv.stage_s").values():
        seconds(entry)
    machine = _keys(conv["machine"], ("runs", "answers", "why", "steps_sum", "steps_max", "steps_unknown"), "conv.machine")
    for key in ("runs", "steps_sum", "steps_unknown"):
        integer(machine[key])
    integer(machine["steps_max"], null=True)
    for entry in _keys(machine["answers"], ANSWERS, "conv.machine.answers").values():
        integer(entry)
    if not isinstance(machine["why"], dict):
        raise _Bad("conv.machine.why is not an object")
    for reason, count in machine["why"].items():
        _str(reason, among=WHYS)
        integer(count, positive=True)
    if conv["longest"] is None:
        if conv["n"] != 0:
            raise _Bad("conv.longest is null with n above 0")
    else:
        _keys(conv["longest"], ("s", "stage"), "conv.longest")
        seconds(conv["longest"]["s"])
        _str(conv["longest"]["stage"], among=stages)
    if fmt in (3, 5, 6):
        _counts(conv)


def _counts(conv: dict) -> None:
    """Format 3: an aggregate's counts agree as the writer keeps them (PROBE.md, ``conv``). Each conversion is decided
    once and refusals are conversions; each machine answer of either pass is one run, each ``CbnFail`` has one reason,
    and ``steps_max`` is null exactly while no run's steps are known."""
    machine = conv["machine"]
    decided = sum(entry["n"] for entry in conv["decided"].values())
    if decided != conv["n"]:
        raise _Bad(f"conv.decided counts {decided} conversions, not n {conv['n']}")
    if not conv["refused_fuel"] <= conv["refused"] <= conv["n"]:
        raise _Bad(f"conv has refused_fuel {conv['refused_fuel']}, refused {conv['refused']} and n {conv['n']}: not "
                   "refused_fuel <= refused <= n")
    if conv["longest"] is not None and conv["n"] == 0:
        raise _Bad("conv.longest is set with n 0")
    if machine["runs"] != sum(machine["answers"].values()):
        raise _Bad(f"conv.machine.runs {machine['runs']} is not the sum of its answers")
    if sum(machine["why"].values()) != machine["answers"]["CbnFail"]:
        raise _Bad("conv.machine.why does not give each CbnFail one reason")
    if machine["steps_unknown"] > machine["runs"]:
        raise _Bad(f"conv.machine.steps_unknown {machine['steps_unknown']} is above its runs {machine['runs']}")
    if (machine["steps_max"] is None) != (machine["steps_unknown"] == machine["runs"]):
        raise _Bad("conv.machine.steps_max is not null exactly while no run's steps are known")
    if machine["steps_max"] is not None and machine["steps_max"] > machine["steps_sum"]:
        raise _Bad("conv.machine.steps_max is above its steps_sum")


def _proc(doc: dict, fmt: int) -> None:
    _str(doc["proc_error"], null=True)
    for key in ("vm_rss_kb", "vm_hwm_kb", "vm_stk_kb"):
        if doc["proc_error"] is None:
            (_int5 if fmt == 5 else _int)(doc[key])
        elif doc[key] is not None:
            raise _Bad(f"{key} is not null beside proc_error")


def _words(doc: dict, fmt: int) -> None:
    """Gc floating word counters are finite integers; other format-5 GC counts are OCaml ints."""
    for word in _WORDS:
        if fmt == 5 and word in ("minor_words", "major_words"):
            _int(doc[word])
            _num(doc[word])
        else:
            (_int5 if fmt == 5 else _int)(doc[word])


def _attempt(entry: object, number: int, *, active: bool = False) -> dict:
    """Format 3's attempt ``number`` (1 for the first) of a conversion (PROBE.md, ``convert``): exactly
    :data:`ATTEMPT_KEYS`, at the stage the schedule runs ``number``-th; a machine's starting budget (any whole number:
    the wire fixes no value), its own seconds, and its answer and why. A machine's steps are known for an answer and for
    ``CbnWSteps``, which spent exactly its budget, and unknown for another failure, which keeps no state; known steps
    never exceed the budget. ``active``: a ``gc`` line's open attempt, which has no answer or why yet and may not know
    its steps."""
    what = "active_attempt" if active else f"attempt {number}"
    stages = STAGES_BY_FORMAT[3]
    attempt = _keys(entry, ATTEMPT_KEYS, what)
    _str(attempt["stage"], among=stages)
    stage, budget = attempt["stage"], attempt["budget"]
    if stage != stages[number - 1]:
        raise _Bad(f"{what} is {stage}, not {stages[number - 1]}: attempts run {', '.join(stages)} in that order")
    machine = stage in MACHINE_STAGES
    if machine:
        _int(budget)
    elif budget is not None:
        raise _Bad(f"{what} ({stage}) has budget {budget!r}, not null")
    _secs(attempt["seconds"])
    answer, why, steps = attempt["answer"], attempt["why"], attempt["steps"]
    if active:
        if answer is not None or why is not None:
            raise _Bad(f"{what} has answer {answer!r} and why {why!r}: an open attempt has neither")
    else:
        _str(answer, among=ATTEMPT_ANSWERS[stage])
        if answer == "CbnFail":
            _str(why, among=WHYS)
        elif answer == "fuel":
            _str(why)
            if not why:
                raise _Bad(f"{what} ({stage}, fuel) has an empty fuel site")
        elif why is not None:
            raise _Bad(f"{what} ({stage}, {answer}) has why {why!r}, not null")
    if not machine:
        if steps is not None:
            raise _Bad(f"{what} ({stage}) has steps {steps!r}, not null")
    elif active:
        _int(steps, null=True)
    elif answer != "CbnFail" or why == "CbnWSteps":
        _int(steps)
        if why == "CbnWSteps" and steps != budget:
            raise _Bad(f"{what} ({stage}, CbnWSteps) has steps {steps}, not its budget {budget}")
    elif steps is not None:
        raise _Bad(f"{what} ({stage}, {why}) has steps {steps!r}, not null: that failure keeps no state")
    if machine and steps is not None and steps > budget:
        raise _Bad(f"{what} ({stage}) has steps {steps} above its budget {budget}")
    return attempt


def _conversion(doc: dict) -> None:
    """Format 3's ``convert`` line against its own attempts (PROBE.md, ``convert``): syntactic, short machine, oracle
    and full machine, in that order, as many as ran. Each attempt before the last answered so that the schedule goes on,
    and the last one did not, unless it is the full machine. The deciding stage is the last attempt's; the result is
    ``ok`` exactly for ``equal``, ``CbnYes`` or ``accepted``; ``fuel`` is true exactly for a refusal that keeps the
    oracle's fuel site; the heads are an ``ok`` result's (none), a fuel refusal's (the two terms') or an ordinary
    refusal's (the terms' and their weak-head forms'). ``s`` sums every attempt's seconds and ``machine_s`` both machine
    passes'; ``syntactic_s`` and ``oracle_s`` are their attempts', even when a later attempt decides."""
    attempts = doc["attempts"]
    stages = STAGES_BY_FORMAT[3]
    if not isinstance(attempts, list):
        raise _Bad("attempts is not a list")
    if not attempts:
        raise _Bad("attempts is empty: every conversion has its syntactic attempt")
    if len(attempts) > len(stages):
        raise _Bad(f"attempts has {len(attempts)} entries, more than the {len(stages)} stages")
    for number, entry in enumerate(attempts, 1):
        _attempt(entry, number)
    *before, last = attempts
    for number, attempt in enumerate(before, 1):
        if attempt["answer"] not in GO_ON[attempt["stage"]]:
            raise _Bad(f"attempt {number} ({attempt['stage']}) answers {attempt['answer']}, yet attempt {number + 1} "
                       "follows")
    if last["answer"] in GO_ON.get(last["stage"], ()):
        raise _Bad(f"the last attempt ({last['stage']}) answers {last['answer']}, on which the schedule goes on")
    if doc["stage"] != last["stage"]:
        raise _Bad(f"stage is {doc['stage']}, not the last attempt's {last['stage']}")
    refused = last["answer"] not in ACCEPTED
    if doc["result"] != ("refused" if refused else "ok"):
        raise _Bad(f"result is {doc['result']}, yet the last attempt answers {last['answer']}")
    oracle = next((attempt for attempt in attempts if attempt["stage"] == "oracle"), None)
    fuel = refused and oracle is not None and oracle["answer"] == "fuel"
    if doc["fuel"] != fuel:
        raise _Bad(f"fuel is {doc['fuel']}, not {fuel}: it is true exactly for a refusal that keeps the oracle's fuel site")
    kind, expected = (("a fuel refusal", _HEADS[:2]) if fuel else ("an ordinary refusal", _HEADS) if refused
                      else ("an ok result", ()))
    heads = [side for side in _HEADS if doc[side] is not None]
    if heads != list(expected):
        raise _Bad(f"the heads set are {heads}, not those of {kind}")
    seconds = [attempt["seconds"] for attempt in attempts]
    if not _sums_to(doc["s"], seconds):
        raise _Bad(f"s is {doc['s']}, not the sum {math.fsum(seconds):.6f} of its attempts' seconds")
    if doc["syntactic_s"] != attempts[0]["seconds"]:
        raise _Bad(f"syntactic_s is {doc['syntactic_s']}, not the syntactic attempt's {attempts[0]['seconds']}")
    machine = [attempt["seconds"] for attempt in attempts if attempt["stage"] in MACHINE_STAGES]
    if (doc["machine_s"] is None) != (not machine) or (machine and not _sums_to(doc["machine_s"], machine)):
        raise _Bad(f"machine_s is {doc['machine_s']}, not the sum of its machine attempts' seconds {machine}")
    oracle_s = None if oracle is None else oracle["seconds"]
    if doc["oracle_s"] != oracle_s:
        raise _Bad(f"oracle_s is {doc['oracle_s']}, not the oracle attempt's {oracle_s}")


def _gc_conversion(doc: dict) -> None:
    """Format 3's open conversion on a ``gc`` line (PROBE.md, ``gc``). With none, ``attempts`` is empty and
    ``active_attempt`` and ``conv_steps`` are null. With one, ``attempts`` holds the completed attempts before
    ``conv_stage``, in order, each answered so that the schedule went on, and ``active_attempt`` is the open one, at
    ``conv_stage``. ``conv_stage_s`` is the open attempt's seconds, and ``conv_s`` adds the completed ones'.
    ``conv_steps`` counts the known steps of the completed machine attempts once, plus the open machine's.
    ``decl_steps`` is the declaration's ``steps_sum``, plus the open machine's steps while its answer has not reached
    the counters: it never holds completed steps twice, and the reader takes it as printed."""
    attempts, active = doc["attempts"], doc["active_attempt"]
    if not isinstance(attempts, list):
        raise _Bad("attempts is not a list")
    live = 0
    if doc["conv_stage"] is None:
        if attempts or active is not None or doc["conv_steps"] is not None:
            raise _Bad("attempts, active_attempt or conv_steps is set while no conversion runs")
    else:
        number = STAGES_BY_FORMAT[3].index(doc["conv_stage"]) + 1
        if len(attempts) != number - 1:
            raise _Bad(f"attempts has {len(attempts)} entries, not the {number - 1} before {doc['conv_stage']}")
        for index, entry in enumerate(attempts, 1):
            attempt = _attempt(entry, index)
            if attempt["answer"] not in GO_ON[attempt["stage"]]:
                raise _Bad(f"attempt {index} ({attempt['stage']}) answers {attempt['answer']}, yet the conversion goes on")
        if active is None:
            raise _Bad(f"active_attempt is null while the conversion is in {doc['conv_stage']}")
        _attempt(active, number, active=True)
        _secs(doc["conv_s"])
        _secs(doc["conv_stage_s"])
        if doc["conv_stage_s"] != active["seconds"]:
            raise _Bad(f"conv_stage_s is {doc['conv_stage_s']}, not the active attempt's {active['seconds']}")
        seconds = [attempt["seconds"] for attempt in attempts] + [active["seconds"]]
        if not _sums_to(doc["conv_s"], seconds):
            raise _Bad(f"conv_s is {doc['conv_s']}, not the sum {math.fsum(seconds):.6f} of its attempts' seconds")
        if active["stage"] in MACHINE_STAGES and active["steps"] is not None:
            live = active["steps"]
        completed = sum(attempt["steps"] for attempt in attempts
                        if attempt["stage"] in MACHINE_STAGES and attempt["steps"] is not None)
        if doc["conv_steps"] != completed + live:
            raise _Bad(f"conv_steps is {doc['conv_steps']}, not the {completed} steps of its completed machine attempts "
                       f"plus the active attempt's {live}")
    if doc["decl_conv"] is not None:
        total = doc["decl_conv"]["machine"]["steps_sum"]
        if doc["decl_steps"] - total not in (0, live):
            raise _Bad(f"decl_steps is {doc['decl_steps']}, not decl_conv's {total} steps plus at most the active "
                       f"machine's {live}")


def _count(value: object, what: str, counter_max: int) -> None:
    if isinstance(value, bool) or not isinstance(value, int) or value < 0:
        raise _Bad(f"{what} is {value!r}, not a whole number")
    if value > counter_max:
        raise _Bad(f"{what} is {value}, above preforce_counter_max {counter_max}")


def _counter(value: object, what: str, counter_max: int) -> None:
    counts = _keys(value, COUNTER_KEYS, what)
    _count(counts["visits"], f"{what}.visits", counter_max)
    for group, names in (("cell_pairs", CELL_PAIRS), ("classes", CLASSES)):
        for name, count in _keys(counts[group], names, f"{what}.{group}").items():
            _count(count, f"{what}.{group}.{name}", counter_max)
    _count(counts["faults"], f"{what}.faults", counter_max)
    if not isinstance(counts["overflow"], bool):
        raise _Bad(f"{what}.overflow is {counts['overflow']!r}, not a bool")
    if counts["faults"] == 0 and not counts["overflow"]:
        pairs = sum(counts["cell_pairs"].values())
        if counts["visits"] != pairs:
            raise _Bad(f"{what}.visits is {counts['visits']}, not the sum {pairs} of its cell pairs, with no fault or "
                       "overflow")
        classes = sum(counts["classes"].values())
        if classes != counts["cell_pairs"]["susp/susp"]:
            raise _Bad(f"{what}.classes sum to {classes}, not its susp/susp {counts['cell_pairs']['susp/susp']}, with "
                       "no fault or overflow")


def _preforce_header(doc: dict) -> None:
    for key, known in (("preforce_schema", PREFORCE_SCHEMA), ("preforce_env_limit", PREFORCE_ENV_LIMIT)):
        if type(doc[key]) is not int or doc[key] != known:
            raise _Bad(f"{key} is {doc[key]!r}, not {known}, the census this reader reads")
    if type(doc["preforce_counter_max"]) is not int or doc["preforce_counter_max"] < 1:
        raise _Bad(f"preforce_counter_max is {doc['preforce_counter_max']!r}, not a positive whole number")


def _envelope(doc: dict, key: str, counter_max: int) -> None:
    envelope = _keys(doc["preforce"], ENVELOPE_KEYS, "preforce")
    pending = envelope["pending"]
    if not isinstance(pending, bool):
        raise _Bad(f"preforce.pending is {pending!r}, not a bool")
    if pending and key != "gc":
        raise _Bad(f"preforce.pending is true on a {doc['ev']} line: only a gc line is made during the observer's "
                   "update")
    opened = key == "decl-end" or (key in ("convert", "gc") and doc["decl"] is not None)
    running = key == "convert" or (key == "gc" and doc["conv_stage"] is not None)
    for scope, applies in (("declaration", opened), ("conversion", running), ("outside", not opened)):
        value = envelope[scope]
        if value is None and applies and not pending:
            raise _Bad(f"preforce.{scope} is null, not the {scope} counts of this {doc['ev']} line")
        if value is not None and not (applies and not pending):
            raise _Bad(f"preforce.{scope} is set on a {doc['ev']} line "
                       + ("whose observer update is pending" if pending else "where it does not apply"))
        if value is not None:
            _counter(value, f"preforce.{scope}", counter_max)
    index = envelope["conversion_index"]
    if index is not None and (isinstance(index, bool) or not isinstance(index, int) or index < 1):
        raise _Bad(f"preforce.conversion_index is {index!r}, not a whole number from 1")
    if (index is not None) != running:
        raise _Bad(f"preforce.conversion_index is {index!r}: it is set exactly while a conversion runs")


def _bool(value: object, what: str) -> None:
    if type(value) is not bool:
        raise _Bad(f"{what} is not a bool")


def _int5(value: object, *, null: bool = False, positive: bool = False) -> None:
    _int(value, null=null, positive=positive)
    if value is not None and value > (1 << 62) - 1:
        raise _Bad("whole number exceeds the H1 OCaml integer range")


def _header5(doc: dict) -> None:
    for field in ("capture", "all"):
        _bool(doc[field], field)
    _int5(doc["short_steps"], null=True)
    for field in ("oracle_cut_s", "shadow_threshold_s"):
        _secs(doc[field])
    _secs(doc["shadow_cut_s"], null=True)
    for field, expected in (("timer_interval", 4096), ("idx_base", 0),
                            ("key_meaningful", 1000), ("key_total", 100000)):
        if type(doc[field]) is not int or doc[field] != expected:
            raise _Bad(f"{field} is not {expected}")
    if not doc["capture"] and (doc["short_steps"] is not None or doc["shadow_cut_s"] is not None
                               or doc["shadow_threshold_s"] != 1 or doc["oracle_cut_s"] == 0):
        raise _Bad("native capture controls in a non-capture header")


def _attempt5(entry: object, *, stage: str, active: bool = False) -> dict:
    """Validate actual measurements, including null-only syntactic counters and sticky cut dominance."""
    a = _keys(entry, ATTEMPT5_KEYS, f"{stage} attempt")
    if a["stage"] != stage:
        raise _Bad(f"attempt stage {a['stage']!r}, not {stage}")
    _bool(a["cut"], "cut")
    _secs(a["seconds"])
    machine, oracle = stage in MACHINE_STAGES, stage in ORACLE5_STAGES
    if machine:
        _int5(a["budget"])
        _int5(a["steps"], null=active or a["answer"] == "CbnFail" and a["why"] != "CbnWSteps")
        if a["steps"] is not None and a["steps"] > a["budget"]:
            raise _Bad("machine steps above its budget")
    elif a["budget"] is not None or a["steps"] is not None:
        raise _Bad(f"{stage} budget and steps must be null")
    if stage == "syntactic":
        if any(a[k] is not None for k in ("cpu_s", "minor_words", "major_words")):
            raise _Bad("syntactic CPU/words must be null")
    else:
        _secs(a["cpu_s"])
        _int(a["minor_words"])
        _int(a["major_words"])
        _num(a["minor_words"])
        _num(a["major_words"])
    if oracle:
        _secs(a["limit_s"])
        for field in ORACLE5_KEYS[1:]:
            _int5(a[field])
        units = a["conversion_units"] + a["reduction_units"]
        if a["timer_checks"] != 1 + units // 4096:
            raise _Bad("timer_checks does not match entry plus 4096-unit cadence")
        for dimension in ("conversion", "reduction"):
            depth, count = a[f"{dimension}_depth"], a[f"{dimension}_units"]
            if depth > count or (count == 0 and depth != 0) or (count > int(a["cut"]) and depth == 0):
                raise _Bad(f"{dimension} depth disagrees with supplied fuel requests")
        if a["cut"] and units % 4096 != 0:
            raise _Bad("cut is not at entry or a 4096-unit boundary")
        if a["limit_s"] == 0 and (not a["cut"] or units != 0):
            raise _Bad("zero limit is an entry cut without fuel requests")
    elif any(a[k] is not None for k in ORACLE5_KEYS) or a["cut"]:
        raise _Bad(f"{stage} oracle counters must be null and cut false")
    if active:
        if a["answer"] is not None or a["why"] is not None:
            raise _Bad("an active attempt has no answer or why")
        return a
    answers = ("accepted", "error", "fuel", "cut") if oracle else ATTEMPT_ANSWERS[stage]
    if a["answer"] not in answers:
        raise _Bad(f"{stage} answer {a['answer']!r} is not one of {answers}")
    if oracle and (a["answer"] == "cut") != a["cut"]:
        raise _Bad("actual cut must dominate the oracle answer")
    if a["answer"] == "cut":
        if a["why"] != "cpu-limit":
            raise _Bad("cut why must be cpu-limit")
    elif a["answer"] == "fuel":
        _str(a["why"])
        if not a["why"]:
            raise _Bad("empty fuel site")
    elif a["answer"] == "CbnFail":
        _str(a["why"], among=WHYS)
        if a["why"] == "CbnWSteps":
            if a["steps"] != a["budget"]:
                raise _Bad("CbnWSteps steps must equal the actual budget")
        elif a["steps"] is not None:
            raise _Bad("other machine failure steps must be null")
    elif a["why"] is not None:
        raise _Bad("why must be null for this answer")
    return a


def _normal5(attempts: object) -> list:
    if not isinstance(attempts, list) or not 1 <= len(attempts) <= 4:
        raise _Bad("attempts must contain the ordered normal attempts")
    for number, a in enumerate(attempts):
        _attempt5(a, stage=STAGES_BY_FORMAT[5][number])
        if number < len(attempts) - 1 and a["answer"] not in (
                (*GO_ON.get(a["stage"], ()), "cut") if a["stage"] == "oracle" else GO_ON.get(a["stage"], ())):
            raise _Bad("attempt order continues after a deciding answer")
    return attempts


def _identity5(doc: dict, *, running: bool = True) -> None:
    _int5(doc["idx"], null=not running)
    _int5(doc["key"], null=True)
    if not running and (doc["idx"] is not None or doc["key"] is not None):
        raise _Bad("idx and key must be null without a conversion")


def _shadow5(doc: dict, *, live: bool = False) -> None:
    shadow = doc["shadow"]
    attempts = doc["attempts"]
    reached = shadow is not None or any(a["stage"] == "oracle" for a in attempts)
    if live and doc["active_attempt"] is not None:
        reached |= doc["active_attempt"]["stage"] == "oracle"
    if reached != (doc["key"] is not None):
        raise _Bad("key must be set exactly when an oracle was reached")
    if shadow is not None:
        if len(attempts) != 2 or attempts[1]["stage"] != "short-machine" or attempts[1]["answer"] != "CbnYes":
            raise _Bad("shadow has no paired machine success")
        if live and doc["active_attempt"] is not None:
            raise _Bad("closed paired machine cannot be the active_attempt during a shadow")
        _attempt5(shadow, stage="shadow-oracle", active=live and shadow["answer"] is None)


def _call5(doc: object) -> None:
    """Identity fields common to normalized completed and open calls, not stream framing."""
    if not isinstance(doc, Mapping):
        raise _Bad("conversion is not an object")
    _str(doc["decl"], null=True)
    _int5(doc["pos"], null=True)
    if (doc["decl"] is None) != (doc["pos"] is None):
        raise _Bad("decl and pos are not both null or both set")
    if "observer_fault" in doc:
        _bool(doc["observer_fault"], "observer_fault")
        if doc["observer_fault"]:
            raise _Bad("observer_fault invalidates diagnostic evidence")
    if "outside_epoch" in doc:
        # This namespace is generated by the Python fold, not an OCaml counter.
        _int(doc["outside_epoch"])


def validate_conversion(doc: object) -> None:
    """Validate a normalized format-5 completed call, or raise :class:`Refused` with its cause.

    Wire framing and normalized metadata (such as ``line``) are not call fields.
    The wire reader and the semantic selector share all call checks here.
    """
    try:
        _call5(doc)
        _str(doc["stage"], among=STAGES_BY_FORMAT[5])
        _str(doc["result"], among=("ok", "refused"))
        _bool(doc["fuel"], "fuel")
        for key in ("s", "syntactic_s", "machine_s", "oracle_s"):
            _secs(doc[key], null=key in ("machine_s", "oracle_s"))
        for side in _HEADS:
            _head(doc[side], 5, null=True)
        _identity5(doc)
        attempts = _normal5(doc["attempts"])
        _shadow5(doc)
        # Project only the new cut answer for the historical path/total/head checks.
        # Actual answers and measurements stay unchanged; shadows never join normal sums.
        legacy = {**doc, "attempts": [{k: a[k] for k in ATTEMPT_KEYS} for a in attempts]}
        for a in legacy["attempts"]:
            if a["answer"] == "cut":
                a.update(answer="fuel", why="bet2428-oracle-cpu-cut")
        _conversion(legacy)
    except (_Bad, KeyError, TypeError, IndexError, ValueError) as error:
        raise Refused(str(error)) from None


def validate_open_call(doc: object) -> None:
    """Validate a normalized format-5 GC call snapshot, or raise :class:`Refused` with its cause.

    A snapshot without a running conversion is valid; only the selector decides
    which last snapshots represent still-open work.
    """
    try:
        _call5(doc)
        _str(doc["phase"], null=True, among=PHASES)
        _secs(doc["decl_s"], null=True)
        _conv(doc["decl_conv"], 5, null=True)
        _int5(doc["decl_steps"], null=True)
        _stuck(doc["decl_stuck"], 5, null=True)
        open_decl = doc["decl"] is not None
        for field in ("pos", "decl_s", "decl_conv", "decl_steps", "decl_stuck"):
            if (doc[field] is not None) != open_decl:
                raise _Bad(f"{field} is not set exactly while a declaration is open")
        _str(doc["conv_stage"], null=True, among=STAGES_BY_FORMAT[5])
        for field in ("conv_s", "conv_stage_s"):
            _secs(doc[field], null=True)
        _int5(doc["conv_steps"], null=True)
        for side in ("conv_lhs_head", "conv_rhs_head"):
            _head(doc[side], 5, null=True)
        running = doc["conv_stage"] is not None
        for field in ("conv_s", "conv_stage_s", "conv_lhs_head", "conv_rhs_head"):
            if (doc[field] is not None) != running:
                raise _Bad(f"{field} is not set exactly while a conversion runs")
        _words(doc, 5)
        _proc(doc, 5)
        attempts, active = doc["attempts"], doc["active_attempt"]
        _identity5(doc, running=running)
        if not isinstance(attempts, list):
            raise _Bad("attempts is not a list")
        if not running:
            if attempts or active is not None or doc["shadow"] is not None or doc["conv_steps"] is not None:
                raise _Bad("attempts or shadow present without a conversion")
            if doc["decl_conv"] is not None and doc["decl_steps"] != doc["decl_conv"]["machine"]["steps_sum"]:
                raise _Bad("decl_steps differs from completed machine steps without active work")
            return
        stage = doc["conv_stage"]
        number = STAGES_BY_FORMAT[5].index(stage)
        if len(attempts) != number + (active is None):
            raise _Bad("completed and active attempts do not match conv_stage")
        if attempts:
            _normal5(attempts)
        live_steps = 0
        if active is not None:
            _attempt5(active, stage=stage, active=True)
            if attempts and attempts[-1]["answer"] not in (*GO_ON.get(attempts[-1]["stage"], ()), "cut"):
                raise _Bad("active attempt follows a deciding answer")
            if stage in MACHINE_STAGES:
                live_steps = active["steps"] or 0
        elif doc["conv_stage_s"] != 0:
            raise _Bad("closed attempt has nonzero conv_stage_s")
        _shadow5(doc, live=True)
        seconds = [a["seconds"] for a in attempts] + [doc["conv_stage_s"]]
        if not _sums_to(doc["conv_s"], seconds):
            raise _Bad("conv_s is not the normal attempt sum excluding shadow")
        completed = sum(a["steps"] or 0 for a in attempts if a["stage"] in MACHINE_STAGES)
        if doc["conv_steps"] != completed + live_steps:
            raise _Bad("conv_steps double counts or omits machine steps")
        if doc["decl_conv"] is not None and doc["decl_steps"] != doc["decl_conv"]["machine"]["steps_sum"] + live_steps:
            raise _Bad("decl_steps double counts or omits machine steps")
    except (_Bad, KeyError, TypeError, IndexError, ValueError) as error:
        raise Refused(str(error)) from None


def _header6(doc: dict) -> None:
    _int(doc["pid"], positive=True)
    _str(doc["ocaml"])
    if not doc["ocaml"]:
        raise _Bad("ocaml must be non-empty")
    for field in ("capture", "all"):
        _bool(doc[field], field)
    for field in PROBE6_KEYS[2:]:
        _int(doc[field])
    for field, expected in (("idx_base", 0), ("key_meaningful", 1000), ("key_total", 100000)):
        if doc[field] != expected:
            raise _Bad(f"{field} is not {expected}")


def _attempt6(entry: object, *, stage: str, active: bool = False) -> dict:
    """Format-6 measurements describe supplied finite fuel, never a sticky CPU cut."""
    a = _keys(entry, ATTEMPT6_KEYS, f"{stage} attempt")
    if a["stage"] != stage:
        raise _Bad(f"attempt stage {a['stage']!r}, not {stage}")
    _secs(a["seconds"])
    machine, oracle = stage in MACHINE_STAGES, stage in ORACLE6_STAGES
    if machine:
        _int(a["budget"])
        _int(a["steps"], null=active or a["answer"] == "CbnFail" and a["why"] != "CbnWSteps")
        if a["steps"] is not None and a["steps"] > a["budget"]:
            raise _Bad("machine steps above its budget")
    elif a["budget"] is not None or a["steps"] is not None:
        raise _Bad(f"{stage} budget and steps must be null")
    if stage == "syntactic":
        if any(a[k] is not None for k in ("cpu_s", "minor_words", "major_words")):
            raise _Bad("syntactic CPU/words must be null")
    else:
        _secs(a["cpu_s"])
        for field in ("minor_words", "major_words"):
            _num(a[field])
    if oracle:
        for field in ORACLE6_KEYS[:-2]:
            _int(a[field])
        for dimension, bound in (("conversion", "conv_fuel_bound"), ("reduction", "red_fuel_bound")):
            if a[f"{dimension}_depth"] > min(a[f"{dimension}_units"], a[bound]):
                raise _Bad(f"{dimension} depth exceeds units or supplied fuel bound")
        if a["red_entry_resets"] == 0 and any(a[k] != 0 for k in (
                "reduction_depth", "reduction_units", "red_fuel_o_hits")):
            raise _Bad("reduction work without red_entry_resets")
        for field in ("nested_fuel", "caught_exhaustion"):
            if active:
                if a[field] is not None:
                    raise _Bad(f"active {field} must be null")
            else:
                _bool(a[field], field)
    elif any(a[k] is not None for k in ORACLE6_KEYS):
        raise _Bad(f"{stage} oracle counters must be null")
    if active:
        if a["answer"] is not None or a["why"] is not None:
            raise _Bad("an active attempt has no answer or why")
        return a
    answers = (("accepted", "error", "fuel") if oracle else
               ANSWERS if machine else ("equal", "different"))
    _str(a["answer"], among=answers)
    if a["answer"] in ("fuel", "CbnFail"):
        _str(a["why"], among=WHYS if a["answer"] == "CbnFail" else None)
        if not a["why"]:
            raise _Bad("empty failure reason or fuel site")
    elif a["why"] is not None:
        raise _Bad("why must be null for this answer")
    if a["answer"] == "CbnFail":
        if a["why"] == "CbnWSteps" and a["steps"] != a["budget"]:
            raise _Bad("CbnWSteps steps must equal the actual budget")
        if a["why"] != "CbnWSteps" and a["steps"] is not None:
            raise _Bad("other machine failure steps must be null")
    if oracle:
        caught = a["answer"] == "accepted" and a["conv_fuel_o_hits"] + a["red_fuel_o_hits"] > 0
        if a["caught_exhaustion"] != caught:
            raise _Bad("caught_exhaustion contradicts answer and FuelO hits")
        if a["answer"] != "fuel" and a["nested_fuel"]:
            raise _Bad("nested_fuel must be false without a fuel answer")
    return a


def _normal6(attempts: object, *, continues: bool = False) -> list:
    stages = STAGES_BY_FORMAT[6]
    if not isinstance(attempts, list) or not 1 <= len(attempts) <= len(stages):
        raise _Bad("attempts must contain the ordered portfolio attempts")
    for number, a in enumerate(attempts):
        _attempt6(a, stage=stages[number])
        if (continues or number < len(attempts) - 1) and a["answer"] not in GO_ON[6][a["stage"]]:
            raise _Bad("attempt order continues after a deciding answer")
    return attempts


def _identity6(doc: dict, stage: str | None) -> None:
    running = stage is not None
    _int(doc["idx"], null=not running)
    _int(doc["key"], null=True)
    if not running and doc["idx"] is not None:
        raise _Bad("idx must be null without a conversion")
    reached = running and STAGES_BY_FORMAT[6].index(stage) >= 2
    if (doc["key"] is not None) != reached:
        raise _Bad("key must be set exactly when an oracle was reached")


def validate_format6_conversion(doc: object) -> None:
    """Validate a normalized format-6 completed call, excluding stream framing and fold metadata."""
    try:
        _call5(doc)
        if "shadow" in doc:
            raise _Bad("format 6 has no shadow field")
        _str(doc["stage"], among=STAGES_BY_FORMAT[6])
        _str(doc["result"], among=("ok", "refused"))
        _bool(doc["fuel"], "fuel")
        for key in ("s", "syntactic_s", "machine_s", "oracle_s"):
            _secs(doc[key], null=key in ("machine_s", "oracle_s"))
        for side in _HEADS:
            _head(doc[side], 6, null=True)
        _identity6(doc, doc["stage"])
        attempts = _normal6(doc["attempts"])
        last = attempts[-1]
        if doc["stage"] != last["stage"] or last["answer"] in GO_ON[6][last["stage"]]:
            raise _Bad("stage or terminal answer contradicts the ordered attempts")
        refused = last["answer"] not in ACCEPTED
        if refused and last["stage"] != "full-oracle":
            raise _Bad("only the full oracle can refuse a conversion")
        if doc["result"] != ("refused" if refused else "ok") or doc["fuel"] != (refused and last["answer"] == "fuel"):
            raise _Bad("result/fuel contradicts the last attempt")
        expected_heads = _HEADS[:2] if doc["fuel"] else _HEADS if refused else ()
        if tuple(side for side in _HEADS if doc[side] is not None) != expected_heads:
            raise _Bad("heads contradict the final result/fuel")
        if not _sums_to(doc["s"], [a["seconds"] for a in attempts]):
            raise _Bad("s is not the sum of attempt seconds")
        if doc["syntactic_s"] != attempts[0]["seconds"]:
            raise _Bad("syntactic_s differs from its attempt")
        for key, stages in (("machine_s", MACHINE_STAGES), ("oracle_s", ORACLE6_STAGES)):
            parts = [a["seconds"] for a in attempts if a["stage"] in stages]
            if (doc[key] is None) != (not parts) or parts and not _sums_to(doc[key], parts):
                raise _Bad(f"{key} differs from its attempt sum")
    except (_Bad, KeyError, TypeError, IndexError, ValueError) as error:
        raise Refused(str(error)) from None


def validate_format6_open_call(doc: object) -> None:
    """Validate a format-6 GC snapshot, including live oracle counters and closed transition windows."""
    try:
        _call5(doc)
        if "shadow" in doc:
            raise _Bad("format 6 has no shadow field")
        _str(doc["phase"], null=True, among=PHASES)
        _secs(doc["decl_s"], null=True)
        _conv(doc["decl_conv"], 6, null=True)
        _int(doc["decl_steps"], null=True)
        _stuck(doc["decl_stuck"], 6, null=True)
        for field in ("pos", "decl_s", "decl_conv", "decl_steps", "decl_stuck"):
            if (doc[field] is not None) != (doc["decl"] is not None):
                raise _Bad(f"{field} is not set exactly while a declaration is open")
        stage = doc["conv_stage"]
        _str(stage, null=True, among=STAGES_BY_FORMAT[6])
        _identity6(doc, stage)
        for field in ("conv_s", "conv_stage_s"):
            _secs(doc[field], null=True)
        _int(doc["conv_steps"], null=True)
        for side in ("conv_lhs_head", "conv_rhs_head"):
            _head(doc[side], 6, null=True)
        for field in ("conv_s", "conv_stage_s", "conv_lhs_head", "conv_rhs_head"):
            if (doc[field] is not None) != (stage is not None):
                raise _Bad(f"{field} is not set exactly while a conversion runs")
        _words(doc, 6)
        _proc(doc, 6)
        attempts, active = doc["attempts"], doc["active_attempt"]
        if not isinstance(attempts, list):
            raise _Bad("attempts is not a list")
        live_steps = 0
        if stage is None:
            if attempts or active is not None or doc["conv_steps"] is not None:
                raise _Bad("attempts present without a conversion")
        else:
            number = STAGES_BY_FORMAT[6].index(stage)
            if len(attempts) != number + (active is None):
                raise _Bad("completed and active attempts do not match conv_stage")
            if attempts:
                _normal6(attempts, continues=active is not None)
            if active is not None:
                _attempt6(active, stage=stage, active=True)
                live_steps = (active["steps"] or 0) if stage in MACHINE_STAGES else 0
            elif doc["conv_stage_s"] != 0:
                raise _Bad("closed attempt has nonzero conv_stage_s")
            if not _sums_to(doc["conv_s"], [a["seconds"] for a in attempts] + [doc["conv_stage_s"]]):
                raise _Bad("conv_s is not the attempt seconds sum")
            completed = sum(a["steps"] or 0 for a in attempts if a["stage"] in MACHINE_STAGES)
            if doc["conv_steps"] != completed + live_steps:
                raise _Bad("conv_steps double counts or omits machine steps")
        if doc["decl_conv"] is not None and doc["decl_steps"] != doc["decl_conv"]["machine"]["steps_sum"] + live_steps:
            raise _Bad("decl_steps double counts or omits machine steps")
    except (_Bad, KeyError, TypeError, IndexError, ValueError) as error:
        raise Refused(str(error)) from None


def _aggregate5(conv: dict, calls: list, *, all_calls: bool, line: int, fmt: int = 5) -> None:
    """Check reported normal aggregates against printed calls, exactly with ALL, else as a subset."""
    def count(actual, observed, what):
        if actual < observed or all_calls and actual != observed:
            raise Refused(f"probe line {line}: normal {what} contradicts completed conversions")

    def seconds(actual, parts, what):
        try:
            fits = _sums_to(actual, parts)
            observed = math.fsum(parts)
        except (OverflowError, _Bad):
            raise Refused(f"probe line {line}: normal {what} sum exceeds finite numeric range") from None
        if (all_calls and not fits) or (actual < observed and not fits):
            raise Refused(f"probe line {line}: normal {what} includes shadow work or omits normal attempts")

    count(conv["n"], len(calls), "conversion count")
    if any(c["idx"] >= conv["n"] for c in calls):
        raise Refused(f"probe line {line}: idx outside completed declaration/flush count")
    count(conv["refused"], sum(c["result"] == "refused" for c in calls), "refused")
    count(conv["refused_fuel"], sum(c["fuel"] for c in calls), "refused_fuel")
    for stage in STAGES_BY_FORMAT[fmt]:
        decided = [c for c in calls if c["stage"] == stage]
        count(conv["decided"][stage]["n"], len(decided), f"{stage} decisions")
        seconds(conv["decided"][stage]["s"], [c["s"] for c in decided], f"{stage} decision seconds")
        seconds(conv["stage_s"][stage], [a["seconds"] for c in calls for a in c["attempts"]
                                         if a["stage"] == stage], f"{stage} seconds")
    machines = [a for c in calls for a in c["attempts"] if a["stage"] in MACHINE_STAGES]
    summary = conv["machine"]
    count(summary["runs"], len(machines), "machine runs")
    for answer in ANSWERS:
        count(summary["answers"][answer], sum(a["answer"] == answer for a in machines), f"machine {answer}")
    for why in WHYS:
        count(summary["why"].get(why, 0), sum(a["why"] == why for a in machines), f"machine {why}")
    known = [a["steps"] for a in machines if a["steps"] is not None]
    count(summary["steps_sum"], sum(known), "machine steps")
    count(summary["steps_unknown"], len(machines) - len(known), "unknown machine steps")
    if known:
        count(summary["steps_max"] or 0, max(known), "maximum machine steps")


_COMMON = ("ev", "seq", "t")
_WORDS = ("minor_words", "major_words", "minor_collections", "major_collections", "heap_words", "top_heap_words")
_PROC = ("vm_rss_kb", "vm_hwm_kb", "vm_stk_kb", "proc_error")
_EVENTS = {
    "probe": (*_COMMON, "format", "pid", "ocaml"),
    "phase-start": (*_COMMON, "phase", "edge", "cpu"),
    "phase-end": (*_COMMON, "phase", "edge", "cpu", "wall_s", "cpu_s", "exn", "outside"),
    "decl-start": (*_COMMON, "name", "pos", "cpu"),
    "decl-end": (*_COMMON, "name", "pos", "result", "failed_at", "wall_s", "cpu_s", "fresh_s", *_WORDS, *_PROC, "stuck",
                 "conv"),
}
#: Each format's events and their keys (PROBE.md). Format 3 changes ``convert`` (its ``attempts`` replace format 2's
#: single-machine ``machine_answer``, ``machine_why`` and ``steps``) and ``gc`` (``attempts`` and ``active_attempt``).
EVENT_KEYS = {
    2: {**_EVENTS,
        "convert": (*_COMMON, "decl", "pos", "stage", "result", "fuel", "s", "syntactic_s", "machine_s", "oracle_s",
                    "machine_answer", "machine_why", "steps", *_HEADS),
        "gc": (*_COMMON, "phase", "decl", "pos", "decl_s", "decl_conv", "decl_steps", "decl_stuck", "conv_stage", "conv_s",
               "conv_stage_s", "conv_steps", "conv_lhs_head", "conv_rhs_head", *_WORDS, *_PROC)},
    3: {**_EVENTS,
        "convert": (*_COMMON, "decl", "pos", "stage", "result", "fuel", "s", "attempts", "syntactic_s", "machine_s",
                    "oracle_s", *_HEADS),
        "gc": (*_COMMON, "phase", "decl", "pos", "decl_s", "decl_conv", "decl_steps", "decl_stuck", "conv_stage", "conv_s",
               "conv_stage_s", "conv_steps", "attempts", "active_attempt", "conv_lhs_head", "conv_rhs_head", *_WORDS,
               *_PROC)},
}
EVENT_KEYS[4] = {
    key: (*keys, *(PREFORCE_HEADER if key == "probe" else ("preforce",) if key in _PREFORCE_EVENTS else ()))
    for key, keys in EVENT_KEYS[2].items()
}
EVENT_KEYS[5] = {
    key: (*keys, "observer_fault", *(PROBE5_KEYS if key == "probe" else
                                    ("idx", "key", "shadow") if key in ("convert", "gc") else ()))
    for key, keys in EVENT_KEYS[3].items()
}
EVENT_KEYS[5]["fuel"] = (*_COMMON, "observer_fault", "sample", "oracle")
EVENT_KEYS[6] = {
    key: (*keys, "observer_fault", *(PROBE6_KEYS if key == "probe" else
                                    ("idx", "key") if key in ("convert", "gc") else ()))
    for key, keys in EVENT_KEYS[3].items()
}
EVENT_KEYS[6]["bounded-entry"] = (*_COMMON, "observer_fault", "mode", "sample", "pb", "oracle")


def _decode_line(text: str) -> dict:
    """Decode one probe line: a JSON object with a text ``ev``. :func:`_fold` validates it against the format that the
    stream's header binds."""
    try:
        doc = json.loads(text[len(PREFIX) :])
    except ValueError as error:
        raise _Bad(f"not JSON: {error}") from None
    if not isinstance(doc, dict) or not isinstance(doc.get("ev"), str):
        raise _Bad("not an object with an ev")
    return doc


def _parse_event(doc: dict, fmt: int, counter_max: int | None = None) -> dict:
    """Check every event field against the tables for ``fmt`` in ``bench/PROBE.md``."""
    ev = doc["ev"]
    key = f"phase-{doc.get('edge')}" if ev == "phase" else ev
    events = EVENT_KEYS[fmt]
    if key not in events:
        raise _Bad(f"the event {ev!r} (edge {doc.get('edge')!r}) is not one PROBE.md describes")
    _keys(doc, events[key], f"a {ev} line")
    integer = _int5 if fmt == 5 else _int
    clock = _secs if fmt in (5, 6) else _num
    integer(doc["seq"])
    clock(doc["t"])
    stages = STAGES_BY_FORMAT[fmt]
    seconds = _secs if fmt in (3, 5, 6) else _num
    if fmt in (5, 6):
        _bool(doc["observer_fault"], "observer_fault")
        if doc["observer_fault"]:
            raise _Bad("observer_fault invalidates diagnostic evidence")
        if ev in ("convert", "gc"):
            try:
                if ev == "convert":
                    (validate_format6_conversion if fmt == 6 else validate_conversion)(doc)
                else:
                    (validate_format6_open_call if fmt == 6 else validate_open_call)(doc)
            except Refused as error:
                raise _Bad(str(error)) from None
            return doc
    if ev == "probe":
        integer(doc["format"])
        if doc["format"] != fmt:
            raise _Bad(f"format {doc['format']} in a run of format {fmt}")
        integer(doc["pid"])
        _str(doc["ocaml"])
        if fmt == 4:
            _preforce_header(doc)
        elif fmt == 5:
            _header5(doc)
        elif fmt == 6:
            _header6(doc)
    elif ev == "phase":
        _str(doc["phase"], among=PHASES)
        clock(doc["cpu"])
        if key == "phase-end":
            seconds(doc["wall_s"])
            seconds(doc["cpu_s"])
            _str(doc["exn"], null=True)
            outside = _keys(doc["outside"], ("stuck", "conv"), "outside")
            _stuck(outside["stuck"], fmt)
            _conv(outside["conv"], fmt)
    elif ev == "decl-start":
        _str(doc["name"])
        integer(doc["pos"])
        clock(doc["cpu"])
    elif ev == "decl-end":
        _str(doc["name"])
        integer(doc["pos"])
        _str(doc["result"], among=("ok", "error"))
        if doc["result"] == "ok":
            if doc["failed_at"] is not None:
                raise _Bad("failed_at is not null for result ok")
        else:
            _str(doc["failed_at"], among=STEPS)
        seconds(doc["wall_s"])
        seconds(doc["cpu_s"])
        seconds(doc["fresh_s"], null=True)
        _words(doc, fmt)
        _proc(doc, fmt)
        _stuck(doc["stuck"], fmt)
        _conv(doc["conv"], fmt)
    elif ev == "fuel":
        _str(doc["sample"])
        _attempt5(doc["oracle"], stage="capture-oracle")
    elif ev == "bounded-entry":
        _str(doc["mode"], among=("bounded-entry",))
        _str(doc["sample"])
        if not doc["sample"]:
            raise _Bad("bounded-entry sample must be non-empty")
        _str(doc["pb"], among=("Conv", "Cumul"))
        _attempt6(doc["oracle"], stage="bounded-entry")
    elif ev == "convert":
        _str(doc["decl"], null=True)
        _int(doc["pos"], null=True)
        if (doc["decl"] is None) != (doc["pos"] is None):
            raise _Bad("decl and pos are not both null or both set")
        _str(doc["stage"], among=stages)
        _str(doc["result"], among=("ok", "refused"))
        if not isinstance(doc["fuel"], bool):
            raise _Bad("fuel is not a bool")
        seconds(doc["s"])
        seconds(doc["syntactic_s"])
        seconds(doc["machine_s"], null=True)
        seconds(doc["oracle_s"], null=True)
        if fmt == 2:
            _str(doc["machine_answer"], null=True, among=ANSWERS)
            _str(doc["machine_why"], null=True, among=WHYS)
            if doc["machine_why"] is not None and doc["machine_answer"] != "CbnFail":
                raise _Bad("machine_why is set for an answer other than CbnFail")
            _int(doc["steps"], null=True)
        for side in _HEADS:
            _head(doc[side], fmt, null=True)
        if fmt == 3:
            _conversion(doc)
        elif (doc["result"] == "refused") != (doc["lhs_head"] is not None and doc["rhs_head"] is not None):
            raise _Bad("lhs_head and rhs_head are not set exactly for a refusal")
    else:  # gc
        _str(doc["phase"], null=True, among=PHASES)
        _str(doc["decl"], null=True)
        _int(doc["pos"], null=True)
        seconds(doc["decl_s"], null=True)
        _conv(doc["decl_conv"], fmt, null=True)
        _int(doc["decl_steps"], null=True)
        _stuck(doc["decl_stuck"], fmt, null=True)
        open_decl = doc["decl"] is not None
        for field in ("pos", "decl_s", "decl_conv", "decl_steps", "decl_stuck"):
            if (doc[field] is not None) != open_decl:
                raise _Bad(f"{field} is not set exactly while a declaration is open")
        _str(doc["conv_stage"], null=True, among=stages)
        for field in ("conv_s", "conv_stage_s"):
            seconds(doc[field], null=True)
        _int(doc["conv_steps"], null=True)
        for side in ("conv_lhs_head", "conv_rhs_head"):
            _head(doc[side], fmt, null=True)
        running = doc["conv_stage"] is not None
        for field in ("conv_s", "conv_stage_s", "conv_lhs_head", "conv_rhs_head"):
            if (doc[field] is not None) != running:
                raise _Bad(f"{field} is not set exactly while a conversion runs")
        _words(doc, fmt)
        _proc(doc, fmt)
        if fmt == 3:
            _gc_conversion(doc)
    if fmt == 4 and key in _PREFORCE_EVENTS:
        _envelope(doc, key, counter_max)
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
            "words": None, "proc": None, "stuck": None, "conv": None, "conversions": [], "last_gc": None,
            "timing_basis": "no usable timing observation", "timing_line": None, "timing_t": None}


@dataclass
class _Scope5:
    """Conversion identities and snapshots in one declaration or outside flush epoch."""

    completed_indices: set[int] = field(default_factory=set)
    snapshots: dict[int, dict] = field(default_factory=dict)
    last_index: int = -1


class _Fold(NamedTuple):
    """The fold of a run's probe lines (the module docstring). ``open_decl`` is the declaration that has a start line
    and no end line (it is also in ``declarations``), or None."""

    format: int
    declarations: list
    open_decl: dict | None
    phases: list
    open_phases: list
    gc_lines: int
    lost_lines: int
    extra: dict


def _probe_lines(output_text: object) -> tuple[list[str], list[tuple[int, str]]]:
    """The output's lines, and its probe lines with their line numbers. :class:`Refused` for output that is not text
    and for output with no probe line (``not a probe run``, 5.4 row 3)."""
    if not isinstance(output_text, str):
        raise Refused("the output is not text")
    lines = output_text.split("\n")
    probe_lines = [(number, line) for number, line in enumerate(lines, 1) if line.startswith(PREFIX)]
    if not probe_lines:
        raise Refused("not a probe run")
    return lines, probe_lines


def _fold(probe_lines: list[tuple[int, str]]) -> _Fold:
    """The fold of a run's probe lines, given with their line numbers in order; no record takes part. The first probe
    line binds the run's probe format, and every probe line is checked against that format alone
    (:func:`_parse_event`). At each later line but its end line, an open declaration's elapsed time is the ``decl_s``
    of its own gc line, else the line's ``t`` minus the start line's, kept only when 0 or more. :class:`Refused` for a
    first probe line that is not the probe line of a read format at seq 0, a probe line that does not parse against
    that format (5.4 row 4, naming its line number), a ``seq`` that does not rise, an elapsed time that is not
    :func:`_num`'s finite number (naming its line and the start line), a second probe line, an end line with no start
    line or a second start line while one is open (row 5, naming both lines), a conversion line before any
    declaration's start line (row 9) or of another declaration, and a ``gc`` line of another declaration."""
    first_number = probe_lines[0][0]
    events = []
    counter_max = None
    for number, line in probe_lines:
        try:
            doc = _decode_line(line)
            if number == first_number:
                fmt = doc.get("format")
                if doc["ev"] != "probe" or type(fmt) is not int or fmt not in FORMATS or doc.get("seq") != 0:
                    raise Refused(f"probe line {number} is not the probe line of format "
                                  f"{' or '.join(map(str, FORMATS))} at seq 0")
            events.append((number, _parse_event(doc, fmt, counter_max)))
            if number == first_number and fmt == 4:
                counter_max = doc["preforce_counter_max"]
        except _Bad as error:
            raise Refused(f"probe line {number} does not parse: {error}") from None
    keys = EVENT_KEYS[fmt]
    declarations, phases, gc_lines, lost = [], [], 0, 0
    open_decl: dict | None = None
    open_phases: dict[str, tuple[int, dict]] = {}
    outside_census = None
    extra = {}
    if fmt in (5, 6):
        extra = {"format": fmt, "probe": {k: v for k, v in events[0][1].items() if k not in _COMMON},
                 "outside_conversions": [], "outside_gc": None,
                 ("fuel_samples" if fmt == 5 else "bounded_entries"): []}
        outside_scope = _Scope5()
        current_scope = outside_scope
    seen_declarations = set()
    outside_epoch = 0
    seen_start = False
    previous_seq = -1
    for number, event in events:
        if event["seq"] <= previous_seq:
            raise Refused(f"probe line {number}: seq {event['seq']} after {previous_seq}")
        if fmt in (5, 6) and event["seq"] != previous_seq + 1:
            raise Refused(f"probe line {number}: lost probe lines")
        lost += event["seq"] - previous_seq - 1
        previous_seq = event["seq"]
        ev = event["ev"]
        if open_decl is not None and ev not in ("probe", "decl-start", "decl-end"):
            if ev == "gc" and event["decl"] is not None:
                elapsed = event["decl_s"]
            else:
                elapsed = _finite(round(event["t"] - open_decl["start_t"], 6),
                                  f"probe line {number}: the elapsed time since start line {open_decl['start_line']}")
            if elapsed >= 0:
                open_decl.update(wall_s=elapsed, timing_basis="through last captured event",
                                 timing_line=number, timing_t=event["t"])
        if "preforce" in event:
            if ev == "decl-end" or (ev in ("convert", "gc") and event["decl"] is not None):
                if open_decl is not None:
                    open_decl.update(preforce=event["preforce"], preforce_line=number)
            else:
                outside_census = {"line": number, "envelope": event["preforce"]}
        if fmt in (5, 6) and ev in ("convert", "gc"):
            header = extra["probe"]
            if ev == "convert":
                if event["idx"] in current_scope.completed_indices or event["idx"] <= current_scope.last_index:
                    raise Refused(f"probe line {number}: repeated or out-of-order idx {event['idx']}")
                current_scope.completed_indices.add(event["idx"])
                current_scope.last_index = event["idx"]
            elif event["idx"] is not None:
                if event["idx"] in current_scope.completed_indices or event["idx"] <= current_scope.last_index:
                    raise Refused(f"probe line {number}: gc reopens completed idx {event['idx']}")
            attempts = event["attempts"]
            if ev == "gc" and event["active_attempt"] is not None:
                attempts = attempts + [event["active_attempt"]]
            for a in attempts:
                if a["stage"] == "short-machine" and header["short_steps"] is not None:
                    if a["budget"] != header["short_steps"]:
                        raise Refused(f"probe line {number}: budget differs from capture override")
                if a["stage"] == "oracle" and a["limit_s"] != header["oracle_cut_s"]:
                    raise Refused(f"probe line {number}: verdict limit differs from header")
                if fmt == 6:
                    if a["stage"] == "full-machine" and a["budget"] != header["full_steps"]:
                        raise Refused(f"probe line {number}: full-machine budget differs from header")
                    if a["stage"] in ORACLE6_STAGES[:2]:
                        prefix = "bounded" if a["stage"] == "bounded-oracle" else "full"
                        for dimension in ("conv", "red"):
                            if a[f"{dimension}_fuel_bound"] != header[f"{prefix}_{dimension}_fuel"]:
                                raise Refused(f"probe line {number}: oracle fuel bound differs from header")
            shadow = event["shadow"] if fmt == 5 else None
            if shadow is not None:
                machine = event["attempts"][1]
                configured = header["shadow_cut_s"]
                matches = (shadow["limit_s"] == configured if configured is not None
                           else _sums_to(shadow["limit_s"], [machine["cpu_s"]]))
                if not matches or machine["cpu_s"] + 1e-6 < header["shadow_threshold_s"]:
                    raise Refused(f"probe line {number}: shadow limit or threshold differs from paired machine/header")
            elif fmt == 5 and ev == "convert" and len(event["attempts"]) == 2:
                a = event["attempts"][1]
                # Only the measured CPU is rounded to six decimals; the control round-trips.
                if a["answer"] == "CbnYes" and a["cpu_s"] - header["shadow_threshold_s"] > 1e-6:
                    raise Refused(f"probe line {number}: missing shadow for eligible paired machine")
            if event["idx"] is not None:
                previous = current_scope.snapshots.get(event["idx"])
                if previous is not None:
                    if previous["key"] is not None and event["key"] != previous["key"]:
                        raise Refused(f"probe line {number}: key changes for idx {event['idx']}")
                    if event["attempts"][:len(previous["attempts"])] != previous["attempts"]:
                        raise Refused(f"probe line {number}: completed attempts change for idx {event['idx']}")
                current_scope.snapshots[event["idx"]] = event
        if ev == "probe":
            if number != first_number:
                raise Refused(f"probe line {number}: a second probe line (the first at line {first_number})")
        elif ev == "decl-start":
            if open_decl is not None:
                raise Refused(f"probe lines {open_decl['start_line']} and {number}: two start lines open")
            open_decl = _declaration(event, number)
            if fmt == 4:
                open_decl.update(preforce=None, preforce_line=None)
            if fmt in (5, 6):
                identity = (event["name"], event["pos"])
                if identity in seen_declarations:
                    raise Refused(f"probe line {number}: repeated declaration identity {identity}")
                seen_declarations.add(identity)
                declaration_scope = _Scope5()
                current_scope = declaration_scope
            declarations.append(open_decl)
            seen_start = True
        elif ev == "decl-end":
            if open_decl is None or (open_decl["name"], open_decl["pos"]) != (event["name"], event["pos"]):
                opened = f"line {open_decl['start_line']}" if open_decl else "no start line"
                raise Refused(f"probe line {number}: an end line of {event['name']} at {event['pos']} with {opened} open")
            if fmt in (5, 6):
                _aggregate5(event["conv"], open_decl["conversions"], all_calls=extra["probe"]["all"], line=number, fmt=fmt)
            open_decl.update(
                end_line=number, result=event["result"], failed_at=event["failed_at"], wall_s=event["wall_s"],
                cpu_s=event["cpu_s"], fresh_s=event["fresh_s"], words={w: event[w] for w in _WORDS},
                proc={p: event[p] for p in _PROC}, stuck=event["stuck"], conv=event["conv"],
                timing_basis="decl-end", timing_line=number, timing_t=event["t"],
            )
            open_decl = None
            if fmt in (5, 6):
                current_scope = outside_scope
        elif ev == "convert":
            if not seen_start and fmt not in (4, 5, 6):
                raise Refused(f"probe line {number}: a conversion line before any declaration's start line")
            if event["decl"] is None:
                if open_decl is not None:
                    raise Refused(f"probe line {number}: a conversion of no declaration while line {open_decl['start_line']} is open")
            elif open_decl is None or (open_decl["name"], open_decl["pos"]) != (event["decl"], event["pos"]):
                raise Refused(f"probe line {number}: a conversion of {event['decl']} at {event['pos']}, not of the open declaration")
            conversion = {key: event[key] for key in keys["convert"] if key not in _COMMON}
            conversion["line"] = number
            if fmt in (5, 6) and event["decl"] is None:
                conversion["outside_epoch"] = outside_epoch
            if open_decl is not None:
                open_decl["conversions"].append(conversion)
            elif fmt in (5, 6):
                extra["outside_conversions"].append(conversion)
        elif ev == "gc":
            gc_lines += 1
            if event["decl"] is not None:
                if open_decl is None or (open_decl["name"], open_decl["pos"]) != (event["decl"], event["pos"]):
                    raise Refused(f"probe line {number}: a gc line of {event['decl']} at {event['pos']}, not of the open declaration")
                open_decl["last_gc"] = {key: event[key] for key in keys["gc"] if key not in ("ev", "seq")} | {"line": number}
            elif fmt in (5, 6):
                extra["outside_gc"] = {**event, "line": number, "outside_epoch": outside_epoch}
        elif ev == "fuel":
            if not extra["probe"]["capture"]:
                raise Refused(f"probe line {number}: fuel event outside native capture mode")
            extra["fuel_samples"].append({"sample": event["sample"], "oracle": event["oracle"], "line": number})
        elif ev == "bounded-entry":
            if not extra["probe"]["capture"]:
                raise Refused(f"probe line {number}: bounded-entry outside native capture mode")
            extra["bounded_entries"].append({k: event[k] for k in ("mode", "sample", "pb", "oracle")} | {"line": number})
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
                if fmt == 4:
                    phases[-1]["preforce"] = event["preforce"]
                elif fmt in (5, 6):
                    phases[-1]["outside"] = event["outside"]
                    flushed = [c for c in extra["outside_conversions"] if c["outside_epoch"] == outside_epoch]
                    _aggregate5(event["outside"]["conv"], flushed, all_calls=extra["probe"]["all"], line=number, fmt=fmt)
                    phases[-1]["outside_epoch"] = outside_epoch
                    outside_epoch += 1
                    outside_scope = _Scope5()
                    if open_decl is None:
                        current_scope = outside_scope
    if open_decl is not None and open_decl["last_gc"] is not None:
        gc = open_decl["last_gc"]
        open_decl.update(words={w: gc[w] for w in _WORDS}, proc={p: gc[p] for p in _PROC}, stuck=gc["decl_stuck"],
                         conv=gc["decl_conv"])
    if fmt == 4:
        header = events[0][1]
        extra = {"preforce": {"schema": header["preforce_schema"], "env_limit": header["preforce_env_limit"],
                              "counter_max": header["preforce_counter_max"], "outside": outside_census}}
    return _Fold(fmt, declarations, open_decl, phases, sorted(open_phases), gc_lines, lost, extra)


def read_probe(output_text: object, samples_text: object, record: object) -> dict:
    """5.4: the read of one probe run (the module docstring). :class:`Refused` for 5.4's refusals, in this order: a
    diagnostic capture (5.10) and ``no record`` (row 10); output that is not text, ``not a probe run`` (row 3) and probe
    lines in a run whose record says it is no probe build; then :func:`_fold`'s refusals, the probe header first; then a
    slowest declaration's share of the run's wall that is not :func:`_num`'s finite number, naming its timing line; then
    :func:`read_samples`'s refusals."""
    doc = _record(record)
    lines, probe_lines = _probe_lines(output_text)
    if doc["probe"] is not True:
        raise Refused("probe lines in a run whose record says it is no probe build")
    rocq_lines = [line for line in lines if not line.startswith(PREFIX)]
    fold = _fold(probe_lines)
    declarations, open_decl = fold.declarations, fold.open_decl
    for declaration in declarations:
        declaration.update(censored=False, ended_by=None)
    verdict = _verdict(doc, rocq_lines)
    capped = doc["time_cap"] is True or doc["oom_killed"] is True
    stopped = None
    if open_decl is not None:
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
    share = None
    if slowest is not None and run_wall:
        share = _finite(round(slowest["wall_s"] / run_wall, 6),
                        f"probe line {slowest['timing_line']}: the share of {slowest['name']} at {slowest['pos']} in "
                        f"the run's wall {run_wall}")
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
            "share": share,
        },
        "stopped_in": None if stopped is None else {
            "name": stopped["name"], "pos": stopped["pos"], "stuck": stopped["stuck"] or [],
            "censored": stopped["censored"], "ended_by": stopped["ended_by"], "result": stopped["result"],
            "timing_basis": stopped["timing_basis"],
            "quoted": _quoted(lines, stopped),
        },
        "phases": fold.phases, "open_phases": fold.open_phases, "gc_lines": fold.gc_lines, "lost_lines": fold.lost_lines,
        "samples": read_samples(samples_text),
        **fold.extra,
    }


def read_native_capture(output_text: object) -> dict:
    """The fold of a native capture's probe lines (``bench/schedule_probe``'s standard error; PROBE.md, "H1 capture
    surface" and "GC capture"), which has no record: ``format`` (the probe format), ``declarations`` (with their
    conversions and last ``gc`` line), ``phases``, ``open_phases``, ``gc_lines`` and ``lost_lines``. It names no run
    id, sample, verdict, run directory or censoring, and no declaration is ``censored`` or ``ended by``: the capture's
    stdout and exit status are separate facts that its caller keeps, and ``x4_record.row17_evidence`` gives it no
    evidence. :class:`Refused` for output that is not text, ``not a probe run``, and :func:`_fold`'s refusals."""
    _lines, probe_lines = _probe_lines(output_text)
    fold = _fold(probe_lines)
    return {"format": fold.format, "declarations": fold.declarations, "phases": fold.phases,
            "open_phases": fold.open_phases, "gc_lines": fold.gc_lines, "lost_lines": fold.lost_lines, **fold.extra}


#: OCaml's line for an uncaught Stack_overflow (P2-R9's real native capture), the one text of a stack cut: what
#: classify_portfolio_row matches for a guarded command, and the Makefile's STACK_OVERFLOW_LINE, which
#: test_probe_read holds equal, for each native command of `capture` and `capture-gc` (option A under plan v70).
STACK_OVERFLOW_LINE = "Fatal error: exception Stack overflow"
_STACK_OVERFLOW = re.compile(f"^{re.escape(STACK_OVERFLOW_LINE)}$", re.MULTILINE)
#: A format-6 capture folder's list of its stack cuts, one stem per line in the order they ran, and the core's record
#: of both folders' lists, which build.sh's P2 python-checks writes (write_stack_cuts).
STACK_CUTS, CORE_STACK_CUTS = "stack-cuts.txt", "stack-cuts.json"
#: The two format-6 capture folders of D's core, by their names under build.sh's $OUT.
CAPTURE_FOLDERS = ("schedule-probe", "schedule-probe-gc")
_STEM = re.compile(r"[A-Za-z0-9][A-Za-z0-9._-]*")


def stack_overflow(stderr: str) -> bool:
    """Whether a native command's standard error ``stderr`` holds STACK_OVERFLOW_LINE as one whole line."""
    return _STACK_OVERFLOW.search(stderr) is not None


class CaptureLimits(NamedTuple):
    """:func:`read_capture_limits`'s reading of a folder: its native commands and its stack cuts, by stem, sorted."""
    native: list[str]
    stack_cuts: list[str]


def read_capture_limits(folder: object) -> CaptureLimits:
    """A format-6 ``capture`` or ``capture-gc`` folder's native stack and stack cuts (PROBE.md, "Native capture
    inventory"): each ``./schedule_probe.exe`` command, a refused startup control or an off twin as much as a row, ran
    at the grade runner's stack, soft = hard = ``native_capture.STACK_BYTES``, and its shell recorded that effective
    stack in ``<stem>.limits.txt`` before it executed the command. The native commands are the stems of the ``.exit``
    files that ``raw-sha256.txt`` lists but ``tiny``, tiny.v's rocq compile, which keeps the stack it inherits and has
    no limits file. Their stack cuts are STACK_CUTS's stems (:func:`_stack_cuts`). Returns both, sorted.
    :class:`Refused`, naming the stem or its file, for a listed file that is absent, unreadable or not of its listed
    sha256; a native command whose standard output, standard error or limits file ``raw-sha256.txt`` does not list; a
    limits file other than the two lines ``stack_soft_bytes=<bytes>`` and ``stack_hard_bytes=<bytes>`` at that stack;
    a limits file of no native command, tiny's included; and a stack-cut list that :func:`_stack_cuts` refuses. No
    probe line is read: :func:`read_native_capture` and formats 2-5 keep their own contracts."""
    # native_capture imports this module; its STACK_BYTES, the stack's one Python owner, is read at call time.
    from schedule_probe import native_capture
    folder = Path(folder)
    expected = (f"stack_soft_bytes={native_capture.STACK_BYTES}\n"
                f"stack_hard_bytes={native_capture.STACK_BYTES}\n").encode()
    try:
        lines = (folder / "raw-sha256.txt").read_text(encoding="utf-8").splitlines()
    except (OSError, UnicodeDecodeError) as error:
        raise Refused(f"raw-sha256.txt: unreadable ({error})") from None
    # sha256sum's lines, each naming a file of the folder the capture wrote (H1's /scratch/out/...).
    raw, directories = {}, set()
    for number, line in enumerate(lines, 1):
        match = re.fullmatch(r"([0-9a-f]{64})  (.+)", line)
        if match is None:
            raise Refused(f"raw-sha256.txt:{number}: not '<sha256>  <path>'")
        directory, _, name = match[2].rpartition("/")
        if name in raw:
            raise Refused(f"raw-sha256.txt:{number}: {name} listed twice")
        raw[name] = match[1]
        directories.add(directory)
    if len(directories) != 1:
        raise Refused("raw-sha256.txt: not the files of one folder")
    for name, digest in raw.items():
        try:
            with (folder / name).open("rb") as source:
                actual = hashlib.file_digest(source, "sha256").hexdigest()
        except OSError as error:
            raise Refused(f"{name}: listed in raw-sha256.txt, unreadable ({error.strerror})") from None
        if actual != digest:
            raise Refused(f"{name}: sha256 {actual}, not raw-sha256.txt's {digest}")
    native = sorted(name.removesuffix(".exit") for name in raw if name.endswith(".exit") and name != "tiny.exit")
    if not native:
        raise Refused("raw-sha256.txt lists no native command")
    for stem in native:
        limits = stem + native_capture.LIMITS
        if limits not in raw:
            raise Refused(f"{stem}: " + ("its limits file is not in raw-sha256.txt" if (folder / limits).exists()
                                         else "no limits file: its effective stack is not recorded"))
        unlisted = [stem + suffix for suffix in (".stdout", ".stderr") if stem + suffix not in raw]
        if unlisted:
            raise Refused(f"{stem}: raw-sha256.txt does not list {', '.join(unlisted)}")
        recorded = (folder / limits).read_bytes()
        if recorded != expected:
            raise Refused(f"{stem}: effective stack {recorded!r}, not soft = hard = {native_capture.STACK_BYTES}")
    files = {name for name in raw if name.endswith(native_capture.LIMITS)}
    files |= {path.name for path in folder.glob("*" + native_capture.LIMITS)}
    stray = sorted(files - {stem + native_capture.LIMITS for stem in native})
    if stray:
        raise Refused(f"{stray[0].removesuffix(native_capture.LIMITS)}: a limits file, but no native command")
    return CaptureLimits(native, _stack_cuts(folder, raw, native))


def _stack_cuts(folder: Path, raw: Mapping[str, str], native: list[str]) -> list[str]:
    """The stack cuts of a capture folder whose ``raw`` files :func:`read_capture_limits` has checked, its ``native``
    commands each with its limits file at the grade stack: STACK_CUTS, hash-bound in ``raw``, lists in one stem per
    line, once each, exactly the native commands that exit nonzero with STACK_OVERFLOW_LINE as a whole line of their
    standard error (:func:`stack_overflow`). Returns them, sorted. :class:`Refused`, naming STACK_CUTS or the stem,
    for a list that is absent, not in ``raw``, not UTF-8, without its last newline or with a line that is no stem; a
    stem listed twice, or listed but no native command, or one that exits 0 or lacks the line; an exit file that is
    not one exit status; and a native command that exits nonzero with the line but is not listed."""
    if STACK_CUTS not in raw:
        raise Refused(f"{STACK_CUTS}: " + ("not in raw-sha256.txt" if (folder / STACK_CUTS).exists()
                                           else "absent: the capture recorded no stack-cut list"))
    try:
        text = (folder / STACK_CUTS).read_bytes().decode("utf-8")
    except UnicodeDecodeError:
        raise Refused(f"{STACK_CUTS}: not UTF-8") from None
    if text and not text.endswith("\n"):
        raise Refused(f"{STACK_CUTS}: not one stem per line")
    listed = []
    for number, stem in enumerate(text[:-1].split("\n") if text else [], 1):
        if _STEM.fullmatch(stem) is None:
            raise Refused(f"{STACK_CUTS}:{number}: {stem!r} is not a stem")
        if stem in listed:
            raise Refused(f"{stem}: listed twice in {STACK_CUTS}")
        if stem not in native:
            raise Refused(f"{stem}: listed in {STACK_CUTS}, but not a native command")
        listed.append(stem)
    for stem in native:
        status = (folder / (stem + ".exit")).read_bytes()
        if re.fullmatch(rb"(0|[1-9][0-9]*)\n", status) is None:
            raise Refused(f"{stem}: exit file {status!r} is not one exit status")
        code = int(status)
        # The line is ASCII: undecodable bytes elsewhere in the stream change no line boundary.
        overflow = stack_overflow((folder / (stem + ".stderr")).read_bytes().decode("utf-8", "replace"))
        if stem in listed and not (code and overflow):
            raise Refused(f"{stem}: listed in {STACK_CUTS}, but " + (
                "it exits 0" if overflow else f"its standard error lacks {STACK_OVERFLOW_LINE!r}"))
        if code and overflow and stem not in listed:
            raise Refused(f"{stem}: a stack overflow (exit {code}) that {STACK_CUTS} does not list")
    return sorted(listed)


def read_stack_cuts(out: object) -> dict[str, list[str]]:
    """The stack cuts of both format-6 capture folders of D's core under ``out`` (build.sh's $OUT), by folder name:
    each :func:`read_capture_limits`'s, which refuses a folder whose hashes, limits or list it cannot accept."""
    out = Path(out)
    return {name: read_capture_limits(out / name).stack_cuts for name in CAPTURE_FOLDERS}


def stack_cut_bytes(record: object) -> bytes:
    """``record``'s one form in the core's CORE_STACK_CUTS: sorted-key, two-space-indented JSON and a newline."""
    return (json.dumps(record, indent=2, sort_keys=True) + "\n").encode()


def stack_cut_triggers(record: Mapping[str, Sequence[str]]) -> list[str]:
    """One ``stack cut: <folder> <stem>`` report trigger for each stack cut of a core's ``record``, folder by
    folder: a stack cut is no witness, and it comes to the architect before any preflight Job."""
    return [f"stack cut: {name} {stem}" for name in CAPTURE_FOLDERS for stem in record[name]]


def read_core_stack_cuts(data: bytes) -> dict[str, list[str]]:
    """The record in a core's CORE_STACK_CUTS, ``data``: for each of CAPTURE_FOLDERS, its sorted, duplicate-free stack
    cuts by stem, in :func:`stack_cut_bytes`'s form. :class:`Refused`, naming CORE_STACK_CUTS, for any other bytes."""
    try:
        record = json.loads(data.decode("utf-8"))
    except ValueError as error:
        raise Refused(f"{CORE_STACK_CUTS}: not JSON ({error})") from None
    if not isinstance(record, dict) or sorted(record) != sorted(CAPTURE_FOLDERS):
        raise Refused(f"{CORE_STACK_CUTS}: not one stem list for each of {', '.join(CAPTURE_FOLDERS)}")
    for name, stems in record.items():
        if not (isinstance(stems, list) and all(isinstance(stem, str) and _STEM.fullmatch(stem) for stem in stems)
                and stems == sorted(set(stems))):
            raise Refused(f"{CORE_STACK_CUTS}: {name}'s stack cuts are not a sorted list of distinct stems")
    if data != stack_cut_bytes(record):
        raise Refused(f"{CORE_STACK_CUTS}: not in its one form")
    return record


def write_stack_cuts(out: object) -> dict[str, list[str]]:
    """build.sh's P2 python-checks, after both captures: ``out``/CORE_STACK_CUTS, the core's record of every stack cut
    of both folders by name (:func:`read_stack_cuts`), and one :func:`stack_cut_triggers` line each on standard output,
    which build.sh's p1_run puts in build.log. A refused folder writes nothing. Returns the record."""
    out = Path(out)
    record = read_stack_cuts(out)
    (out / CORE_STACK_CUTS).write_bytes(stack_cut_bytes(record))
    for trigger in stack_cut_triggers(record):
        print(trigger)
    return record


def classify_portfolio_row(row, pb, stdout, stderr, exit_code, *, sample="main", k=None, unrun_reason=None):
    """Classify P2's retained native commands, not benchmark runs or Rocq witnesses.

    A cut is evidence of an ending only. The one-second threshold reports a measurement;
    it never changes a completed witness into a failure.
    """
    entry = row in ("P2-R5-bounded", "P2-R8", "B09", "B10")
    result = {"row": row, "pb": pb, "sample": sample, "mode": "bounded-entry" if entry else "schedule",
              "classification": "wrong answer", "cut_kind": None, "attempts": [],
              "bounded_wall_seconds": None, "report_triggers": [], "reason": None}
    if unrun_reason is not None:
        result.update(classification="unrun", reason=unrun_reason)
    elif exit_code in (124, 137):
        result.update(classification="cut", cut_kind="time", reason=f"exit {exit_code}")
    elif any(word in stderr.lower() for word in
             ("out_of_memory", "out of memory", "cannot allocate memory", "address space limit",
              "std::bad_alloc", "failed to allocate")):
        result.update(classification="cut", cut_kind="memory", reason=f"allocation failure (exit {exit_code})")
    elif stack_overflow(stderr):
        # OCaml's uncaught Stack_overflow at the guarded command's 16 GiB stack (native_capture.STACK_BYTES).
        result.update(classification="cut", cut_kind="stack", reason=f"stack overflow (exit {exit_code})")
    else:
        try:
            if row not in ("P2-R5", "P2-R5-bounded", "P2-R8", "P2-R9", "B09", "B10") or pb not in ("Conv", "Cumul"):
                raise Refused("unknown native row or conversion problem")
            if type(exit_code) is not int or exit_code != 0:
                raise Refused(f"unexpected exit {exit_code}")
            read = read_native_capture(stderr)
            if (read["format"] != 6 or not read["probe"]["capture"] or not read["probe"]["all"] or
                    read["lost_lines"] or read["open_phases"]):
                raise Refused("not a complete observed format-6 capture")
            for field, expected in (("short_steps", 1_000_000), ("bounded_conv_fuel", 1278),
                                    ("bounded_red_fuel", 1760), ("full_steps", 4_000_000_000),
                                    ("full_conv_fuel", 2**62), ("full_red_fuel", 2**62)):
                if read["probe"][field] != expected:
                    raise Refused(f"wrong native header {field}")
            if entry:
                if read["declarations"] or read["outside_conversions"]:
                    raise Refused("direct entry contains schedule conversions")
                entries = read["bounded_entries"]
                samples = [e["sample"] for e in entries]
                if row in ("B09", "B10") and sample == "search":
                    match = re.search(rf"^{row} {pb} K ([1-9][0-9]*)\n?$", stdout, re.MULTILINE)
                    if match is None or not 0 < int(match[1]) < 128:
                        raise Refused("native search did not find K in 1..127")
                    k = int(match[1])
                    expected_samples = [f"{row}/search/{n}" for n in range(128)]
                    bounds = [(128, n) for n in range(128)]
                    answers = [e["oracle"]["answer"] for e in entries]
                    if len(answers) != 128 or answers[k] != "accepted" or "accepted" in answers[:k]:
                        raise Refused("search does not identify the first success over 0..127")
                    expected_stdout = "".join(f"{row} {pb} search/{n} {a}\n" for n, a in enumerate(answers))
                    expected_stdout += f"{row} {pb} K {k}\n"
                    result["k"] = k
                else:
                    expected_samples = [row + "/" + sample]
                    if row in ("B09", "B10"):
                        if type(k) is not int or not 0 < k < 128:
                            raise Refused("missing native search K")
                        red = {"K-1": k - 1, "K": k, "K+1": k + 1, "default": 2**62, "full": 2**62}.get(sample)
                        if red is None:
                            raise Refused("unknown boundary sample")
                        bounds = [(2**62 if sample == "full" else 128, red)]
                    else:
                        bounds = [(32, 5) if row == "P2-R8" else (1278, 1760)]
                    expected_stdout = f"{row} {pb} {sample} {entries[0]['oracle']['answer']}\n" if entries else ""
                if samples != expected_samples or any(e["pb"] != pb for e in entries):
                    raise Refused("missing, extra or reordered bounded-entry samples")
                attempts = [e["oracle"] for e in entries]
                for a, (conv, red) in zip(attempts, bounds):
                    if (a["conv_fuel_bound"], a["red_fuel_bound"]) != (conv, red):
                        raise Refused("wrong direct-entry fuels")
                if row == "P2-R8" and not (attempts[0]["answer"] == "accepted" and
                                           attempts[0]["caught_exhaustion"] and
                                           attempts[0]["conv_fuel_o_hits"] + attempts[0]["red_fuel_o_hits"] > 0):
                    raise Refused("R8 must catch inner exhaustion and succeed in the same invocation")
                if row in ("B09", "B10") and sample != "search":
                    a = attempts[0]
                    if sample == "K-1":
                        if a["answer"] != "fuel" or a["why"] != f"isconv_prog Fix {1 if row == 'B09' else 2}" or a["nested_fuel"]:
                            raise Refused("boundary predecessor did not fail at its physical reducer site")
                    elif a["answer"] != "accepted":
                        raise Refused("boundary or full-default oracle did not accept")
                if row == "P2-R5-bounded":
                    result["bounded_wall_seconds"] = attempts[0]["seconds"]
            else:
                decls = read["declarations"]
                if (len(decls) != 1 or decls[0]["end_line"] is None or decls[0]["result"] != "ok" or
                        read["outside_conversions"] or read["bounded_entries"] or len(decls[0]["conversions"]) != 1):
                    raise Refused("expected one complete schedule conversion")
                call = decls[0]["conversions"][0]
                attempts = call["attempts"]
                if call["result"] != "ok" or attempts[2]["answer"] != "error":
                    raise Refused("expected bounded ordinary error and final Checked")
                if row == "P2-R5":
                    if ([a["stage"] for a in attempts] != list(STAGES_BY_FORMAT[6]) or
                            attempts[1]["answer"] != "CbnNoRule" or attempts[3]["answer"] != "CbnNoRule" or
                            attempts[4]["answer"] != "accepted"):
                        raise Refused("R5 did not reach the real full oracle after both CbnNoRule answers")
                else:
                    if attempts[1]["answer"] != "CbnFail" or attempts[1]["why"] != "CbnWSteps":
                        raise Refused("R9 short machine did not exhaust")
                    if call["stage"] not in ("full-machine", "full-oracle"):
                        raise Refused("R9 did not fall through in schedule order")
                    result["bounded_wall_seconds"] = attempts[2]["seconds"]
                expected_stdout = f"{row} {pb} Checked\n"
            result["attempts"] = attempts
            if stdout != expected_stdout:
                raise Refused("stdout does not agree with the observed answer")
            result["classification"] = "witness"
        except (Refused, IndexError, KeyError) as error:
            result["reason"] = str(error)
    if result["classification"] != "witness":
        result["report_triggers"].append(f"{row} {pb} {sample}: {result['classification']}: {result['reason']}")
    if result["bounded_wall_seconds"] is not None and result["bounded_wall_seconds"] > 1:
        result["report_triggers"].append(f"{row} {pb}: real bounded attempt exceeded 1 s wall")
    return result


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


def _percent(share: float, what: str) -> str:
    """``share`` as a percentage with one decimal. :class:`Refused`, naming ``what``, when the percentage is not
    :func:`_num`'s finite number (a share above about 1.8e306)."""
    percent = _finite(share * 100, f"{what}: the share {share} as a percentage")
    return f"{percent:.1f}%"


def _stages(conv: Mapping) -> tuple:
    """The stages of a conversion aggregate in its format's order (:data:`STAGES_BY_FORMAT`). The reader checked the
    aggregate against its run's format, so its ``stage_s`` keys are exactly format 3's or format 2's. The order never
    comes from the mapping, whose keys a JSON round trip with ``sort_keys`` reorders."""
    keys = set(conv["stage_s"])
    for stages in STAGES_BY_FORMAT.values():
        if keys == set(stages):
            return stages
    raise Refused(f"conversion aggregate has unknown stages: {sorted(keys)}")


def _passes(conv: Mapping | None) -> str:
    """Format 3's machine counters count both machine passes, the short one and the full one; the profile says so."""
    return " (both machine passes)" if conv and _stages(conv) == STAGES_BY_FORMAT[3] else ""


def _stage_of(conv: Mapping | None) -> str:
    """The stage that spent the most seconds of a declaration's conversions, with its seconds; on a tie, the stage
    that its format runs first."""
    if not conv:
        return "hypothesis: no counters measured"
    stages = _stages(conv)
    stage = max(stages, key=lambda name: (conv["stage_s"][name], -stages.index(name)))
    return f"{stage} {conv['stage_s'][stage]:,.3f} s"


def _whys(conv: Mapping | None) -> str:
    if not conv:
        return "hypothesis: no counters measured"
    why = conv["machine"]["why"]
    return (", ".join(f"{reason} {count:,}" for reason, count in sorted(why.items(), key=lambda kv: (-kv[1], kv[0])))
            or "none") + _passes(conv)


def _steps_text(declaration: Mapping) -> str:
    """A declaration's machine steps: an open one's last ``gc`` line's ``decl_steps``, as the writer printed it (the
    completed steps once, plus only the active machine's live ticks), else its counters' ``steps_sum``."""
    steps = None
    if declaration["last_gc"] is not None and declaration["end_line"] is None:
        steps = declaration["last_gc"]["decl_steps"]
    elif declaration["conv"]:
        steps = declaration["conv"]["machine"]["steps_sum"]
    return _n(steps) + (_passes(declaration["conv"]) if steps is not None else "")


def _in_progress(gc: Mapping) -> str:
    """The sentence on the conversion in progress at a censored declaration's last ``gc`` line. Format 3 adds the open
    attempt (its own seconds, budget and steps) and the completed attempts before it; its ``conv_steps`` counts both
    machine passes."""
    text = (f"The conversion in progress at the last gc line (probe line {gc['line']}): stage {gc['conv_stage']}, "
            f"{_s(gc['conv_s'])} s, machine steps {_n(gc['conv_steps'])}")
    if _passes(gc["decl_conv"]):
        active = gc["active_attempt"]
        done = ", ".join(f"{attempt['stage']} {attempt['answer']}" for attempt in gc["attempts"]) or "none"
        if active is not None:
            text += (f"{_passes(gc['decl_conv'])}, its open attempt {_s(gc['conv_stage_s'])} s with budget "
                     f"{_n(active['budget'])} and steps {_n(active['steps'])}, after the completed attempts: {done}")
        else:
            text += f", normal attempt closed, after the completed attempts: {done}"
        if gc.get("shadow") is not None:
            shadow = gc["shadow"]
            text += f", shadow {shadow['answer'] or 'open (unknown)'} CPU {_s(shadow['cpu_s'])} s"
    return text + (f", heads {json.dumps(gc['conv_lhs_head'], sort_keys=True)} and "
                   f"{json.dumps(gc['conv_rhs_head'], sort_keys=True)} (censored).")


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
    with no counters measured is marked ``hypothesis``. Reads of probe formats 2 and 3 mix: each declaration's stages
    are its own format's, in that format's order, so format 3's short pass is never format 2's single machine, and
    format 3's machine reasons and steps are marked ``(both machine passes)``."""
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
            "-" if slow is None or slow["share"] is None else _percent(
                slow["share"], f"{read['run_id']}, {slow['name']} at {slow['pos']}") + (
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
            out.append(f"| {d['name']} | {d['pos']} | {_s(d['wall_s'])} | {_s(d['cpu_s'])} | {_s(d['fresh_s'])} | {how} | "
                       f"{_stage_of(d['conv'])} | {_steps_text(d)} | {_stuck_text(d['stuck'])} |")
        gc = next((d["last_gc"] for d in read["declarations"] if d["censored"] and d["last_gc"]), None)
        if gc is not None and gc["conv_stage"] is not None:
            out += ["", _in_progress(gc)]
    return "\n".join(out) + "\n"
