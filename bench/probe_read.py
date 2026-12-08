"""The reading of a probe run (plan.md v20, 5.4, R1, k1; format 3: plan.md v27; format 4: plan v31, G1 census):
:func:`read_probe` over a run's ``output.txt``, its samples and its ``record.json``; :func:`read_native_capture` over
the probe lines of a native capture, which has no record; :func:`profile_md`, the ``profile.md`` table of T4 from a
list of reads.

The probe lines are ``bench/PROBE.md``'s: ``BET2428-PROBE `` and one JSON object. A run's first probe line declares
its probe format, 2 (the historical runs), 3 (the conversion schedule's ordered attempts) or 4 (format 2 with the
pre-force census); :func:`_fold` binds that format, and every probe line is read against it alone. The reader refuses
every line the format does not describe: an event of another name, a key absent or extra (so a line of another
format), a value of another type, out of its list or beyond the float range, ``null`` where the table allows none, in
format 3 an attempt path, total, fuel flag, result or step count that the line's own attempts contradict, and in
format 4 a census header of another schema or environment limit, a count that is a bool, a fraction, negative or
above the header's counter maximum, a counter object or envelope of other keys, a scope set or null against the
event's table, a pending snapshot on a line other than ``gc``, and totals that do not hold in a scope with no fault
or overflow. Format 2's events, values and reads are unchanged, and format 4 keeps them, its stages and meanings: no
budget is invented for its single machine. The probe format is not the format of ``check_run``'s
record, a separate number. Lines of Rocq (any line that does not start with the prefix) are the base's output: the
verdict is BET-1402's T1 (``outcome.run_verdict``) over them and the record. The samples are ``check_run``'s
sampler's (``samples.jsonl``, or the parts ``samples-<n>.jsonl`` joined in order); the record is ``check_run``'s
``record.json``, read by ``check_run.read_record``, its one reader.

Both readers share the fold of the probe lines (:func:`_fold`), which needs no record: each declaration that
``check_wf_decls`` started (its seconds, words, collections, heap, stack, stuck constants and conversions; an open one
takes its counters from its last ``gc`` line), the phases, the ``gc`` lines and the lost probe lines (gaps of
``seq``). Open declaration times cover only the last captured observation, not the process's unobserved tail; absent
observations remain unknown. :func:`read_native_capture` gives the fold alone: no run id, sample, verdict, run
directory or censoring, so ``x4_record.row17_evidence`` takes it for no evidence. In format 4 both readers also give
the top-level ``preforce`` census object and keep each validated envelope beside its line (:func:`_fold`); a read of
format 2 or 3 has neither, so its shape is unchanged. ``bench/preforce_read.py`` reads the counts.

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
from typing import NamedTuple

import bet1402
import capture_diagnostics
import check_run

PREFIX = check_run.PROBE_PREFIX
#: The probe formats read: 2, the historical runs' (their bytes and meanings unchanged), 3, the conversion
#: schedule's, and 4, format 2 with the pre-force census (PROBE.md). The first probe line declares one, and the run is
#: read against it alone.
FORMATS = (2, 3, 4)
PHASES = ("quoting", "glue-checking", "translation", "checking")
#: Each format's stages, in the order a conversion runs them: the keys of a conversion aggregate's ``decided`` and
#: ``stage_s``, a ``convert`` line's ``stage``, a ``gc`` line's ``conv_stage``. Format 2 has one machine, whose budget
#: no line records; format 3 has a short and a full machine pass, each with the starting budget it printed; format 4
#: keeps format 2's stages and their meanings.
STAGES_BY_FORMAT = {2: ("syntactic", "machine", "oracle"), 3: ("syntactic", "short-machine", "oracle", "full-machine"),
                    4: ("syntactic", "machine", "oracle")}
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
ACCEPTED = ("equal", "CbnYes", "accepted")
_HEADS = ("lhs_head", "rhs_head", "lhs_whnf_head", "rhs_whnf_head")
STUCK_BY = ("machine", "reducer-axiom", "reducer-prim-partial", "reducer-prim-no-denotation", "reducer-prim-not-literal")
HEAD_KINDS = ("tConst", "tInd", "tConstruct", "tRel", "tVar", "tEvar", "tSort", "tProd", "tLambda", "tLetIn", "tCase",
              "tProj", "tFix", "tCoFix", "tPrim")
SAMPLE_KEYS = frozenset(("at", "seconds", "memory_current", "procs", "gaps"))
#: Format 4's pre-force census (PROBE.md, "The pre-force census"): the header's census fields, the one schema and
#: environment limit this reader knows, a counter object's keys, cell kinds and classes, and an envelope's keys.
PREFORCE_HEADER = ("preforce_schema", "preforce_env_limit", "preforce_counter_max")
PREFORCE_SCHEMA = 1
PREFORCE_ENV_LIMIT = 256
CELLS = ("susp", "done", "busy", "fwd", "missing")
CELL_PAIRS = tuple(f"{first}/{second}" for first in CELLS for second in CELLS)
CLASSES = ("shape_mismatch", "unknown_code", "free_same_id", "unknown_environment", "invalid_environment",
           "inspection_limit")
COUNTER_KEYS = ("visits", "cell_pairs", "classes", "faults", "overflow")
SCOPES = ("declaration", "conversion", "outside")
ENVELOPE_KEYS = (*SCOPES, "conversion_index", "pending")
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


def _conv(value: object, fmt: int, *, null: bool = False) -> None:
    if value is None and null:
        return
    stages = STAGES_BY_FORMAT[fmt]
    seconds = _secs if fmt == 3 else _num
    conv = _keys(value, ("n", "decided", "refused", "refused_fuel", "stage_s", "machine", "longest"), "conv")
    for key in ("n", "refused", "refused_fuel"):
        _int(conv[key])
    for stage, entry in _keys(conv["decided"], stages, "conv.decided").items():
        _keys(entry, ("n", "s"), f"conv.decided.{stage}")
        _int(entry["n"])
        seconds(entry["s"])
    for entry in _keys(conv["stage_s"], stages, "conv.stage_s").values():
        seconds(entry)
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
        seconds(conv["longest"]["s"])
        _str(conv["longest"]["stage"], among=stages)
    if fmt == 3:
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


def _proc(doc: dict) -> None:
    _str(doc["proc_error"], null=True)
    for key in ("vm_rss_kb", "vm_hwm_kb", "vm_stk_kb"):
        if doc["proc_error"] is None:
            _int(doc[key])
        elif doc[key] is not None:
            raise _Bad(f"{key} is not null beside proc_error")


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
    """Format 4's census count: a JSON integer, never a bool or a fraction, from 0 to the header's
    ``preforce_counter_max``."""
    if isinstance(value, bool) or not isinstance(value, int) or value < 0:
        raise _Bad(f"{what} is {value!r}, not a whole number")
    if value > counter_max:
        raise _Bad(f"{what} is {value}, above preforce_counter_max {counter_max}")


def _counter(value: object, what: str, counter_max: int) -> None:
    """Format 4's counter object (PROBE.md, "The counter object"): exactly its five keys, its 25 cell pairs and its
    six classes, each count :func:`_count`'s, and ``overflow`` a bool. Without a fault or an overflow its totals hold:
    ``visits`` is the sum of the cell pairs, and the classes sum to ``susp/susp``. With a fault or an overflow the
    scope's counts are invalid evidence, and no total is required of them."""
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
    """Format 4's census fields of the ``probe`` line: the one schema and environment limit this reader knows, and a
    counter maximum that is a positive whole number."""
    for key, known in (("preforce_schema", PREFORCE_SCHEMA), ("preforce_env_limit", PREFORCE_ENV_LIMIT)):
        if type(doc[key]) is not int or doc[key] != known:
            raise _Bad(f"{key} is {doc[key]!r}, not {known}, the census this reader reads")
    if type(doc["preforce_counter_max"]) is not int or doc["preforce_counter_max"] < 1:
        raise _Bad(f"preforce_counter_max is {doc['preforce_counter_max']!r}, not a positive whole number")


def _envelope(doc: dict, key: str, counter_max: int) -> None:
    """Format 4's ``preforce`` envelope of a ``decl-end``, ``phase`` end, ``convert`` or ``gc`` line (PROBE.md, "The
    preforce envelope"): exactly its five keys. Each scope is a counter object (:func:`_counter`) where the event's
    table gives one and null elsewhere; all three are null while the observer's update is pending, which only a ``gc``
    line can show. ``conversion_index`` is a whole number from 1 exactly while a conversion runs: on a ``convert``
    line, and on a ``gc`` line whose ``conv_stage`` is set."""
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
#: Format 4 is format 2 with the census: the header's census fields, and a ``preforce`` envelope as the last field of
#: the four events that carry counts.
_PREFORCE_EVENTS = ("phase-end", "decl-end", "convert", "gc")
EVENT_KEYS[4] = {key: (*keys, *(PREFORCE_HEADER if key == "probe" else ("preforce",) if key in _PREFORCE_EVENTS else ()))
                 for key, keys in EVENT_KEYS[2].items()}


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
    """Check every event field against the tables for ``fmt`` in ``bench/PROBE.md``; ``counter_max``: a format-4
    run's ``preforce_counter_max``, from its header."""
    ev = doc["ev"]
    key = f"phase-{doc.get('edge')}" if ev == "phase" else ev
    events = EVENT_KEYS[fmt]
    if key not in events:
        raise _Bad(f"the event {ev!r} (edge {doc.get('edge')!r}) is not one PROBE.md describes")
    _keys(doc, events[key], f"a {ev} line")
    _int(doc["seq"])
    _num(doc["t"])
    stages = STAGES_BY_FORMAT[fmt]
    seconds = _secs if fmt == 3 else _num
    if ev == "probe":
        _int(doc["format"])
        if doc["format"] != fmt:
            raise _Bad(f"format {doc['format']} in a run of format {fmt}")
        _int(doc["pid"])
        _str(doc["ocaml"])
        if fmt == 4:
            _preforce_header(doc)
    elif ev == "phase":
        _str(doc["phase"], among=PHASES)
        _num(doc["cpu"])
        if key == "phase-end":
            seconds(doc["wall_s"])
            seconds(doc["cpu_s"])
            _str(doc["exn"], null=True)
            outside = _keys(doc["outside"], ("stuck", "conv"), "outside")
            _stuck(outside["stuck"])
            _conv(outside["conv"], fmt)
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
        seconds(doc["wall_s"])
        seconds(doc["cpu_s"])
        seconds(doc["fresh_s"], null=True)
        for word in _WORDS:
            _int(doc[word])
        _proc(doc)
        _stuck(doc["stuck"])
        _conv(doc["conv"], fmt)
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
            _head(doc[side], null=True)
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
        _stuck(doc["decl_stuck"], null=True)
        open_decl = doc["decl"] is not None
        for field in ("pos", "decl_s", "decl_conv", "decl_steps", "decl_stuck"):
            if (doc[field] is not None) != open_decl:
                raise _Bad(f"{field} is not set exactly while a declaration is open")
        _str(doc["conv_stage"], null=True, among=stages)
        for field in ("conv_s", "conv_stage_s"):
            seconds(doc[field], null=True)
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


class _Fold(NamedTuple):
    """The fold of a run's probe lines (the module docstring). ``open_decl`` is the declaration that has a start line
    and no end line (it is also in ``declarations``), or None. ``preforce``: format 4's top-level census object, None
    for formats 2 and 3."""

    format: int
    declarations: list
    open_decl: dict | None
    phases: list
    open_phases: list
    gc_lines: int
    lost_lines: int
    preforce: dict | None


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
    declaration's start line (row 9; in format 4, a conversion of no declaration may come first, since its census
    counts the time outside a declaration from the ``checking`` phase's start: PROBE.md, "Scopes, numbers and resets")
    or of another declaration, and a ``gc`` line of another declaration.

    Format 4 keeps each validated ``preforce`` envelope where its line is kept, without copying it: a declaration's
    ``preforce`` is the envelope of its latest line that holds the declaration's counts (its end line, else its last
    ``convert`` or ``gc`` line), with that line as ``preforce_line`` (both None before any); a conversion and a
    ``last_gc`` keep their line's; a phase keeps its end line's. The top-level census object holds the header's
    ``schema``, ``env_limit`` and ``counter_max``, and ``outside``: the last line made while no declaration was open
    (a ``phase`` end, ``convert`` or ``gc`` line), as ``{"line", "envelope"}``, or None without one."""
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
    outside = None
    seen_start = False
    previous_seq = -1
    for number, event in events:
        if event["seq"] <= previous_seq:
            raise Refused(f"probe line {number}: seq {event['seq']} after {previous_seq}")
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
                outside = {"line": number, "envelope": event["preforce"]}
        if ev == "probe":
            if number != first_number:
                raise Refused(f"probe line {number}: a second probe line (the first at line {first_number})")
        elif ev == "decl-start":
            if open_decl is not None:
                raise Refused(f"probe lines {open_decl['start_line']} and {number}: two start lines open")
            open_decl = _declaration(event, number)
            if fmt == 4:
                open_decl.update(preforce=None, preforce_line=None)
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
            if not seen_start and fmt != 4:
                raise Refused(f"probe line {number}: a conversion line before any declaration's start line")
            if event["decl"] is None:
                if open_decl is not None:
                    raise Refused(f"probe line {number}: a conversion of no declaration while line {open_decl['start_line']} is open")
            elif open_decl is None or (open_decl["name"], open_decl["pos"]) != (event["decl"], event["pos"]):
                raise Refused(f"probe line {number}: a conversion of {event['decl']} at {event['pos']}, not of the open declaration")
            conversion = {key: event[key] for key in keys["convert"] if key not in _COMMON}
            conversion["line"] = number
            if open_decl is not None:
                open_decl["conversions"].append(conversion)
        elif ev == "gc":
            gc_lines += 1
            if event["decl"] is not None:
                if open_decl is None or (open_decl["name"], open_decl["pos"]) != (event["decl"], event["pos"]):
                    raise Refused(f"probe line {number}: a gc line of {event['decl']} at {event['pos']}, not of the open declaration")
                open_decl["last_gc"] = {key: event[key] for key in keys["gc"] if key not in ("ev", "seq")} | {"line": number}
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
    if open_decl is not None and open_decl["last_gc"] is not None:
        gc = open_decl["last_gc"]
        open_decl.update(words={w: gc[w] for w in _WORDS}, proc={p: gc[p] for p in _PROC}, stuck=gc["decl_stuck"],
                         conv=gc["decl_conv"])
    preforce = None
    if fmt == 4:
        header = events[0][1]
        preforce = {"schema": header["preforce_schema"], "env_limit": header["preforce_env_limit"],
                    "counter_max": header["preforce_counter_max"], "outside": outside}
    return _Fold(fmt, declarations, open_decl, phases, sorted(open_phases), gc_lines, lost, preforce)


def read_probe(output_text: object, samples_text: object, record: object) -> dict:
    """5.4: the read of one probe run (the module docstring). :class:`Refused` for 5.4's refusals, in this order: a
    diagnostic capture (5.10) and ``no record`` (row 10); output that is not text, ``not a probe run`` (row 3) and probe
    lines in a run whose record says it is no probe build; then :func:`_fold`'s refusals, the probe header first; then a
    slowest declaration's share of the run's wall that is not :func:`_num`'s finite number, naming its timing line; then
    :func:`read_samples`'s refusals. A format-4 read adds the top-level ``preforce`` census object (:func:`_fold`)."""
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
        **({} if fold.preforce is None else {"preforce": fold.preforce}),
    }


def read_native_capture(output_text: object) -> dict:
    """The fold of a native capture's probe lines (the standard error of ``bench/schedule_probe`` or
    ``bench/preforce_probe``; PROBE.md, "H1 capture surface", "GC capture" and "Native census rows"), which has no
    record: ``format`` (the probe format), ``declarations`` (with their conversions and last ``gc`` line), ``phases``,
    ``open_phases``, ``gc_lines`` and ``lost_lines``, and for format 4 the top-level ``preforce`` census object. It
    names no run id, sample, verdict, run directory or censoring, and no declaration is ``censored`` or ``ended by``:
    the capture's stdout and exit status are separate facts that its caller keeps, and ``x4_record.row17_evidence``
    gives it no evidence. :class:`Refused` for output that is not text, ``not a probe run``, and :func:`_fold`'s
    refusals."""
    _lines, probe_lines = _probe_lines(output_text)
    fold = _fold(probe_lines)
    return {"format": fold.format, "declarations": fold.declarations, "phases": fold.phases,
            "open_phases": fold.open_phases, "gc_lines": fold.gc_lines, "lost_lines": fold.lost_lines,
            **({} if fold.preforce is None else {"preforce": fold.preforce})}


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
    aggregate against its run's format, so its ``stage_s`` keys are exactly format 3's or format 2's, which format 4
    keeps. The order never comes from the mapping, whose keys a JSON round trip with ``sort_keys`` reorders."""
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
        text += (f"{_passes(gc['decl_conv'])}, its open attempt {_s(gc['conv_stage_s'])} s with budget "
                 f"{_n(active['budget'])} and steps {_n(active['steps'])}, after the completed attempts: {done}")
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
    with no counters measured is marked ``hypothesis``. Reads of probe formats 2, 3 and 4 mix: each declaration's
    stages are its own format's, in that format's order, so format 3's short pass is never format 2's single machine,
    and format 3's machine reasons and steps are marked ``(both machine passes)``. A format-4 read gives format 2's
    cells: its census counts are ``bench/preforce_read.py``'s, not the profile's."""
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
