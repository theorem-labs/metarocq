"""``same_susp_gate.py``: the step gate of plan v38 (G1, "a proved same-suspension rule", measurement 3) and step 4's
target rule, one case per row: ``test_step_gate_rows`` (the plan's rows and the gate's own), ``test_target_rows``,
``test_input_refusals``, and the command over the real runs (``test_command_self_comparison``).

Every input is a real record of the private fixture store's ``probe/same-susp-gate/`` (its ``SOURCES.md``): the census
long report's pinned ``summary.json``, F's profile-v2 format-2 probe runs of the three long objects (build 5b1a7a05),
and one V4 F probe run of a fast object, which the census summary does not hold. A row that the real records do not
hold changes a real record in the test, never the stored file: a field of one declaration's ``decl-end`` line of F's
real output (``test_probe_read._line``), read again through ``probe_read``; a run cut after a declaration's start line,
which is what a run that stopped there wrote (the real long runs stopped at the cap); or an entry of the real summary.
Objects and declarations are read from the store, never written here.
"""

from __future__ import annotations

import copy
import functools
import hashlib
import json
import re
from fractions import Fraction
from pathlib import Path
from typing import NamedTuple

import pytest

import preforce_read as fr
import private_fixtures
import probe_read as pr
import same_susp_gate as sg
from test_preforce_read import V2_CHANGES
from test_probe_read import _line, _put, record_bytes, schedule_captures

MEMBER = "probe/same-susp-gate"
#: The census long report's ``summary.json`` (plan v38; ``long/summary.json`` of the census evidence, artifact v2).
SUMMARY_SHA256 = "4555d0b65e48ad439c65e8cf3ee3dabc95e4e07d30ab73c8d7f6829789fe1cc5"
#: F's format-2 probe build of profile v2: its commit and its tarball's sha256, as both arms' build of the F-against-F
#: indexes.
F_PROBE_COMMIT = "5b1a7a05a01bcda888ec76ccb9f6c4bc15d985ca"
F_PROBE_SHA256 = "cef9655f142aaa817f984ccb3d899f9da76c92918080e2dacae89116de6cbfaa"
BUILDS = {arm: {"build_commit": F_PROBE_COMMIT, "build_sha256": F_PROBE_SHA256} for arm in ("f", "candidate")}
FILES = ("record.json", "output.txt", "samples.jsonl")
STEPS = ("conv", "machine", "steps_sum")


class Real(NamedTuple):
    """A real probe run of the store: its index entry, its files' text and its read."""

    entry: dict
    output: str
    samples: str
    record: bytes
    read: dict


def _sha(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


@functools.cache
def _member() -> Path:
    return private_fixtures.root() / MEMBER


@functools.cache
def _real(kind: str) -> tuple:
    """The store's real runs of ``kind`` (``f-probe`` or ``v4-fprobe``) in folder order, read through ``probe_read``.
    The reads are shared: a test never changes one in place."""
    out = []
    for path in sorted((_member() / kind).glob("*/*/record.json")):
        folder = path.parent
        data = {name: (folder / name).read_bytes() for name in FILES}
        read = pr.read_or_refusal(data["output.txt"].decode(), data["samples.jsonl"].decode(), data["record.json"])
        assert "refused" not in read, read
        entry = {"run_id": read["run_id"], "sample": read["sample"], "dir": str(folder),
                 "files": {name: _sha(body) for name, body in data.items()}}
        out.append(Real(entry, data["output.txt"].decode(), data["samples.jsonl"].decode(), data["record.json"], read))
    return tuple(out)


def _runs() -> tuple:
    return _real("f-probe")


@functools.cache
def _summary_bytes() -> bytes:
    return (_member() / "census" / "summary.json").read_bytes()


def _summary() -> dict:
    """The real census summary, a fresh copy for each call."""
    return json.loads(_summary_bytes())


def _census(summary: dict, obj: str) -> dict:
    return next(run for run in summary["runs"] if run["identity"]["object"] == obj)


def _obj(real: Real) -> str:
    return real.read["object"]


def _by_pos(read: dict) -> dict:
    return {d["pos"]: d for d in read["declarations"]}


def _complete(read: dict, pos: int) -> bool:
    return _by_pos(read)[pos]["end_line"] is not None


def _steps(declaration: dict) -> int:
    return declaration["conv"]["machine"]["steps_sum"]


def _positives(real: Real, summary: dict | None = None) -> list:
    """The positions the census summary lists as positive whose declaration F's run completed, in order."""
    run = _census(_summary() if summary is None else summary, _obj(real))
    by_pos = _by_pos(real.read)
    return sorted(d["pos"] for d in run["positives"]["declarations"]
                  if d["pos"] in by_pos and by_pos[d["pos"]]["end_line"] is not None)


def _unsnapped() -> Real:
    """The long object whose census run lists a declaration scope without a valid snapshot (its open declaration)."""
    found = [real for real in _runs()
             if any(u["scope"] == "declaration" for u in _census(_summary(), _obj(real))["unknown"])]
    assert len(found) == 1
    return found[0]


def _slow_top() -> list:
    """The long objects whose positive declaration of most machine steps took more than 6,000 s in F's run: the A/B
    target rule never takes it, so its reduction makes the object pass without making it a target."""
    found = []
    for real in _runs():
        top = max(_positives(real), key=lambda pos: _steps(_by_pos(real.read)[pos]))
        if _by_pos(real.read)[top]["wall_s"] > 6000:
            found.append((real, top))
    assert len(found) == 2
    return found


def _add(*path, delta):
    def change(doc):
        for key in path[:-1]:
            doc = doc[key]
        doc[path[-1]] += delta
    return change


def _text(lines: list) -> str:
    return "\n".join(lines)


def _reread(real: Real, text: str) -> dict:
    read = pr.read_or_refusal(text, real.samples, real.record)
    assert "refused" not in read, read
    return read


def _edit(real: Real, changes: dict) -> dict:
    """``real``'s read with each ``{pos: change}`` applied to that declaration's ``decl-end`` line of its output."""
    lines, by_pos = real.output.split("\n"), _by_pos(real.read)
    for pos, change in changes.items():
        _line(by_pos[pos]["end_line"], change)(lines)
    return _reread(real, _text(lines))


def _cut(real: Real, pos: int) -> dict:
    """``real``'s read had its run stopped right after the start line of the declaration at ``pos``."""
    lines = real.output.split("\n")
    return _reread(real, _text(lines[:_by_pos(real.read)[pos]["start_line"]]) + "\n")


def _where(declaration: dict) -> dict:
    return {"name": declaration["name"], "pos": declaration["pos"], "occurrence": 1}


def _entry(result: dict, obj: str) -> dict:
    return next(entry for entry in result["objects"] if entry["object"] == obj)


def _excluded(entry: dict, pos: int) -> list:
    return [e for e in entry["exclusions"] if e["pos"] == pos]


def _unknown_steps(real: Real, positions) -> int:
    return sum(_by_pos(real.read)[pos]["conv"]["machine"]["steps_unknown"] for pos in positions)


# --- test_step_gate_rows ----------------------------------------------------------------------------------------------


def _ratio_case(extra: int):
    """On one positive declaration, F's copy has ``d`` (0 to 9) steps more and the candidate's ``k`` fewer, so that
    the candidate's positive steps are 9/10 of F's plus ``extra``."""
    real = _unsnapped()
    positives = _positives(real)
    total = sum(_steps(_by_pos(real.read)[pos]) for pos in positives)
    top = max(positives, key=lambda pos: _steps(_by_pos(real.read)[pos]))
    d = -total % 10
    want = 9 * (total + d) // 10 + extra
    f = _edit(real, {top: _add(*STEPS, delta=d)})
    candidate = _edit(real, {top: _add(*STEPS, delta=want - total)})
    assert _by_pos(candidate)[top]["conv"]["machine"]["steps_max"] <= _steps(_by_pos(candidate)[top])
    entry = _entry(sg.evaluate([(_obj(real), f, candidate)], _summary()), _obj(real))
    unknown = _unknown_steps(real, positives)
    return entry, {"declarations": len(positives), "f_steps": total + d, "candidate_steps": want,
                   "ratio": str(Fraction(want, total + d)), "decimal": "0.900000", "limit": "9/10",
                   "steps_unknown": {"f": unknown, "candidate": unknown}}


def _ratio_exactly_090():
    entry, measure = _ratio_case(0)
    assert measure["ratio"] == "9/10"
    assert entry["measure"] == {**measure, "passed": True, "reason": None}
    assert (entry["result"], entry["defects"]) == ("passed", [])


def _ratio_just_above():
    entry, measure = _ratio_case(1)
    assert Fraction(measure["ratio"]) > Fraction(9, 10)
    assert entry["measure"] == {**measure, "passed": False, "reason": f"{measure['ratio']} is above 9/10"}
    assert (entry["result"], entry["defects"]) == ("not passed", [])


def _empty_set():
    """The candidate stopped at the start of the first positive declaration: no common completed positive one."""
    real = _unsnapped()
    first = _positives(real)[0]
    entry = _entry(sg.evaluate([(_obj(real), real.read, _cut(real, first))], _summary()), _obj(real))
    assert entry["measure"] == {"declarations": 0, "f_steps": 0, "candidate_steps": 0, "ratio": None, "decimal": None,
                                "limit": "9/10", "passed": False,
                                "reason": "no common completed positive declaration: 0/0",
                                "steps_unknown": {"f": 0, "candidate": 0}}
    assert (entry["result"], entry["defects"]) == ("not passed", [])
    assert entry["report"]["common_completed"] == first and entry["report"]["classes"] == {
        "positive": 0, "zero": first, "unknown": 0}


def _zero_fire_counter():
    """Each V1 counter of F's first declaration, a zero declaration of the census, changed in the candidate's copy."""
    real = _unsnapped()
    run = _census(_summary(), _obj(real))
    zero = real.read["declarations"][0]
    assert zero["pos"] < run["open"][0]["pos"] and zero["end_line"] is not None
    assert zero["pos"] not in {d["pos"] for d in run["positives"]["declarations"]}
    assert zero["pos"] not in {u.get("pos") for u in run["unknown"]}
    increases = {"steps_sum": "steps_sum", "steps_max": "steps_max", "refused": "refused",
                 "refused_fuel": "refused_fuel"}
    for field, change in V2_CHANGES.items():
        candidate = _edit(real, {zero["pos"]: change})
        a, b = fr._logical(zero), fr._logical(_by_pos(candidate)[zero["pos"]])
        assert [key for key in fr.LOGICAL if a[key] != b[key]] == [field]
        want = [{"rule": "zero-fire identity", **_where(zero), "field": field, "f": a[field], "candidate": b[field]}]
        if field in increases:
            want.append({"rule": "no step increase", **_where(zero), "field": field, "f": a[field],
                         "candidate": b[field]})
        entry = _entry(sg.evaluate([(_obj(real), real.read, candidate)], _summary()), _obj(real))
        assert (entry["result"], entry["defects"]) == ("defect", want), field


def _complete_in_one_run():
    """A positive declaration open in one run and complete in the other: excluded and listed, in both directions."""
    real = _unsnapped()
    positives = _positives(real)
    pos = positives[1]
    declaration = _by_pos(real.read)[pos]
    for f, candidate, states in ((real.read, _cut(real, pos), ("complete", "open")),
                                 (_cut(real, pos), real.read, ("open", "complete"))):
        entry = _entry(sg.evaluate([(_obj(real), f, candidate)], _summary()), _obj(real))
        assert _excluded(entry, pos) == [{**_where(declaration), "reason": "not complete in both runs",
                                          "f": states[0], "candidate": states[1]}]
        after = _by_pos(real.read)[pos + 1]
        assert _excluded(entry, pos + 1) == [{**_where(after), "reason": "not complete in both runs",
                                              "f": "complete" if states[0] == "complete" else "absent",
                                              "candidate": "absent" if states[0] == "complete" else "complete"}]
        assert entry["measure"]["declarations"] == 1 and entry["result"] == "not passed"


def _unsnapped_scope():
    """The census run's open declaration has no census snapshot; F completed it and the declarations after it, which
    the census run never reached: each is excluded and listed with its cause."""
    real = _unsnapped()
    run = _census(_summary(), _obj(real))
    scope = next(u for u in run["unknown"] if u["scope"] == "declaration")
    opened = run["open"][0]
    assert (scope["name"], scope["pos"]) == (opened["name"], opened["pos"]) and _complete(real.read, scope["pos"])
    entry = _entry(sg.evaluate([(_obj(real), real.read, real.read)], _summary()), _obj(real))
    assert _excluded(entry, scope["pos"]) == [{**_where(_by_pos(real.read)[scope["pos"]]),
                                               "reason": "unknown census class",
                                               "cause": f"no valid census snapshot: {scope['cause']}"}]
    after = _by_pos(real.read)[scope["pos"] + 1]
    assert _excluded(entry, after["pos"]) == [{
        **_where(after), "reason": "unknown census class",
        "cause": f"beyond the census run's completed prefix: its open declaration {opened['name']} at {opened['pos']}"}]
    beyond = [d for d in real.read["declarations"] if d["end_line"] is not None and d["pos"] >= opened["pos"]]
    assert len([e for e in entry["exclusions"] if e["reason"] == "unknown census class"]) == len(beyond)
    assert entry["census"]["prefix"] == {"kind": "below", "open": {"name": opened["name"], "pos": opened["pos"]}}
    assert (entry["result"], entry["measure"]["ratio"], entry["defects"]) == ("not passed", "1", [])


def _positive_open_census_declaration():
    """A declaration whose census count is positive in its last snapshot, while it was still open in the census run,
    and that both probe runs completed, is positive: it is in the primary measure."""
    for real in _runs():
        run = _census(_summary(), _obj(real))
        opened = run["open"][0]
        listed = {d["pos"] for d in run["positives"]["declarations"]}
        if opened["pos"] in listed and _complete(real.read, opened["pos"]):
            break
    else:
        raise AssertionError("no long object whose open census declaration is positive and complete in F's run")
    entry = _entry(sg.evaluate([(_obj(real), real.read, real.read)], _summary()), _obj(real))
    positives = _positives(real)
    assert opened["pos"] in positives
    assert entry["measure"]["declarations"] == len(positives)
    assert entry["measure"]["f_steps"] == sum(_steps(_by_pos(real.read)[pos]) for pos in positives)


def _open_census_declaration_without_count():
    """The census run's open declaration, its last snapshot valid with no ``free_same_id`` visit yet (the positive
    one above, taken out of the summary's positives), is past the completed prefix: unknown, never zero."""
    for real in _runs():
        summary = _summary()
        run = _census(summary, _obj(real))
        opened = run["open"][0]
        listed = {d["pos"] for d in run["positives"]["declarations"]}
        if opened["pos"] in listed and _complete(real.read, opened["pos"]):
            break
    else:
        raise AssertionError("no long object whose open census declaration is positive and complete in F's run")
    run["positives"]["declarations"] = [d for d in run["positives"]["declarations"] if d["pos"] != opened["pos"]]
    entry = _entry(sg.evaluate([(_obj(real), real.read, real.read)], summary), _obj(real))
    assert _excluded(entry, opened["pos"]) == [{
        **_where(_by_pos(real.read)[opened["pos"]]), "reason": "unknown census class",
        "cause": f"beyond the census run's completed prefix: its open declaration {opened['name']} at {opened['pos']}"}]


def _no_step_increase_row(field: str, change, pick):
    real = _unsnapped()
    pos = next(pos for pos in _positives(real) if pick(_by_pos(real.read)[pos]))
    a = fr._logical(_by_pos(real.read)[pos])
    candidate = _edit(real, {pos: change})
    b = fr._logical(_by_pos(candidate)[pos])
    value = {"CbnYes": lambda logical: logical["answers"]["CbnYes"]}.get(field, lambda logical: logical[field])
    entry = _entry(sg.evaluate([(_obj(real), real.read, candidate)], _summary()), _obj(real))
    assert (entry["result"], entry["defects"]) == ("defect", [{
        "rule": "no step increase", **_where(_by_pos(real.read)[pos]), "field": field, "f": value(a),
        "candidate": value(b)}])


def _step_sum_increase():
    _no_step_increase_row("steps_sum", _add(*STEPS, delta=1), lambda d: True)


def _step_max_increase():
    machine = ("conv", "machine")
    _no_step_increase_row("steps_max", _add(*machine, "steps_max", delta=1),
                          lambda d: d["conv"]["machine"]["steps_max"] is not None
                          and d["conv"]["machine"]["steps_max"] < d["conv"]["machine"]["steps_sum"])


def _lost_cbnyes():
    _no_step_increase_row("CbnYes", _add("conv", "machine", "answers", "CbnYes", delta=-1),
                          lambda d: d["conv"]["machine"]["answers"]["CbnYes"] > 0)


def _refusal_difference():
    _no_step_increase_row("refused", _add("conv", "refused", delta=1), lambda d: True)
    _no_step_increase_row("refused_fuel", _add("conv", "refused_fuel", delta=1), lambda d: True)
    # One refusal fewer than F's is a difference too.
    real = _unsnapped()
    pos = _positives(real)[0]
    f = _edit(real, {pos: _add("conv", "refused", delta=1)})
    entry = _entry(sg.evaluate([(_obj(real), f, real.read)], _summary()), _obj(real))
    assert (entry["result"], entry["defects"]) == ("defect", [{
        "rule": "no step increase", **_where(_by_pos(real.read)[pos]), "field": "refused", "f": 1, "candidate": 0}])


def _sha256_mismatch(tmp_path, capsys):
    """A run file or the census summary of another sha256 than the index's: refused, exit 1, nothing written."""
    real = _runs()[0]
    other = _sha(b"other bytes\n")
    wrong = copy.deepcopy(real.entry)
    wrong["files"]["output.txt"] = other
    output = Path(real.entry["dir"]) / "output.txt"
    for number, (index, path, digest) in enumerate((
            (_index(tmp_path, [(_obj(real), real.entry, wrong)], name="run.json"), output, other),
            (_index(tmp_path, [(_obj(real), real.entry, real.entry)], census_sha256=other, name="census.json"),
             _member() / "census" / "summary.json", other))):
        out = tmp_path / f"gate-{number}.json"
        assert sg.main(["--index", str(index), "--out", str(out)]) == 1
        captured = capsys.readouterr()
        actual = _sha(path.read_bytes())
        assert (captured.out, captured.err) == ("", f"same_susp_gate.py: {path}: sha256 {actual}, not the index's "
                                                    f"{digest}\n")
        assert not out.exists()


def _another_object():
    """A summary of other objects: the V4 F probe run's fast object has no census run in it; and a census run of
    another object relabelled as this object's names other declarations at F's positions."""
    (fast,) = _real("v4-fprobe")
    with pytest.raises(fr.Refused) as refused:
        sg.evaluate([(_obj(fast), fast.read, fast.read)], _summary())
    assert str(refused.value) == f"census summary: 0 runs of {_obj(fast)}, not one"
    real, other = _runs()[0], _runs()[1]
    summary = _summary()
    relabelled = _census(summary, _obj(other))
    relabelled["identity"]["object"] = _obj(real)
    first = min(relabelled["positives"]["declarations"], key=lambda d: d["pos"])
    assert _by_pos(real.read)[first["pos"]]["name"] != first["name"]
    clash = next(d for d in sorted([*relabelled["positives"]["declarations"],
                                    *(u for u in relabelled["unknown"] if u["scope"] == "declaration"),
                                    *relabelled["open"]], key=lambda d: d["pos"])
                 if d["pos"] in _by_pos(real.read) and _by_pos(real.read)[d["pos"]]["name"] != d["name"])
    with pytest.raises(fr.Refused) as refused:
        sg.evaluate([(_obj(real), real.read, real.read)], {"runs": [relabelled]})
    assert str(refused.value) == (f"census summary: its run of {_obj(real)} has {clash['name']} at {clash['pos']}, "
                                  f"where F's run has {_by_pos(real.read)[clash['pos']]['name']}: not this object's "
                                  "declarations")


def _unbounded_prefix():
    """A census run whose summary gives no completed prefix: a sequence gap, no open declaration, or no census read.
    Every declaration it does not list as positive or unsnapped is unknown, never zero."""
    real = _unsnapped()
    zero = real.read["declarations"][0]
    gap = "sequence gap: 1 probe lines lost"
    summary = _summary()
    run = _census(summary, _obj(real))
    run["finding"]["causes"].insert(0, gap)
    entry = _entry(sg.evaluate([(_obj(real), real.read, real.read)], summary), _obj(real))
    assert entry["census"]["prefix"] == {"kind": "none", "cause": gap}
    assert _excluded(entry, zero["pos"]) == [{**_where(zero), "reason": "unknown census class",
                                              "cause": f"the census summary bounds no completed prefix of its run: "
                                                       f"{gap}"}]
    assert entry["report"]["classes"]["zero"] == 0
    # A run stopped between two declarations: no open declaration.
    summary = _summary()
    run = _census(summary, _obj(real))
    run["open"] = []
    causes = run["finding"]["causes"]
    entry = _entry(sg.evaluate([(_obj(real), real.read, real.read)], summary), _obj(real))
    cause = f"0 open declarations, not one: {'; '.join(causes)}"
    assert entry["census"]["prefix"] == {"kind": "none", "cause": cause}
    assert _excluded(entry, zero["pos"])[0]["cause"] == f"the census summary bounds no completed prefix of its run: " \
                                                        f"{cause}"
    # A census run without a census read (preforce_read's summary of a run that has no read).
    summary = _summary()
    run = _census(summary, _obj(real))
    run.update(positives=None, open=None, unknown=[], observed=None,
               finding={"kind": "unknown", "causes": ["missing: the pod was lost"]})
    entry = _entry(sg.evaluate([(_obj(real), real.read, real.read)], summary), _obj(real))
    cause = "the census run has no census read: missing: the pod was lost"
    assert entry["census"]["prefix"] == {"kind": "no census read", "cause": cause}
    assert _excluded(entry, zero["pos"])[0]["cause"] == cause
    assert entry["report"]["classes"] == {"positive": 0, "zero": 0, "unknown": entry["report"]["common_completed"]}


def _complete_census_run():
    """A complete census run (finding ``zero``, or ``positive`` and complete) bounds nothing: every declaration it
    does not list as positive is zero, also F's declarations after the real census run's open declaration."""
    for real in _runs():
        opened = _census(_summary(), _obj(real))["open"][0]
        if any(d["end_line"] is not None and d["pos"] > opened["pos"] for d in real.read["declarations"]):
            summary = _summary()
            run = _census(summary, _obj(real))
            run.update(open=[], unknown=[], finding={"kind": "positive", "free_same_id": run["finding"]["free_same_id"],
                                                     "complete": True, "causes": []})
            entry = _entry(sg.evaluate([(_obj(real), real.read, real.read)], summary), _obj(real))
            positives = len(_positives(real))
            assert entry["census"]["prefix"] == {"kind": "every declaration"}
            assert entry["report"]["classes"] == {"positive": positives, "unknown": 0,
                                                  "zero": entry["report"]["common_completed"] - positives}
    real = _unsnapped()
    summary = _summary()
    run = _census(summary, _obj(real))
    run.update(open=[], unknown=[], positives={"declarations": [], "conversions": []},
               finding={"kind": "zero", "free_same_id": 0, "scope": fr.ZERO_SCOPE})
    entry = _entry(sg.evaluate([(_obj(real), real.read, real.read)], summary), _obj(real))
    assert entry["report"]["classes"] == {"positive": 0, "zero": entry["report"]["common_completed"], "unknown": 0}
    assert entry["measure"]["reason"] == "no common completed positive declaration: 0/0"


def _repeated_name_pos():
    """A (name, position) named twice, in the census summary or in a probe run: the summary names no occurrence, so
    each such declaration is unknown."""
    cause = "named more than once in a probe run or in the census summary, which names no occurrence"
    real = _unsnapped()
    summary = _summary()
    run = _census(summary, _obj(real))
    first = run["positives"]["declarations"][0]
    run["positives"]["declarations"].append(copy.deepcopy(first))
    entry = _entry(sg.evaluate([(_obj(real), real.read, real.read)], summary), _obj(real))
    assert _excluded(entry, first["pos"]) == [{**_where(_by_pos(real.read)[first["pos"]]),
                                               "reason": "unknown census class", "cause": cause}]
    assert entry["measure"]["declarations"] == len(_positives(real)) - 1
    # F's run, where the declaration after a zero declaration is renamed to it, start and end line.
    by_pos = _by_pos(real.read)
    zero = next(d for d in real.read["declarations"][:-1] if not by_pos[d["pos"] + 1]["conversions"]
                and by_pos[d["pos"] + 1]["last_gc"] is None and d["pos"] + 1 < _positives(real)[0])
    renamed = by_pos[zero["pos"] + 1]
    lines = real.output.split("\n")
    for number in (renamed["start_line"], renamed["end_line"]):
        _line(number, _put("name", value=zero["name"]))(lines)
        _line(number, _put("pos", value=zero["pos"]))(lines)
    twice = _reread(real, _text(lines))
    entry = _entry(sg.evaluate([(_obj(real), twice, twice)], _summary()), _obj(real))
    assert _excluded(entry, zero["pos"]) == [
        {**_where(zero), "reason": "unknown census class", "cause": cause},
        {**_where(zero), "occurrence": 2, "reason": "unknown census class", "cause": cause}]


ROWS = {
    "a ratio of exactly 0.90 passes": _ratio_exactly_090,
    "a ratio just above 0.90 does not pass": _ratio_just_above,
    "an empty set (0/0) does not pass": _empty_set,
    "a zero-fire declaration with one counter different is a defect": _zero_fire_counter,
    "a declaration complete in only one run is excluded and listed": _complete_in_one_run,
    "a census scope with no valid snapshot is excluded and listed": _unsnapped_scope,
    "a positive census count of a declaration open in the census run is positive": _positive_open_census_declaration,
    "the census run's open declaration with no count yet is unknown": _open_census_declaration_without_count,
    "a step-sum increase on one declaration is a defect": _step_sum_increase,
    "a step-maximum increase on one declaration is a defect": _step_max_increase,
    "a lost CbnYes is a defect": _lost_cbnyes,
    "a refusal-count difference is a defect": _refusal_difference,
    "a file whose sha256 does not match is refused": _sha256_mismatch,
    "a summary of another object is refused": _another_object,
    "a census run without a completed prefix gives no zero": _unbounded_prefix,
    "a complete census run gives zero to every unlisted declaration": _complete_census_run,
    "a repeated (name, position) is unknown": _repeated_name_pos,
}


@pytest.mark.parametrize("row", list(ROWS))
def test_step_gate_rows(row, tmp_path, capsys):
    """plan v38, G1 measurement 3, ``test_step_gate_rows``: one case per row of the plan, the rows the brief adds,
    and the census classes' own rows."""
    function = ROWS[row]
    function(tmp_path, capsys) if function is _sha256_mismatch else function()


# --- test_target_rows -------------------------------------------------------------------------------------------------


def _eligible(real: Real, count: int, *, last: bool = False) -> list:
    """``count`` positive declarations of ``real`` that F completed in at most 6,000 s, whose steps can fall by 1,000
    and stay at least their maximum: the first ones by position, or the last ones."""
    by_pos = _by_pos(real.read)
    found = [pos for pos in _positives(real) if by_pos[pos]["wall_s"] <= 6000
             and _steps(by_pos[pos]) - (by_pos[pos]["conv"]["machine"]["steps_max"] or 0) >= 1000]
    return found[-count:] if last else found[:count]


def _passing(real: Real, top: int, reductions: dict) -> dict:
    """``real``'s candidate: its slow positive declaration ``top`` has a tenth of the object's positive steps fewer,
    so that it passes, and each declaration of ``reductions`` has that many steps fewer."""
    total = sum(_steps(_by_pos(real.read)[pos]) for pos in _positives(real))
    drop = total // 10 + 1
    assert _steps(_by_pos(real.read)[top]) - drop >= _by_pos(real.read)[top]["conv"]["machine"]["steps_max"]
    changes = {top: _add(*STEPS, delta=-drop), **{pos: _add(*STEPS, delta=-n) for pos, n in reductions.items()}}
    return _edit(real, changes)


def _target(real: Real, pos: int, reduction: int, chosen: str, f_read: dict | None = None) -> dict:
    declaration = _by_pos(real.read if f_read is None else f_read)[pos]
    return {"object": _obj(real), **_where(declaration), "class": "positive", "f_steps": _steps(declaration),
            "candidate_steps": _steps(declaration) - reduction, "reduction": reduction,
            "f_wall_s": declaration["wall_s"], "chosen": chosen}


BEST, NEXT = "largest reduction of its object", "next largest"


def _largest_reduction():
    """One object passes. Its slow declaration has the largest reduction and F's wall above 6,000 s: never a target.
    The eligible declaration of largest reduction is taken first, then the next largest until three."""
    (real, top), _other = _slow_top()
    y1, y2, y3 = _eligible(real, 3)
    candidate = _passing(real, top, {y1: 100, y2: 300, y3: 200})
    result = sg.evaluate([(_obj(real), real.read, candidate)], _summary())
    assert (result["result"], _entry(result, _obj(real))["result"]) == ("passed", "passed")
    assert result["targets"] == {"computed": True, "reason": None, "eligible": 3, "shortfall": None, "chosen": [
        _target(real, y2, 300, BEST), _target(real, y3, 200, NEXT), _target(real, y1, 100, NEXT)]}


def _wall_limit():
    """F's wall of the declaration of largest reduction at 5,999, 6,000 and 6,001 s: eligible, eligible, not."""
    (real, top), _other = _slow_top()
    y1, y2, y3 = _eligible(real, 3)
    candidate = _passing(real, top, {y1: 100, y2: 300, y3: 200})
    for wall, first in ((5999.0, y2), (6000.0, y2), (6001.0, y3)):
        f = _edit(real, {y2: _put("wall_s", value=wall)})
        assert _by_pos(f)[y2]["wall_s"] == wall
        targets = sg.evaluate([(_obj(real), f, candidate)], _summary())["targets"]
        chosen = [(t["pos"], t["chosen"]) for t in targets["chosen"]]
        if first == y2:
            assert chosen == [(y2, BEST), (y3, NEXT), (y1, NEXT)], wall
            assert targets["chosen"][0] == _target(real, y2, 300, BEST, f), wall
        else:
            assert chosen == [(y3, BEST), (y1, NEXT)] and targets["eligible"] == 2, wall
            assert targets["shortfall"] == "2 of 3 targets: the passing objects have 2 eligible declarations"


def _two_pass():
    """Two objects pass and the third does not: each passing object's largest eligible reduction, then the next
    largest of either; a tie in reduction goes to the lower position, whichever object holds it."""
    (a, a_top), (b, b_top) = _slow_top()
    a1, a2 = _eligible(a, 2, last=True)
    b1, b2 = _eligible(b, 2)
    assert b2 < a1
    third = next(real for real in _runs() if _obj(real) not in (_obj(a), _obj(b)))
    pairs = [(_obj(a), a.read, _passing(a, a_top, {a1: 100, a2: 300})),
             (_obj(b), b.read, _passing(b, b_top, {b1: 200, b2: 100})),
             (_obj(third), third.read, third.read)]
    result = sg.evaluate(pairs, _summary())
    assert [entry["result"] for entry in result["objects"]] == ["passed", "passed", "not passed"]
    assert result["targets"]["chosen"] == [_target(a, a2, 300, BEST), _target(b, b1, 200, BEST),
                                           _target(b, b2, 100, NEXT)]
    assert result["targets"]["eligible"] == 4


def _fewer_than_three_eligible():
    """Two eligible declarations in all: two targets, and the shortfall reported, not filled."""
    (real, top), _other = _slow_top()
    y1, y2 = _eligible(real, 2)
    result = sg.evaluate([(_obj(real), real.read, _passing(real, top, {y1: 100, y2: 300}))], _summary())
    assert result["targets"] == {"computed": True, "reason": None, "eligible": 2,
                                 "shortfall": "2 of 3 targets: the passing objects have 2 eligible declarations",
                                 "chosen": [_target(real, y2, 300, BEST), _target(real, y1, 100, NEXT)]}


def _no_target_without_a_pass_or_with_a_defect():
    (real, top), _other = _slow_top()
    y1, = _eligible(real, 1)
    third = next(other for other in _runs() if _obj(other) != _obj(real))
    defect = _edit(third, {_positives(third)[0]: _add(*STEPS, delta=1)})
    result = sg.evaluate([(_obj(real), real.read, _passing(real, top, {y1: 100})), (_obj(third), third.read, defect)],
                         _summary())
    assert [entry["result"] for entry in result["objects"]] == ["passed", "defect"]
    assert (result["result"], result["targets"]) == ("defect", {
        "computed": False, "reason": "a defect: the plan stops and returns the rule to G1, with no A/B",
        "eligible": None, "shortfall": None, "chosen": []})
    result = sg.evaluate([(_obj(real), real.read, real.read)], _summary())
    assert (result["result"], result["targets"]) == ("not passed", {
        "computed": False, "reason": "no object passed the step gate", "eligible": None, "shortfall": None,
        "chosen": []})


TARGET_ROWS = {
    "the largest reduction, F's wall at most 6,000 s": _largest_reduction,
    "the 6,000 s limit at 5,999, 6,000 and 6,001 s": _wall_limit,
    "fewer than three passing objects, ties by position": _two_pass,
    "fewer than three eligible declarations": _fewer_than_three_eligible,
    "no target without a pass, or with a defect": _no_target_without_a_pass_or_with_a_defect,
}


@pytest.mark.parametrize("row", list(TARGET_ROWS))
def test_target_rows(row):
    """plan v38, G1 measurement 4: the three declaration targets, chosen from the step gate's data before the A/B."""
    TARGET_ROWS[row]()


# --- test_input_refusals ----------------------------------------------------------------------------------------------


def _index(tmp_path: Path, pairs: list, *, census_sha256: str = SUMMARY_SHA256, name: str = "index.json") -> Path:
    """A gate index of ``pairs`` (object, F's run entry, the candidate's run entry), the store's census summary, and
    F's probe build as both arms' build."""
    doc = {"format": 1, "census": {"path": str(_member() / "census" / "summary.json"), "sha256": census_sha256},
           "builds": BUILDS,
           "objects": [{"object": obj, "f": f, "candidate": candidate} for obj, f, candidate in pairs]}
    path = tmp_path / name
    path.write_text(json.dumps(doc), encoding="utf-8")
    return path


def _run_dir(tmp_path: Path, name: str, record: bytes, output: str) -> dict:
    folder = tmp_path / name
    folder.mkdir()
    (folder / "record.json").write_bytes(record)
    (folder / "output.txt").write_text(output, encoding="utf-8")
    doc = json.loads(record)
    return {"run_id": doc["run_id"], "sample": doc.get("sample", 1), "dir": str(folder),
            "files": {"record.json": _sha(record), "output.txt": _sha(output.encode())}}


def _changed_record(tmp_path: Path, name: str, **fields) -> dict:
    """The index entry of the store's V4 F run with ``fields`` of its real record changed: the record is written in
    ``name``, beside links to the run's own output and samples."""
    (fast,) = _real("v4-fprobe")
    folder = tmp_path / name
    folder.mkdir()
    record = (json.dumps({**json.loads(fast.record), **fields}, indent=2, sort_keys=True) + "\n").encode()
    (folder / "record.json").write_bytes(record)
    for file in ("output.txt", "samples.jsonl"):
        (folder / file).symlink_to(Path(fast.entry["dir"]) / file)
    return {**fast.entry, "dir": str(folder), "files": {**fast.entry["files"], "record.json": _sha(record)}}


def _calibration_diag() -> dict:
    """The store's real fa22a71c DIAG run of the V4 run's fast object: a format-4 (census) probe run."""
    (fast,) = _real("v4-fprobe")
    base = private_fixtures.root() / "v4-calibration" / "diag-fa22a71c"
    (folder,) = [path.parent for path in base.glob("*/*/record.json") if json.loads(path.read_bytes())["object"]
                 == _obj(fast)]
    files = {name: _sha((folder / name).read_bytes()) for name in FILES}
    doc = json.loads((folder / "record.json").read_bytes())
    return {"run_id": doc["run_id"], "sample": 1, "dir": str(folder), "files": files}


def _refusal_cases(tmp_path: Path) -> list:
    real = _runs()[0]
    obj, entry = _obj(real), real.entry
    index = str(tmp_path / "index.json")
    census = str(_member() / "census" / "summary.json")
    good = {"format": 1, "census": {"path": census, "sha256": SUMMARY_SHA256}, "builds": BUILDS,
            "objects": [{"object": obj, "f": entry, "candidate": entry}]}
    form = (f"{index}: not a gate index {{format: 1, census: {{path, sha256}}, builds: {{f, candidate}}, "
            "objects: [...]}")
    rocq_only = _run_dir(tmp_path, "no-probe", real.record,
                         "\n".join(line for line in real.output.split("\n") if not line.startswith(pr.PREFIX)))
    fmt3 = (schedule_captures() / "rows-request23" / "S1-Conv.stderr").read_text(encoding="utf-8")
    wire3 = _run_dir(tmp_path, "wire-3", record_bytes(time_cap=False, exit_status=0, wall=1.0), fmt3)
    wire3_read = pr.read_probe(fmt3, "", record_bytes(time_cap=False, exit_status=0, wall=1.0))
    wire3_decl = wire3_read["declarations"][0]
    diag = _calibration_diag()
    (fast,) = _real("v4-fprobe")
    bad_summary = tmp_path / "bad-summary.json"
    bad_summary.write_bytes(b"[]\n")
    other_commit, other_sha256 = "0" * 40, _sha(b"another tarball\n")
    fast_doc = json.loads(fast.record)

    def pair(candidate: dict, f: dict | None = None) -> dict:
        f = fast.entry if f is None else f
        return {**good, "objects": [{"object": _obj(fast), "f": f, "candidate": candidate}]}

    def build(arm: str, commit: object, sha256: object) -> str:
        return (f"{index}: object 1: {arm}: build {commit!r} with tarball {sha256!r} is not the index's {arm} build "
                f"({F_PROBE_COMMIT}, {F_PROBE_SHA256})")

    def inputs(fact: str, f: object, candidate: object) -> str:
        return (f"{index}: object 1: {fact} is {f!r} in F's run and {candidate!r} in the candidate's: not the same "
                "known inputs")

    unknown_inputs = _changed_record(tmp_path, "no-check-file", check_file_sha256=None)
    return [
        ("not JSON", "{", f"{index}: not a readable JSON index: Expecting property name enclosed in double quotes: "
                          "line 1 column 2 (char 1)"),
        ("another format", {**good, "format": 2}, form),
        ("an extra key", {**good, "runs": []}, form),
        ("census without its sha256", {**good, "census": {"path": census}}, f"{index}: census is not {{path, sha256}}"),
        ("a census summary that is no summary", {**good, "census": {"path": str(bad_summary),
                                                                    "sha256": _sha(b"[]\n")}},
         "census summary: not a preforce_read summary {runs: [...]}"),
        ("no object", {**good, "objects": []}, f"{index}: objects is not a list of one or more objects"),
        ("an object without its candidate", {**good, "objects": [{"object": obj, "f": entry}]},
         f"{index}: object 1: not {{object, f, candidate}}"),
        ("an object listed twice", {**good, "objects": good["objects"] * 2},
         f"{index}: object 2: {obj} is listed twice"),
        ("a missing run", {**good, "objects": [{"object": obj, "f": entry, "candidate": {
            "run_id": entry["run_id"], "sample": 1, "missing": "lost"}}]},
         f"{index}: object 1: candidate: not a probe run {{run_id, sample, dir, files}}"),
        ("a run that probe_read refuses", {**good, "objects": [{"object": obj, "f": entry, "candidate": rocq_only}]},
         f"{index}: object 1: candidate: refused: not a probe run"),
        ("a run of another object", {**good, "objects": [{"object": obj, "f": entry, "candidate": fast.entry}]},
         f"{index}: object 1: candidate: a run of {_obj(fast)}, not of {obj}"),
        ("a format-4 census run", {**good, "objects": [{"object": _obj(fast), "f": fast.entry, "candidate": diag}]},
         f"{index}: object 1: candidate: a format-4 census run: the gate compares format-2 probe runs"),
        ("a format-3 run", {**good, "objects": [{"object": wire3_read["object"], "f": wire3, "candidate": wire3}]},
         f"{index}: object 1: f's declaration {wire3_decl['name']} at {wire3_decl['pos']} has the stages "
         f"{sorted(wire3_decl['conv']['decided'])}, not F's {list(pr.STAGES_BY_FORMAT[2])}"),
        ("builds without the candidate's", {**good, "builds": {"f": BUILDS["f"]}},
         f"{index}: builds is not {{f, candidate}}, each {{build_commit, build_sha256}}"),
        ("builds with a short commit", {**good, "builds": {**BUILDS, "f": {**BUILDS["f"], "build_commit": "5b1a7a05"}}},
         f"{index}: builds is not {{f, candidate}}, each {{build_commit, build_sha256}}"),
        ("the candidate's record of another build commit",
         pair(_changed_record(tmp_path, "commit", build_commit=other_commit)),
         build("candidate", other_commit, F_PROBE_SHA256)),
        ("the candidate's record of another build tarball",
         pair(_changed_record(tmp_path, "tarball", build_sha256=other_sha256)),
         build("candidate", F_PROBE_COMMIT, other_sha256)),
        ("the candidate's record without its build tarball",
         pair(_changed_record(tmp_path, "no-tarball", build_sha256=None)), build("candidate", F_PROBE_COMMIT, None)),
        ("F's run of another build than the index's F build",
         {**pair(fast.entry), "builds": {**BUILDS, "f": {"build_commit": other_commit, "build_sha256": other_sha256}}},
         f"{index}: object 1: f: build {F_PROBE_COMMIT!r} with tarball {F_PROBE_SHA256!r} is not the index's f build "
         f"({other_commit}, {other_sha256})"),
        ("the candidate's record of a declaration run", pair(_changed_record(tmp_path, "kind", kind="declaration")),
         f"{index}: object 1: candidate: a run of kind 'declaration': the gate compares whole-object runs (kind "
         "object)"),
        ("the candidate's record without probe true", pair(_changed_record(tmp_path, "probe", probe=False)),
         f"{index}: object 1: candidate: refused: probe lines in a run whose record says it is no probe build"),
        *((f"the candidate's record of another {fact}",
           pair(_changed_record(tmp_path, fact, **{fact: _sha(f"another {fact}\n".encode())})),
           inputs(fact, fast_doc[fact], _sha(f"another {fact}\n".encode())))
          for fact in ("check_file_sha256", "tree_sha256", "objects_sha256")),
        ("both records without their check file", pair(unknown_inputs, unknown_inputs),
         inputs("check_file_sha256", None, None)),
    ]


def test_input_refusals(tmp_path, capsys):
    """Each input the gate cannot read refuses the command with its reason (exit 1), before anything is written."""
    for case, doc, reason in _refusal_cases(tmp_path):
        path = tmp_path / "index.json"
        path.write_text(doc if isinstance(doc, str) else json.dumps(doc), encoding="utf-8")
        out = tmp_path / "gate.json"
        assert sg.main(["--index", str(path), "--out", str(out)]) == 1, case
        captured = capsys.readouterr()
        assert (captured.out, captured.err) == ("", f"same_susp_gate.py: {reason}\n"), case
        assert not out.exists(), case


def test_usage(tmp_path, capsys):
    """Usage errors exit 2: no index, and an output path that exists (the output is written create-only)."""
    with pytest.raises(SystemExit) as stopped:
        sg.main(["--out", str(tmp_path / "gate.json")])
    assert stopped.value.code == 2
    capsys.readouterr()
    real = _runs()[0]
    out = tmp_path / "gate.json"
    out.write_text("kept\n", encoding="utf-8")
    index = _index(tmp_path, [(_obj(real), real.entry, real.entry)])
    assert sg.main(["--index", str(index), "--out", str(out)]) == 2
    assert capsys.readouterr().err == f"same_susp_gate.py: {out} exists: give a new path\n"
    assert out.read_text(encoding="utf-8") == "kept\n"


# --- the command over the real runs -----------------------------------------------------------------------------------


def test_command_self_comparison(tmp_path, capsys):
    """F's three real long probe runs against themselves: ratio 1 for each object, no defect, the gate not passed,
    exit 0; the document names every input with its sha256."""
    runs = _runs()
    index = _index(tmp_path, [(_obj(real), real.entry, real.entry) for real in runs])
    out = tmp_path / "gate.json"
    assert sg.main(["--index", str(index), "--out", str(out)]) == 0
    doc = json.loads(out.read_bytes())
    lines = []
    for real in runs:
        run = _census(_summary(), _obj(real))
        bound = run["open"][0]["pos"]
        positives = _positives(real)
        listed = {d["pos"] for d in run["positives"]["declarations"]}
        total = sum(_steps(_by_pos(real.read)[pos]) for pos in positives)
        unknown = len([d for d in real.read["declarations"]
                       if d["end_line"] is not None and d["pos"] >= bound and d["pos"] not in listed])
        entry = _entry(doc, _obj(real))
        assert (entry["result"], entry["measure"]["ratio"], entry["measure"]["decimal"], entry["defects"]) == (
            "not passed", "1", "1.000000", [])
        assert entry["measure"]["f_steps"] == entry["measure"]["candidate_steps"] == total
        assert entry["report"]["memory_peak_bytes"] == {"f": real.read["memory_peak_bytes"],
                                                        "candidate": real.read["memory_peak_bytes"]}
        assert entry["report"]["reached"]["f"] == fr._prefix(real.read)
        lines.append(f"same_susp_gate.py: {_obj(real)}: not passed: positive steps {total}/{total} = 1.000000 over "
                     f"{len(positives)} declarations (pass at most 9/10); 0 defects; excluded 1 not complete in both "
                     f"runs, {unknown} of unknown census class")
    assert (doc["result"], doc["targets"]["computed"]) == ("not passed", False)
    assert doc["inputs"]["census"] == {"path": str(_member() / "census" / "summary.json"), "sha256": SUMMARY_SHA256}
    assert doc["inputs"]["builds"] == BUILDS
    assert doc["inputs"]["index"] == {"path": str(index), "sha256": _sha(index.read_bytes())}
    assert [(o["f"]["files"], o["candidate"]["files"]) for o in doc["inputs"]["objects"]] == [
        (real.entry["files"], real.entry["files"]) for real in runs]
    lines += ["same_susp_gate.py: gate not passed; no targets: no object passed the step gate", str(out)]
    assert capsys.readouterr().out == "\n".join(lines) + "\n"


def test_same_susp_gate_fixture_inventory():
    """The store's ``probe/same-susp-gate/`` lists each of its files with its sha256 in its ``SOURCES.md``, as
    ``sha256sum`` prints them: no file unlisted, none listed and absent; the summary is the pinned one, and the runs
    are F's format-2 probe build's, the long ones of the summary's three objects."""
    folder = _member()
    sources = (folder / "SOURCES.md").read_text(encoding="utf-8")
    listed = {name: digest for digest, name in re.findall(r"^([0-9a-f]{64})  (\S+)$", sources, flags=re.M)}
    files = {str(path.relative_to(folder)) for path in folder.rglob("*") if path.is_file()} - {"SOURCES.md"}
    assert set(listed) == files and {name: _sha((folder / name).read_bytes()) for name in listed} == listed
    assert listed["census/summary.json"] == SUMMARY_SHA256
    assert {(json.loads(real.record)["build_commit"], json.loads(real.record)["build_sha256"],
             real.read["ended"]["time_cap"]) for real in _runs()} == {(F_PROBE_COMMIT, F_PROBE_SHA256, True)}
    assert {_obj(real) for real in _runs()} == {run["identity"]["object"] for run in _summary()["runs"]}
    (fast,) = _real("v4-fprobe")
    assert (json.loads(fast.record)["build_commit"], json.loads(fast.record)["build_sha256"]) == (
        F_PROBE_COMMIT, F_PROBE_SHA256)
    assert _obj(fast) not in {_obj(real) for real in _runs()}
