"""P1C A1-A18. Synthetic *semantic* perturbations of real parsed F1/F4 observations.

These are not traces, grade records or measured runs. The CLI never accepts this unit
input in place of hash-bound raw files. Missing native inputs deliberately fail.
"""
from __future__ import annotations

import copy
import json
from fractions import Fraction

import pytest

import m2_shadow as m2
import probe_read as pr
from test_probe_read import format5_read


OBJECTS = ("directed_both_ca_total", "fuzzdecoder_both_cb_total", "fuzzdecoder_both",
           "json_fuzzer_both_ca_total")


def _retime(call):
    call["s"] = sum(a["seconds"] for a in call["attempts"])
    call["syntactic_s"] = call["attempts"][0]["seconds"]
    machine = [a["seconds"] for a in call["attempts"] if a["stage"] in pr.MACHINE_STAGES]
    call["machine_s"] = sum(machine) if machine else None
    oracle = next((a for a in call["attempts"] if a["stage"] == "oracle"), None)
    call["oracle_s"] = oracle["seconds"] if oracle else None
    return call


def _semantic_runs():
    seed = format5_read("F1-Conv")["declarations"][0]["conversions"][0]
    call = copy.deepcopy(seed)
    call["attempts"][1].update(cpu_s=2500, seconds=2500, steps=1_000_000_000)
    call["shadow"].update(cpu_s=1, seconds=1, conversion_depth=8, reduction_depth=8,
                          conversion_units=8, reduction_units=8, timer_checks=1)
    _retime(call)
    return [{"identity": {"synthetic_semantic_case": name}, "object": name, "status": "finished",
             "capture": False, "calls": [copy.deepcopy(call)] if i < 2 else [], "open_calls": [],
             "unknown": [], "milestone": []} for i, name in enumerate(OBJECTS)]


def _m1(answer="accepted", depth=8):
    call = copy.deepcopy(format5_read("F4-Conv")["declarations"][0]["conversions"][0])
    call.update(idx=100, shadow=None)
    call["attempts"][1].update(budget=2_000_000_000, steps=2_000_000_000)
    oracle = call["attempts"][2]
    oracle.update(answer=answer, why="cpu-limit" if answer == "cut" else None, cut=answer == "cut",
                  limit_s=1800, conversion_depth=depth, reduction_depth=depth,
                  conversion_units=depth, reduction_units=depth, timer_checks=1)
    if answer == "cut":
        oracle.update(limit_s=0, conversion_depth=0, reduction_depth=0, conversion_units=0, reduction_units=0)
    if answer == "accepted":
        call["attempts"] = call["attempts"][:3]
        call["stage"] = "oracle"
    return _retime(call)


def _row(result, budget=1_000_000, conversion=8, reduction=8):
    return next(row for row in result["grid"] if row["short_budget"] == budget
                and row["conversion_depth"] == conversion and row["reduction_depth"] == reduction)


ROWS = ["A1", "A2", "A3", "A4", "A5", "A6", "A7", "A8", "A9", "A10", "A11", "A12",
        "A13", "A14", "A15", "A16", "A17", "A18"]


@pytest.mark.parametrize("row", ROWS)
def test_decision_rows(row, tmp_path, capsys):
    runs = _semantic_runs()
    if row == "A1":
        for bad, cause in ((None, "runs"), ({}, "runs"), ([{}], "object")):
            with pytest.raises(m2.Refused, match=cause):
                m2.decide(bad)
        for value in (None, True, -1, float("inf"), 10 ** 400):
            changed = copy.deepcopy(runs)
            changed[0]["calls"][0]["attempts"][1]["cpu_s"] = value
            with pytest.raises(m2.Refused, match="CPU|number|finite"):
                m2.decide(changed)
        test_index_refusals(tmp_path, capsys)
    elif row == "A2":
        for status in ("lost", "no finished record"):
            runs[0].update(status=status, calls=[], open_calls=[])
            result = m2.decide(runs)
            assert (result["outcome"], result["reason"]) == ("not measured", "incomplete inputs")
            assert result["sources"][0]["identity"] == runs[0]["identity"]
            assert result["sources"][0]["rerun"] == "one reserved rerun slot available for this wave"
            used = m2.decide(runs, reserved_rerun_used=True)
            assert used["sources"][0]["rerun"] == "revised reservation required"
    elif row == "A3":
        for status in ("time cap", "memory kill"):
            runs[0]["status"] = status
            runs[0]["unknown"] = [{"cause": "unreached suffix", "savings": "unknown"}]
            result = m2.decide(runs)
            assert (result["outcome"], result["reason"]) == ("candidate", "common candidate")
            assert result["sources"][0]["censored"] is True
            assert result["sources"][0]["unknown"] == runs[0]["unknown"]
    elif row == "A4":
        for answer, why in (("cut", "cpu-limit"), ("error", None), ("fuel", "actual-fuel-site")):
            runs = _semantic_runs()
            for run in runs[:2]:
                run["calls"][0]["shadow"].update(answer=answer, why=why, cut=answer == "cut")
                if answer == "cut":
                    run["calls"][0]["shadow"] = copy.deepcopy(
                        format5_read("F3-Conv")["declarations"][0]["conversions"][0]["shadow"])
            result = m2.decide(runs)
            assert (result["outcome"], result["reason"], result["grid"]) == ("not measured", "no common candidate", [])
            assert result["sources"][0]["unobserved_alternate_paths"] is True
        runs = _semantic_runs()
        for run in runs[:2]:
            failed = copy.deepcopy(run["calls"][0])
            failed["idx"] = 1
            failed["attempts"][1].update(cpu_s=1000, seconds=1000)
            failed["shadow"].update(answer="error")
            run["calls"].append(_retime(failed))
        observed = _row(m2.decide(runs))["objects"][OBJECTS[0]]
        assert observed["estimated_short_cpu_s"] == 3.5
        assert observed["score"] == float(Fraction(4991, 7000))
    elif row == "A5":
        gc = copy.deepcopy(format5_read("gc-shadow-Conv.cap", gc=True)["declarations"][0]["last_gc"])
        runs[0]["open_calls"] = [gc]
        runs[0]["unknown"] = [{"cause": "later machine not reached", "savings": "unknown"}]
        result = m2.decide(runs)
        assert result["outcome"] == "candidate"
        assert result["sources"][0]["unknown"][0] == runs[0]["unknown"][0]
        assert any(u["cause"] == "open shadow" and u["savings"] == "unknown"
                   for u in result["sources"][0]["unknown"])
    elif row == "A6":
        for defect, cause in (("machine", "paired machine"), ("idx", "idx"), ("fault", "observer_fault"),
                              ("capture", "capture"), ("identity", "identity")):
            changed = copy.deepcopy(runs)
            if defect == "machine":
                del changed[0]["calls"][0]["attempts"][1]
            elif defect == "idx":
                changed[0]["calls"] *= 2
            elif defect == "fault":
                changed[0]["calls"][0]["observer_fault"] = True
            elif defect == "capture":
                changed[0]["capture"] = True
            else:
                changed[0]["identity"] = None
            with pytest.raises(m2.Refused, match=cause):
                m2.decide(changed)
        # Synthetic semantic defects use the same reader-owned boundary as wire calls.
        opened = format5_read("gc-shadow-Conv.cap", gc=True)["declarations"][0]["last_gc"]
        for key, seed, validate in (("calls", runs[0]["calls"][0], pr.validate_conversion),
                                    ("open_calls", opened, pr.validate_open_call)):
            malformed = [None, [], {}, {**seed, "decl": []}, {**seed, "pos": 1 << 62},
                         {**seed, "attempts": [None]}, {**seed, "shadow": []},
                         {**seed, "observer_fault": "false"}]
            malformed += [{**seed, "outside_epoch": value} for value in (None, True, -1, 0.5, [], {})]
            for call in malformed:
                with pytest.raises(pr.Refused) as refusal:
                    validate(call)
                changed = copy.deepcopy(runs)
                changed[0].update(calls=[], open_calls=[])
                changed[0][key] = [call]
                with pytest.raises(m2.Refused) as selected:
                    m2.decide(changed)
                context = "conversion" if key == "calls" else "open conversion"
                assert str(selected.value) == f"{OBJECTS[0]}: {context}: {refusal.value}"
            for epoch in (0, 1 << 80):
                validate({**seed, "outside_epoch": epoch})
        for field, value in (("conv_s", -1), ("conv_stage", []), ("active_attempt", []),
                             ("conv_lhs_head", {"kind": "tInd", "name": "synthetic", "index": 1 << 62})):
            changed = copy.deepcopy(runs)
            changed[0].update(calls=[], open_calls=[{**opened, field: value}])
            with pytest.raises(m2.Refused, match="open conversion"):
                m2.decide(changed)
    elif row == "A7":
        for cpu, outcome, reason in ((2499, "not measured", "insufficient coverage"),
                                     (2500, "candidate", "eligible"), (2501, "candidate", "eligible")):
            for run in runs[:2]:
                run["calls"][0]["attempts"][1].update(cpu_s=cpu, seconds=cpu)
                _retime(run["calls"][0])
            result = m2.decide(runs)
            assert result["outcome"] == outcome
            assert _row(result)["objects"][OBJECTS[0]]["reason"] == reason
            assert _row(result)["objects"][OBJECTS[0]]["machine_cpu_s"] == cpu
    elif row == "A8":
        for difference, outcome in ((Fraction(-1, 1000), "not measured"), (Fraction(0), "candidate"),
                                     (Fraction(1, 1000), "candidate")):
            for run, target in zip(runs[:2], (Fraction(439, 1000), Fraction(372, 1000))):
                call = run["calls"][0]
                call["attempts"][1]["steps"] = 2_000_000
                # b/n = 1/2; all decimal values are exact at these boundaries.
                cost = float(2500 * (Fraction(1, 2) - target - difference))
                call["shadow"].update(cpu_s=cost, seconds=cost)
            result = m2.decide(runs)
            assert result["outcome"] == outcome
            assert _row(result)["objects"][OBJECTS[0]]["score"] == float(Fraction(439, 1000) + difference)
    elif row == "A9":
        for depth, fits in ((7, True), (8, True), (9, False)):
            # M1 consumes K and must fit the common M2 grid's D=8, at K=D-1/D/D+1.
            for run in runs[:2]:
                run["calls"].append(_m1(depth=depth))
            result = m2.decide(runs)
            assert (result["outcome"] == "candidate") is fits
            for run in runs[:2]:
                run["calls"].pop()
    elif row == "A10":
        runs[2]["calls"] = [_m1(depth=9)]
        result = m2.decide(runs)
        assert result["outcome"] == "not measured"
        assert _row(result)["reason"] == "M1 depth exceeded"
        # A non-step machine failure is visible but is not an M1 exhaustion.
        runs[2]["calls"][0]["attempts"][1].update(why="CbnWShape", steps=None)
        assert m2.decide(runs)["outcome"] == "candidate"
    elif row == "A11":
        runs[2]["calls"] = [_m1("cut")]
        result = m2.decide(runs)
        assert (result["outcome"], _row(result)["reason"]) == ("not measured", "M1 preservation unknown")
        runs[2]["calls"] = []
        runs[2]["open_calls"] = [copy.deepcopy(format5_read("gc-oracle-Conv.cap", gc=True)["declarations"][0]["last_gc"])]
        result = m2.decide(runs)
        assert (result["outcome"], _row(result)["reason"]) == ("not measured", "M1 preservation unknown")
    elif row == "A12":
        result = m2.decide(runs)
        assert (result["outcome"], result["reason"], result["candidate"]) == (
            "candidate", "common candidate", {"conversion_depth": 8, "reduction_depth": 8, "short_budget": 1_000_000})
        # Exact tie at b=1e6 and 3e6: the larger budget wins; 1e7/2.6e7 score lower.
        for run in runs[:2]:
            call = run["calls"][0]
            call["shadow"].update(cpu_s=0, seconds=0)
            failed = copy.deepcopy(call)
            failed.update(idx=1)
            failed["attempts"][1].update(cpu_s=10, seconds=10, steps=2_000_000)
            failed["shadow"].update(answer="error")
            run["calls"].append(_retime(failed))
        assert m2.decide(runs)["candidate"]["short_budget"] == 3_000_000
        runs = _semantic_runs()
        for run in runs[:2]:
            high = copy.deepcopy(run["calls"][0])
            high["idx"] = 1
            high["attempts"][1].update(cpu_s=1, seconds=1, steps=1)
            run["calls"][0]["shadow"].update(conversion_depth=7, reduction_depth=7,
                                              conversion_units=7, reduction_units=7)
            run["calls"].append(_retime(high))
        assert m2.decide(runs)["candidate"] == {
            "conversion_depth": 7, "reduction_depth": 7, "short_budget": 1_000_000}
        # 90/99/100% are CPU-weighted, not unweighted order statistics.
        runs = _semantic_runs()
        seed = copy.deepcopy(runs[0]["calls"][0])
        for run in runs[:2]:
            run["calls"] = []
            for idx, (cpu, depth) in enumerate(((2250, 7), (225, 8), (25, 9))):
                call = copy.deepcopy(seed)
                call["idx"] = idx
                call["attempts"][1].update(cpu_s=cpu, seconds=cpu)
                call["shadow"].update(conversion_depth=depth, reduction_depth=depth,
                                      conversion_units=depth, reduction_units=depth)
                run["calls"].append(_retime(call))
        assert m2.decide(runs)["grid_depths"] == {"conversion": [7, 8, 9], "reduction": [7, 8, 9]}
    elif row == "A13":
        for run in runs[:2]:
            run["calls"][0]["shadow"].update(cpu_s=2400, seconds=2400)
        result = m2.decide(runs)
        assert (result["outcome"], result["reason"], result["candidate"]) == ("not measured", "no common candidate", None)
        assert all(row["reason"] == "below nomination target" for row in result["grid"])
    elif row == "A14":
        result = m2.decide(runs[:2])
        assert (result["outcome"], result["reason"]) == ("not measured", "incomplete inputs")
        assert result["missing_objects"] == list(OBJECTS[2:])
    elif row == "A15":
        for run in runs[:2]:
            run["calls"][0]["shadow"].update(cpu_s=2400, seconds=2400)
            run["status"] = "time cap"
            run["unknown"] = [{"cause": "omitted calls could contain all required savings", "savings": "unknown"}]
        result = m2.decide(runs)
        assert result["outcome"] == "not measured" and result["exclusion"] is False
        assert result["sources"][0]["unknown"] == runs[0]["unknown"]
    elif row == "A16":
        for run in runs[:2]:
            run["calls"][0]["shadow"].update(answer="error")
        result = m2.decide(runs)
        assert result["outcome"] == "not measured" and result["exclusion"] is False
        assert result["limitations"]["alternate_fuel_paths"] == "admissible; unmeasured"
    elif row == "A17":
        result = m2.decide(runs)
        assert result["limitations"]["outside_grid"] == "admissible; unmeasured"
        assert result["exclusion"] is False and result["performance_pass"] is False
        # Independent depth quantiles are unioned across objects, then fully crossed.
        runs[0]["calls"][0]["shadow"].update(conversion_depth=7, reduction_depth=9,
                                              conversion_units=7, reduction_units=9)
        grid = m2.decide(runs)["grid"]
        assert {(r["conversion_depth"], r["reduction_depth"], r["short_budget"]) for r in grid} == {
            (c, d, b) for c in (7, 8) for d in (8, 9) for b in (1_000_000, 3_000_000, 10_000_000, 26_000_000)}
    else:  # A18
        result = m2.decide(runs)
        assert result["limitations"]["short_cost"] == "m*b/n estimate; neither upper nor lower bound"
        assert result["performance_pass"] is False and result["exclusion"] is False
        row = _row(result)
        assert row["objects"][OBJECTS[0]]["estimated_short_cpu_s"] == 2.5
        assert row["objects"][OBJECTS[0]]["score"] == (2500 - 1 - 2.5) / 2500
        for steps in (999_999, 1_000_000):
            for run in runs[:2]:
                run["calls"][0]["attempts"][1]["steps"] = steps
            row = _row(m2.decide(runs))
            assert row["objects"][OBJECTS[0]]["estimated_short_cpu_s"] == 0
            assert row["objects"][OBJECTS[0]]["score"] == 0


def test_index_refusals(tmp_path, capsys):
    """No raw input error raises a traceback or becomes a score; no record is made for native data."""
    missing = tmp_path / "missing.json"
    assert m2.main(["--index", str(missing), "--out", str(tmp_path / "report")]) == 1
    assert "missing.json" in capsys.readouterr().err
    path = tmp_path / "index.json"
    path.write_text(json.dumps({"format": 1, "runs": []}))
    assert m2.main(["--index", str(path), "--out", str(tmp_path / "report")]) == 1
    assert "index" in capsys.readouterr().err
    # Hash-before-use and control refusals use actual retained bytes, not a successful
    # fabricated grade. A native stderr is intentionally NOT a build.json input.
    from test_probe_read import format5_folder
    source = format5_folder() / "F1-Conv.stderr"
    ref = {"path": str(source), "sha256": "0" * 64}
    with pytest.raises(m2.Refused, match="build input.*sha256"):
        m2._pinned(ref, tmp_path, "build input")
    for env in ({"BET2428_PROBE": "1", "BET2428_CAPTURE": "0"},
                {"BET2428_PROBE": "1", "BET2428_CAPTURE_SHORT_STEPS": ""},
                {"BET2428_PROBE": "1", "BET2428_ORACLE_CUT": "0"},
                {"BET2428_PROBE": "1", "BET2428_ORACLE_CUT": ""}):
        with pytest.raises(m2.Refused, match="capture control|default oracle"):
            m2._benchmark_controls(env, "synthetic invalid benchmark control")
    assert not (tmp_path / "report").exists()
