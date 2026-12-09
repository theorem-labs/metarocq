"""Synthetic format-6 protocol contracts, not native path or growth evidence."""
from __future__ import annotations

import hashlib
import json
import os
from pathlib import Path
from datetime import datetime, timedelta, timezone

import pytest

import probe_read as pr
import timeout_path as tp
from test_probe_read import PortfolioLines, ProbeLines, T0, portfolio_call

ROOT = Path(__file__).resolve().parents[1]
NAME = "Harness.Submission.schedule_timeout_pair"


def stream(*, kind="c", steps=None, budget=None, calls=None, end=True, capture=None,
           outside=False, header=None, result="ok"):
    capture = kind != "c" if capture is None else capture
    budget = (tp.SHORT if kind == "c" else tp.FULL) if budget is None else budget
    if calls is None:
        call = portfolio_call("bounded-oracle" if kind == "c" else "short-machine", decl=NAME)
        machine = call["attempts"][1]
        machine.update(budget=budget, steps=budget if kind == "c" else 2**24)
        if kind == "c":
            machine.update(answer="CbnFail", why="CbnWSteps")
        if steps is not None:
            machine["steps"] = steps
        calls = [call]
    w = PortfolioLines(capture=capture)
    first = json.loads(w.lines[0][len(pr.PREFIX):])
    first.update(short_steps=budget, **(header or {}))
    w.lines[0] = pr.PREFIX + ProbeLines.value(first)
    if outside:
        w.add("convert", portfolio_call("full-machine", decl=None, pos=None))
    w.decl_start(NAME, 0)
    for call in calls:
        w.add("convert", call)
    if end:
        if result == "ok":
            w.decl_end(NAME, 0, calls=calls)
        else:
            from test_probe_read import portfolio_aggregate
            ProbeLines.decl_end(w, NAME, 0, result="error", failed_at="check_wf_decl",
                                conversions=portfolio_aggregate(calls))
    return w.text()


def rewrite_event(text, index, **changes):
    lines = text.splitlines()
    doc = json.loads(lines[index][len(pr.PREFIX):])
    doc.update(changes)
    lines[index] = pr.PREFIX + ProbeLines.value(doc)
    return "\n".join(lines) + "\n"


def seal(path, *, row_receipts=True):
    if row_receipts:
        for row in tp.ROWS:
            names = {row + suffix for suffix in (".v", ".stdout", ".stderr", ".exit", ".record.json")}
            if row == tp.F_ROW:
                names.add(tp.MEMORY_FILE)
            if (path / (row + ".core-limit.txt")).is_file():
                names.add(row + ".core-limit.txt")
            if all((path / name).is_file() for name in names):
                (path / (row + ".sha256.txt")).write_text("".join(
                    f"{hashlib.sha256((path / name).read_bytes()).hexdigest()}  {name}\n"
                    for name in sorted(names)))
    names = {"commands.txt", "source-sha256.txt", tp.MEMORY_FILE}
    names.update(p.name for p in path.iterdir() if p.suffix in (".v", ".stdout", ".stderr", ".exit")
                 or p.name in ("job-created.json", "capture-context.json")
                 or p.name.endswith((".record.json", ".sha256.txt", ".core-limit.txt")))
    (path / "raw-sha256.txt").write_text("".join(
        f"{hashlib.sha256((path / name).read_bytes()).hexdigest()}  {name}\n" for name in sorted(names)))


def sync_record(path, row):
    record_path = path / (row + ".record.json")
    record = json.loads(record_path.read_text())
    header = json.loads((path / (row + ".stderr")).read_text().splitlines()[0][len(pr.PREFIX):])
    record["controls"] = {"BET2428_PROBE": "1", "BET2428_PROBE_ALL": "1" if header["all"] else None,
                          "BET2428_CAPTURE": "1" if header["capture"] else None,
                          "BET2428_CAPTURE_SHORT_STEPS": str(header["short_steps"]) if header["capture"] else None}
    record["exit"] = int((path / (row + ".exit")).read_text())
    record_path.write_text(json.dumps(record))


@pytest.fixture
def capture(tmp_path):
    path = tmp_path / "capture"
    path.mkdir()
    tp.prepare_sources(ROOT, path)
    memory = tmp_path / "memory.current"
    memory.write_text("0\n")
    (path / tp.MEMORY_FILE).write_text(json.dumps(tp.memory_gate(memory)))
    job = created_job()
    epoch = datetime(1970, 1, 1, tzinfo=timezone.utc)
    job["metadata"]["creationTimestamp"] = (epoch + timedelta(seconds=int(T0) - 100)).isoformat().replace("+00:00", "Z")
    job["status"]["startTime"] = (epoch + timedelta(seconds=int(T0) - 90)).isoformat().replace("+00:00", "Z")
    (path / "job-created.json").write_text(json.dumps(job))
    clock = tp.job_clock(path / "job-created.json", job_name="capture-protocol",
                         intent="0123456789ab", expected_deadline=14400)
    context = {"clock": clock,
               "readback_uri": "gs://theorem-build-io/results/BET-2428/pre-drivers/created/0123456789ab.json",
               "core_reference": "gs://bucket/protocol/complete.json",
               "upload_prefix": "gs://bucket/protocol/timeout-captures/protocol-pod",
               "upload_margin_seconds": 900, "row_order": list(tp.ROWS)}
    (path / "capture-context.json").write_text(json.dumps(context))
    history = []
    for row in tp.ROWS:
        if row.startswith("timeout_c_"):
            text = stream()
        elif row.startswith("timeout_law_"):
            text = stream(kind="law", steps=2 ** int(row.rsplit("_", 1)[1]))
        else:
            text = stream(kind="f")
        (path / f"{row}.stderr").write_text(text)
        (path / f"{row}.stdout").write_text("")
        (path / f"{row}.exit").write_text("0\n")
        (path / (row + ".core-limit.txt")).write_text("0\n")
        record = {"row": row, "state": "completed", "reason": None, "core_limit_blocks": 0,
                  "command": tp._row_command(path, row), "controls": {}, "exit": 0,
                  "ended_epoch_ceil": int(T0) + 10,
                  "window": tp.row_window(clock, now=int(T0), limit=tp.ROW_LIMITS[row])}
        (path / (row + ".record.json")).write_text(json.dumps(record))
        sync_record(path, row)
        record = json.loads((path / (row + ".record.json")).read_text())
        history.append({"row": row, "cwd": str(path), **{k: record[k] for k in ("command", "controls", "state", "reason")}})
    (path / "commands.txt").write_text("".join(json.dumps(row) + "\n" for row in history))
    seal(path)
    return path


def row_report(path, row="timeout_c_24", **kwargs):
    (path / f"{row}.stderr").write_text(stream(**kwargs))
    sync_record(path, row)
    seal(path)
    report = tp.read_capture(path)
    return report["rows"][row], report


def test_timeout_verdicts_and_exact_report(capture):
    report = tp.read_capture(capture)
    assert all(report["rows"][r]["verdict"] == "c_path" for r in tp.C_ROWS)
    assert all(report["rows"][r]["verdict"] == "machine_success" for r in tp.LAW_ROWS)
    assert report["rows"][tp.F_ROW]["verdict"] == "f_success_observed"
    assert report["growth"]["doubling_holds"] and report["growth"]["exceeds_2_pow_n"]
    assert len(report["growth"]["ratios"]) == 16
    assert all(p["ratio"] == "2" for p in report["growth"]["ratios"])
    inferred = report["size40_f_path"]
    assert inferred["verdict"] == "inferred"
    assert inferred["native_observed"] is False
    assert "continues" in inferred["assumption"]
    assert inferred["basis"]["steps20"] == 2**20
    assert report["fcase_create_ready"] is True
    assert "procedure" in report["readiness_meaning"]
    assert report["machine_equivalence"]["lemma"].endswith(":124 cbn_run_budget_full_eq")
    call = report["rows"]["timeout_c_24"]["conversions"][0]
    assert [a["stage"] for a in call["attempts"]] == ["syntactic", "short-machine", "bounded-oracle"]
    assert set(call["attempts"][0]) == {"stage", "answer", "why", "steps", "budget", "seconds"}


@pytest.mark.parametrize("budget", [999_999, 1_000_000, 1_000_001])
def test_timeout_c_budget_boundary(capture, budget):
    row, report = row_report(capture, budget=budget, capture=budget != tp.SHORT)
    assert row["verdict"] == ("c_path" if budget == tp.SHORT else "other_path")
    if budget != tp.SHORT:
        assert "capture" in row["reason"]
        assert not report["fcase_create_ready"]


@pytest.mark.parametrize("steps", [999_999, 1_000_001])
def test_timeout_c_steps_contradict_exhaustion(capture, steps):
    with pytest.raises(tp.Refused, match="steps|budget"):
        row_report(capture, steps=steps)


@pytest.mark.parametrize("steps,verdict", [(999_999, "unobserved"), (1_000_000, "unobserved"),
    (1_000_001, "f_success_observed"), (3_999_999_999, "f_success_observed"),
    (4_000_000_000, "f_success_observed")])
def test_timeout_f_steps_boundaries(capture, steps, verdict):
    row, report = row_report(capture, tp.F_ROW, kind="f", steps=steps)
    assert row["verdict"] == verdict
    assert row["steps"] == steps
    if verdict == "unobserved":
        assert "not expensive" in row["reason"]
        assert not report["fcase_create_ready"]


def test_timeout_f_steps_above_budget_refused(capture):
    with pytest.raises(tp.Refused, match="above its budget"):
        row_report(capture, tp.F_ROW, kind="f", steps=4_000_000_001)


@pytest.mark.parametrize("case,reason", [("no-rule", "answer"), ("other-why", "why"),
    ("fallback", "bounded-oracle"), ("capture", "capture"), ("zero", "no selected"),
    ("no-end", "declaration"), ("error-end", "declaration"), ("equal", "no selected"),
    ("not-all", "all"), ("exit", "exit")])
def test_timeout_c_other_paths(capture, case, reason):
    calls = [portfolio_call("bounded-oracle", decl=NAME)]
    calls[0]["attempts"][1].update(answer="CbnFail", why="CbnWSteps", steps=tp.SHORT)
    kwargs = {"calls": calls}
    if case == "no-rule":
        calls[0]["attempts"][1].update(answer="CbnNoRule", why=None, steps=9)
    elif case == "other-why":
        calls[0]["attempts"][1].update(why="CbnWDepth", steps=None)
    elif case == "fallback":
        kwargs["calls"] = [portfolio_call("full-machine", bounded="error", decl=NAME)]
        kwargs["calls"][0]["attempts"][1].update(answer="CbnFail", why="CbnWSteps", steps=tp.SHORT)
    elif case == "capture":
        kwargs["capture"] = True
    elif case == "zero":
        kwargs["calls"] = []
    elif case == "equal":
        kwargs["calls"] = [portfolio_call("syntactic", decl=NAME)]
    elif case == "no-end":
        kwargs["end"] = False
    elif case == "error-end":
        kwargs["result"] = "error"
    elif case == "not-all":
        kwargs["header"] = {"all": False}
    elif case == "exit":
        (capture / "timeout_c_24.exit").write_text("1\n")
    row, report = row_report(capture, **kwargs)
    assert row["verdict"] == "other_path" and reason in row["reason"]
    assert not report["fcase_create_ready"]


PRODUCTION_BOUNDS = {"bounded_conv_fuel": 1278, "bounded_red_fuel": 1760, "full_steps": 4_000_000_000,
                     "full_conv_fuel": 2**62, "full_red_fuel": 2**62}


@pytest.mark.parametrize("row", [tp.C_ROWS[0], tp.LAW_ROWS[0], tp.F_ROW])
@pytest.mark.parametrize("field", PRODUCTION_BOUNDS)
def test_timeout_rows_require_production_bounds(capture, row, field):
    kind = "c" if row in tp.C_ROWS else "law" if row in tp.LAW_ROWS else "f"
    wrong = PRODUCTION_BOUNDS[field] - 1
    call = portfolio_call("bounded-oracle" if kind == "c" else "short-machine", decl=NAME)
    if kind == "c":
        call["attempts"][1].update(answer="CbnFail", why="CbnWSteps", budget=tp.SHORT, steps=tp.SHORT)
        # The protocol reader requires an oracle attempt's supplied fuel to equal its header's bound.
        bound = {"bounded_conv_fuel": "conv_fuel_bound", "bounded_red_fuel": "red_fuel_bound"}.get(field)
        if bound is not None:
            call["attempts"][2][bound] = wrong
    else:
        call["attempts"][1].update(budget=tp.FULL, steps=2**24)
    result, report = row_report(capture, row, kind=kind, calls=[call], header={field: wrong})
    assert result["verdict"] == ("unobserved" if row == tp.F_ROW else "other_path")
    assert field in result["reason"]
    assert not report["fcase_create_ready"]


@pytest.mark.parametrize("row", [tp.C_ROWS[0], tp.F_ROW, tp.LAW_ROWS[0]])
def test_timeout_row_wrappers_kill_inside_the_outer_limit(tmp_path, row):
    """A foreground timeout does not stop a TERM-surviving child, so every wrapper needs its own kill-after."""
    command = tp._row_command(tmp_path, row)
    starts = [i for i, word in enumerate(command) if word == "timeout"]
    assert starts[0] == 0 and command[-1] == row + ".v"
    assert all(command[i + 1:i + 3] == ["--foreground", "--kill-after=5"] for i in starts)
    limits = [int(command[i + 3]) for i in starts]
    assert limits == ([1855, 1800] if row == tp.F_ROW else [tp.ROW_LIMITS[row] - 5])
    assert limits[0] + 5 == tp.ROW_LIMITS[row]
    assert all(inner + 5 <= outer for outer, inner in zip(limits, limits[1:]))


def test_timeout_outside_conversion_ignored_and_all_selected_required(capture):
    assert row_report(capture, outside=True)[0]["verdict"] == "c_path"
    good = portfolio_call("bounded-oracle", decl=NAME)
    good["attempts"][1].update(answer="CbnFail", why="CbnWSteps", steps=tp.SHORT)
    bad = portfolio_call("short-machine", decl=NAME, idx=1)
    row, _ = row_report(capture, calls=[good, bad])
    assert len(row["conversions"]) == 2 and row["verdict"] == "other_path"


def test_timeout_machine_all_steps_and_max(capture):
    calls = [portfolio_call("short-machine", decl=NAME, idx=i) for i in range(2)]
    for call, steps in zip(calls, [16, 19]):
        call["attempts"][1].update(budget=tp.FULL, steps=steps)
    row, _ = row_report(capture, "timeout_law_4", kind="law", calls=calls)
    assert row["verdict"] == "machine_success" and row["steps"] == 19
    assert row["all_steps"] == [16, 19]


@pytest.mark.parametrize("case", ["budget", "capture", "fallback", "no-end", "no-selected", "exit"])
def test_timeout_law_failed_rows_not_filled(capture, case):
    kwargs = {"kind": "law"}
    if case == "budget":
        kwargs["budget"] = tp.FULL - 1
    elif case == "capture":
        kwargs["capture"] = False
        kwargs.update(budget=tp.SHORT, steps=16)
    elif case == "fallback":
        call = portfolio_call("full-machine", decl=NAME)
        call["attempts"][1]["budget"] = tp.FULL
        kwargs["calls"] = [call]
    elif case == "no-end":
        kwargs["end"] = False
    elif case == "no-selected":
        kwargs["calls"] = []
    else:
        (capture / "timeout_law_4.exit").write_text("1\n")
    row, report = row_report(capture, "timeout_law_4", **kwargs)
    assert row["verdict"] == "other_path" and row["steps"] is None
    assert not report["growth"]["complete"]
    assert report["size40_f_path"]["verdict"] == "not_inferred"
    assert not report["fcase_create_ready"]


@pytest.mark.parametrize("case,reason", [("timeout", "timeout"), ("memory", "memory failure"),
    ("exit", "other exit"), ("missing", "missing stream"), ("exhausted", "budget exhausted"),
    ("no-end", "declaration"), ("no-selected", "no selected")])
def test_timeout_f_unobserved_endings(capture, case, reason):
    kwargs = {"kind": "f"}
    if case in ("timeout", "memory", "exit"):
        (capture / f"{tp.F_ROW}.exit").write_text({"timeout": "124\n", "memory": "2\n", "exit": "7\n"}[case])
    if case == "memory":
        (capture / f"{tp.F_ROW}.stdout").write_text("Fatal error: exception Out_of_memory\n")
    elif case == "missing":
        (capture / f"{tp.F_ROW}.stderr").write_text("")
        seal(capture)
    elif case == "exhausted":
        call = portfolio_call("bounded-oracle", decl=NAME)
        call["attempts"][1].update(answer="CbnFail", why="CbnWSteps", budget=tp.FULL, steps=tp.FULL)
        kwargs["calls"] = [call]
    elif case == "no-end":
        kwargs["end"] = False
    elif case == "no-selected":
        kwargs["calls"] = []
    report = tp.read_capture(capture) if case == "missing" else row_report(capture, tp.F_ROW, **kwargs)[1]
    row = report["rows"][tp.F_ROW]
    assert row["verdict"] == "unobserved" and reason in row["reason"]
    assert not report["fcase_create_ready"]


@pytest.mark.parametrize("last,holds,lower", [(2**20 - 1, False, False), (2**20, True, True),
                                            (2**20 + 1, True, True)])
def test_timeout_growth_boundaries(capture, last, holds, lower):
    growth = row_report(capture, "timeout_law_20", kind="law", steps=last)[1]["growth"]
    assert growth["doubling_holds"] is holds and growth["exceeds_2_pow_n"] is lower
    from fractions import Fraction
    assert growth["ratios"][-1]["ratio"] == str(Fraction(last, 2**19))


@pytest.mark.parametrize("case", ["doubling-only", "lower-only"])
def test_timeout_growth_conditions_independent(capture, case):
    for n in range(4, 21):
        steps = 2**n - 1 if case == "doubling-only" else 2**n + int(n == 19)
        (capture / f"timeout_law_{n}.stderr").write_text(stream(kind="law", steps=steps))
    seal(capture)
    report = tp.read_capture(capture)
    assert report["growth"]["doubling_holds"] is (case == "doubling-only")
    assert report["growth"]["exceeds_2_pow_n"] is (case == "lower-only")
    assert report["size40_f_path"]["verdict"] == "not_inferred"
    assert not report["fcase_create_ready"]


def test_timeout_growth_no_division_by_zero(capture):
    growth = row_report(capture, "timeout_law_4", kind="law", steps=0)[1]["growth"]
    assert growth["ratios"][0]["ratio"] is None
    assert "zero" in growth["ratios"][0]["reason"]
    assert not growth["exceeds_2_pow_n"]


@pytest.mark.parametrize("case", ["wrong-c", "source-receipt", "raw-hash", "unhashed", "extra-change",
                                  "extra-row", "duplicate-hash", "unsafe-path"])
def test_timeout_integrity_refusals(capture, case):
    if case == "wrong-c":
        (capture / "timeout_c_24.v").write_text("wrong source\n")
    elif case == "source-receipt":
        path = capture / "source-sha256.txt"
        path.write_text(path.read_text().replace(tp.C_HASHES[24], "0" * 64))
    elif case == "raw-hash":
        (capture / "timeout_c_24.stdout").write_text("not rehashed\n")
    elif case == "unhashed":
        (capture / "timeout_c_24.stderr").unlink()
    elif case == "extra-change":
        path = capture / "timeout_law_4.v"
        path.write_bytes(path.read_bytes().replace(b"f (f y)", b"f y"))
    elif case == "extra-row":
        (capture / "timeout_law_21.v").write_text("extra row\n")
    elif case == "duplicate-hash":
        path = capture / "raw-sha256.txt"
        path.write_text(path.read_text() + path.read_text().splitlines(keepends=True)[0])
    elif case == "unsafe-path":
        path = capture / "raw-sha256.txt"
        path.write_text(path.read_text().replace("  commands.txt", "  ../commands.txt"))
    if case not in ("raw-hash", "unhashed", "duplicate-hash", "unsafe-path"):
        seal(capture)
    with pytest.raises(tp.Refused):
        tp.read_capture(capture)


@pytest.mark.parametrize("row", ["timeout_law_10", "timeout_c_24", "timeout_c_40", tp.F_ROW])
def test_timeout_missing_row_reported(capture, row):
    for suffix in (".v", ".stdout", ".stderr", ".exit"):
        (capture / (row + suffix)).unlink()
    (capture / (row + ".sha256.txt")).unlink()
    seal(capture)
    report = tp.read_capture(capture)
    assert report["rows"][row]["reason"].startswith("missing row")
    if row.startswith("timeout_law_"):
        assert report["growth"]["missing_or_failed"] == [10]
        assert not report["growth"]["complete"]
    assert not report["fcase_create_ready"]


@pytest.mark.parametrize("case", ["fault", "gap", "malformed", "legacy", "budget"])
def test_timeout_protocol_refusals(capture, case):
    text = stream()
    if case == "fault":
        text = rewrite_event(text, 1, observer_fault=True)
    elif case == "gap":
        text = rewrite_event(text, 1, seq=5)
    elif case == "malformed":
        text += pr.PREFIX + "{broken\n"
    elif case == "legacy":
        w = ProbeLines()
        w.probe()
        text = w.text()
    elif case == "budget":
        text = rewrite_event(text, 0, short_steps=999_999)
    (capture / "timeout_c_24.stderr").write_text(text)
    seal(capture)
    with pytest.raises(tp.Refused):
        tp.read_capture(capture)


@pytest.mark.parametrize("value,allowed", [(str(28 * 2**30), True), (str(28 * 2**30 + 1), False),
                                         ("", False), ("unknown", False), ("-1", False), (None, False)])
def test_timeout_memory_gate(tmp_path, value, allowed):
    path = tmp_path / "memory.current"
    if value is not None:
        path.write_text(value + "\n")
    gate = tp.memory_gate(path)
    assert gate["allowed"] is allowed
    assert gate["cap_bytes"] == 34_359_738_368 and gate["limit_bytes"] == 68_719_476_736
    if value is not None and value.isdecimal():
        assert gate["sum_bytes"] == int(value) + 34_359_738_368
        assert gate["margin_bytes"] == 68_719_476_736 - gate["sum_bytes"]
    else:
        assert gate["memory_current_bytes"] is None and gate["sum_bytes"] is None


def test_timeout_memory_refusal_unobserved(capture, tmp_path):
    path = tmp_path / "memory.current"
    path.write_text(str(28 * 2**30 + 1))
    (capture / "timeout_fbudget_24.memory.json").write_text(json.dumps(tp.memory_gate(path)))
    (capture / f"{tp.F_ROW}.stderr").write_text("memory gate refused: no compiler launched\n")
    (capture / f"{tp.F_ROW}.exit").write_text("125\n")
    record_path = capture / (tp.F_ROW + ".record.json")
    record = json.loads(record_path.read_text())
    record.update(state="unrun", reason="memory gate refused: memory.current exceeds 28 GiB",
                  exit=125, core_limit_blocks=None)
    record_path.write_text(json.dumps(record))
    (capture / (tp.F_ROW + ".core-limit.txt")).unlink()
    seal(capture)
    report = tp.read_capture(capture)
    assert report["rows"][tp.F_ROW]["verdict"] == "unobserved"
    assert "memory gate refused" in report["rows"][tp.F_ROW]["reason"]
    assert not report["fcase_create_ready"]


def test_timeout_prepare_only_two_lines_change(capture):
    base = (capture / "timeout_c_24.v").read_bytes().splitlines(keepends=True)
    for n in range(4, 21):
        actual = (capture / f"timeout_law_{n}.v").read_bytes().splitlines(keepends=True)
        assert [i for i, pair in enumerate(zip(base, actual), 1) if pair[0] != pair[1]] == [12, 16]
    actual = (capture / f"{tp.F_ROW}.v").read_bytes().splitlines(keepends=True)
    assert [i for i, pair in enumerate(zip(base, actual), 1) if pair[0] != pair[1]] == [16]
    assert hashlib.sha256((capture / "timeout_c_40.v").read_bytes()).hexdigest() == tp.C_HASHES[40]


def test_timeout_create_only_reports(capture, tmp_path, capsys):
    out = tmp_path / "report"
    assert tp.main(["read", str(capture), "--out", str(out)]) == 0
    report = json.loads((out / "timeout-path.json").read_text())
    assert report == tp.read_capture(capture)
    markdown = (out / "timeout-path.md").read_text()
    for needle in ("empirical", "not a proved", "schedule_timeout_pair", "CbnWSteps", "cbn_run_budget_full_eq"):
        assert needle in markdown
    before = (out / "timeout-path.json").read_bytes()
    assert tp.main(["read", str(capture), "--out", str(out)]) == 1
    assert (out / "timeout-path.json").read_bytes() == before
    assert "exists" in capsys.readouterr().err


def test_timeout_prepare_refuses_before_generating(tmp_path):
    root, out = tmp_path / "source", tmp_path / "out"
    (root / "test-suite").mkdir(parents=True)
    out.mkdir()
    (root / tp.C_SOURCES[24]).write_bytes(b"not the pinned source\n")
    with pytest.raises(tp.Refused, match="pinned C SHA-256"):
        tp.prepare_sources(root, out)
    assert list(out.iterdir()) == []


@pytest.mark.parametrize("small", [True, False])
def test_timeout_f_requires_every_selected_call(capture, small):
    calls = [portfolio_call("short-machine", decl=NAME, idx=0),
             portfolio_call("short-machine" if small else "bounded-oracle", decl=NAME, idx=1)]
    for call in calls:
        call["attempts"][1].update(budget=tp.FULL, steps=2**24)
    if small:
        calls[1]["attempts"][1]["steps"] = tp.SHORT
    row, report = row_report(capture, tp.F_ROW, kind="f", calls=calls)
    assert row["verdict"] == "unobserved"
    assert not report["fcase_create_ready"]


def test_timeout_real_capture_unset_selection_policy(monkeypatch):
    from types import SimpleNamespace
    monkeypatch.delenv("BET2428_TIMEOUT_CAPTURE", raising=False)
    args = ("test_timeout_path.py::test_timeout_capture",)
    request = SimpleNamespace(config=SimpleNamespace(invocation_params=SimpleNamespace(args=args)))
    with pytest.raises(pytest.fail.Exception, match="BET2428_TIMEOUT_CAPTURE"):
        test_timeout_capture(request)
    request.config.invocation_params.args = ("test_timeout_path.py",)
    with pytest.raises(pytest.skip.Exception, match="not requested"):
        test_timeout_capture(request)


@pytest.mark.parametrize("field,value", [("allowed", True), ("sum_bytes", 0), ("margin_bytes", 0),
                                       ("memory_current_bytes", False)])
def test_timeout_memory_receipt_contradictions(capture, tmp_path, field, value):
    gate = tp.memory_gate(tmp_path / "missing_memory_current")
    gate[field] = value
    (capture / tp.MEMORY_FILE).write_text(json.dumps(gate))
    seal(capture)
    with pytest.raises(tp.Refused, match="memory receipt"):
        tp.read_capture(capture)


def test_timeout_capture(request):
    """Real H1 evidence only; explicit selection without its directory must fail."""
    location = os.environ.get("BET2428_TIMEOUT_CAPTURE")
    if not location:
        explicit = any("::test_timeout_capture" in str(arg) or str(arg) == "test_timeout_capture"
                       for arg in request.config.invocation_params.args)
        if explicit:
            pytest.fail("BET2428_TIMEOUT_CAPTURE is required for the explicitly selected real-capture test")
        pytest.skip("real H1 capture not requested")
    path = Path(location)
    out = path / "report"
    assert tp.main(["read", str(path), "--out", str(out)]) == 0
    json.loads((out / "timeout-path.json").read_text())
    assert (out / "timeout-path.md").is_file()


def created_job():
    return {"apiVersion": "batch/v1", "kind": "Job",
            "metadata": {"name": "capture-protocol", "uid": "protocol-uid",
                         "creationTimestamp": "1970-01-01T00:01:40.900Z",
                         "labels": {"theorem.dev/issue": "BET-2428", "theorem.dev/bench-intent": "0123456789ab"}},
            "spec": {"activeDeadlineSeconds": 14400}, "status": {"startTime": "1970-01-01T00:02:00Z"}}


@pytest.mark.parametrize("case", ["valid", "missing", "malformed", "job", "intent", "duration", "creation", "expected"])
def test_timeout_conservative_job_clock(tmp_path, case):
    path = tmp_path / "job-created.json"
    doc = created_job()
    if case == "job":
        doc["metadata"]["name"] = "another-job"
    elif case == "intent":
        doc["metadata"]["labels"]["theorem.dev/bench-intent"] = "abcdef012345"
    elif case == "duration":
        doc["spec"]["activeDeadlineSeconds"] = 21600
    elif case == "creation":
        del doc["metadata"]["creationTimestamp"]
    if case != "missing":
        path.write_text("bad JSON" if case == "malformed" else json.dumps(doc))
    clock = tp.job_clock(path, job_name="capture-protocol", intent="0123456789ab",
                         expected_deadline=21600 if case == "expected" else 14400)
    if case == "valid":
        assert clock["error"] is None
        assert clock["creation_epoch_floor"] == 100
        assert clock["deadline_epoch_lower_bound"] == 14500
        assert clock["deadline_epoch_lower_bound"] < 120 + 14400
        assert "not the actual" in clock["basis"]
    else:
        assert clock["error"]


@pytest.mark.parametrize("row", [tp.C_ROWS[0], tp.F_ROW, tp.LAW_ROWS[0]])
@pytest.mark.parametrize("offset,allowed", [(-1, True), (0, True), (1, False)])
def test_timeout_whole_process_window_boundaries(row, offset, allowed):
    clock = {"error": None, "creation_epoch_floor": 100, "deadline_epoch_lower_bound": 14500}
    now = 14500 - tp.UPLOAD_MARGIN - tp.ROW_LIMITS[row] + offset
    window = tp.row_window(clock, now=now, limit=tp.ROW_LIMITS[row])
    assert window["allowed"] is allowed
    assert window["remaining_seconds"] == tp.ROW_LIMITS[row] - offset
    assert window["elapsed_since_creation_upper_bound_seconds"] == now - 100


def test_timeout_unknown_and_future_clock_never_start():
    unknown = tp.row_window({"error": "readback unavailable"}, now=1, limit=90)
    assert not unknown["allowed"] and unknown["remaining_seconds"] is None
    future = tp.row_window({"error": None, "creation_epoch_floor": 100, "deadline_epoch_lower_bound": 14500},
                           now=99, limit=90)
    assert not future["allowed"] and "future" in future["reason"]


@pytest.mark.parametrize("clock_valid", [True, False])
def test_timeout_runner_row_order_uploads_and_unrun_contract(tmp_path, monkeypatch, clock_valid):
    """Executor/upload substitutes test orchestration only, never native evidence."""
    import time
    capture = tmp_path / "capture"
    capture.mkdir()
    (capture / "job-created.json").write_text(json.dumps(created_job()) if clock_valid else "")
    memory_file = tmp_path / "memory.current"
    memory_file.write_text("0\n")
    gate = tp.memory_gate(memory_file)
    monkeypatch.setattr(tp, "memory_gate", lambda: dict(gate))
    monkeypatch.setattr(time, "time_ns", lambda: 101_000_000_000)
    events = []
    monkeypatch.setattr(tp, "_upload_file", lambda path, prefix: events.append(("upload", path.name)))

    def execute(path, row, env, command):
        events.append(("run", row))
        kind = "c" if row in tp.C_ROWS else "f"
        (path / (row + ".stderr")).write_text(stream(kind=kind))
        (path / (row + ".stdout")).write_text("")
        (path / (row + ".core-limit.txt")).write_text("0\n")
        return 1 if row == tp.C_ROWS[0] else 0

    monkeypatch.setattr(tp, "_execute_row", execute)
    env = {"BET2428_PROBE": "1", "BET2428_PROBE_ALL": "1",
           "BET2428_CAPTURE": "inherited", "BET2428_CAPTURE_SHORT_STEPS": "bad-inherited",
           "BET2428_TIMEOUT_UPLOAD_PREFIX": "gs://bucket/protocol/timeout-captures/protocol-pod",
           "BET2428_TIMEOUT_READBACK_URI": "gs://theorem-build-io/results/BET-2428/pre-drivers/created/0123456789ab.json",
           "BET2428_TIMEOUT_CORE_REFERENCE": "gs://bucket/protocol/complete.json",
           "BET2428_TIMEOUT_DEADLINE_SECONDS": "14400",
           "BET2428_JOB_NAME": "capture-protocol", "BET2428_INTENT": "0123456789ab"}
    assert tp.capture_timeout(ROOT, capture, env) == int(clock_valid)
    runs = [name for kind, name in events if kind == "run"]
    assert runs == (list(tp.ROWS) if clock_valid else [])
    assert list(tp.ROWS[:3]) == ["timeout_c_24", "timeout_c_40", "timeout_fbudget_24"]
    for i, row in enumerate(tp.ROWS):
        record = json.loads((capture / (row + ".record.json")).read_text())
        assert record["state"] == ("completed" if clock_valid else "unrun")
        assert record["command"] == tp._row_command(capture, row)
        assert ("upload", row + ".sha256.txt") in events
        if clock_valid and i + 1 < len(tp.ROWS):
            assert events.index(("upload", row + ".sha256.txt")) < events.index(("run", tp.ROWS[i + 1]))
    report = tp.read_capture(capture)
    if not clock_valid:
        assert all(row["verdict"] == "unobserved" for row in report["rows"].values())
    assert not report["fcase_create_ready"]


def test_timeout_unrun_record_cannot_be_native_success(capture):
    row = "timeout_c_24"
    record = json.loads((capture / (row + ".record.json")).read_text())
    record.update(state="unrun", reason="time did not fit")
    (capture / (row + ".record.json")).write_text(json.dumps(record))
    seal(capture)
    with pytest.raises(tp.Refused, match="unrun row contains execution"):
        tp.read_capture(capture)


@pytest.mark.parametrize("value", [True, 100.0, "100", None])
def test_timeout_deadline_decisions_refuse_noninteger_bounds(value):
    with pytest.raises(tp.Refused, match="noninteger clock"):
        tp.row_window({"error": None, "creation_epoch_floor": value, "deadline_epoch_lower_bound": 14500},
                      now=101, limit=90)


def test_timeout_core_limit_observation_required(capture):
    (capture / "timeout_c_24.core-limit.txt").write_text("unlimited\n")
    seal(capture)
    with pytest.raises(tp.Refused, match="core limit"):
        tp.read_capture(capture)


@pytest.mark.parametrize("missing", [("capture-context.json",), ("job-created.json",),
                                    ("capture-context.json", "job-created.json")])
def test_timeout_missing_authority_never_establishes_a_path(capture, missing):
    for name in missing:
        (capture / name).unlink()
    seal(capture)
    report = tp.read_capture(capture)
    assert all(row["verdict"] == "unobserved" for row in report["rows"].values())
    assert not report["fcase_create_ready"]
    assert not report["growth"]["complete"]


@pytest.mark.parametrize("row", [tp.C_ROWS[0], tp.F_ROW, tp.LAW_ROWS[0], "all"])
def test_timeout_completed_evidence_requires_row_receipt(capture, row):
    rows = tp.ROWS if row == "all" else [row]
    for name in rows:
        (capture / (name + ".sha256.txt")).unlink()
    seal(capture, row_receipts=False)
    report = tp.read_capture(capture)
    assert all(report["rows"][name]["verdict"] == "unobserved" for name in rows)
    assert not report["fcase_create_ready"]


@pytest.mark.parametrize("case", ["empty", "only-record", "missing-memory", "extra-file", "wrong-hash"])
def test_timeout_row_receipt_requires_exact_inventory(capture, case):
    row = tp.F_ROW
    path = capture / (row + ".sha256.txt")
    lines = path.read_text().splitlines(keepends=True)
    if case == "empty":
        lines = []
    elif case == "only-record":
        lines = [line for line in lines if line.rstrip().endswith(".record.json")]
    elif case == "missing-memory":
        lines = [line for line in lines if not line.rstrip().endswith(tp.MEMORY_FILE)]
    elif case == "wrong-hash":
        lines[0] = "0" * 64 + lines[0][64:]
    else:
        data = capture / "timeout_c_24.stdout"
        lines.append(f"{hashlib.sha256(data.read_bytes()).hexdigest()}  {data.name}\n")
    path.write_text("".join(lines))
    seal(capture, row_receipts=False)
    with pytest.raises(tp.Refused, match="receipt|inventory"):
        tp.read_capture(capture)


@pytest.mark.parametrize("row", [tp.C_ROWS[0], tp.F_ROW, tp.LAW_ROWS[0]])
@pytest.mark.parametrize("case", ["exit", "exit-bool", "controls", "capture-control", "short-control",
                                  "row", "command-row", "window", "clock", "minimal", "ending"])
def test_timeout_record_contradictions_are_refused(capture, case, row):
    path = capture / (row + ".record.json")
    record = json.loads(path.read_text())
    if case == "exit":
        record["exit"] = 1
    elif case == "exit-bool":
        record["exit"] = False
    elif case == "controls":
        record["controls"]["BET2428_PROBE_ALL"] = None
    elif case == "capture-control":
        controls = record["controls"]
        controls["BET2428_CAPTURE"] = None if controls["BET2428_CAPTURE"] == "1" else "1"
    elif case == "short-control":
        record["controls"]["BET2428_CAPTURE_SHORT_STEPS"] = "999999"
    elif case == "row":
        record["row"] = "timeout_c_40"
    elif case == "command-row":
        record["command"][-1] = "timeout_c_40.v"
    elif case == "window":
        record["window"]["remaining_seconds"] += 1
    elif case == "clock":
        clock = dict(record["window"]["clock"])
        clock["deadline_epoch_lower_bound"] += 1000
        record["window"] = tp.row_window(clock, now=record["window"]["checked_epoch_ceil"], limit=tp.ROW_LIMITS[row])
    elif case == "minimal":
        record = {k: record[k] for k in ("row", "state", "window")}
    else:
        record["ended_epoch_ceil"] = record["window"]["checked_epoch_ceil"] - 1
    path.write_text(json.dumps(record))
    seal(capture)
    with pytest.raises(tp.Refused):
        tp.read_capture(capture)


@pytest.mark.parametrize("case", ["context-clock", "readback-clock", "context-identity", "unknown-executed"])
def test_timeout_authority_contradictions_are_refused(capture, case):
    path = capture / ("job-created.json" if case == "readback-clock" else "capture-context.json")
    doc = json.loads(path.read_text())
    if case == "readback-clock":
        doc["metadata"]["creationTimestamp"] = "1970-01-01T00:01:41Z"
    elif case == "context-identity":
        doc["clock"]["intent"] = "abcdef012345"
    elif case == "unknown-executed":
        doc["clock"] = {"error": "readback unavailable", "job": "capture-protocol", "intent": "0123456789ab"}
    else:
        doc["clock"]["deadline_epoch_lower_bound"] += 1000
    path.write_text(json.dumps(doc))
    seal(capture)
    with pytest.raises(tp.Refused):
        tp.read_capture(capture)


@pytest.mark.parametrize("name", ["capture-context.json", "job-created.json"])
def test_timeout_authority_must_be_in_raw_hash_inventory(capture, name):
    receipt = capture / "raw-sha256.txt"
    receipt.write_text("".join(line for line in receipt.read_text().splitlines(keepends=True)
                               if not line.rstrip().endswith("  " + name)))
    with pytest.raises(tp.Refused, match="raw inventory"):
        tp.read_capture(capture)
