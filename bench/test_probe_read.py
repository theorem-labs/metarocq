"""``probe_read.py``: ``read_probe`` one case per row of plan.md v20, 5.4, ``profile_md``, T2's first real probe run,
and the format-3 reader of plan.md v27 over the real schedule captures.

The real run (``test_read_probe_on_the_first_real_probe_run``) is an accepted run of 31 s: it has no cap, no refusal
and no ``gc`` line. The rows it cannot show are tested on outputs constructed, line by line, in the exact form of the
probe's writer (``safechecker-plugin/src/bet2428_probe.ml``: compact JSON, keys in ``bench/PROBE.md``'s order, seconds
with 6 decimals, counts as integers; :class:`ProbeLines`, historical format 2). The records are
``check_run.record_doc``'s (the runner's own writer) and the samples ``check_run.Sampler``'s (its own writer, over a
fake ``/proc``). Constructed declaration names are invented (``Diag.example.*``), never an r188 name; the real run is
read from the private fixture store's ``probe/first-run/``.

Every valid format-3 shape is a real capture of the private store's ``probe/schedule-v3/`` (H1 requests 23, 25 and
26): the S rows and the GC captures, read by ``read_native_capture``, since a native capture has no record and none
is made for it. A malformed format-3 input is one line of a real capture changed in memory; the stored files are left
unchanged.
"""

from __future__ import annotations

import hashlib
import json
import math
import re
import os
import shutil
import subprocess
from collections import Counter
from pathlib import Path
from typing import NamedTuple

import pytest

import check_run
import private_fixtures
import probe_read as pr

HEAD = "1" * 40
OBJECT = "Diag_object"
NOW = "2026-12-06T00:00:00Z"
T0 = 1765000000.0
SUCCESS = "Environment is well-formed and Diag.example.top has type False"


class ProbeLines:
    """Probe lines in the exact form of ``safechecker-plugin/src/bet2428_probe.ml``'s writer: ``BET2428-PROBE ``,
    compact JSON, keys in PROBE.md's order, seconds with 6 decimals, counts as integers."""

    def __init__(self, t0: float = T0):
        self.lines, self.seq, self.t = [], 0, t0

    @staticmethod
    def value(value) -> str:
        if isinstance(value, bool) or value is None or isinstance(value, (int, str)):
            return json.dumps(value, ensure_ascii=False)
        if isinstance(value, float):
            return f"{value:.6f}"
        if isinstance(value, dict):
            return "{" + ",".join(f"{json.dumps(k)}:{ProbeLines.value(v)}" for k, v in value.items()) + "}"
        return "[" + ",".join(ProbeLines.value(v) for v in value) + "]"

    def add(self, ev, fields, *, dt=1.0, seq=None):
        self.t += dt
        doc = {"ev": ev, "seq": self.seq if seq is None else seq, "t": self.t, **fields}
        self.lines.append("BET2428-PROBE " + self.value(doc))
        self.seq = doc["seq"] + 1

    def probe(self, fmt=2):
        self.add("probe", {"format": fmt, "pid": 4242, "ocaml": "4.14.2"}, dt=0.0)

    def phase_start(self, phase, cpu=0.5):
        self.add("phase", {"phase": phase, "edge": "start", "cpu": cpu})

    def phase_end(self, phase, wall_s=1.0, cpu_s=1.0, exn=None):
        self.add("phase", {"phase": phase, "edge": "end", "cpu": 2.0, "wall_s": wall_s, "cpu_s": cpu_s, "exn": exn,
                           "outside": {"stuck": [], "conv": conv()}})

    def decl_start(self, name, pos, cpu=1.0):
        self.add("decl-start", {"name": name, "pos": pos, "cpu": cpu})
        self.decl_start_t = self.t

    def decl_end(self, name, pos, *, wall_s=1.0, result="ok", failed_at=None, stuck=(), conversions=None):
        self.add("decl-end", {"name": name, "pos": pos, "result": result, "failed_at": failed_at, "wall_s": wall_s,
                              "cpu_s": wall_s, "fresh_s": 0.001, **WORDS, "vm_rss_kb": 2_000_000, "vm_hwm_kb": 2_100_000,
                              "vm_stk_kb": 8_192, "proc_error": None, "stuck": list(stuck), "conv": conversions or conv()},
                 dt=wall_s)

    def convert(self, decl, pos, *, stage="oracle", result="ok", answer="CbnFail", why="CbnWSteps", steps=4_000_000_000):
        self.add("convert", {"decl": decl, "pos": pos, "stage": stage, "result": result, "fuel": False, "s": 2.5,
                             "syntactic_s": 0.001, "machine_s": 1.2, "oracle_s": 1.299, "machine_answer": answer,
                             "machine_why": why, "steps": steps, "lhs_head": None, "rhs_head": None, "lhs_whnf_head": None,
                             "rhs_whnf_head": None})

    def gc(self, phase, decl, pos, *, stuck=(), conv_stage=None, decl_conv=None):
        running = conv_stage is not None
        head = {"kind": "tConst", "name": "Diag.example.f"}
        self.add("gc", {"phase": phase, "decl": decl, "pos": pos,
                        "decl_s": None if decl is None else self.t + 30.0 - self.decl_start_t,
                        "decl_conv": None if decl is None else (decl_conv or conv()),
                        "decl_steps": None if decl is None else 1000,
                        "decl_stuck": None if decl is None else list(stuck), "conv_stage": conv_stage,
                        "conv_s": 12.5 if running else None, "conv_stage_s": 12.0 if running else None,
                        "conv_steps": 999 if conv_stage == "machine" else None,
                        "conv_lhs_head": head if running else None, "conv_rhs_head": head if running else None,
                        **WORDS, "vm_rss_kb": 3_000_000, "vm_hwm_kb": 3_100_000, "vm_stk_kb": 16_384, "proc_error": None},
                 dt=30.0)

    def text(self, rocq_lines=()) -> str:
        return "\n".join([*self.lines, *rocq_lines]) + "\n"


WORDS = {"minor_words": 1_000_000, "major_words": 200_000, "minor_collections": 40, "major_collections": 2,
         "heap_words": 3_000_000, "top_heap_words": 3_500_000}


def conv(n=0, *, oracle=0, why=None, answers=None, stage_s=None):
    return {"n": n, "decided": {"syntactic": {"n": n - oracle, "s": 0.5 if n - oracle else 0.0},
                                "machine": {"n": 0, "s": 0.0}, "oracle": {"n": oracle, "s": 2.5 if oracle else 0.0}},
            "refused": 0, "refused_fuel": 0, "stage_s": stage_s or {"syntactic": 0.5 if n else 0.0, "machine": 0.0, "oracle": 0.0},
            "machine": {"runs": sum((answers or {}).values()), "answers": {"CbnYes": 0, "CbnNoRule": 0, "CbnFail": 0, **(answers or {})},
                        "why": why or {}, "steps_sum": 0, "steps_max": None, "steps_unknown": 0},
            "longest": None if n == 0 else {"s": 2.5 if oracle else 0.5, "stage": "oracle" if oracle else "syntactic"}}


def record_bytes(object_name=OBJECT, *, commit=HEAD, time_cap=True, exit_status=None, wall=19780.0, probe=True,
                 sample=1, **fields) -> bytes:
    """A check run's ``record.json`` by ``check_run.record_doc`` (the runner's writer) for a probe run of ``sample``."""
    run_id = check_run.run_id(commit, object_name, check_run.OBJECT, None, check_run.NONE, check_run.TIME_CAP_SECONDS,
                              sample=sample)
    base = {key: None for key in check_run.RECORD_KEYS - {"format"}}
    base.update(run_id=run_id, sample=sample, pod="bet2428-bench-check-0123456789ab-x7k2p",
                job="bet2428-bench-check-0123456789ab",
                intent="0123456789ab", object=object_name, kind="object", profile="none", probe=probe,
                build_commit=commit, started_at=NOW, ended_at=NOW, time_cap=time_cap, oom_killed=False,
                exit_status=exit_status, wall_seconds=wall, cpu_seconds=wall, memory_peak_bytes=7_000_000_000,
                node="gke-node", instance_type="n2-highmem-80",
                node_cpu=check_run.read_node_cpu({check_run.CPUINFO: "model name\t: Intel(R) Xeon(R) CPU @ 2.80GHz\n",
                                                  check_run.MEMINFO: "MemTotal:       660454944 kB\n"}.__getitem__,
                                                 lambda: 80))
    base.update(fields)
    return json.dumps(check_run.record_doc(**base), sort_keys=True).encode()


def historical(record: bytes, fmt: int) -> bytes:
    """``record`` (format 3, by ``check_run.record_doc``) in the exact schema of the historical format ``fmt`` (1 or 2,
    ``check_run.RECORD_KEYS_BY_FORMAT``): the keys that format did not have removed. The runner wrote format 1 until
    2026-12-06 and format 2 until the sample index; every real run directory copied so far holds format 1 (the private
    store's ``probe/first-run/``, T4's runs), none format 2, so format 2 is built here from the writer's own record."""
    doc = json.loads(record)
    kept = {key: value for key, value in doc.items() if key in check_run.RECORD_KEYS_BY_FORMAT[fmt]}
    return json.dumps({**kept, "format": fmt}, sort_keys=True).encode()


class _Proc:
    """A fake leaf and ``/proc`` for ``check_run.Sampler``."""

    def read(self, path):
        return {"/leaf/memory.current": "123456789\n", "/leaf/cgroup.procs": "42\n",
                "/proc/42/status": "Name:\trocq\nVmHWM:\t  2100000 kB\nVmRSS:\t  2000000 kB\nVmStk:\t     8192 kB\n"}.get(path)


def _samples(tmp_path, count=2) -> str:
    path = tmp_path / "samples.jsonl"
    sampler = check_run.Sampler(_Proc(), "/leaf", str(path), upload_part=lambda n, text: None, clock=lambda: NOW,
                                monotonic=iter([0.0, *[30.0 * i for i in range(1, count + 1)]]).__next__)
    for _ in range(count):
        sampler.sample()
    return path.read_text(encoding="utf-8")


def _finished() -> ProbeLines:
    """Row 1's run: quoting, then three declarations (0.25, 4 and 1.5 s), each with its end line, then the checking
    phase's end; Rocq's success line follows."""
    w = ProbeLines()
    w.probe()
    w.phase_start("quoting")
    w.phase_end("quoting", wall_s=1.5)
    w.phase_start("checking")
    for pos, (name, wall, stuck) in enumerate([("Diag.example.a", 0.25, ()),
                                                ("Diag.example.b", 4.0, ({"name": "Diag.example.ax", "by": "machine", "n": 12},)),
                                                ("Diag.example.c", 1.5, ())]):
        w.decl_start(name, pos)
        w.decl_end(name, pos, wall_s=wall, stuck=stuck)
    w.phase_end("checking", wall_s=6.0)
    return w


# --- 5.4, one case per row --------------------------------------------------------------------------------------------


def test_read_probe_row1_each_declaration_and_the_slowest(tmp_path):
    read = pr.read_probe(_finished().text([SUCCESS]), _samples(tmp_path), record_bytes(time_cap=False, exit_status=0, wall=10.0))
    names = [(d["name"], d["pos"], d["wall_s"], d["censored"], d["ended_by"]) for d in read["declarations"]]
    assert names == [("Diag.example.a", 0, 0.25, False, None), ("Diag.example.b", 1, 4.0, False, None),
                     ("Diag.example.c", 2, 1.5, False, None)]
    b = read["declarations"][1]
    assert b["words"] == WORDS
    assert b["proc"] == {"vm_rss_kb": 2_000_000, "vm_hwm_kb": 2_100_000, "vm_stk_kb": 8_192, "proc_error": None}
    assert b["stuck"] == [{"name": "Diag.example.ax", "by": "machine", "n": 12}]
    assert read["slowest"] == {"name": "Diag.example.b", "pos": 1, "wall_s": 4.0, "censored": False, "share": 0.4}
    assert (read["ended"]["verdict"], read["ended"]["row"]) == ("accepted", 4)
    assert [(p["phase"], p["wall_s"]) for p in read["phases"]] == [("quoting", 1.5), ("checking", 6.0)]
    assert read["samples"] == {"count": 2, "gaps": 0, "memory_current_max": 123456789, "vm_hwm_kb_max": 2100000,
                               "vm_stk_kb_max": 8192}
    assert (read["stopped_in"], read["lost_lines"], read["build_commit"], read["object"]) == (None, 0, HEAD, OBJECT)
    assert read["run_dir"] == check_run.run_dir(read["run_id"]) + "bet2428-bench-check-0123456789ab-x7k2p/"


def _capped() -> tuple[ProbeLines, float]:
    """Row 2's run: one declaration ended, one in progress at the cap, with two gc lines; the counters of the last."""
    w = ProbeLines()
    w.probe()
    w.phase_start("checking")
    w.decl_start("Diag.example.a", 0)
    w.decl_end("Diag.example.a", 0, wall_s=2.0)
    w.decl_start("Diag.example.slow", 1)
    start = w.t
    w.gc("checking", "Diag.example.slow", 1, stuck=[{"name": "Diag.example.ax", "by": "machine", "n": 3}])
    w.gc("checking", "Diag.example.slow", 1, stuck=[{"name": "Corelib.Strings.PrimString.make", "by": "reducer-prim-no-denotation",
                                                     "n": 9}], conv_stage="machine",
         decl_conv=conv(2, oracle=1, why={"CbnWSteps": 1}, answers={"CbnFail": 1}))
    return w, start


def test_read_probe_row2_a_declaration_in_progress_at_the_cap_is_censored():
    w, start = _capped()
    read = pr.read_probe(w.text(), "", record_bytes(time_cap=True, wall=19780.0))
    slow = read["declarations"][1]
    assert (slow["name"], slow["censored"], slow["ended_by"], slow["end_line"]) == ("Diag.example.slow", True, "time cap", None)
    assert slow["wall_s"] == 60.0
    assert (slow["timing_basis"], slow["timing_line"], slow["timing_t"]) == (
        "through last captured event", 7, w.t)
    assert slow["stuck"] == [{"name": "Corelib.Strings.PrimString.make", "by": "reducer-prim-no-denotation", "n": 9}]
    assert slow["conv"]["machine"]["why"] == {"CbnWSteps": 1} and slow["last_gc"]["conv_steps"] == 999
    assert read["slowest"]["censored"] is True and read["slowest"]["name"] == "Diag.example.slow"
    assert read["stopped_in"]["name"] == "Diag.example.slow" and read["stopped_in"]["quoted"] == w.lines[-1]


def test_read_probe_row3_no_probe_line():
    with pytest.raises(pr.Refused, match="^not a probe run$"):
        pr.read_probe(SUCCESS + "\n", "", record_bytes(time_cap=False, exit_status=0, wall=1.0))


@pytest.mark.parametrize(
    ("change", "reason"),
    [(lambda line: line[:-2], "not JSON"),
     (lambda line: line.replace('"ev":"decl-end"', '"ev":"decl-stop"'), "the event 'decl-stop'"),
     (lambda line: line.replace('"pos":1,', '"pos":1,"extra":0,', 1), "has the keys"),
     (lambda line: line.replace('"fresh_s":0.001000,', "", 1), "has the keys"),
     (lambda line: line.replace('"pos":1,', '"pos":"1",', 1), "is not a whole number"),
     (lambda line: line.replace('"result":"ok"', '"result":null', 1), "is not one of ok, error"),
     (lambda line: line.replace('"by":"machine"', '"by":"elsewhere"', 1), "is not one of machine")],
    ids=["not-json", "unknown-event", "extra-key", "missing-key", "wrong-type", "null-not-allowed", "unknown-by"],
)
def test_read_probe_row4_a_probe_line_that_does_not_parse(change, reason):
    w = _finished()
    index = next(i for i, line in enumerate(w.lines) if '"name":"Diag.example.b"' in line and "decl-end" in line)
    w.lines[index] = change(w.lines[index])
    with pytest.raises(pr.Refused, match=f"^probe line {index + 1} does not parse: .*{reason}"):
        pr.read_probe(w.text([SUCCESS]), "", record_bytes(time_cap=False, exit_status=0, wall=10.0))


def test_read_probe_row4_a_probe_line_of_format_1():
    w = ProbeLines()
    w.probe(fmt=1)
    w.decl_start("Diag.example.a", 0)
    with pytest.raises(pr.Refused, match="^probe line 1 is not the probe line of format 2 or 3 or 4 or 5 or 6 at seq 0$"):
        pr.read_probe(w.text(), "", record_bytes())


def test_read_probe_row5_an_end_line_with_no_start_line_or_two_starts_open():
    w = ProbeLines()
    w.probe()
    w.decl_end("Diag.example.a", 0)
    with pytest.raises(pr.Refused, match="^probe line 2: an end line of Diag.example.a at 0 with no start line open$"):
        pr.read_probe(w.text(), "", record_bytes())
    w = ProbeLines()
    w.probe()
    w.decl_start("Diag.example.a", 0)
    w.decl_start("Diag.example.b", 1)
    with pytest.raises(pr.Refused, match="^probe lines 2 and 3: two start lines open$"):
        pr.read_probe(w.text(), "", record_bytes())


def test_read_probe_row6_a_declaration_of_0_s_is_kept():
    w = ProbeLines()
    w.probe()
    w.decl_start("Diag.example.zero", 0)
    w.decl_end("Diag.example.zero", 0, wall_s=0.0)
    read = pr.read_probe(w.text([SUCCESS]), "", record_bytes(time_cap=False, exit_status=0, wall=3.0))
    assert [(d["name"], d["wall_s"]) for d in read["declarations"]] == [("Diag.example.zero", 0.0)]
    assert read["slowest"]["share"] == 0.0


@pytest.mark.parametrize("samples", [None, "", "\n"], ids=["absent", "empty", "blank"])
def test_read_probe_row7_no_samples(samples):
    read = pr.read_probe(_finished().text([SUCCESS]), samples, record_bytes(time_cap=False, exit_status=0, wall=10.0))
    assert read["samples"] == "no samples" and len(read["declarations"]) == 3


def test_read_probe_row8_a_conversion_the_oracle_decided_after_the_machine_failed():
    w = ProbeLines()
    w.probe()
    w.decl_start("Diag.example.c", 0)
    w.convert("Diag.example.c", 0)
    w.decl_end("Diag.example.c", 0, wall_s=3.0, conversions=conv(1, oracle=1, why={"CbnWSteps": 1}, answers={"CbnFail": 1}))
    read = pr.read_probe(w.text([SUCCESS]), "", record_bytes(time_cap=False, exit_status=0, wall=4.0))
    decl = read["declarations"][0]
    assert decl["conv"]["decided"]["oracle"] == {"n": 1, "s": 2.5} and decl["conv"]["machine"]["why"] == {"CbnWSteps": 1}
    assert [(c["stage"], c["machine_answer"], c["machine_why"]) for c in decl["conversions"]] == [("oracle", "CbnFail", "CbnWSteps")]


def test_read_probe_row9_a_conversion_line_before_any_declaration():
    w = ProbeLines()
    w.probe()
    w.convert(None, None)
    with pytest.raises(pr.Refused, match="^probe line 2: a conversion line before any declaration's start line$"):
        pr.read_probe(w.text(), "", record_bytes())


@pytest.mark.parametrize(("record", "reason"), [(None, "no record"), (b"", "no record"),
                                                (record_bytes(build_commit=None), "no record: it names no build commit"),
                                                (b"{}", "no record: not a record of check_run's form: format None is not 1 or 2 or 3"),
                                                (record_bytes(input_refused="tree: sha256", time_cap=False),
                                                 r"no record: rocq did not run \(tree: sha256\)")],
                         ids=["absent", "empty", "no-build-commit", "other-form", "rocq-did-not-run"])
def test_read_probe_row10_no_record(record, reason):
    with pytest.raises(pr.Refused, match=f"^{reason}$"):
        pr.read_probe(_finished().text([SUCCESS]), "", record)


@pytest.mark.parametrize("field", ["wall_seconds", "cpu_seconds"],
                         ids=["numeric_overflow-wall", "numeric_overflow-cpu"])
def test_read_probe_row10_no_record_numeric_overflow(field):
    """Row 10 over T2's first real probe run and its real record, whose wall or CPU seconds change in memory to a JSON
    integer that no float holds: ``check_run.read_record`` refuses that record, so the read is ``no record``, never an
    ``OverflowError``."""
    folder = private_fixtures.root() / pr.REAL_FIXTURE
    output = (folder / "output.txt").read_text(encoding="utf-8")
    changed = json.dumps({**json.loads((folder / "record.json").read_bytes()), field: 10 ** 400}).encode()
    with pytest.raises(pr.Refused, match="^no record: a run that ran without its wall and CPU seconds$"):
        pr.read_probe(output, "", changed)


def test_read_probe_row11_a_declaration_open_at_a_run_that_ended_without_a_cap():
    w = ProbeLines()
    w.probe()
    w.decl_start("Diag.example.deep", 0)
    start = w.t
    w.gc("checking", "Diag.example.deep", 0)
    output = w.text(['File "./bet1402_check.v", line 2, characters 0-30:', "Error: Stack overflow."])
    read = pr.read_probe(output, "", record_bytes(time_cap=False, exit_status=1, wall=50.0))
    deep = read["declarations"][0]
    assert (deep["censored"], deep["ended_by"]) == (False, "no verdict: input: Stack overflow.")
    assert deep["wall_s"] == 30.0
    assert deep["timing_basis"] == "through last captured event"
    assert read["stopped_in"]["ended_by"] == deep["ended_by"]


def test_read_probe_refuses_a_line_order_it_does_not_describe():
    w = _finished()
    w.lines.insert(3, w.lines[2])  # the same seq twice
    with pytest.raises(pr.Refused, match="^probe line 4: seq 2 after 2$"):
        pr.read_probe(w.text([SUCCESS]), "", record_bytes(time_cap=False, exit_status=0, wall=10.0))


def test_read_samples_refuses_a_line_of_another_form():
    with pytest.raises(pr.Refused, match="^samples line 1 does not read"):
        pr.read_samples('{"at": "x"}\n')


# --- profile.md -------------------------------------------------------------------------------------------------------


def test_profile_md_renders_the_runs_and_marks_censored_and_hypothesis():
    w, _start = _capped()
    capped = pr.read_probe(w.text(), "", record_bytes(time_cap=True, wall=19780.0))
    text = pr.profile_md([capped])
    lines = text.splitlines()
    assert lines[0] == "# Profile of the probe runs (plan.md v20, T4, R1)"
    row = lines[4]
    assert row.startswith(f"| {OBJECT} | 1 | {capped['run_dir']} | bet2428-bench-check-0123456789ab | no verdict: time (time cap) |")
    assert "| Diag.example.slow (censored) |" in row and "(through last captured event)" in row
    assert "Diag.example.slow, 60.000 s, censored, through last captured event |" in row
    assert "| CbnWSteps 1 |" in row and "Corelib.Strings.PrimString.make (reducer-prim-no-denotation) 9" in row
    assert lines[-1].startswith("The conversion in progress at the last gc line (probe line 7): stage machine, 12.500 s, "
                                "machine steps 999, heads")
    assert lines[-1].endswith("(censored).")
    w2 = ProbeLines()
    w2.probe()
    w2.decl_start("Diag.example.nocount", 0)
    unmeasured = pr.read_probe(w2.text(), "", record_bytes(time_cap=True, wall=60.0))
    assert "hypothesis: no counters measured" in pr.profile_md([unmeasured]).splitlines()[4]


@pytest.mark.parametrize("loader_delay", [0.0, 250.0])
@pytest.mark.parametrize("wall", [1000.0, 19780.0])
def test_open_timing_uses_the_last_gc_observation_not_loader_or_cap(loader_delay, wall):
    w = ProbeLines(T0 + loader_delay)
    w.probe()
    w.decl_start("Diag.example.open", 0)
    w.gc("checking", "Diag.example.open", 0)
    read = pr.read_probe(w.text(), "", record_bytes(time_cap=True, wall=wall))
    d = read["declarations"][0]
    assert (d["wall_s"], d["timing_basis"], d["timing_line"], d["timing_t"]) == (
        30.0, "through last captured event", 3, T0 + loader_delay + 31.0)
    assert read["slowest"]["share"] == round(30.0 / wall, 6)
    assert read["stopped_in"]["timing_basis"] == "through last captured event"
    assert "(at least)" not in pr.profile_md([read])


def test_open_timing_uses_gc_elapsed_counter_at_its_own_capture():
    w = ProbeLines()
    w.probe()
    w.decl_start("Diag.example.open", 0)
    w.gc("checking", "Diag.example.open", 0)
    gc = json.loads(w.lines[-1][len(pr.PREFIX):])
    gc["decl_s"] = 12.0
    w.lines[-1] = pr.PREFIX + ProbeLines.value(gc)
    read = pr.read_probe(w.text(), "", record_bytes())
    assert read["declarations"][0]["wall_s"] == 12.0


def test_open_timing_uses_a_later_probe_event_without_extending_gc_counters():
    w = ProbeLines()
    w.probe()
    w.decl_start("Diag.example.open", 0)
    w.gc("checking", "Diag.example.open", 0)
    w.convert("Diag.example.open", 0)
    read = pr.read_probe(w.text(), "", record_bytes())
    d = read["declarations"][0]
    assert (d["wall_s"], d["timing_line"], d["timing_t"], d["last_gc"]["line"]) == (
        31.0, 4, T0 + 32.0, 3)


@pytest.mark.parametrize("capped", [True, False], ids=["cap", "error"])
def test_open_declaration_without_observation_has_unknown_timing_not_zero(capped):
    w = ProbeLines()
    w.probe()
    w.decl_start("Diag.example.unobserved", 0)
    read = pr.read_probe(w.text(), "", record_bytes(time_cap=capped, exit_status=None if capped else 1))
    d = read["declarations"][0]
    assert (d["wall_s"], d["timing_basis"], d["timing_line"], d["timing_t"]) == (
        None, "no usable timing observation", None, None)
    assert read["slowest"] is None
    assert read["stopped_in"]["timing_basis"] == "no usable timing observation"
    assert "no usable timing observation" in pr.profile_md([read])


def test_complete_declaration_keeps_its_decl_end_measurement_and_basis():
    read = pr.read_probe(_finished().text([SUCCESS]), "", record_bytes(time_cap=False, exit_status=0, wall=10.0))
    assert [(d["wall_s"], d["cpu_s"], d["timing_basis"]) for d in read["declarations"]] == [
        (0.25, 0.25, "decl-end"), (4.0, 4.0, "decl-end"), (1.5, 1.5, "decl-end")]


POD = "bet2428-bench-check-0123456789ab-x7k2p"
SAMPLE_PROFILE_ROWS = ("one arm, samples 1, 2 and 3", "two arms, samples 1 and 2 of each", "format 2 reads as sample 1",
                       "format 2 of a sampled run id", "format 3 whose sample is not its run id's")


def _capped_read(record: bytes) -> dict:
    return pr.read_probe(_capped()[0].text(), "", record)


@pytest.mark.parametrize("row", SAMPLE_PROFILE_ROWS)
def test_sample_profile_rows(row):
    """plan.md v23, the writer/consumer row of ``probe_read._record``, ``read_probe`` and ``profile_md``: each read
    names its sample, run id, run directory and output location; ``profile_md`` gives each sample its own row and its
    own titled section, never one for two; a historical record reads as sample 1, and a record whose sample is not its
    run id's is refused. The records are ``check_run.record_doc``'s (``record_bytes``), format 2 its exact schema
    (``historical``)."""
    base = check_run.run_id(HEAD, OBJECT, "object", None, "none", 19780, sample=1)
    location = "gs://theorem-build-io/results/BET-2428/bench/run-dirs/{}/" + POD + "/output.txt"
    if row in ("one arm, samples 1, 2 and 3", "two arms, samples 1 and 2 of each"):
        other = check_run.run_id("2" * 40, OBJECT, "object", None, "none", 19780, sample=1)
        arms = ([(HEAD, 1, base), (HEAD, 2, base + "-sample2"), (HEAD, 3, base + "-sample3")]
                if row.startswith("one arm") else
                [(HEAD, 1, base), ("2" * 40, 1, other), (HEAD, 2, base + "-sample2"), ("2" * 40, 2, other + "-sample2")])
        reads = [_capped_read(record_bytes(commit=commit, sample=sample)) for commit, sample, _rid in arms]
        assert [(r["sample"], r["run_id"], r["build_commit"]) for r in reads] == [(s, rid, c) for c, s, rid in arms]
        assert [r["output_location"] for r in reads] == [location.format(rid) for _c, _s, rid in arms]
        lines = pr.profile_md(reads).splitlines()
        assert [line.split(" | ")[:3] for line in lines[4:4 + len(arms)]] == [
            [f"| {OBJECT}", str(s), f"results/BET-2428/bench/run-dirs/{rid}/{POD}/"] for _c, s, rid in arms]
        assert lines[4 + len(arms)] == ""
        assert [line for line in lines if line.startswith("## ")] == [f"## {OBJECT}: {rid}, sample {s}" for _c, s, rid in arms]
    elif row == "format 2 reads as sample 1":
        read = _capped_read(historical(record_bytes(), 2))
        assert (read["sample"], read["run_id"], read["output_location"]) == (1, base, location.format(base))
        assert pr.profile_md([read]).splitlines()[4].split(" | ")[1] == "1"
    elif row == "format 2 of a sampled run id":
        with pytest.raises(pr.Refused, match=f"^no record: sample 1 disagrees with run id '{base}-sample2', whose sample is 2$"):
            _capped_read(historical(record_bytes(sample=2), 2))
    else:
        doc = json.loads(record_bytes(sample=2))
        with pytest.raises(pr.Refused, match=f"^no record: sample 3 disagrees with run id '{base}-sample2', whose sample is 2$"):
            _capped_read(json.dumps({**doc, "sample": 3}).encode())


# --- the real run ----------------------------------------------------------------------------------------------------


def test_read_probe_on_the_first_real_probe_run():
    """T2's first real probe run (plan 6.2; ``probe/first-run/SOURCE.md`` of the private fixture store names its run
    directory): ``record.json`` and ``samples.jsonl`` whole, ``output.txt`` cut to its first 51 and last 50 probe lines
    and every other line. Every probe line the real writer printed reads; the figures are checked against the raw
    lines, read here by a plain scan, and against the record."""
    folder = private_fixtures.root() / pr.REAL_FIXTURE
    if not folder.is_dir():
        pytest.fail(f"the first real probe run is not in the private fixture store: add {pr.REAL_FIXTURE} "
                    "(output.txt, samples.jsonl, record.json and SOURCE.md naming its run directory) in a new store version "
                    "(bench/README.md, 'The private fixture store')")
    output = (folder / "output.txt").read_text(encoding="utf-8")
    record = (folder / "record.json").read_bytes()
    read = pr.read_probe(output, (folder / "samples.jsonl").read_text(encoding="utf-8"), record)
    events = [json.loads(line[len(pr.PREFIX):]) for line in output.splitlines() if line.startswith(pr.PREFIX)]
    ends = [event for event in events if event["ev"] == "decl-end"]
    assert (len(events), len(read["declarations"]), len(ends)) == (101, 46, 46)
    assert [(d["name"], d["pos"], d["wall_s"], d["result"]) for d in read["declarations"]] == [
        (e["name"], e["pos"], e["wall_s"], e["result"]) for e in ends]
    slowest = max(ends, key=lambda e: e["wall_s"])
    doc = json.loads(record)
    assert (doc["wall_seconds"], doc["exit_status"], doc["probe"], doc["build_commit"]) == (
        31.237, 0, True, "5b1a7a05a01bcda888ec76ccb9f6c4bc15d985ca")
    assert read["slowest"] == {"name": slowest["name"], "pos": slowest["pos"], "wall_s": slowest["wall_s"], "censored": False,
                               "share": round(slowest["wall_s"] / 31.237, 6)}
    assert (read["ended"]["verdict"], read["ended"]["row"], read["stopped_in"], read["open_phases"]) == ("accepted", 4, None, [])
    assert read["lost_lines"] == 6_414  # the cut: seq 51 to 6,464
    assert [(p["phase"], p["wall_s"]) for p in read["phases"]] == [
        ("quoting", 2.698574), ("translation", 0.430598), ("checking", 19.398942), ("glue-checking", 19.82981)]
    assert read["samples"] == {"count": 2, "gaps": 0, "memory_current_max": 2574520320, "vm_hwm_kb_max": 2567708,
                               "vm_stk_kb_max": 1668}
    assert read["run_dir"] == f"results/BET-2428/bench/run-dirs/{doc['run_id']}/{doc['pod']}/"
    # A record of format 1 (before the sample index) holds no sample and reads as sample 1, its run directory the one
    # it was written to.
    assert (doc["format"], "sample" in doc, read["sample"], check_run.read_run_id(doc["run_id"]).sample) == (1, False, 1, 1)


def _first_line(lines, ev):
    """The number of the first probe line of the event ``ev`` in ``lines``."""
    return next(number for number, line in enumerate(lines, 1)
                if line.startswith(pr.PREFIX) and json.loads(line[len(pr.PREFIX):])["ev"] == ev)


@pytest.mark.parametrize(("ev", "field", "value"), [("probe", "t", 10 ** 400), ("decl-start", "cpu", -10 ** 400),
                                                    ("decl-end", "wall_s", 10 ** 400)],
                         ids=["header-time", "declaration-cpu-clock", "format-2-duration"])
def test_read_probe_refuses_a_number_beyond_the_float_range(ev, field, value):
    """``read_probe`` refuses a JSON integer that no float holds, as ``read_native_capture`` does, in a time, a CPU
    clock or a format-2 duration: the refusal names its probe line, and no ``OverflowError`` escapes. The input is T2's
    first real probe run (format 2) and its record; the first line of the event ``ev`` changes in memory."""
    folder = private_fixtures.root() / pr.REAL_FIXTURE
    output, record = (folder / "output.txt").read_text(encoding="utf-8"), (folder / "record.json").read_bytes()
    pr.read_probe(output, "", record)  # the unchanged run reads
    lines = output.split("\n")
    number = _first_line(lines, ev)
    _line(number, _put(field, value=value))(lines)
    with pytest.raises(pr.Refused,
                       match=f"^probe line {number} does not parse: seconds is outside the finite numeric range$"):
        pr.read_probe("\n".join(lines), "", record)


def test_read_samples_refuses_seconds_beyond_the_float_range():
    """A sample's ``seconds`` that no float holds is refused with its line, not raised. The input is T2's real samples,
    their first line changed in memory."""
    lines = (private_fixtures.root() / pr.REAL_FIXTURE / "samples.jsonl").read_text(encoding="utf-8").split("\n")
    lines[0] = json.dumps({**json.loads(lines[0]), "seconds": 10 ** 400})
    with pytest.raises(pr.Refused, match="^samples line 1 does not read: seconds is outside the finite numeric range$"):
        pr.read_samples("\n".join(lines))


def _first_run_share(wall_s, run_wall):
    """T2's first real probe run and its record, changed in memory: the first ``decl-end`` line's ``wall_s`` and the
    record's ``wall_seconds``. Gives the output, the record, that line's number and its declaration's name and
    position."""
    folder = private_fixtures.root() / pr.REAL_FIXTURE
    lines = (folder / "output.txt").read_text(encoding="utf-8").split("\n")
    number = _first_line(lines, "decl-end")
    _line(number, _put("wall_s", value=wall_s))(lines)
    end = json.loads(lines[number - 1][len(pr.PREFIX):])
    record = json.loads((folder / "record.json").read_bytes())
    return ("\n".join(lines), json.dumps({**record, "wall_seconds": run_wall}).encode(), number,
            f"{end['name']} at {end['pos']}")


@pytest.mark.parametrize("wall_s", [1e308, 10 ** 308], ids=["float", "integer"])
def test_read_probe_refuses_a_share_beyond_the_float_range(wall_s):
    """The slowest declaration's share of the run's wall takes ``_num``'s rule: a finite wall over a finite run wall
    whose quotient no float holds is refused, naming the declaration's timing line, never read as ``inf``."""
    output, record, number, decl = _first_run_share(wall_s, 1e-308)
    with pytest.raises(pr.Refused, match="^" + re.escape(
            f"probe line {number}: the share of {decl} in the run's wall 1e-308: inf is not a number") + "$"):
        pr.read_probe(output, "", record)


def test_profile_md_refuses_a_share_with_no_finite_percentage():
    """``profile_md`` writes the share as a percentage, which takes ``_num``'s rule too: the read keeps a finite share
    above 1, and a percentage of it that no float holds is refused, naming the run and the declaration, never written
    as ``inf%``."""
    output, record, _, decl = _first_run_share(1e308, 1.0)
    read = pr.read_probe(output, "", record)
    assert read["slowest"]["share"] == 1e308
    with pytest.raises(pr.Refused, match="^" + re.escape(
            f"{read['run_id']}, {decl}: the share 1e+308 as a percentage: inf is not a number") + "$"):
        pr.profile_md([read])


# --- format 3: the real schedule captures (plan.md v27, "Probe changes and reader/writer contract") -------------------

SCHEDULE = "probe/schedule-v3/"
#: Historical writer identity: line 5 of source-sha256.txt in rows-request23, rows-request25, gc-request25 and
#: gc-request26 of the locked private store records this digest for safechecker-plugin/src/bet2428_probe.ml.
#: It identifies the writer that produced these captures, not the current working-tree writer.
CAPTURE_WRITER_SHA256 = "8db4672e18363b8257fdd220e5149ab9f21cc3e7adbdd69fee540b6684d8f6c1"
ROW_REQUESTS = ("rows-request23", "rows-request25")
SIDES = ("Conv", "Cumul")
SCHEDULE_STAGES = ("syntactic", "short-machine", "oracle", "full-machine")
DIRECT, NESTED = "schedule-direct-site", "schedule-original-site"
_SYN = ("syntactic", "different", None)
_SHORT_OUT = ("short-machine", "CbnFail", "CbnWSteps")
_SHORT_NO = ("short-machine", "CbnNoRule", None)
#: S1 to S7 (``test-suite/eta_cbn_schedule.v``, run by ``bench/schedule_probe/schedule_probe.ml``): the deciding stage,
#: the result, the final fuel flag, the ordered attempts as (stage, answer, why), and the outcome that the harness
#: prints from the saved diagnostic, apart from the probe.
S_ROWS = {
    "S1": ("syntactic", "ok", False, (("syntactic", "equal", None),), "Checked"),
    "S2": ("short-machine", "ok", False, (_SYN, ("short-machine", "CbnYes", None)), "Checked"),
    "S3": ("oracle", "ok", False, (_SYN, _SHORT_OUT, ("oracle", "accepted", None)), "Checked"),
    "S4": ("full-machine", "ok", False,
           (_SYN, _SHORT_OUT, ("oracle", "error", None), ("full-machine", "CbnYes", None)), "Checked"),
    "S5": ("full-machine", "refused", False,
           (_SYN, _SHORT_NO, ("oracle", "error", None), ("full-machine", "CbnNoRule", None)), "NotCumulSmaller"),
    "S6-direct": ("full-machine", "ok", False,
                  (_SYN, _SHORT_OUT, ("oracle", "fuel", DIRECT), ("full-machine", "CbnYes", None)), "Checked"),
    "S6-nested": ("full-machine", "ok", False,
                  (_SYN, _SHORT_OUT, ("oracle", "fuel", NESTED), ("full-machine", "CbnYes", None)), "Checked"),
    "S7-direct": ("full-machine", "refused", True,
                  (_SYN, _SHORT_NO, ("oracle", "fuel", DIRECT), ("full-machine", "CbnNoRule", None)),
                  f"NotEnoughFuel:{DIRECT}"),
    "S7-nested": ("full-machine", "refused", True,
                  (_SYN, _SHORT_NO, ("oracle", "fuel", NESTED), ("full-machine", "CbnNoRule", None)),
                  f"NotEnoughFuel:{NESTED}"),
}
#: The starting budgets that the captures observed for the two machine passes. The reader holds no budget value: these
#: are facts of the captures, checked here.
OBSERVED_BUDGETS = {"short-machine": 1_000_000, "full-machine": 4_000_000_000}
OBSERVED_STEPS = {
    "S1": (), "S2": (9,), "S3": (1_000_000,), "S4": (1_000_000, 2_621_556), "S5": (9, 9),
    "S6-direct": (1_000_000, 2_621_556), "S6-nested": (1_000_000, 2_621_556),
    "S7-direct": (9, 9), "S7-nested": (9, 9),
}
_ROW_FILES = (".exit", ".stdout", ".stderr", ".off.exit", ".off.stdout", ".off.stderr")


class GcMode(NamedTuple):
    request: str  # the capture folder whose captures of the mode are accepted
    stage: str  # the attempt open at its gc line
    cap: str  # the capped run's timeout in seconds, as commands.txt gives it
    completed: int  # the observed steps of the completed machine attempts at the gc line
    live: int | None  # the observed steps of the open attempt; None: the open attempt is no machine


#: PROBE.md, "GC capture". Request 25's gc-oracle captures are a counterexample (``test_schedule_fixture_inventory``).
GC_MODES = {"gc-short": GcMode("gc-request25", "short-machine", "31.6", 0, 24_225),
            "gc-oracle": GcMode("gc-request26", "oracle", "36", 1_000_000, None),
            "gc-full": GcMode("gc-request25", "full-machine", "33", 1_000_000, 176_550)}


class Unusable(ValueError):
    """A capture file that is absent, empty, unreadable or not of its capture's shape; the message names it."""


class Capture(NamedTuple):
    stdout: str
    stderr: str
    events: list


def schedule_captures() -> Path:
    """The private fixture store's folder of the real format-3 captures, ``probe/schedule-v3/``. A store without it
    fails the calling test, which names the folder."""
    folder = private_fixtures.root() / SCHEDULE
    if not folder.is_dir():
        pytest.fail(f"the real format-3 captures are not in the private fixture store: add {SCHEDULE} in a new store "
                    "version (bench/README.md, 'The private fixture store')")
    return folder


def _bytes(path: Path, *, empty: bool = False) -> bytes:
    try:
        data = path.read_bytes()
    except FileNotFoundError:
        raise Unusable(f"{path.name}: absent") from None
    except OSError as error:
        raise Unusable(f"{path.name}: unreadable: {error.strerror or error}") from None
    if not data and not empty:
        raise Unusable(f"{path.name}: empty")
    return data


def _file(path: Path, *, empty: bool = False) -> str:
    data = _bytes(path, empty=empty)
    try:
        return data.decode("utf-8")
    except UnicodeDecodeError:
        raise Unusable(f"{path.name}: unreadable: not UTF-8") from None


def _exit(path: Path) -> int:
    text = _file(path)
    if not re.fullmatch(r"[0-9]+\n", text):
        raise Unusable(f"{path.name}: {text!r} is not an exit status")
    return int(text)


def _events(path: Path) -> tuple[str, list]:
    """A capture's standard error and its events, read by a plain scan, apart from ``probe_read``: probe lines only,
    each one JSON object, the last one ended, the first format 3's header, ``seq`` 0, 1, 2 and so on."""
    text = _file(path)
    if not text.endswith("\n"):
        raise Unusable(f"{path.name}: its last line is not ended")
    events = []
    for number, line in enumerate(text[:-1].split("\n"), 1):
        if not line.startswith(pr.PREFIX):
            raise Unusable(f"{path.name} line {number} is not a probe line")
        try:
            event = json.loads(line[len(pr.PREFIX):])
        except ValueError:
            raise Unusable(f"{path.name} line {number} is not JSON") from None
        if not isinstance(event, dict):
            raise Unusable(f"{path.name} line {number} is not an object")
        events.append(event)
    if (events[0].get("ev"), events[0].get("seq"), events[0].get("format")) != ("probe", 0, 3):
        raise Unusable(f"{path.name}: its first line is not the format-3 header at seq 0")
    if [event.get("seq") for event in events] != list(range(len(events))):
        raise Unusable(f"{path.name}: its seq is not 0, 1, 2 and so on")
    return text, events


def _hashes(folder: Path) -> set:
    """The names that ``raw-sha256.txt`` lists (H1 wrote its /scratch paths), each file here of that sha256."""
    names = set()
    for line in _file(folder / "raw-sha256.txt").splitlines():
        match = re.fullmatch(r"([0-9a-f]{64})  /scratch/\S*/([^/\s]+)", line)
        if match is None:
            raise Unusable(f"raw-sha256.txt: {line!r} is not '<sha256>  <path>'")
        digest = hashlib.sha256(_bytes(folder / match.group(2), empty=True)).hexdigest()
        if digest != match.group(1):
            raise Unusable(f"{match.group(2)}: sha256 {digest}, not raw-sha256.txt's {match.group(1)}")
        names.add(match.group(2))
    return names


def _writer_pin(folder: Path) -> None:
    """Check the capture's archived writer identity and workbench provenance, not current source bytes."""
    pins = {}
    for line in _file(folder / "source-sha256.txt").splitlines():
        digest, _, path = line.partition("  ")
        pins[path.rsplit("/", 1)[-1]] = digest
    writer = pins.get("bet2428_probe.ml")
    if writer != CAPTURE_WRITER_SHA256:
        raise Unusable(f"{folder.name}/source-sha256.txt gives bet2428_probe.ml {writer}, not the captured writer "
                       f"{CAPTURE_WRITER_SHA256}")
    request = int(folder.name[-2:])
    provenance = json.loads(_file(folder.parent / "provenance" / f"capture-{request}-exit.json"))
    if (provenance["n"], provenance["exit"]) != (request, 0):
        raise Unusable(f"{folder.name}: its workbench request did not exit 0")
    if provenance["tarball_sha256"] not in _file(folder.parent / "SOURCES.md"):
        raise Unusable(f"{folder.name}: SOURCES.md does not identify its request input hash")
    for name in ("Makefile", "schedule_probe.ml"):
        if pins[name] not in provenance["cmd"]:
            raise Unusable(f"{folder.name}: workbench command does not identify the captured {name} hash")


def _row(folder: Path, row: str, side: str) -> Capture:
    """One S-row capture (``make -C bench/schedule_probe capture``): exit 0, the harness's outcome line, the same exit
    and stdout and an empty stderr with the probe off, and standard error of one declaration with one conversion."""
    stem = f"{row}-{side}"
    status, stdout = _exit(folder / f"{stem}.exit"), _file(folder / f"{stem}.stdout")
    if status != 0:
        raise Unusable(f"{stem}.exit is {status}, not 0")
    if not re.fullmatch(rf"{re.escape(row)} {side} \S+\n", stdout):
        raise Unusable(f"{stem}.stdout: {stdout!r} is not '{row} {side} <outcome>'")
    off = (_exit(folder / f"{stem}.off.exit"), _file(folder / f"{stem}.off.stdout"),
           _file(folder / f"{stem}.off.stderr", empty=True))
    if off != (status, stdout, ""):
        raise Unusable(f"{stem}: the run with the probe off differs: {off!r}")
    stderr, events = _events(folder / f"{stem}.stderr")
    shape = ["probe", "phase", "decl-start", "convert", "decl-end", "phase"]
    if [event.get("ev") for event in events] != shape:
        raise Unusable(f"{stem}.stderr: its events are not {shape}")
    return Capture(stdout, stderr, events)


def _gc(folder: Path, mode: str, side: str, variant: str) -> Capture:
    """One GC capture (``make -C bench/schedule_probe capture-gc``): ``end`` exits 0 and prints the mode's line, then
    ``<mode> <side> Checked``; ``cap`` exits 124 and prints the mode's line only. Standard error holds one gc line,
    taken while the mode's attempt is open, then the conversion, declaration end and phase end (``end``) or nothing
    more (``cap``)."""
    stem = f"{mode}-{side}.{variant}"
    status, stdout = _exit(folder / f"{stem}.exit"), _file(folder / f"{stem}.stdout")
    expected = 0 if variant == "end" else 124
    if status != expected:
        raise Unusable(f"{stem}.exit is {status}, not {expected}")
    lines = stdout.split("\n")
    if not lines[0].startswith(f"{mode} {side}: GC-only, ") or lines[1:] != (
            [f"{mode} {side} Checked", ""] if variant == "end" else [""]):
        raise Unusable(f"{stem}.stdout: {stdout!r} is not the mode's line" + (" and its verdict" if variant == "end" else ""))
    stderr, events = _events(folder / f"{stem}.stderr")
    target = GC_MODES[mode].stage
    stages = [event.get("conv_stage") for event in events if event.get("ev") == "gc"]
    if not stages:
        raise Unusable(f"{stem}.stderr: no gc line")
    if stages != [target]:
        raise Unusable(f"{stem}.stderr: gc lines in {stages}, not one in {target}")
    shape = ["probe", "phase", "decl-start", "gc"] + (["convert", "decl-end", "phase"] if variant == "end" else [])
    if [event.get("ev") for event in events] != shape:
        raise Unusable(f"{stem}.stderr: its events are not {shape}")
    return Capture(stdout, stderr, events)


def _row_commands() -> list:
    """An S-row capture's ``commands.txt``: the tiny SafeCheck, then each row and side with the probe on and off."""
    off = "env -u BET2428_PROBE -u BET2428_PROBE_ALL "
    return ["env -u BET2428_PROBE_ALL rocq compile -native-compiler no tiny.v"] + [
        f"{prefix}./schedule_probe.exe {row} {side}" for row in S_ROWS for side in SIDES for prefix in ("", off)]


def _gc_commands(modes) -> list:
    """A GC capture's ``commands.txt``: each mode and side to its end (120 s at most), then capped."""
    return [f"timeout --foreground --kill-after=5 {seconds} ./schedule_probe.exe {mode} {side}"
            for mode in modes for side in SIDES for seconds in ("120", GC_MODES[mode].cap)]


def test_schedule_fixture_inventory():
    """plan.md v27, ``test_schedule_fixture_inventory``: the historical runs' header is format 2, and each real format-3
    capture of the private store is listed with its source, exit and framing: the 18 S-row variants of requests 23 and
    25 with their probe-off twins and the tiny SafeCheck, and the 12 accepted GC captures (requests 25 and 26), each
    with its one gc line inside the target attempt. Request 25's gc-oracle captures are refused: the capped ones hold
    no gc line and the complete ones first report the full machine. Each file has H1's sha256 (``raw-sha256.txt``).
    Each capture identifies its historical writer (``source-sha256.txt``), independent of later source changes, and
    retains its request input hash and command provenance. The events are read by a plain scan here."""
    first_run = (private_fixtures.root() / pr.REAL_FIXTURE / "output.txt").read_text(encoding="utf-8")
    header = next(line for line in first_run.splitlines() if line.startswith(pr.PREFIX))
    assert json.loads(header[len(pr.PREFIX):])["format"] == 2
    folder = schedule_captures()
    for request in ROW_REQUESTS:
        rows = folder / request
        listed = _hashes(rows)
        _writer_pin(rows)
        assert _file(rows / "commands.txt").splitlines() == _row_commands()
        for row, (stage, result, fuel, attempts, outcome) in S_ROWS.items():
            for side in SIDES:
                capture = _row(rows, row, side)
                assert {f"{row}-{side}{part}" for part in _ROW_FILES} <= listed
                convert = capture.events[3]
                assert capture.stdout == f"{row} {side} {outcome}\n"
                assert (convert["stage"], convert["result"], convert["fuel"]) == (stage, result, fuel)
                assert [(a["stage"], a["answer"], a["why"]) for a in convert["attempts"]] == list(attempts)
        assert {"tiny.v", "tiny.exit", "tiny.stdout", "tiny.stderr", "commands.txt", "source-sha256.txt"} <= listed
        assert _exit(rows / "tiny.exit") == 0
        assert _file(rows / "tiny.stdout").startswith("Environment is well-formed and ")
        _text, tiny = _events(rows / "tiny.stderr")
        assert [(e["phase"], e["edge"]) for e in tiny if e["ev"] == "phase"] == [
            ("quoting", "start"), ("quoting", "end"), ("glue-checking", "start"), ("translation", "start"),
            ("translation", "end"), ("checking", "start"), ("checking", "end"), ("glue-checking", "end")]
        starts = [e["name"] for e in tiny if e["ev"] == "decl-start"]
        assert starts and starts == [e["name"] for e in tiny if e["ev"] == "decl-end"]
        assert [e for e in tiny if e["ev"] in ("convert", "gc")] == []  # no BET2428_PROBE_ALL, and each conversion < 1 s
    for request, modes in (("gc-request25", ("gc-short", "gc-oracle", "gc-full")), ("gc-request26", ("gc-oracle",))):
        listed = _hashes(folder / request)
        _writer_pin(folder / request)
        assert _file(folder / request / "commands.txt").splitlines() == _gc_commands(modes)
        assert {f"{mode}-{side}.{variant}.{part}" for mode in modes for side in SIDES for variant in ("end", "cap")
                for part in ("exit", "stdout", "stderr")} <= listed
    for mode, spec in GC_MODES.items():
        for side in SIDES:
            for variant in ("end", "cap"):
                (gc,) = [e for e in _gc(folder / spec.request, mode, side, variant).events if e["ev"] == "gc"]
                active = gc["active_attempt"]
                completed = sum(a["steps"] for a in gc["attempts"] if a["stage"] in OBSERVED_BUDGETS)
                live = active["steps"] if active["stage"] in OBSERVED_BUDGETS else None
                assert (completed, live) == (spec.completed, spec.live)
    for side in SIDES:
        with pytest.raises(Unusable, match="^" + re.escape(f"gc-oracle-{side}.cap.stderr: no gc line") + "$"):
            _gc(folder / "gc-request25", "gc-oracle", side, "cap")
        with pytest.raises(Unusable, match="^" + re.escape(
                f"gc-oracle-{side}.end.stderr: gc lines in ['full-machine'], not one in oracle") + "$"):
            _gc(folder / "gc-request25", "gc-oracle", side, "end")


UNUSABLE = {
    "absent": ("S3-Conv.stderr", lambda path: path.unlink(), "S3-Conv.stderr: absent"),
    "empty": ("S3-Conv.stdout", lambda path: path.write_bytes(b""), "S3-Conv.stdout: empty"),
    "unreadable": ("S3-Conv.exit", lambda path: (path.unlink(), path.mkdir()), "S3-Conv.exit: unreadable"),
    "not UTF-8": ("S3-Conv.stderr", lambda path: path.write_bytes(path.read_bytes() + b"\xff\n"),
                  "S3-Conv.stderr: unreadable: not UTF-8"),
    "a line that is no probe line": ("S3-Conv.stderr", lambda path: path.write_bytes(path.read_bytes() + b"Error: x\n"),
                                     "S3-Conv.stderr line 7 is not a probe line"),
    "a format-2 header": ("S3-Conv.stderr",
                          lambda path: path.write_bytes(path.read_bytes().replace(b'"format":3', b'"format":2', 1)),
                          "S3-Conv.stderr: its first line is not the format-3 header at seq 0"),
    "another exit": ("S3-Conv.exit", lambda path: path.write_bytes(b"1\n"), "S3-Conv.exit is 1, not 0"),
    "a probe-off run that differs": ("S3-Conv.off.stdout", lambda path: path.write_bytes(b"S3 Conv NotCumulSmaller\n"),
                                     "S3-Conv: the run with the probe off differs"),
}


@pytest.mark.parametrize("case", list(UNUSABLE))
def test_schedule_fixture_inventory_refuses_unusable_captures(tmp_path, case):
    """A capture file that is absent, empty, unreadable or of another shape is refused by name, never read as a
    capture. Each case changes a copy, in a temporary folder, of a real S-row capture's files."""
    source = schedule_captures() / "rows-request25"
    for part in _ROW_FILES:
        (tmp_path / f"S3-Conv{part}").write_bytes((source / f"S3-Conv{part}").read_bytes())
    assert _row(tmp_path, "S3", "Conv").events[0]["format"] == 3  # the unchanged copy reads
    name, change, reason = UNUSABLE[case]
    change(tmp_path / name)
    with pytest.raises(Unusable, match="^" + re.escape(reason)):
        _row(tmp_path, "S3", "Conv")


@pytest.mark.parametrize("side", SIDES)
@pytest.mark.parametrize("row", list(S_ROWS))
@pytest.mark.parametrize("folder", ROW_REQUESTS)
def test_schedule_probe_table(folder, row, side):
    """plan.md v27, ``test_schedule_probe_table``, the S rows: ``read_native_capture`` over each real capture gives
    the row's decision and its attempts in order, both machine budgets as observed, the oracle's original direct or
    nested fuel site, the full machine's rescue of an ordinary or a fuel error, and the refusals the harness printed.
    The declaration's own counters (its decl-end line, written apart from the convert line) hold every attempt's
    seconds and both machine passes. A native capture has no record: the read has no run, verdict or censoring."""
    capture = _row(schedule_captures() / folder, row, side)
    read = pr.read_native_capture(capture.stderr)
    stage, result, fuel, attempts, outcome = S_ROWS[row]
    assert set(read) == {"format", "declarations", "phases", "open_phases", "gc_lines", "lost_lines"}
    assert (read["format"], read["open_phases"], read["gc_lines"], read["lost_lines"]) == (3, [], 0, 0)
    (decl,) = read["declarations"]
    (conversion,) = decl["conversions"]
    assert (decl["end_line"], decl["result"], conversion["line"]) == (5, "ok", 4)
    assert "censored" not in decl and "ended_by" not in decl
    assert (conversion["stage"], conversion["result"], conversion["fuel"]) == (stage, result, fuel)
    assert [(a["stage"], a["answer"], a["why"]) for a in conversion["attempts"]] == list(attempts)
    assert [a["budget"] for a in conversion["attempts"]] == [OBSERVED_BUDGETS.get(a[0]) for a in attempts]
    machine = [a for a in conversion["attempts"] if a["stage"] in OBSERVED_BUDGETS]
    assert tuple(a["steps"] for a in machine) == OBSERVED_STEPS[row]
    for attempt in machine:
        if attempt["why"] == "CbnWSteps":
            assert attempt["steps"] == attempt["budget"]
        else:
            assert isinstance(attempt["steps"], int) and 0 <= attempt["steps"] < attempt["budget"]
    # Every attempt's seconds and both machine passes, in the declaration's own counters.
    seconds = {a["stage"]: a["seconds"] for a in conversion["attempts"]}
    counters = decl["conv"]
    assert counters["decided"][stage] == {"n": 1, "s": conversion["s"]}
    assert counters["stage_s"] == {name: seconds.get(name, 0.0) for name in SCHEDULE_STAGES}
    assert conversion["s"] == pytest.approx(math.fsum(seconds.values()), rel=0, abs=5e-7 * (len(seconds) + 1) + 1e-9)
    assert (conversion["syntactic_s"], conversion["oracle_s"]) == (seconds["syntactic"], seconds.get("oracle"))
    if machine:
        assert conversion["machine_s"] == pytest.approx(math.fsum(a["seconds"] for a in machine),
                                                        rel=0, abs=5e-7 * (len(machine) + 1) + 1e-9)
    else:
        assert conversion["machine_s"] is None
    assert (counters["machine"]["runs"], counters["machine"]["steps_sum"]) == (len(machine), sum(a["steps"] for a in machine))
    assert counters["machine"]["answers"] == {
        answer: sum(a["answer"] == answer for a in machine) for answer in ("CbnYes", "CbnNoRule", "CbnFail")}
    assert counters["machine"]["why"] == dict(Counter(a["why"] for a in machine if a["why"]))
    # Rescues and refusals: the harness prints its outcome from the saved diagnostic.
    assert capture.stdout == f"{row} {side} {outcome}\n"
    oracle = next((a for a in conversion["attempts"] if a["stage"] == "oracle"), None)
    heads = [conversion[key] is not None for key in ("lhs_head", "rhs_head", "lhs_whnf_head", "rhs_whnf_head")]
    if result == "ok":
        assert heads == [False] * 4
    elif fuel:
        assert heads == [True, True, False, False] and outcome == f"NotEnoughFuel:{oracle['why']}"
    else:
        assert heads == [True] * 4 and oracle["answer"] == "error"
    if result == "refused":
        assert conversion["lhs_head"] == conversion["rhs_head"] == {"kind": "tProd"}
        if not fuel:
            assert conversion["lhs_whnf_head"] == conversion["rhs_whnf_head"] == {"kind": "tProd"}


@pytest.mark.parametrize("variant", ["end", "cap"])
@pytest.mark.parametrize("side", SIDES)
@pytest.mark.parametrize("mode", list(GC_MODES))
def test_schedule_probe_table_gc(mode, side, variant):
    """plan.md v27, ``test_schedule_probe_table``, a gc line in an open short machine, oracle or full machine, complete
    or capped there: the open attempt has no answer or why, only its own seconds and steps; the completed attempts
    precede it in order; the machine steps count the completed ones once and the open one once, and the read keeps the
    writer's ``decl_steps`` without adding ``conv_steps`` to it. A capped run's open declaration takes the gc line's
    counters, and no conversion is made up for the open attempt."""
    spec = GC_MODES[mode]
    capture = _gc(schedule_captures() / spec.request, mode, side, variant)
    raw = capture.events[3]
    read = pr.read_native_capture(capture.stderr)
    (decl,) = read["declarations"]
    gc = decl["last_gc"]
    assert (read["format"], read["gc_lines"], gc["line"], gc["conv_stage"]) == (3, 1, 4, spec.stage)
    active = gc["active_attempt"]
    assert (active["stage"], active["answer"], active["why"], active["budget"], active["steps"]) == (
        spec.stage, None, None, OBSERVED_BUDGETS.get(spec.stage), spec.live)
    stages = SCHEDULE_STAGES
    assert [a["stage"] for a in gc["attempts"]] == list(stages[:stages.index(spec.stage)])
    assert sum(a["steps"] for a in gc["attempts"] if a["stage"] in OBSERVED_BUDGETS) == spec.completed
    assert (gc["conv_steps"], gc["decl_steps"], raw["decl_steps"]) == (spec.completed + (spec.live or 0),) * 3
    assert gc["decl_conv"]["machine"]["steps_sum"] == spec.completed
    assert gc["conv_stage_s"] == active["seconds"]
    assert gc["conv_s"] == pytest.approx(math.fsum([a["seconds"] for a in gc["attempts"]] + [active["seconds"]]),
                                         rel=0, abs=5e-7 * (len(gc["attempts"]) + 2) + 1e-9)
    if variant == "cap":
        assert (decl["end_line"], decl["conversions"], read["phases"], read["open_phases"]) == (None, [], [], ["checking"])
        assert (decl["conv"], decl["stuck"], decl["wall_s"], decl["timing_basis"]) == (
            gc["decl_conv"], gc["decl_stuck"], raw["decl_s"], "through last captured event")
    else:
        (conversion,) = decl["conversions"]
        done = len(gc["attempts"])
        assert (decl["end_line"], conversion["line"], read["open_phases"]) == (6, 5, [])
        assert conversion["attempts"][:done] == gc["attempts"]
        assert conversion["attempts"][done]["stage"] == spec.stage
        assert (conversion["stage"], conversion["result"]) == ("oracle" if mode == "gc-short" else "full-machine", "ok")


def _line(number: int, change):
    """An edit of probe line ``number`` of a capture's lines: ``change`` of its object, written back compactly."""
    def edit(lines):
        doc = json.loads(lines[number - 1][len(pr.PREFIX):])
        change(doc)
        lines[number - 1] = pr.PREFIX + json.dumps(doc, separators=(",", ":"))
    return edit


def _put(*path, value):
    def change(doc):
        for key in path[:-1]:
            doc = doc[key]
        doc[path[-1]] = value
    return change


def _drop(*path):
    def change(doc):
        for key in path[:-1]:
            doc = doc[key]
        del doc[path[-1]]
    return change


def _both(*changes):
    def change(doc):
        for each in changes:
            each(doc)
    return change


def _second_header(lines):
    header = json.loads(lines[0][len(pr.PREFIX):])
    lines.insert(-1, pr.PREFIX + json.dumps({**header, "seq": 6, "format": 2}, separators=(",", ":")))


def _historical_convert(doc):
    del doc["attempts"]
    doc.update(machine_answer="CbnYes", machine_why=None, steps=2_621_556)


def _historical_stages(doc):
    doc["conv"]["decided"] = {"syntactic": {"n": 0, "s": 0.0}, "machine": {"n": 1, "s": 4.870684},
                              "oracle": {"n": 0, "s": 0.0}}


def _swap_oracle_and_full(doc):
    doc["attempts"][2], doc["attempts"][3] = doc["attempts"][3], doc["attempts"][2]


def _continue_after_equal(doc):
    doc["attempts"].append({"stage": "short-machine", "budget": 1_000_000, "answer": "CbnYes", "why": None,
                            "seconds": 0.000001, "steps": 9})
    doc["stage"] = "short-machine"


def _stop_after_short_exhaustion(doc):
    del doc["attempts"][2]
    doc["stage"] = "short-machine"


def _no_conversion(doc):
    doc.update(conv_stage=None, conv_s=None, conv_stage_s=None, conv_steps=None, active_attempt=None,
               conv_lhs_head=None, conv_rhs_head=None)


def _times(start, later, *, cut=False):
    """An edit of an S-row capture: the ``t`` of its decl-start line (3) is ``start`` and that of its convert line (4)
    is ``later``. With ``cut``, the lines after the convert line are removed, so the declaration stays open."""
    def edit(lines):
        _line(3, _put("t", value=start))(lines)
        _line(4, _put("t", value=later))(lines)
        if cut:
            del lines[4:-1]
    return edit


_S1, _S3, _S4, _S5, _S6, _S7 = (f"rows-request25/{row}-Conv.stderr"
                                for row in ("S1", "S3", "S4", "S5", "S6-direct", "S7-direct"))
_FULL_CAP, _SHORT_CAP = "gc-request25/gc-full-Conv.cap.stderr", "gc-request25/gc-short-Conv.cap.stderr"
_P4, _P5 = "probe line 4 does not parse: ", "probe line 5 does not parse: "
#: Each case: a real capture, an edit of its lines, and the start of the refusal. The S4 capture's lines are 1 probe,
#: 2 phase start, 3 decl-start, 4 convert, 5 decl-end, 6 phase end; a capped GC capture's line 4 is its gc line.
MALFORMED = {
    "unsupported header": (_S4, _line(1, _put("format", value=7)),
                           "probe line 1 is not the probe line of format 2 or 3 or 4 or 5 or 6 at seq 0"),
    "a format-2 header over format-3 lines": (_S4, _line(1, _put("format", value=2)), _P4 + "a convert line has the keys"),
    "a format-2 convert line in a format-3 run": (_S4, _line(4, _historical_convert), _P4 + "a convert line has the keys"),
    "a format-2 aggregate in a format-3 run": (_S4, _line(5, _historical_stages),
                                               _P5 + "conv.decided has the keys ['machine', 'oracle', 'syntactic']"),
    "a second header, of format 2": (_S4, _second_header, "probe line 7 does not parse: format 2 in a run of format 3"),
    "missing attempts": (_S4, _line(4, _drop("attempts")), _P4 + "a convert line has the keys"),
    "empty attempts": (_S4, _line(4, _put("attempts", value=[])), _P4 + "attempts is empty"),
    "an attempt's missing field": (_S4, _line(4, _drop("attempts", 1, "budget")), _P4 + "attempt 2 has the keys"),
    "an attempt's extra field": (_S4, _line(4, _put("attempts", 1, "left", value=0)), _P4 + "attempt 2 has the keys"),
    "an extra field": (_S4, _line(4, _put("machine_answer", value="CbnYes")), _P4 + "a convert line has the keys"),
    "an unknown stage": (_S4, _line(4, _put("attempts", 1, "stage", value="machine")),
                         _P4 + "'machine' is not one of syntactic, short-machine, oracle, full-machine"),
    "a budget that is a bool": (_S4, _line(4, _put("attempts", 1, "budget", value=True)), _P4 + "True is not a whole number"),
    "a negative budget": (_S4, _line(4, _put("attempts", 3, "budget", value=-1)), _P4 + "-1 is not a whole number"),
    "a budget on the oracle": (_S4, _line(4, _put("attempts", 2, "budget", value=0)),
                               _P4 + "attempt 3 (oracle) has budget 0, not null"),
    "negative seconds": (_S4, _line(4, _put("attempts", 0, "seconds", value=-0.000008)),
                         _P4 + "-8e-06 is not a nonnegative number"),
    "infinite seconds": (_S4, _line(4, _put("s", value=math.inf)), _P4 + "inf is not a number"),
    "seconds as text": (_S4, _line(4, _put("s", value="4.870684")), _P4 + "'4.870684' is not a number"),
    "negative steps": (_S4, _line(4, _put("attempts", 1, "steps", value=-1)), _P4 + "-1 is not a whole number"),
    "steps as text": (_S4, _line(4, _put("attempts", 3, "steps", value="2621556")), _P4 + "'2621556' is not a whole number"),
    "steps above the budget": (_S4, _line(4, _put("attempts", 3, "steps", value=4_000_000_001)),
                               _P4 + "attempt 4 (full-machine) has steps 4000000001 above its budget 4000000000"),
    "an exhaustion short of the budget": (_S4, _line(4, _put("attempts", 1, "steps", value=999_999)),
                                          _P4 + "attempt 2 (short-machine, CbnWSteps) has steps 999999, not its budget "
                                                "1000000"),
    "an invalid answer": (_S4, _line(4, _put("attempts", 2, "answer", value="maybe")),
                          _P4 + "'maybe' is not one of accepted, error, fuel"),
    "an invalid failure reason": (_S4, _line(4, _put("attempts", 1, "why", value="CbnWSlow")),
                                  _P4 + "'CbnWSlow' is not one of CbnWDepth"),
    "a reason on a success": (_S4, _line(4, _put("attempts", 3, "why", value="CbnWSteps")),
                              _P4 + "attempt 4 (full-machine, CbnYes) has why 'CbnWSteps', not null"),
    "a fuel answer with no site": (_S6, _line(4, _put("attempts", 2, "why", value="")),
                                   _P4 + "attempt 3 (oracle, fuel) has an empty fuel site"),
    "a skipped stage": (_S4, _line(4, _drop("attempts", 1)), _P4 + "attempt 2 is oracle, not short-machine"),
    "a reordered path": (_S4, _line(4, _swap_oracle_and_full), _P4 + "attempt 3 is full-machine, not oracle"),
    "an attempt after success": (_S1, _line(4, _continue_after_equal),
                                 _P4 + "attempt 1 (syntactic) answers equal, yet attempt 2 follows"),
    "a stop on an answer that goes on": (_S3, _line(4, _stop_after_short_exhaustion),
                                         _P4 + "the last attempt (short-machine) answers CbnFail, on which the schedule "
                                               "goes on"),
    "a deciding stage other than the last attempt's": (_S4, _line(4, _put("stage", value="oracle")),
                                                       _P4 + "stage is oracle, not the last attempt's full-machine"),
    "a result the last attempt contradicts": (_S4, _line(4, _put("result", value="refused")),
                                              _P4 + "result is refused, yet the last attempt answers CbnYes"),
    "a lost fuel flag": (_S7, _line(4, _put("fuel", value=False)), _P4 + "fuel is False, not True"),
    "a fuel flag on a rescue": (_S6, _line(4, _put("fuel", value=True)), _P4 + "fuel is True, not False"),
    "the heads of another refusal": (_S5, _line(4, _put("lhs_whnf_head", value=None)),
                                     _P4 + "the heads set are ['lhs_head', 'rhs_head', 'rhs_whnf_head'], not those of an "
                                           "ordinary refusal"),
    "a total that leaves out the full pass": (_S4, _line(4, _put("s", value=1.031657)), _P4 + "s is 1.031657, not the sum"),
    "a total beyond rounding tolerance": (_S4, _line(4, _put("s", value=4.870687)),
                                          _P4 + "s is 4.870687, not the sum"),
    "seconds outside the finite numeric range": (_S4, _line(4, _put("s", value=10 ** 400)),
                                                 _P4 + "seconds is outside the finite numeric range"),
    "an overflowing sum of finite durations": (
        _S4, _line(4, _both(*(_put("attempts", index, "seconds", value=1e308) for index in range(4)))),
        _P4 + "attempt seconds sum is outside the finite numeric range"),
    "a header time beyond the float range": (_S4, _line(1, _put("t", value=10 ** 400)),
                                             "probe line 1 does not parse: seconds is outside the finite numeric range"),
    "a phase CPU clock beyond the float range": (_S4, _line(2, _put("cpu", value=10 ** 400)),
                                                 "probe line 2 does not parse: seconds is outside the finite numeric "
                                                 "range"),
    "a declaration CPU clock below the float range": (_S4, _line(3, _put("cpu", value=-10 ** 400)),
                                                      "probe line 3 does not parse: seconds is outside the finite "
                                                      "numeric range"),
    "a gc line time beyond the float range": (_FULL_CAP, _line(4, _put("t", value=10 ** 400)),
                                              _P4 + "seconds is outside the finite numeric range"),
    "a time that is a bool": (_S4, _line(3, _put("t", value=True)), "probe line 3 does not parse: True is not a number"),
    "a CPU clock as text": (_S4, _line(2, _put("cpu", value="0.5")), "probe line 2 does not parse: '0.5' is not a number"),
    "a time that is NaN": (_S4, _line(4, _put("t", value=math.nan)), _P4 + "nan is not a number"),
    "an infinite CPU clock": (_S4, _line(3, _put("cpu", value=-math.inf)),
                              "probe line 3 does not parse: -inf is not a number"),
    "an elapsed time beyond the float range, of integer times": (
        _S4, _times(-10 ** 308, 10 ** 308),
        "probe line 4: the elapsed time since start line 3: seconds is outside the finite numeric range"),
    "an elapsed time beyond the float range, of float times": (
        _S4, _times(-1.7e308, 1.7e308), "probe line 4: the elapsed time since start line 3: inf is not a number"),
    "a negative elapsed time beyond the float range": (
        _S4, _times(10 ** 308, -10 ** 308),
        "probe line 4: the elapsed time since start line 3: seconds is outside the finite numeric range"),
    "an open declaration's elapsed time beyond the float range, of integer times": (
        _S4, _times(-10 ** 308, 10 ** 308, cut=True),
        "probe line 4: the elapsed time since start line 3: seconds is outside the finite numeric range"),
    "an open declaration's elapsed time beyond the float range, of float times": (
        _S4, _times(-1.7e308, 1.7e308, cut=True),
        "probe line 4: the elapsed time since start line 3: inf is not a number"),
    "attempts of another type": (_S4, _line(4, _put("attempts", value=None)), _P4 + "attempts is not a list"),
    "an attempt of another type": (_S4, _line(4, _put("attempts", 1, value=None)), _P4 + "attempt 2 has the keys"),
    "a success without known steps": (_S4, _line(4, _put("attempts", 3, "steps", value=None)),
                                       _P4 + "None is not a whole number"),
    "a failure without its reason": (_S4, _line(4, _put("attempts", 1, "why", value=None)),
                                      _P4 + "None is not one of CbnWDepth"),
    "state invented for another failure": (
        _S4, _line(4, _put("attempts", 1, "why", value="CbnWDepth")),
        _P4 + "attempt 2 (short-machine, CbnWDepth) has steps 1000000, not null"),
    "steps on the oracle": (_S4, _line(4, _put("attempts", 2, "steps", value=0)),
                            _P4 + "attempt 3 (oracle) has steps 0, not null"),
    "negative declaration duration": (_S4, _line(5, _put("wall_s", value=-1)),
                                       _P5 + "-1 is not a nonnegative number"),
    "negative phase duration": (_S4, _line(6, _put("cpu_s", value=-1)),
                                 "probe line 6 does not parse: -1 is not a nonnegative number"),
    "negative open declaration duration": (_FULL_CAP, _line(4, _put("decl_s", value=-1)),
                                            _P4 + "-1 is not a nonnegative number"),
    "a machine total of one pass": (_S4, _line(4, _put("machine_s", value=1.031633)),
                                    _P4 + "machine_s is 1.031633, not the sum"),
    "an oracle total dropped after the full pass decides": (_S4, _line(4, _put("oracle_s", value=None)),
                                                            _P4 + "oracle_s is None, not the oracle attempt's"),
    "a syntactic total of another attempt": (_S4, _line(4, _put("syntactic_s", value=0.000016)),
                                             _P4 + "syntactic_s is 1.6e-05, not the syntactic attempt's"),
    "machine counters that are not their answers": (_S4, _line(5, _put("conv", "machine", "runs", value=3)),
                                                    _P5 + "conv.machine.runs 3 is not the sum of its answers"),
    "an answer made up for the open attempt": (_FULL_CAP, _line(4, _put("active_attempt", "answer", value="CbnYes")),
                                               _P4 + "active_attempt has answer 'CbnYes'"),
    "an open attempt after a missing one": (_FULL_CAP, _line(4, _drop("attempts", 2)),
                                            _P4 + "attempts has 2 entries, not the 3 before full-machine"),
    "an open attempt of another stage": (_FULL_CAP, _line(4, _put("active_attempt", "stage", value="short-machine")),
                                         _P4 + "active_attempt is short-machine, not full-machine"),
    "a completed attempt that ended the conversion": (
        _FULL_CAP, _line(4, _both(_put("attempts", 1, "answer", value="CbnYes"), _put("attempts", 1, "why", value=None))),
        _P4 + "attempt 2 (short-machine) answers CbnYes, yet the conversion goes on"),
    "live steps counted twice in conv_steps": (_FULL_CAP, _line(4, _put("conv_steps", value=2_176_550)),
                                               _P4 + "conv_steps is 2176550, not the 1000000 steps"),
    "conv_steps added to decl_steps": (_FULL_CAP, _line(4, _put("decl_steps", value=2_176_550)),
                                       _P4 + "decl_steps is 2176550, not decl_conv's 1000000 steps"),
    "a conversion time that is not its attempts'": (_FULL_CAP, _line(4, _put("conv_s", value=32.076079)),
                                                    _P4 + "conv_s is 32.076079, not the sum"),
    "an attempt time that is not the open attempt's": (_FULL_CAP, _line(4, _put("conv_stage_s", value=0.075976)),
                                                       _P4 + "conv_stage_s is 0.075976, not the active attempt's 0.075975"),
    "attempts with no conversion running": (_FULL_CAP, _line(4, _no_conversion),
                                            _P4 + "attempts, active_attempt or conv_steps is set while no conversion runs"),
    "open steps above the budget": (_SHORT_CAP, _line(4, _put("active_attempt", "steps", value=1_000_001)),
                                    _P4 + "active_attempt (short-machine) has steps 1000001 above its budget 1000000"),
    "negative open seconds": (_SHORT_CAP, _line(4, _put("active_attempt", "seconds", value=-0.5)),
                              _P4 + "-0.5 is not a nonnegative number"),
}


@pytest.mark.parametrize("case", list(MALFORMED))
def test_schedule_probe_table_refuses_malformed_input(case):
    """plan.md v27, ``test_schedule_probe_table``'s failure rows: an unsupported or mixed format, a missing or empty
    attempt list, a missing or extra field, an unknown stage, a value of another type, below 0 or beyond the float
    range (a time, a CPU clock, a duration, or the elapsed time from a declaration's start line to a later line), an
    answer or why out of its list, a skipped, reordered or continued path, and a total, fuel flag, result or step count
    that the attempts contradict. Each case changes lines of a real capture in memory: the read refuses it, naming the
    line and the reason, never a zero cost, a result or an exception of another type. The unchanged capture reads, and
    its stored bytes stay unchanged."""
    name, edit, reason = MALFORMED[case]
    path = schedule_captures() / name
    original = path.read_bytes()
    pr.read_native_capture(original.decode("utf-8"))
    lines = original.decode("utf-8").split("\n")
    edit(lines)
    with pytest.raises(pr.Refused, match="^" + re.escape(reason)):
        pr.read_native_capture("\n".join(lines))
    assert path.read_bytes() == original


@pytest.mark.parametrize("output", ["absent", "empty", "the harness's stdout"])
def test_read_native_capture_refuses_an_output_with_no_probe_line(output):
    text = {"absent": None, "empty": "",
            "the harness's stdout": _file(schedule_captures() / "rows-request25" / "S4-Conv.stdout")}[output]
    reason = "the output is not text" if text is None else "not a probe run"
    with pytest.raises(pr.Refused, match=f"^{reason}$"):
        pr.read_native_capture(text)


@pytest.mark.parametrize(("record", "reason"), [(None, "no record"), (b"", "no record"),
                                                (record_bytes(build_commit=None), "no record: it names no build commit")],
                         ids=["absent", "empty", "no-build-commit"])
def test_read_probe_refuses_its_record_before_reading_format_3_lines(record, reason):
    """5.4 row 10 comes before every probe-line check: a real format-3 capture, unchanged or with an unsupported
    header, gives the record's refusal. A native capture has no record, and none is made for it here."""
    text = _file(schedule_captures() / "rows-request25" / "S7-direct-Conv.stderr")
    for output in (text, text.replace('"format":3', '"format":4', 1)):
        with pytest.raises(pr.Refused, match=f"^{re.escape(reason)}$"):
            pr.read_probe(output, "", record)


def test_profile_cells_of_real_format_2_and_format_3_declarations():
    """plan.md v27: ``profile_md``'s cells read real format-2 declarations (T2's first run, with its record) and real
    format-3 ones (native captures, which have none) with no missing key. Format 2 keeps its three stages in their
    order, unlabelled; format 3 keeps its four stages apart, so a short pass that spent its budget is never format 2's
    single machine, and its machine counters say that they count both passes."""
    folder = private_fixtures.root() / pr.REAL_FIXTURE
    first = pr.read_probe((folder / "output.txt").read_text(encoding="utf-8"),
                          (folder / "samples.jsonl").read_text(encoding="utf-8"), (folder / "record.json").read_bytes())
    for d in first["declarations"]:
        cells = (pr._stage_of(d["conv"]), pr._whys(d["conv"]), pr._steps_text(d))
        assert cells[0].split(" ")[0] in ("syntactic", "machine", "oracle")
        assert not any("both machine passes" in cell for cell in cells)

    def native(name):
        (decl,) = pr.read_native_capture(_file(schedule_captures() / name))["declarations"]
        return decl

    s3 = native("rows-request25/S3-Conv.stderr")
    assert pr._stage_of(s3["conv"]).startswith("short-machine ")
    assert pr._whys(s3["conv"]) == "CbnWSteps 1 (both machine passes)"
    s4 = native("rows-request25/S4-Conv.stderr")
    assert pr._stage_of(s4["conv"]).startswith("full-machine ")
    assert pr._steps_text(s4) == f"{s4['conv']['machine']['steps_sum']:,} (both machine passes)"
    capped = native("gc-request25/gc-full-Conv.cap.stderr")
    assert pr._steps_text(capped) == "1,176,550 (both machine passes)"
    text = pr._in_progress(capped["last_gc"])
    assert text.startswith("The conversion in progress at the last gc line (probe line 4): stage full-machine, ")
    for part in ("machine steps 1,176,550 (both machine passes)", "budget 4,000,000,000", "steps 176,550",
                 "after the completed attempts: syntactic different, short-machine CbnFail, oracle error"):
        assert part in text


@pytest.mark.parametrize(("seconds", "expected"), [
    ({"syntactic": 1.0, "machine": 1.0, "oracle": 1.0}, "syntactic 1.000 s"),
    ({"syntactic": 0.0, "machine": 1.0, "oracle": 1.0}, "machine 1.000 s"),
])
def test_stage_of_preserves_historical_tie_order_after_sorted_json(seconds, expected):
    historical_view = json.loads(json.dumps(conv(stage_s=seconds), sort_keys=True))
    assert pr._stage_of(historical_view) == expected


def test_profile_cells_refuse_an_unknown_aggregate_stage_set():
    malformed = conv()
    malformed["stage_s"] = {"syntactic": 0.0, "unknown": 0.0, "oracle": 0.0}
    with pytest.raises(pr.Refused, match=r"^conversion aggregate has unknown stages: \['oracle', 'syntactic', 'unknown'\]$"):
        pr._stage_of(malformed)


# P1C tests precede the reader/selector implementation. No successful wire is made here.
def format5_folder(*, gc=False):
    variable = "BET2428_FORMAT5_GC_CAPTURE" if gc else "BET2428_FORMAT5_CAPTURE"
    value = os.environ.get(variable)
    if not value or not Path(value).is_dir():
        target = "capture-gc GC_CAPTURE_DIR=/scratch/out/schedule-probe-gc" if gc else (
            "capture CAPTURE_DIR=/scratch/out/schedule-probe")
        pytest.fail(f"Missing real format-5 captures: in the exact P1 H1 build after installation run "
                    f"BET2428_PROBE=1 BET2428_PROBE_ALL=1 make -C bench/schedule_probe {target}; "
                    f"retain stdout/stderr/exits, commands.txt, source-sha256.txt and raw-sha256.txt; "
                    f"set {variable} to that downloaded directory. Do not synthesize captures.")
    return Path(value)


def format5_read(stem, *, gc=False):
    folder = format5_folder(gc=gc)
    try:
        return pr.read_native_capture(_file(folder / f"{stem}.stderr"))
    except Unusable as error:
        variable = "BET2428_FORMAT5_GC_CAPTURE" if gc else "BET2428_FORMAT5_CAPTURE"
        pytest.fail(f"{error}; retrieve the exact P1 H1 build's complete retained native capture folder "
                    f"and set {variable}. Do not synthesize captures.")


def _format5_mutate(text, ev, change):
    """A labelled synthetic malformed event, made only from retained real writer output."""
    lines = text.splitlines()
    number = _first_line(lines, ev)
    doc = json.loads(lines[number - 1][len(pr.PREFIX):])
    change(doc)
    lines[number - 1] = pr.PREFIX + json.dumps(doc, separators=(",", ":"))
    return "\n".join(lines) + "\n"


def _historical_exact_reads():
    root = private_fixtures.root()
    first = root / pr.REAL_FIXTURE
    read = pr.read_probe(_file(first / "output.txt"), _file(first / "samples.jsonl"),
                         _bytes(first / "record.json"))
    digest = lambda value: hashlib.sha256(value.encode()).hexdigest()
    assert digest(json.dumps(read, sort_keys=True)) == "51340d9ec0ba9aad5c13e13e2db08959d871840183b406560cafe49fbfe5496d"
    assert digest(pr.profile_md([read])) == "5fe8dffdcdcd4d1d059463d7dd8bc8f0f0946ab86e4b00996818095db528911f"
    folder = root / SCHEDULE
    reads = {str(p.relative_to(folder)): pr.read_native_capture(_file(p))
             for p in sorted(folder.glob("*/*.stderr")) if not p.name.endswith(".off.stderr")}
    assert len(reads) == 54
    assert digest(json.dumps(reads, sort_keys=True)) == "7082bb7eb110e1f2a36950afddafb2c7e4f1919416a4333294986b5479c22cfb"
    # Format 4 is the frozen PTOOLS reader's exact format-2 fold plus retained envelopes.
    # Project the real bytes, not a fabricated successful run, to check every normalized field.
    paths = sorted((root / "probe/preforce-v4").glob("*.stderr"))
    assert len(paths) > 20
    for path in paths:
        if path.name.endswith(".off.stderr"):
            continue
        events = [json.loads(line[len(pr.PREFIX):]) for line in _file(path).splitlines()
                  if line.startswith(pr.PREFIX)]
        projected = []
        for event in events:
            event = dict(event)
            event.pop("preforce", None)
            for key in ("preforce_schema", "preforce_env_limit", "preforce_counter_max"):
                event.pop(key, None)
            if event["ev"] == "probe":
                event["format"] = 2
            projected.append(pr.PREFIX + json.dumps(event))
        # Format 2 cannot frame a pre-declaration outside conversion. Such lines
        # have no retained format-2 fold field, so omit them only in this reference
        # projection, preserve line numbers, and account for the projected seq gaps.
        removed = 0
        for i, event in enumerate(events):
            if event["ev"] == "convert" and event["decl"] is None:
                projected[i] = ""
                removed += 1
        expected = pr.read_native_capture("\n".join(projected))
        expected["lost_lines"] -= removed
        expected["format"] = 4
        expected["preforce"] = {"schema": 1, "env_limit": 256,
                               "counter_max": events[0]["preforce_counter_max"], "outside": None}
        for declaration in expected["declarations"]:
            relevant = [(n, e) for n, e in enumerate(events, 1)
                        if declaration["start_line"] < n <= (declaration["end_line"] or len(events))
                        and "preforce" in e and e["ev"] in ("convert", "gc", "decl-end")
                        and (e.get("decl", e.get("name")), e.get("pos")) ==
                        (declaration["name"], declaration["pos"])]
            declaration.update(preforce=relevant[-1][1]["preforce"] if relevant else None,
                               preforce_line=relevant[-1][0] if relevant else None)
            for conversion in declaration["conversions"]:
                conversion["preforce"] = events[conversion["line"] - 1]["preforce"]
            if declaration["last_gc"] is not None:
                gc = declaration["last_gc"]
                gc["preforce"] = events[gc["line"] - 1]["preforce"]
        for phase in expected["phases"]:
            phase["preforce"] = events[phase["end_line"] - 1]["preforce"]
        for n, event in enumerate(events, 1):
            if "preforce" in event and (event["ev"] == "phase" or event.get("decl") is None
                                       and event["ev"] != "decl-end"):
                expected["preforce"]["outside"] = {"line": n, "envelope": event["preforce"]}
        assert pr.read_native_capture(_file(path)) == expected, path.name
    # Supplemental malformed census envelopes still use real frozen bytes.
    text = _file(root / "probe/preforce-v4/P5.stderr")
    for change, reason in ((_put("preforce", "declaration", "visits", value=True), "whole number"),
                           (_put("preforce", "pending", value=True), "only a gc"),
                           (_drop("preforce", "conversion_index"), "keys")):
        with pytest.raises(pr.Refused, match=reason):
            pr.read_native_capture(_format5_mutate(text, "decl-end", change))


def test_historical_exact_reads():
    """Safe record/native-file replay only: exact formats 2/3 and frozen format-4 fields."""
    _historical_exact_reads()


def test_format5_capture_rows():
    """F1-F7, identities, live work, malformed fields and exact historical reads; H1's approved node."""
    _historical_exact_reads()
    folder, gc_folder = format5_folder(), format5_folder(gc=True)
    for directory in (folder, gc_folder):
        listed = _hashes(directory)
        assert {"commands.txt", "source-sha256.txt"} <= listed
    assert _exit(folder / "tiny.exit") == 0
    tiny = pr.read_native_capture(_file(folder / "tiny.stderr"))
    assert tiny["format"] == 5 and tiny["probe"]["capture"] is False
    assert tiny["probe"]["short_steps"] is None and tiny["probe"]["oracle_cut_s"] == 1800
    assert tiny["probe"]["shadow_threshold_s"] == 1 and tiny["probe"]["shadow_cut_s"] is None
    for side in SIDES:
        for row, (stage, result, fuel, attempts, outcome) in S_ROWS.items():
            stem = f"{row}-{side}"
            read = format5_read(stem)
            (call,) = read["declarations"][0]["conversions"]
            assert (call["stage"], call["result"], call["fuel"]) == (stage, result, fuel)
            assert tuple((a["stage"], a["answer"], a["why"]) for a in call["attempts"]) == attempts
            assert _file(folder / f"{stem}.stdout") == f"{row} {side} {outcome}\n"
            assert read["probe"]["short_steps"] == 1_000_000
            for a in call["attempts"]:
                if a["stage"] in pr.MACHINE_STAGES:
                    assert a["budget"] == OBSERVED_BUDGETS[a["stage"]]
        for row, answer in (("F1", "accepted"), ("F2", "error"), ("F3", "cut"), ("F4", "cut")):
            stem = f"{row}-{side}"
            assert _exit(folder / f"{stem}.exit") == 0
            assert _file(folder / f"{stem}.stdout") == f"{row} {side} Checked\n"
            read = format5_read(stem)
            assert read["format"] == 5 and read["probe"]["capture"] is True
            assert not {"run_id", "sample", "object", "ended", "run_dir"} & set(read)
            (declaration,) = read["declarations"]
            (call,) = declaration["conversions"]
            assert (call["idx"], type(call["key"]), call["result"], call["fuel"]) == (0, int, "ok", False)
            assert call["attempts"][0]["cpu_s"] is None
            assert call["attempts"][0]["minor_words"] is call["attempts"][0]["major_words"] is None
            if row == "F4":
                assert [a["answer"] for a in call["attempts"]] == ["different", "CbnFail", "cut", "CbnYes"]
                assert call["attempts"][1]["why"] == "CbnWSteps"
                assert call["attempts"][1]["budget"] == call["attempts"][1]["steps"] == 0
                assert call["stage"] == "full-machine" and call["shadow"] is None
                oracle = call["attempts"][2]
                assert declaration["conv"]["machine"]["runs"] == 2
            else:
                assert [a["answer"] for a in call["attempts"]] == ["different", "CbnYes"]
                assert call["attempts"][1]["budget"] == 2_000_000_000
                assert call["stage"] == "short-machine"
                oracle = call["shadow"]
                assert declaration["conv"]["machine"]["runs"] == 1
                assert declaration["conv"]["decided"]["oracle"] == {"n": 0, "s": 0}
                assert declaration["conv"]["stage_s"]["oracle"] == 0
            assert (oracle["answer"], oracle["cut"], oracle["why"]) == (
                answer, answer == "cut", "cpu-limit" if answer == "cut" else None)
            assert pr._sums_to(call["s"], [a["seconds"] for a in call["attempts"]])
            for a in call["attempts"][1:] + ([call["shadow"]] if call["shadow"] else []):
                assert a["cpu_s"] >= 0 and type(a["minor_words"]) is type(a["major_words"]) is int
            if answer == "cut":
                assert [oracle[k] for k in ("conversion_depth", "reduction_depth", "conversion_units",
                                            "reduction_units", "timer_checks")] == [0, 0, 0, 0, 1]
            if row == "F1":
                assert oracle["conversion_depth"] > 0 and oracle["conversion_units"] > 0
            # F6: the very same checker outcome, without any diagnostic event.
            assert _bytes(folder / f"{stem}.off.stdout") == _bytes(folder / f"{stem}.stdout")
            assert _exit(folder / f"{stem}.off.exit") == 0
            assert _bytes(folder / f"{stem}.off.stderr", empty=True) == b""
        fuel = format5_read(f"F5-{side}")
        assert fuel["declarations"] == [] and fuel["outside_conversions"] == []
        samples = {e["sample"]: e["oracle"] for e in fuel["fuel_samples"]}
        assert len(samples) == 18
        for dimension in ("conversion", "reduction"):
            other = "reduction" if dimension == "conversion" else "conversion"
            for n in (7, 8, 9, 4095, 4096, 4097):
                a = samples[f"{dimension}-{n}"]
                assert (a["answer"], a["cut"], a[f"{dimension}_depth"], a[f"{dimension}_units"],
                        a[f"{other}_depth"], a[f"{other}_units"], a["timer_checks"]) == (
                            "accepted", False, n, n, 0, 0, 1 + n // 4096)
        assert (samples["siblings"]["conversion_depth"], samples["siblings"]["conversion_units"]) == (2, 3)
        assert [samples["nested-reducer"][k] for k in ("conversion_depth", "conversion_units",
                                                      "reduction_depth", "reduction_units")] == [8, 8, 9, 16]
        for name in ("after-exception", "after-critical"):
            assert (samples[name]["answer"], samples[name]["conversion_units"]) == ("accepted", 7)
        assert [samples["entry-cut"][k] for k in ("answer", "cut", "conversion_depth", "conversion_units",
                                                 "reduction_units", "timer_checks")] == ["cut", True, 0, 0, 0, 1]
        assert [samples["caught-cut"][k] for k in ("answer", "cut", "conversion_depth", "conversion_units",
                                                  "reduction_units", "timer_checks")] == ["cut", True, 4095, 4096, 0, 2]
        for setting, limit in (("unset", 1800), ("zero", 0), ("positive", 2.5)):
            stem = f"F7-{setting}-{side}"
            assert _exit(folder / f"{stem}.exit") == 0
            assert _file(folder / f"{stem}.stdout") == f"F7 {side} Checked\n"
            assert format5_read(stem)["probe"]["oracle_cut_s"] == limit
        for setting in ("empty", "negative", "nan", "infinite", "malformed"):
            stem = f"F7-{setting}-{side}"
            assert _exit(folder / f"{stem}.exit") != 0
            assert _bytes(folder / f"{stem}.stdout", empty=True) == b""
            with pytest.raises(pr.Refused, match="not a probe run"):
                format5_read(stem)
        for setting, limit in (("small", 0.0000001), ("precise", 2.1234567890123457)):
            for mode in ("verdict", "shadow", "plain"):
                stem = f"precision-{setting}-{mode}-{side}"
                assert _exit(folder / f"{stem}.exit") == 0
                assert _file(folder / f"{stem}.stdout") == f"F7 {side} Checked\n"
                read = format5_read(stem)
                header = read["probe"]
                assert header["capture"] is (mode != "plain")
                assert header["oracle_cut_s"] == limit
                assert header["shadow_threshold_s"] == (limit if mode == "verdict" else 0 if mode == "shadow" else 1)
                assert header["shadow_cut_s"] == (None if mode == "plain" else limit)
                call = read["declarations"][0]["conversions"][0]
                if mode != "plain":
                    oracle = call["attempts"][2] if mode == "verdict" else call["shadow"]
                    assert oracle["limit_s"] == limit
                    assert oracle["stage"] == ("oracle" if mode == "verdict" else "shadow-oracle")
                    machine = call["attempts"][1]
                    if mode == "verdict":
                        assert machine["answer"] == "CbnFail" and machine["why"] == "CbnWSteps"
                        assert machine["budget"] == machine["steps"] == 0
                        assert call["shadow"] is None
                    else:
                        assert machine["answer"] == "CbnYes" and machine["budget"] == 2_000_000_000
                        assert call["stage"] == "short-machine"
                    if setting == "precise":
                        assert oracle["conversion_units"] > 0
                    # Synthetic malformed derivatives of real output: even a sub-microsecond
                    # control mismatch is refused, rather than rounded into agreement.
                    path = ("attempts", 2, "limit_s") if mode == "verdict" else ("shadow", "limit_s")
                    with pytest.raises(pr.Refused, match="limit"):
                        pr.read_native_capture(_format5_mutate(
                            _file(folder / f"{stem}.stderr"), "convert", _put(*path, value=limit + 1e-8)))
                else:
                    with pytest.raises(pr.Refused, match="non-capture header"):
                        pr.read_native_capture(_format5_mutate(
                            _file(folder / f"{stem}.stderr"), "probe", _put("oracle_cut_s", value=0)))
        stem = f"precision-zero-plain-{side}"
        assert _exit(folder / f"{stem}.exit") != 0
        assert _bytes(folder / f"{stem}.stdout", empty=True) == b""
        with pytest.raises(pr.Refused, match="not a probe run"):
            format5_read(stem)
        expected = [tuple(map(int, line.split())) for line in _file(folder / f"identity-{side}.stdout").splitlines()]
        identity = format5_read(f"identity-{side}")
        calls = identity["declarations"][0]["conversions"]
        assert [idx for idx, _ in expected] == list(range(6))
        assert {1, 2, 3, 4} <= {c["idx"] for c in calls}
        assert [(c["idx"], c["key"]) for c in calls] == [expected[c["idx"]] for c in calls]
        assert expected[1][1] == expected[2][1]
        for row in ("sampling-ok", "sampling-fail"):
            stem = f"{row}-{side}"
            assert _exit(folder / f"{stem}.exit") == 0
            assert _file(folder / f"{stem}.stdout").splitlines() == [
                "begin propagated cleaned", "machine propagated cleaned", "final propagated cleaned"]
            with pytest.raises(pr.Refused, match="observer_fault"):
                format5_read(stem)
        for mode in ("gc-short", "gc-oracle", "gc-full", "gc-shadow"):
            for variant, status in (("cap", 124), ("end", 0)):
                stem = f"{mode}-{side}.{variant}"
                assert _exit(gc_folder / f"{stem}.exit") == status
                read = format5_read(stem, gc=True)
                (d,) = read["declarations"]
                gc = d["last_gc"]
                assert gc["conv_stage"] == {"gc-short": "short-machine", "gc-oracle": "oracle",
                                            "gc-full": "full-machine", "gc-shadow": "short-machine"}[mode]
                assert (d["end_line"] is None, len(d["conversions"])) == (variant == "cap", int(variant == "end"))
                if mode == "gc-shadow":
                    assert gc["active_attempt"] is None and gc["shadow"]["answer"] is None
                    assert gc["shadow"]["why"] is None and gc["conv_stage_s"] == 0
                    assert gc["attempts"][1]["answer"] == "CbnYes"
                    assert gc["idx"] == 0 and type(gc["key"]) is int
                    assert gc["decl_conv"]["machine"]["runs"] == 1
                    assert gc["conv_steps"] == gc["attempts"][1]["steps"]
                    assert pr._sums_to(gc["conv_s"], [a["seconds"] for a in gc["attempts"]])
                    # The profile must not mistake the closed machine for an active one.
                    assert "shadow" in pr._in_progress(gc)
                else:
                    assert gc["active_attempt"]["answer"] is gc["active_attempt"]["why"] is None
                    assert gc["shadow"] is None
    real = _file(folder / "F1-Conv.stderr")
    malformed = [
        ("probe", _put("capture", value=1), "capture"),
        ("probe", _put("timer_interval", value=4095), "timer_interval"),
        ("convert", _drop("key"), "keys"),
        ("convert", _put("key", value=None), "key"),
        ("convert", _put("idx", value=True), "whole number"),
        ("convert", _put("idx", value=10 ** 400), "integer range"),
        ("convert", _put("unexpected", value=0), "keys"),
        ("convert", _put("decl", value="another.declaration"), "open declaration"),
        ("convert", _put("attempts", 0, "cpu_s", value=0), "syntactic"),
        ("convert", _put("attempts", 1, "cpu_s", value=None), "number"),
        ("convert", _put("attempts", 1, "cpu_s", value=10 ** 400), "finite"),
        ("convert", _put("attempts", 1, "minor_words", value=-1), "whole number"),
        ("convert", _put("attempts", 1, "major_words", value=False), "whole number"),
        ("convert", _put("attempts", 1, "minor_words", value=10 ** 400), "finite"),
        ("convert", _put("shadow", "conversion_depth", value=None), "whole number"),
        ("convert", _put("shadow", "conversion_units", value=-1), "whole number"),
        ("convert", _put("shadow", "conversion_depth", value=True), "whole number"),
        ("convert", _put("shadow", "timer_checks", value=0), "timer_checks"),
        ("convert", _put("shadow", "cut", value=True), "cut"),
        ("convert", _put("shadow", "answer", value=None), "answer"),
        ("convert", _put("shadow", "seconds", value=math.nan), "number"),
        ("convert", _put("s", value=1000000), "sum"),
        ("convert", _put("shadow", value=None), "key"),
        ("convert", _put("observer_fault", value=True), "observer_fault"),
        ("convert", _put("seq", value=50), "lost"),
    ]
    # Every schema owner keeps its numeric policy after removal of the recursive walk.
    beyond_int = 1 << 62
    malformed += [
        (event, _put(*path, value=beyond_int), "integer range")
        for event, path in [
            # The probe line's own seq is its identity, refused as no probe line at seq 0 (row below).
            ("probe", ("pid",)), ("probe", ("short_steps",)), ("decl-start", ("seq",)),
            ("decl-start", ("pos",)), ("decl-end", ("pos",)),
            *(("decl-end", (word,)) for word in ("minor_collections", "major_collections",
                                                "heap_words", "top_heap_words")),
            *(("decl-end", ("conv", count)) for count in ("n", "refused", "refused_fuel")),
            ("decl-end", ("conv", "decided", "syntactic", "n")),
            *(("decl-end", ("conv", "machine", count)) for count in (
                "runs", "steps_sum", "steps_max", "steps_unknown")),
            ("decl-end", ("conv", "machine", "answers", "CbnYes")),
            ("decl-end", ("conv", "machine", "why", "CbnWSteps")),
            ("convert", ("pos",)), ("convert", ("key",)),
            ("convert", ("attempts", 1, "budget")), ("convert", ("attempts", 1, "steps")),
            *(("convert", ("shadow", count)) for count in (
                "conversion_depth", "reduction_depth", "conversion_units", "reduction_units", "timer_checks")),
        ]
    ]
    malformed.append(("probe", _put("seq", value=beyond_int), "probe line of format .* at seq 0"))
    malformed += [
        ("decl-end", _put("stuck", value=[{"name": "synthetic", "by": "machine", "n": beyond_int}]),
         "integer range"),
        ("convert", _put("lhs_head", value={"kind": "tInd", "name": "synthetic", "index": beyond_int}),
         "integer range"),
        ("convert", _put("lhs_head", value={"kind": "tConstruct", "name": "synthetic",
                                          "index": 0, "ctor": beyond_int}), "integer range"),
    ]
    for event, change, reason in malformed:
        with pytest.raises(pr.Refused, match=reason):
            pr.read_native_capture(_format5_mutate(real, event, change))
    for text in (None, "", "not output", pr.PREFIX + "{"):
        with pytest.raises(pr.Refused):
            pr.read_native_capture(text)
    # A6: a second completed line reusing an index (not just a repeated seq).
    lines = real.splitlines()
    number = _first_line(lines, "convert")
    duplicate = json.loads(lines[number - 1][len(pr.PREFIX):])
    duplicate["seq"] += 1
    for i in range(number, len(lines)):
        event = json.loads(lines[i][len(pr.PREFIX):])
        event["seq"] += 1
        lines[i] = pr.PREFIX + json.dumps(event)
    lines.insert(number, pr.PREFIX + json.dumps(duplicate))
    with pytest.raises(pr.Refused, match="idx"):
        pr.read_native_capture("\n".join(lines))
    gc_real = _file(gc_folder / "gc-shadow-Conv.cap.stderr")
    for field in ("pos", "decl_steps", "conv_steps", "minor_collections", "major_collections",
                  "heap_words", "top_heap_words", "vm_rss_kb", "vm_hwm_kb", "vm_stk_kb"):
        with pytest.raises(pr.Refused, match="integer range"):
            pr.read_native_capture(_format5_mutate(gc_real, "gc", _put(field, value=beyond_int)))
    for text, event in ((real, "decl-end"), (gc_real, "gc")):
        for word in ("minor_words", "major_words"):
            # Printed Gc floating word totals are not bounded OCaml integer counters.
            pr.read_native_capture(_format5_mutate(text, event, _put(word, value=beyond_int)))
            with pytest.raises(pr.Refused, match="finite"):
                pr.read_native_capture(_format5_mutate(text, event, _put(word, value=10 ** 400)))
    for word in ("minor_words", "major_words"):
        pr.read_native_capture(_format5_mutate(real, "convert", _put("attempts", 1, word, value=beyond_int)))

    # Synthetic framing-only replays of one actual call exercise scope lifetimes.
    # They are not native captures or evidence of new checker executions.
    events = [json.loads(line[len(pr.PREFIX):]) for line in real.splitlines() if line.startswith(pr.PREFIX)]
    header = next(e for e in events if e["ev"] == "probe")
    started = next(e for e in events if e["ev"] == "phase" and e["edge"] == "start")
    ended = next(e for e in events if e["ev"] == "phase" and e["edge"] == "end")
    decl_start = next(e for e in events if e["ev"] == "decl-start")
    decl_end = next(e for e in events if e["ev"] == "decl-end")
    call = next(e for e in events if e["ev"] == "convert")
    outside_call = {**call, "decl": None, "pos": None}
    outside_end = {**ended, "outside": {"stuck": decl_end["stuck"], "conv": decl_end["conv"]}}

    def replay(*rows):
        return pr.read_native_capture("\n".join(
            pr.PREFIX + json.dumps({**event, "seq": seq}) for seq, event in enumerate(rows)))

    flushed = replay(header, started, outside_call, outside_end, started, outside_call, outside_end)
    assert [c["outside_epoch"] for c in flushed["outside_conversions"]] == [0, 1]
    # Ending a declaration restores the old outside state unless a flush replaced it.
    with pytest.raises(pr.Refused, match="repeated or out-of-order idx"):
        replay(header, started, outside_call, decl_start, call, decl_end, outside_call)
    # A flush while a declaration is open must not reset that declaration's state.
    with pytest.raises(pr.Refused, match="repeated or out-of-order idx"):
        replay(header, started, outside_call, decl_start, call, outside_end, call)
    flushed = replay(header, started, outside_call, decl_start, call, outside_end,
                     decl_end, started, outside_call, outside_end)
    assert len(flushed["declarations"][0]["conversions"]) == 1
    assert [c["outside_epoch"] for c in flushed["outside_conversions"]] == [0, 1]


# These builders describe the frozen wire contract, not output captured from a checker.
PORTFOLIO_STAGES = ("syntactic", "short-machine", "bounded-oracle", "full-machine", "full-oracle")
PORTFOLIO_ORACLE_FIELDS = (
    "conv_fuel_bound", "red_fuel_bound", "conversion_depth", "reduction_depth", "conversion_units",
    "reduction_units", "conv_fuel_o_hits", "red_fuel_o_hits", "red_entry_resets", "nested_fuel", "caught_exhaustion")


class PortfolioLines(ProbeLines):
    """Protocol-contract unit inputs only; real H1 captured fixtures will be verified on D's build."""

    def __init__(self, *, capture=False):
        super().__init__()
        self.add("probe", {"format": 6, "pid": 4242, "ocaml": "4.14.2", "capture": capture, "all": True,
                           "short_steps": 1_000_000, "bounded_conv_fuel": 1278, "bounded_red_fuel": 1760,
                           "full_steps": 4_000_000_000, "full_conv_fuel": 1 << 62, "full_red_fuel": 1 << 62,
                           "idx_base": 0, "key_meaningful": 1000, "key_total": 100000}, dt=0)

    def add(self, ev, fields, **kwargs):
        super().add(ev, {"observer_fault": False, **fields}, **kwargs)

    def decl_end(self, name, pos, *, calls=()):
        super().decl_end(name, pos, conversions=portfolio_aggregate(calls))

    def phase_end(self, phase, *, calls=()):
        self.add("phase", {"phase": phase, "edge": "end", "cpu": 2.0, "wall_s": 1.0, "cpu_s": 1.0, "exn": None,
                           "outside": {"stuck": [], "conv": portfolio_aggregate(calls)}})


def portfolio_attempt(stage, answer=None, *, active=False, nested=False, caught=False):
    machine = stage in ("short-machine", "full-machine")
    oracle = stage in ("bounded-oracle", "full-oracle", "bounded-entry")
    default = {"syntactic": "different", "short-machine": "CbnNoRule", "bounded-oracle": "error",
               "full-machine": "CbnNoRule", "full-oracle": "accepted", "bounded-entry": "accepted"}
    answer = None if active else (answer or default[stage])
    budget = (1_000_000 if stage == "short-machine" else 4_000_000_000) if machine else None
    a = {"stage": stage, "budget": budget, "answer": answer,
         "why": "unit-fuel-site" if answer == "fuel" else "CbnWSteps" if answer == "CbnFail" else None,
         "seconds": 0.125, "cpu_s": None if stage == "syntactic" else 0.1,
         "minor_words": None if stage == "syntactic" else 12.5,
         "major_words": None if stage == "syntactic" else 0.0,
         "steps": (budget if answer == "CbnFail" else 9) if machine else None,
         **dict.fromkeys(PORTFOLIO_ORACLE_FIELDS)}
    if oracle:
        a.update(conv_fuel_bound=(1 << 62) if stage == "full-oracle" else 1278,
                 red_fuel_bound=(1 << 62) if stage == "full-oracle" else 1760,
                 conversion_depth=2, reduction_depth=3, conversion_units=4, reduction_units=6,
                 conv_fuel_o_hits=int(answer == "fuel"), red_fuel_o_hits=int(caught), red_entry_resets=2,
                 nested_fuel=None if active else nested, caught_exhaustion=None if active else caught)
    return a


def portfolio_call(stage="bounded-oracle", answer=None, *, bounded="error", nested=False, idx=0,
                   decl="Diag.portfolio.call", pos=0):
    attempts = [portfolio_attempt(s) for s in PORTFOLIO_STAGES[:PORTFOLIO_STAGES.index(stage) + 1]]
    if len(attempts) > 2:
        attempts[2] = portfolio_attempt("bounded-oracle", bounded)
    terminal = answer or {"syntactic": "equal", "short-machine": "CbnYes", "bounded-oracle": "accepted",
                          "full-machine": "CbnYes", "full-oracle": "accepted"}[stage]
    attempts[-1] = portfolio_attempt(stage, terminal, nested=nested)
    refused, fuel = terminal not in ("equal", "CbnYes", "accepted"), terminal == "fuel"
    head = {"kind": "tSort"}
    return {"decl": decl, "pos": pos, "idx": idx, "key": 123 if len(attempts) >= 3 else None,
            "stage": stage, "result": "refused" if refused else "ok", "fuel": fuel,
            "s": sum(a["seconds"] for a in attempts), "attempts": attempts,
            "syntactic_s": attempts[0]["seconds"],
            "machine_s": sum(a["seconds"] for a in attempts if a["stage"].endswith("machine")) if len(attempts) > 1 else None,
            "oracle_s": sum(a["seconds"] for a in attempts if a["stage"].endswith("oracle")) if len(attempts) > 2 else None,
            "lhs_head": head if refused else None, "rhs_head": head if refused else None,
            "lhs_whnf_head": head if refused and not fuel else None,
            "rhs_whnf_head": head if refused and not fuel else None}


def portfolio_aggregate(calls=(), *, completed=()):
    stages = PORTFOLIO_STAGES
    attempts = [a for c in calls for a in c["attempts"]] + list(completed)
    machines = [a for a in attempts if a["stage"].endswith("machine")]
    known = [a["steps"] for a in machines if a["steps"] is not None]
    return {"n": len(calls),
            "decided": {s: {"n": sum(c["stage"] == s for c in calls),
                            "s": sum(c["s"] for c in calls if c["stage"] == s)} for s in stages},
            "refused": sum(c["result"] == "refused" for c in calls), "refused_fuel": sum(c["fuel"] for c in calls),
            "stage_s": {s: sum(a["seconds"] for a in attempts if a["stage"] == s) for s in stages},
            "machine": {"runs": len(machines), "answers": {k: sum(a["answer"] == k for a in machines)
                        for k in ("CbnYes", "CbnNoRule", "CbnFail")},
                        "why": dict(Counter(a["why"] for a in machines if a["why"] is not None)),
                        "steps_sum": sum(known), "steps_max": max(known, default=None),
                        "steps_unknown": len(machines) - len(known)},
            "longest": {k: max(calls, key=lambda c: c["s"])[k] for k in ("s", "stage")} if calls else None}


def portfolio_gc(stage="bounded-oracle", *, closed=False, bounded="error", idx=0, calls=(),
                 decl="Diag.portfolio.call", pos=0):
    number = PORTFOLIO_STAGES.index(stage)
    attempts = [portfolio_attempt(s) for s in PORTFOLIO_STAGES[:number + int(closed)]]
    if len(attempts) > 2:
        attempts[2] = portfolio_attempt("bounded-oracle", bounded)
    active = None if closed else portfolio_attempt(stage, active=True)
    live = active["steps"] or 0 if active and stage.endswith("machine") else 0
    summary = portfolio_aggregate(calls, completed=attempts)
    head = {"kind": "tSort"}
    return {"phase": "checking", "decl": decl, "pos": pos, "decl_s": 1.0 if decl else None,
            "decl_conv": summary if decl else None,
            "decl_steps": summary["machine"]["steps_sum"] + live if decl else None,
            "decl_stuck": [] if decl else None, "idx": idx, "key": 123 if number >= 2 else None,
            "conv_stage": stage, "conv_s": sum(a["seconds"] for a in attempts) + (active["seconds"] if active else 0),
            "conv_stage_s": active["seconds"] if active else 0,
            "conv_steps": sum(a["steps"] or 0 for a in attempts) + live,
            "attempts": attempts, "active_attempt": active, "conv_lhs_head": head, "conv_rhs_head": head,
            **WORDS, "vm_rss_kb": 100, "vm_hwm_kb": 100, "vm_stk_kb": 8, "proc_error": None}


PORTFOLIO_ROWS = {
    "R1": ("syntactic", None, "error", False),
    "R2": ("short-machine", None, "error", False),
    "R3": ("bounded-oracle", None, "error", False),
    "R4a": ("full-machine", None, "error", False),
    "R4b": ("full-machine", None, "fuel", False),
    "R5": ("full-oracle", None, "error", False),
    "R6": ("full-oracle", "error", "error", False),
    "R7-direct": ("full-oracle", "fuel", "fuel", False),
    "R7-nested": ("full-oracle", "fuel", "error", True),
    "R9": ("full-oracle", "error", "fuel", False),
}
PORTFOLIO_BAD = (
    ("caught-without-hits", ("attempts", 2, "caught_exhaustion"), True),
    ("uncaught-accepted", ("attempts", 2, "red_fuel_o_hits"), 1),
    ("reset-zero", ("attempts", 2, "red_entry_resets"), 0),
    ("depth-above-units", ("attempts", 2, "conversion_depth"), 5),
    ("red-depth-above-units", ("attempts", 2, "reduction_depth"), 7),
    ("nested-without-fuel", ("attempts", 2, "nested_fuel"), True),
    ("unexpected-why", ("attempts", 2, "why"), "not-a-fuel-answer"),
    ("shadow", ("shadow",), None), ("fault", ("observer_fault",), True), ("gap", ("seq",), 9),
    ("key", ("key",), None), ("machine-null", ("machine_s",), None), ("oracle-null", ("oracle_s",), None),
    ("total", ("s",), 42), ("oracle-total", ("oracle_s",), 42),
    ("result", ("result",), "refused"), ("fuel-flag", ("fuel",), True),
    ("wrong-bound", ("attempts", 2, "red_fuel_bound"), 1759),
    ("wrong-budget", ("attempts", 1, "budget"), 1),
    ("extra-attempt-key", ("attempts", 2, "extra"), 0),
)
PORTFOLIO_CASES = (
    *PORTFOLIO_ROWS, "R8", *(f"B{i:02}" for i in range(1, 15)),
    *(f"gc-{s}" for s in PORTFOLIO_STAGES), "gc-after-bounded", "gc-after-full", "gc-fallback-fuel",
    "gc-idle", "gc-outside", "outside", "legacy", "capture-only", "skip-full", "skip-short",
    "missing-header", "extra-header", "missing-attempt", "missing-convert", "missing-gc", "gc-shadow",
    "gc-active-answer", "gc-active-nested", "gc-active-caught", "gc-reset-zero", "gc-order",
    "gc-steps", "gc-total", "gc-active-missing", "gc-key", "missing-entry", "extra-entry", "entry-mode",
    "entry-sample", "entry-pb", "entry-stage", "empty-fuel-why", "missing-fuel-why", "empty-cbn-why",
    *(case for case, _, _ in PORTFOLIO_BAD),
    *(f"header-{field}" for field in ("pid", "ocaml", "capture", "all", "short_steps", "bounded_conv_fuel",
                                      "bounded_red_fuel", "full_steps", "full_conv_fuel", "full_red_fuel",
                                      "idx_base", "key_meaningful", "key_total", "observer_fault", "t")),
    *(f"number-{field}" for field in ("seconds", "cpu_s", "minor_words", "major_words",
                                     *PORTFOLIO_ORACLE_FIELDS[:-2])),
    *(f"nonoracle-{field}" for field in PORTFOLIO_ORACLE_FIELDS),
)


@pytest.mark.parametrize("case", PORTFOLIO_CASES)
def test_portfolio_fuel_entry_rows(case):
    """Protocol-contract unit tests, not native evidence. Real H1 captured fixtures will be verified on D's build.

    R1--R9 and B01--B14 here test decoding only, not typed witnesses, native entry reachability,
    fuel-boundary behavior or checker correctness.
    """
    if case == "legacy":
        for fmt in (2, 3, 4, 5):
            w = ProbeLines()
            fields = {"format": fmt, "pid": 4242, "ocaml": "4.14.2"}
            if fmt == 4:
                fields.update(preforce_schema=1, preforce_env_limit=256, preforce_counter_max=1000)
            if fmt == 5:
                fields.update(observer_fault=False, capture=False, all=False, short_steps=None, oracle_cut_s=1800,
                              shadow_threshold_s=1, shadow_cut_s=None, timer_interval=4096,
                              idx_base=0, key_meaningful=1000, key_total=100000)
            w.add("probe", fields)
            expected = {"format": fmt, "declarations": [], "phases": [], "open_phases": [],
                        "gc_lines": 0, "lost_lines": 0}
            if fmt == 4:
                expected["preforce"] = {"schema": 1, "env_limit": 256, "counter_max": 1000, "outside": None}
            if fmt == 5:
                expected.update(probe=fields, outside_conversions=[], outside_gc=None, fuel_samples=[])
            assert pr.read_native_capture(w.text()) == expected
        return
    if case in PORTFOLIO_ROWS:
        stage, answer, bounded, nested = PORTFOLIO_ROWS[case]
        c = portfolio_call(stage, answer, bounded=bounded, nested=nested)
        w = PortfolioLines(capture=True)
        w.phase_start("checking")
        w.decl_start(c["decl"], c["pos"])
        w.add("convert", c)
        w.decl_end(c["decl"], c["pos"], calls=[c])
        w.phase_end("checking")
        read = pr.read_native_capture(w.text())
        actual = read["declarations"][0]["conversions"][0]
        assert actual == {**c, "observer_fault": False, "line": 4}
        assert len(actual["attempts"]) == PORTFOLIO_STAGES.index(stage) + 1
        assert read["bounded_entries"] == [] and read["lost_lines"] == 0
        assert read["phases"][0]["outside"]["conv"] == portfolio_aggregate()
        return
    if case == "R8" or case.startswith("B") or case.startswith("entry-") or case in (
            "capture-only", "missing-entry", "extra-entry"):
        for side in SIDES:
            w = PortfolioLines(capture=case != "capture-only")
            entry = {"mode": "bounded-entry", "sample": case, "pb": side,
                     "oracle": portfolio_attempt("bounded-entry", caught=True)}
            if case == "missing-entry":
                del entry["oracle"]["caught_exhaustion"]
            elif case == "extra-entry":
                entry["shadow"] = None
            elif case.startswith("entry-"):
                entry[case[6:]] = {"mode": "schedule", "sample": "", "pb": "Other", "stage": "oracle"}[case[6:]]
                if case == "entry-stage":
                    del entry["stage"]
                    entry["oracle"]["stage"] = "bounded-oracle"
            w.add("bounded-entry", entry)
            if case == "R8" or case.startswith("B"):
                read = pr.read_native_capture(w.text())
                assert read["declarations"] == []
                assert read["bounded_entries"] == [{**entry, "line": 2}]
                a = read["bounded_entries"][0]["oracle"]
                assert a["answer"] == "accepted" and a["caught_exhaustion"]
                assert a["conv_fuel_o_hits"] + a["red_fuel_o_hits"] > 0
            else:
                with pytest.raises(pr.Refused):
                    pr.read_native_capture(w.text())
        return
    if case.startswith("gc-") or case == "missing-gc":
        stage = case[3:] if case[3:] in PORTFOLIO_STAGES else "full-oracle"
        closed = case in ("gc-after-bounded", "gc-after-full")
        if closed:
            stage = "bounded-oracle" if case == "gc-after-bounded" else "full-machine"
        g = portfolio_gc(stage, closed=closed, bounded="fuel" if case == "gc-fallback-fuel" else "error")
        w = PortfolioLines()
        w.phase_start("checking")
        if case == "gc-outside":
            g.update(decl=None, pos=None, decl_s=None, decl_conv=None, decl_steps=None, decl_stuck=None)
        else:
            w.decl_start(g["decl"], g["pos"])
        bad = case in ("missing-gc", "gc-shadow", "gc-active-answer", "gc-active-nested", "gc-active-caught",
                       "gc-reset-zero", "gc-order", "gc-steps", "gc-total", "gc-active-missing", "gc-key")
        if case == "gc-idle":
            g.update(idx=None, key=None, conv_stage=None, conv_s=None, conv_stage_s=None, conv_steps=None,
                     attempts=[], active_attempt=None, conv_lhs_head=None, conv_rhs_head=None,
                     decl_conv=portfolio_aggregate(), decl_steps=0)
        elif case == "missing-gc":
            del g["idx"]
        elif case == "gc-shadow":
            g["shadow"] = None
        elif case in ("gc-active-answer", "gc-active-nested", "gc-active-caught", "gc-reset-zero"):
            field = {"gc-active-answer": "answer", "gc-active-nested": "nested_fuel",
                     "gc-active-caught": "caught_exhaustion", "gc-reset-zero": "red_entry_resets"}[case]
            g["active_attempt"][field] = "accepted" if field == "answer" else 0 if field == "red_entry_resets" else False
        elif case == "gc-order":
            g["attempts"].pop(2)
        elif case == "gc-steps":
            g["conv_steps"] += 1
        elif case == "gc-total":
            g["conv_s"] += 1
        elif case == "gc-active-missing":
            g["active_attempt"] = None
        elif case == "gc-key":
            g["key"] = None
        w.add("gc", g)
        if bad:
            with pytest.raises(pr.Refused):
                pr.read_native_capture(w.text())
        else:
            read = pr.read_probe(w.text(), None, record_bytes())
            actual = read["outside_gc"] if case == "gc-outside" else read["declarations"][0]["last_gc"]
            assert actual["attempts"] == g["attempts"] and actual["active_attempt"] == g["active_attempt"]
            if case != "gc-outside":
                assert read["declarations"][0]["censored"] is True
            if g["active_attempt"] and stage.endswith("oracle"):
                assert actual["active_attempt"]["nested_fuel"] is actual["active_attempt"]["caught_exhaustion"] is None
        return
    w = PortfolioLines()
    c = portfolio_call()
    if case == "outside":
        c.update(decl=None, pos=None)
        w.phase_start("checking")
        w.add("convert", c)
        w.phase_end("checking", calls=[c])
        read = pr.read_native_capture(w.text())
        assert read["outside_conversions"] == [{**c, "observer_fault": False, "line": 3, "outside_epoch": 0}]
        return
    if case.startswith("header-"):
        field = case[7:]
        for bad in ((None, "", 0) if field == "ocaml" else (None, 0, "false") if field in (
                "capture", "all", "observer_fault") else (None, True, -1, math.inf, math.nan)):
            text = _format5_mutate(w.text(), "probe", _put(field, value=bad))
            with pytest.raises(pr.Refused):
                pr.read_native_capture(text)
        return
    if case in ("missing-header", "extra-header"):
        text = _format5_mutate(w.text(), "probe", _drop("pid") if case == "missing-header" else _put("extra", value=0))
        with pytest.raises(pr.Refused):
            pr.read_native_capture(text)
        return
    w.decl_start(c["decl"], c["pos"])
    if case == "skip-full":
        c = portfolio_call("full-oracle")
        c["attempts"].pop(3)
    elif case == "skip-short":
        c["attempts"].pop(1)
    elif case == "missing-attempt":
        del c["attempts"][2]["caught_exhaustion"]
    elif case == "missing-convert":
        del c["idx"]
    elif case in ("empty-fuel-why", "missing-fuel-why", "empty-cbn-why"):
        c = portfolio_call("full-oracle", "fuel")
        if case == "empty-cbn-why":
            c["attempts"][1] = portfolio_attempt("short-machine", "CbnFail")
            c["attempts"][1]["why"] = ""
        else:
            c["attempts"][-1]["why"] = None if case == "missing-fuel-why" else ""
    elif case.startswith("number-"):
        field = case[7:]
        for bad in (None, True, -1, math.inf, math.nan):
            # Word deltas are finite floats, not constrained to be nonnegative by §3.
            if bad == -1 and field in ("minor_words", "major_words"):
                continue
            changed = portfolio_call()
            changed["attempts"][2][field] = bad
            v = PortfolioLines()
            v.decl_start(c["decl"], c["pos"])
            v.add("convert", changed)
            with pytest.raises(pr.Refused):
                pr.read_native_capture(v.text())
        return
    elif case.startswith("nonoracle-"):
        c["attempts"][1][case[10:]] = False if case[10:] in ("nested_fuel", "caught_exhaustion") else 0
    else:
        _, path, value = next(row for row in PORTFOLIO_BAD if row[0] == case)
        _put(*path, value=value)(c)
    w.add("convert", c)
    with pytest.raises(pr.Refused):
        pr.read_native_capture(w.text())


def native_row_stream(row="P2-R5", *, seconds=0.125, answer="accepted", caught=False):
    """Synthetic native-row contracts; these are not real-oracle evidence."""
    w = PortfolioLines(capture=True)
    if row in ("P2-R5-bounded", "P2-R8"):
        a = portfolio_attempt("bounded-entry", answer, caught=caught)
        if row == "P2-R8":
            a.update(conv_fuel_bound=32, red_fuel_bound=5)
        a["seconds"] = seconds
        w.add("bounded-entry", {"mode": "bounded-entry", "sample": row + "/main", "pb": "Conv", "oracle": a})
        return w.text(), f"{row} Conv main {answer}\n"
    c = portfolio_call("full-machine" if row == "P2-R9" else "full-oracle", bounded="error")
    if row == "P2-R9":
        c["attempts"][1].update(answer="CbnFail", why="CbnWSteps", steps=1_000_000)
    c["attempts"][2]["seconds"] = seconds
    c["s"] = sum(a["seconds"] for a in c["attempts"])
    c["oracle_s"] = sum(a["seconds"] for a in c["attempts"] if a["stage"].endswith("oracle"))
    w.phase_start("checking")
    w.decl_start(c["decl"], c["pos"])
    w.add("convert", c)
    w.decl_end(c["decl"], c["pos"], calls=[c])
    w.phase_end("checking")
    return w.text(), f"{row} Conv Checked\n"


@pytest.mark.parametrize("row", ["P2-R5", "P2-R5-bounded", "P2-R8", "P2-R9"])
def test_native_rows_require_actual_path_and_answer(row):
    stderr, stdout = native_row_stream(row, caught=row == "P2-R8")
    result = pr.classify_portfolio_row(row, "Conv", stdout, stderr, 0)
    assert result["classification"] == "witness"
    assert result["report_triggers"] == []
    assert pr.classify_portfolio_row(row, "Conv", stdout.replace("Checked", "Refused").replace(
        "accepted", "error"), stderr, 0)["classification"] == "wrong answer"
    if row == "P2-R8":
        stderr, stdout = native_row_stream(row)
        assert pr.classify_portfolio_row(row, "Conv", stdout, stderr, 0)["classification"] == "wrong answer"


@pytest.mark.parametrize("code,text,kind", [
    (124, "", "time"), (137, "", "time"), (2, "Fatal error: exception Out_of_memory\n", "memory"),
    (2, "cannot allocate memory\n", "memory"), (139, "address space limit\n", "memory"),
])
def test_native_cut_never_counts_as_witness(code, text, kind):
    result = pr.classify_portfolio_row("P2-R5", "Conv", "", text, code)
    assert result["classification"] == "cut" and result["cut_kind"] == kind
    assert result["report_triggers"]


#: P2-R9 Conv's real standard error after its probe lines, lines 5-7 of
#: ``native-captures/bet2428-bench-build-03ac9cfe0cf1-vs45s-9ll46/P2-R9-Conv.stderr`` (D build intent 7c800f5d244d, run
#: at the default 8 MiB stack; exit 2, read then as ``wrong answer: unexpected exit 2``).
P2_R9_STACK_OVERFLOW = (
    "Fatal error: exception Stack overflow\n"
    "Raised by primitive operation at PCUICCallByNeedEta.cbn_bh_find in file \"src/pCUICCallByNeedEta.ml\" (inlined), "
    "line 799, characters 2-30\n"
    "Called from PCUICCallByNeedEta.cbn_bh_get in file \"src/pCUICCallByNeedEta.ml\", line 858, characters 8-23\n")


@pytest.mark.parametrize("code,kind,reason", [
    (2, "stack", "stack overflow (exit 2)"), (124, "time", "exit 124"), (137, "time", "exit 137"),
])
def test_native_stack_overflow_is_a_stack_cut(code, kind, reason):
    """OCaml's uncaught `Stack overflow` is a stack cut, a report trigger like the memory cut, never a witness or a
    wrong answer; exit 124/137 stays a time cut."""
    result = pr.classify_portfolio_row("P2-R9", "Conv", "", P2_R9_STACK_OVERFLOW, code)
    assert (result["classification"], result["cut_kind"], result["reason"]) == ("cut", kind, reason)
    assert result["report_triggers"] == [f"P2-R9 Conv main: cut: {reason}"]


def test_native_unrun_and_unexpected_answer_report():
    result = pr.classify_portfolio_row("P2-R9", "Conv", "", "", 125, unrun_reason="clock unreadable")
    assert result["classification"] == "unrun"
    assert "clock unreadable" in result["report_triggers"][0]
    stderr, stdout = native_row_stream("P2-R5-bounded")
    result = pr.classify_portfolio_row("P2-R5-bounded", "Conv", stdout, stderr, 1)
    assert result["classification"] == "wrong answer" and result["report_triggers"]


@pytest.mark.parametrize("row", ["P2-R5-bounded", "P2-R9"])
@pytest.mark.parametrize("seconds,trigger", [(1.0, False), (1.000001, True)])
def test_native_shipping_bounded_one_second_is_report_only(row, seconds, trigger):
    stderr, stdout = native_row_stream(row, seconds=seconds)
    result = pr.classify_portfolio_row(row, "Conv", stdout, stderr, 0)
    assert result["classification"] == "witness"
    assert bool(result["report_triggers"]) == trigger
    assert result["bounded_wall_seconds"] == seconds


def test_native_b09_b10_entry_boundary_contract():
    for row, site in (("B09", "isconv_prog Fix 1"), ("B10", "isconv_prog Fix 2")):
        for sample, red, answer in (("K-1", 13, "fuel"), ("K", 14, "accepted"),
                                    ("K+1", 15, "accepted"), ("default", 2**62, "accepted"),
                                    ("full", 2**62, "accepted")):
            w = PortfolioLines(capture=True)
            a = portfolio_attempt("bounded-entry", answer)
            a.update(conv_fuel_bound=2**62 if sample == "full" else 128, red_fuel_bound=red)
            if answer == "fuel":
                a["why"] = site
            w.add("bounded-entry", {"mode": "bounded-entry", "sample": row + "/" + sample,
                                    "pb": "Conv", "oracle": a})
            result = pr.classify_portfolio_row(row, "Conv", f"{row} Conv {sample} {answer}\n", w.text(), 0,
                                               sample=sample, k=14)
            assert result["classification"] == "witness"
            assert result["attempts"][0]["cpu_s"] == 0.1
            assert not result["report_triggers"]


@pytest.mark.parametrize("value,allowed", [
    ("0\n", True), (str(32 * 2**30), True), (str(32 * 2**30 + 1), False),
    ("", False), ("-1", False), ("1.0", False), ("unreadable", False),
])
def test_native_memory_start_guard(tmp_path, monkeypatch, value, allowed):
    from schedule_probe import native_capture as nc
    path = tmp_path / "memory.current"
    path.write_text(value)
    if value == "unreadable":
        def unreadable(self, *args, **kwargs):
            raise PermissionError("memory reading denied")
        monkeypatch.setattr(Path, "read_text", unreadable)
    gate = nc.memory_gate(path)
    assert gate["allowed"] is allowed
    assert gate["cap_bytes"] == 25769803776
    assert gate["max_current_bytes"] == 34359738368
    if value == "unreadable":
        assert gate["read_error"] == "memory reading denied"


NATIVE_MEMORY_ALLOWED = {"source": "/sys/fs/cgroup/memory.current", "memory_current_bytes": 0, "read_error": None,
                         "cap_bytes": 25769803776, "max_current_bytes": 34359738368, "allowed": True, "reason": None}
NATIVE_CLOCK = {"error": None, "creation_epoch_floor": 0, "deadline_epoch_lower_bound": 14400}
#: row_command's effective limits as its wrapper records them: no core, the 24 GiB address-space cap, then the grade
#: runner's 16 GiB soft and hard stack.
NATIVE_LIMITS = ("core_blocks=0\nas_bytes=25769803776\n"
                 "stack_soft_bytes=17179869184\nstack_hard_bytes=17179869184\n")


def test_native_command_runs_at_the_grade_stack(tmp_path):
    """BET-59's condition 2 (dispatch://BET-2428/comment/70407e2f-bc24-47d6-9af6-26a09ebd5087): every guarded command
    runs at the stack the grade's measurement runner gives the checker, soft = hard = 16 GiB (grading-tools 2f64b738c225,
    setup_gate.STACK_LIMIT_KB, runner.STACK_BYTES), set by prlimit beside the address-space cap; the wrapper records
    the effective soft and hard stack, read from its own process as it reads the address-space cap."""
    from schedule_probe import native_capture as nc
    assert nc.STACK_BYTES == 16 * 2**30 == 17179869184
    command = nc.row_command(tmp_path, {"row": "B09", "pb": "Conv", "sample": "K", "k": 14, "off": True})
    assert command[:9] == ["timeout", "--foreground", "--kill-after=5", "600", "prlimit", "--as=25769803776",
                           "--stack=17179869184:17179869184", "bash", "-c"]
    assert command[10:] == ["native-capture", str(tmp_path / "B09-Conv-K.off.limits.txt"), "./schedule_probe.exe",
                            "B09", "Conv", "K", "14"]
    assert command[9] == (
        "ulimit -c 0 && printf 'core_blocks=%s\\nas_bytes=%s\\nstack_soft_bytes=%s\\nstack_hard_bytes=%s\\n' "
        '"$(ulimit -c)" "$(prlimit --pid $$ --as --noheadings --raw --output SOFT)" '
        '"$(prlimit --pid $$ --stack --noheadings --raw --output SOFT)" '
        '"$(prlimit --pid $$ --stack --noheadings --raw --output HARD)" > "$1" && shift && exec "$@"')


@pytest.mark.parametrize("limits,established", [
    (NATIVE_LIMITS, True),
    (None, False),
    ("core_blocks=0\nas_bytes=25769803776\n", False),
    ("core_blocks=0\nas_bytes=25769803776\nstack_soft_bytes=17179869184\n", False),
    ("core_blocks=0\nas_bytes=25769803776\nstack_soft_bytes=8388608\nstack_hard_bytes=17179869184\n", False),
    ("core_blocks=0\nas_bytes=25769803776\nstack_soft_bytes=17179869184\nstack_hard_bytes=unlimited\n", False),
    ("core_blocks=0\nas_bytes=25769803776\nstack_soft_bytes=17179869185\nstack_hard_bytes=17179869185\n", False),
], ids=["grade stack", "absent", "no stack lines", "no hard stack", "8 MiB soft", "unlimited hard", "another value"])
def test_native_limits_require_the_grade_stack(tmp_path, monkeypatch, limits, established):
    """A completed command's limits file must be exactly NATIVE_LIMITS: one without the stack lines (the form before
    BET-59's condition 2), or with another soft or hard stack, gives `effective process limits not established`."""
    from schedule_probe import native_capture as nc
    capture = tmp_path / "capture"
    capture.mkdir()
    monkeypatch.setattr(nc, "memory_gate", lambda: dict(NATIVE_MEMORY_ALLOWED))
    monkeypatch.setattr(nc.time, "time_ns", lambda: 1_000_000_000_000)
    monkeypatch.setattr(nc, "upload_file", lambda path, prefix: None)

    def execute(root, folder, stem, env, command):
        stderr, stdout = native_row_stream()
        (folder / (stem + ".stderr")).write_text(stderr)
        (folder / (stem + ".stdout")).write_text(stdout)
        if limits is not None:
            (folder / (stem + ".limits.txt")).write_text(limits)
        return 0
    monkeypatch.setattr(nc, "execute", execute)
    spec = {"row": "P2-R5", "pb": "Conv", "sample": "main", "k": None, "off": False}
    record = nc.capture_command(tmp_path, capture, spec, {}, NATIVE_CLOCK, "gs://bucket/native")
    assert (record["state"], record["effective_limits"]) == ("completed", limits)
    result = record["classification"]
    if established:
        assert (result["classification"], result["report_triggers"]) == ("witness", [])
    else:
        assert (result["classification"], result["reason"]) == (
            "wrong answer", "effective process limits not established")
        assert result["report_triggers"] == ["P2-R5-Conv: effective process limits not established"]


#: NATIVE_LIMITS at the default 8 MiB soft stack, and at the pod's 2 GiB address-space cap.
NATIVE_LIMITS_8_MIB_STACK = NATIVE_LIMITS.replace("stack_soft_bytes=17179869184", "stack_soft_bytes=8388608")
NATIVE_LIMITS_2_GIB_AS = NATIVE_LIMITS.replace("as_bytes=25769803776", "as_bytes=2147483648")
NATIVE_OUT_OF_MEMORY = "Fatal error: exception Out_of_memory\n"


@pytest.mark.parametrize("code,stderr,kind,reason,limits,established", [
    (2, P2_R9_STACK_OVERFLOW, "stack", "stack overflow (exit 2)", NATIVE_LIMITS, True),
    (2, P2_R9_STACK_OVERFLOW, "stack", "stack overflow (exit 2)", NATIVE_LIMITS_8_MIB_STACK, False),
    (2, P2_R9_STACK_OVERFLOW, "stack", "stack overflow (exit 2)", None, False),
    (2, NATIVE_OUT_OF_MEMORY, "memory", "allocation failure (exit 2)", NATIVE_LIMITS, True),
    (2, NATIVE_OUT_OF_MEMORY, "memory", "allocation failure (exit 2)", NATIVE_LIMITS_2_GIB_AS, False),
    (124, "", "time", "exit 124", NATIVE_LIMITS, True),
    (137, "", "time", "exit 137", NATIVE_LIMITS, True),
    (124, "", "time", "exit 124", None, False),
    (137, "", "time", "exit 137", NATIVE_LIMITS_8_MIB_STACK, False),
], ids=["stack cut", "overflow at 8 MiB", "overflow without limits", "memory cut", "memory cut at 2 GiB",
        "time cut 124", "time cut 137", "124 without limits", "137 at 8 MiB"])
def test_native_cut_stands_only_at_the_grade_limits(tmp_path, monkeypatch, code, stderr, kind, reason, limits,
                                                    established):
    """A cut is the guarded command's ending only at NATIVE_LIMITS. P2-R9's real Stack overflow at the recorded 16 GiB
    stack is a stack cut, and an allocation failure at the recorded 24 GiB cap a memory cut; at another stack or cap,
    or with no limits file, each is `wrong answer` (`effective process limits not established`, no cut kind), the
    classifier's cut trigger followed by the limits one. A time cut (exit 124/137) is held to the same rule: the
    wrapper writes the file before it executes the checker, so a command that timeout ends at ROW_LIMIT has it."""
    from schedule_probe import native_capture as nc
    capture = tmp_path / "capture"
    capture.mkdir()
    monkeypatch.setattr(nc, "memory_gate", lambda: dict(NATIVE_MEMORY_ALLOWED))
    monkeypatch.setattr(nc.time, "time_ns", lambda: 1_000_000_000_000)
    monkeypatch.setattr(nc, "upload_file", lambda path, prefix: None)

    def execute(root, folder, stem, env, command):
        (folder / (stem + ".stderr")).write_text(stderr)
        (folder / (stem + ".stdout")).write_text("")
        if limits is not None:
            (folder / (stem + ".limits.txt")).write_text(limits)
        return code
    monkeypatch.setattr(nc, "execute", execute)
    spec = {"row": "P2-R9", "pb": "Conv", "sample": "main", "k": None, "off": False}
    record = nc.capture_command(tmp_path, capture, spec, {}, NATIVE_CLOCK, "gs://bucket/native")
    assert (record["state"], record["exit"], record["effective_limits"]) == ("completed", code, limits)
    result = record["classification"]
    cut_trigger = f"P2-R9 Conv main: cut: {reason}"
    if established:
        assert (result["classification"], result["cut_kind"], result["reason"]) == ("cut", kind, reason)
        assert result["report_triggers"] == [cut_trigger]
    else:
        assert (result["classification"], result["cut_kind"], result["reason"]) == (
            "wrong answer", None, "effective process limits not established")
        assert result["report_triggers"] == [cut_trigger, "P2-R9-Conv: effective process limits not established"]


@pytest.mark.parametrize("spare,allowed", [(1, True), (0, True), (-1, False)])
def test_native_time_left_refuses_before_launch(tmp_path, monkeypatch, spare, allowed):
    """capture_command's own start check: a guarded command starts when now + ROW_LIMIT + NATIVE_TAIL + TIMEOUT_NEED
    is within the conservative deadline, exactly that much included; one second less leaves it unrun with the window's
    reason, nothing runs, and none of its files is uploaded on its own (capture_guarded bundles them)."""
    from schedule_probe import native_capture as nc
    capture = tmp_path / "capture"
    capture.mkdir()
    executed, uploaded = [], []
    monkeypatch.setattr(nc, "memory_gate", lambda: dict(NATIVE_MEMORY_ALLOWED))
    monkeypatch.setattr(nc.time, "time_ns", lambda: 1_000_000_000_000)
    monkeypatch.setattr(nc, "upload_file", lambda path, prefix: uploaded.append(path.name))

    def execute(root, folder, stem, env, command):
        executed.append(stem)
        stderr, stdout = native_row_stream()
        (folder / (stem + ".stderr")).write_text(stderr)
        (folder / (stem + ".stdout")).write_text(stdout)
        (folder / (stem + ".limits.txt")).write_text(NATIVE_LIMITS)
        return 0
    monkeypatch.setattr(nc, "execute", execute)
    # time_ns gives the start check's now = 1000.
    clock = {"error": None, "creation_epoch_floor": 0,
             "deadline_epoch_lower_bound": 1000 + 600 + nc.NATIVE_TAIL + nc.TIMEOUT_NEED + spare}
    spec = {"row": "P2-R5", "pb": "Conv", "sample": "main", "k": None, "off": False}
    record = nc.capture_command(tmp_path, capture, spec, {}, clock, "gs://bucket/native")
    window = record["window"]
    assert (window["whole_process_limit_seconds"], window["upload_margin_seconds"], window["remaining_seconds"]) == (
        600, nc.NATIVE_TAIL + nc.TIMEOUT_NEED, 600 + spare)
    assert window["allowed"] is allowed
    assert executed == (["P2-R5-Conv"] if allowed else [])
    assert (record["state"], record["reason"]) == (("completed", None) if allowed else (
        "unrun", "unrun: whole-process limit does not fit before conservative deadline minus upload margin"))
    assert uploaded == ([f"P2-R5-Conv{suffix}" for suffix in (".exit", ".limits.txt", ".record.json", ".stderr",
                                                               ".stdout", ".sha256.txt")] if allowed else [])


def _native_copy(nc):
    """native_capture executed again from its file into a module of its own, reading timeout_path as it is now."""
    import importlib.util
    spec = importlib.util.spec_from_file_location("native_capture_terms_copy", nc.__file__)
    copy = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(copy)
    assert copy.tp is nc.tp
    return copy


def test_native_time_terms_are_derived_from_timeout_path(monkeypatch):
    """TIMEOUT_NEED and NATIVE_TAIL are computed, not copied. TIMEOUT_NEED = readback 30 + start 60 + three uploads
    (source-sha256.txt and both AUTHORITY_FILES) of 30 + timeout_c_24's 90 + its seven receipt uploads of 30 +
    timeout_c_40's 90 + the 900 s upload margin + 1 rounding second = 1471. NATIVE_TAIL = 5 KILL grace + (six own
    uploads, one bundle, two final files, build.sh's four) of 30 + 30 local = 425. A copy of the module loaded while
    timeout_path gives the C rows other limits, another margin, one more authority file or one more row file moves
    TIMEOUT_NEED by exactly that much (the last C row's own uploads lie in the margin; the F and law rows not at all),
    and its window accepts its own terms and refuses the module's."""
    from schedule_probe import native_capture as nc
    assert (nc.UPLOAD_SECONDS, nc.KILL_AFTER, nc.ROW_LIMIT) == (30, 5, 600)
    assert nc.TIMEOUT_NEED == 30 + 60 + 3 * 30 + 90 + 7 * 30 + 90 + 900 + 1 == 1471
    assert nc.NATIVE_TAIL == 5 + (6 + 1 + 2 + 4) * 30 + 30 == 425
    assert nc.NATIVE_LATEST_START == 14400 - nc.TIMEOUT_NEED - 15 * nc.UPLOAD_SECONDS - nc.NATIVE_LOCAL_SECONDS
    tp = nc.tp
    monkeypatch.setattr(tp, "ROW_LIMITS", {**tp.ROW_LIMITS, tp.C_ROWS[0]: 100, tp.C_ROWS[1]: 130, tp.F_ROW: 1,
                                           tp.LAW_ROWS[0]: 1})
    assert _native_copy(nc).TIMEOUT_NEED == 1471 + 10 + 40
    monkeypatch.setattr(tp, "UPLOAD_MARGIN", 1000)
    assert _native_copy(nc).TIMEOUT_NEED == 1471 + 10 + 40 + 100
    monkeypatch.setattr(tp, "AUTHORITY_FILES", (*tp.AUTHORITY_FILES, "another-authority.json"))
    assert _native_copy(nc).TIMEOUT_NEED == 1471 + 10 + 40 + 100 + 30
    row_files = tp._row_files
    monkeypatch.setattr(tp, "_row_files", lambda row, core_limit: row_files(row, core_limit) | {row + ".another"})
    copy = _native_copy(nc)
    assert copy.TIMEOUT_NEED == 1471 + 10 + 40 + 100 + 30 + 30
    assert copy.NATIVE_TAIL == nc.NATIVE_TAIL
    assert copy.NATIVE_LATEST_START == nc.NATIVE_LATEST_START - (copy.TIMEOUT_NEED - nc.TIMEOUT_NEED)
    assert copy.command_window(NATIVE_CLOCK, now=1000, limit=600, tail=copy.NATIVE_TAIL,
                               need=copy.TIMEOUT_NEED)["allowed"] is True
    assert copy.command_window(NATIVE_CLOCK, now=1000, limit=600, tail=nc.NATIVE_TAIL,
                               need=nc.TIMEOUT_NEED)["reason"] == "unrun: missing or invalid Timeout need"
    # A row ordered before the last C row is waited for in full: the F row's 1 s and its nine receipt uploads (its
    # seven row files, the added one and the receipt).
    monkeypatch.setattr(tp, "ROWS", (tp.C_ROWS[0], tp.F_ROW, tp.C_ROWS[1], *tp.LAW_ROWS))
    assert _native_copy(nc).TIMEOUT_NEED == copy.TIMEOUT_NEED + 1 + 9 * 30


def test_native_transfer_bound_is_every_transfer_s(tmp_path, monkeypatch):
    """UPLOAD_SECONDS is the bound of the command every native transfer and every C row receipt upload runs under:
    timeout's TERM at 25 s and its KILL KILL_AFTER later; a guarded command is killed KILL_AFTER after ROW_LIMIT."""
    import types
    from schedule_probe import native_capture as nc
    argv = []
    fake = types.SimpleNamespace(run=lambda command, **kwargs: argv.append(command) or
                                 types.SimpleNamespace(returncode=0))
    monkeypatch.setattr(nc, "subprocess", fake)
    monkeypatch.setattr(nc.tp, "subprocess", fake)
    nc.upload_file(tmp_path / "a", "gs://b/native")
    nc.download("gs://b/a", tmp_path / "a")
    nc.tp._upload_file(tmp_path / "a", "gs://b/timeout")
    assert [command[:4] for command in argv] == [nc.UPLOAD_TIMEOUT] * 3
    assert nc.UPLOAD_TIMEOUT == ["timeout", "--foreground", f"--kill-after={nc.KILL_AFTER}",
                                 str(nc.UPLOAD_SECONDS - nc.KILL_AFTER)]
    command = nc.row_command(tmp_path, {"row": "P2-R5", "pb": "Conv", "sample": "main", "k": None, "off": False})
    assert command[:4] == ["timeout", "--foreground", f"--kill-after={nc.KILL_AFTER}", str(nc.ROW_LIMIT)]


@pytest.mark.parametrize("refusal", [None, "memory", "clock", "upload"])
def test_native_command_guards_and_immediate_upload(tmp_path, monkeypatch, refusal):
    """A started command, and one the memory gate or an earlier upload failure leaves unrun, uploads its own files and
    receipt at once; one the time gate (here an unknown clock) refuses uploads nothing on its own."""
    from schedule_probe import native_capture as nc
    capture = tmp_path / "capture"
    capture.mkdir()
    events = []
    memory = nc.memory_gate(tmp_path / "missing")
    if refusal != "memory":
        memory.update(allowed=True, memory_current_bytes=0, read_error=None, reason=None)
    monkeypatch.setattr(nc, "memory_gate", lambda: memory)
    monkeypatch.setattr(nc.time, "time_ns", lambda: 1_000_000_000_000)
    monkeypatch.setattr(nc, "upload_file", lambda path, prefix: events.append(("upload", path.name)))
    def execute(root, folder, stem, env, command):
        events.append(("execute", stem))
        stderr, stdout = native_row_stream()
        (folder / (stem + ".stderr")).write_text(stderr)
        (folder / (stem + ".stdout")).write_text(stdout)
        (folder / (stem + ".limits.txt")).write_text(NATIVE_LIMITS)
        return 0
    monkeypatch.setattr(nc, "execute", execute)
    clock = {"error": "missing readback"} if refusal == "clock" else {
        "error": None, "creation_epoch_floor": 0, "deadline_epoch_lower_bound": 14400}
    spec = {"row": "P2-R5", "pb": "Conv", "sample": "main", "k": None, "off": False}
    result = nc.capture_command(tmp_path, capture, spec, {}, clock, "gs://bucket/native",
                                block_reason="earlier upload failed" if refusal == "upload" else None)
    assert result["state"] == ("completed" if refusal is None else "unrun")
    assert any(e == ("execute", "P2-R5-Conv") for e in events) == (refusal is None)
    if refusal == "clock":
        assert events == []
        assert (capture / "P2-R5-Conv.sha256.txt").is_file()
    else:
        assert events[-1] == ("upload", "P2-R5-Conv.sha256.txt")
        assert ("upload", "P2-R5-Conv.record.json") in events
        assert ("upload", "P2-R5-Conv.stderr") in events
    command = result["command"]
    assert command[:7] == ["timeout", "--foreground", "--kill-after=5", "600", "prlimit", "--as=25769803776",
                           "--stack=17179869184:17179869184"]
    assert "ulimit -c 0" in command[9]
    if refusal:
        assert result["exit"] == 125 and result["classification"]["classification"] == "unrun"


NATIVE_BUILD = "results/BET-2428/bench/build-outputs/" + "1" * 40 + "-p2-capture"
NATIVE_CORE = f"gs://theorem-build-io/{NATIVE_BUILD}/complete.json"
NATIVE_HASHES = f"gs://theorem-build-io/{NATIVE_BUILD}/attempts/core1/core-sha256.txt"


def native_core(tmp_path, bucket, store, monkeypatch, stack_cuts=None):
    """D's core attempt as build.sh's work publishes it: ``publication.publish`` over the artifacts, whose
    core-sha256.txt holds ``sha256sum PATH`` of each at its pod path, among them the stack-cut record ``stack_cuts``
    (none by default), which the checkpoint reads where build.sh left it (native_core_stack_cuts). The runner's
    downloads read that bucket. Returns the receipt the checkpoint must record and the list of URIs downloaded."""
    import publication
    import test_publication as tpub
    from schedule_probe import native_capture as nc
    artifacts = tpub.files(tmp_path, "core")
    raw = tmp_path / "core" / "raw-sha256.txt"
    raw.write_text("earlier capture hashes\n")
    artifacts["schedule-probe/raw-sha256.txt"] = raw
    record = NO_STACK_CUTS if stack_cuts is None else stack_cuts
    cuts = native_core_stack_cuts(tmp_path)
    cuts.write_bytes(pr.stack_cut_bytes(record))
    artifacts["stack-cuts.json"] = cuts
    pod = {name: "/scratch/out/" + name for name in artifacts} | {"metarocq.tar.gz": "/scratch/metarocq.tar.gz"}
    hashes = tmp_path / "core" / "core-sha256.txt"
    hashes.write_text("".join(f"{hashlib.sha256(path.read_bytes()).hexdigest()}  {pod[name]}\n"
                              for name, path in artifacts.items()))
    artifacts["core-sha256.txt"] = hashes
    publication.publish(tpub.Store(bucket), NATIVE_BUILD, "build.json", tpub.COMMIT, artifacts, attempt="core1")
    downloads = []

    def download(uri, path):
        downloads.append(uri)
        name = uri.removeprefix("gs://theorem-build-io/")
        nc.tp._require(name in store, f"download of {uri} failed (exit 1)")
        path.write_bytes(store[name])
    monkeypatch.setattr(nc, "download", download)
    receipt = {"core_reference": NATIVE_CORE, "attempt": "core1", "commit": tpub.COMMIT, "error": None,
               "sha256": {"metarocq.tar.gz": hashlib.sha256(artifacts["metarocq.tar.gz"].read_bytes()).hexdigest(),
                          "schedule-probe/raw-sha256.txt": hashlib.sha256(raw.read_bytes()).hexdigest(),
                          "stack-cuts.json": hashlib.sha256(cuts.read_bytes()).hexdigest()},
               "stack_cuts": record}
    return receipt, downloads


def native_core_stack_cuts(tmp_path):
    """Where native_core's build left its stack-cuts.json, the path p2_native_rows gives as BET2428_NATIVE_STACK_CUTS
    ($OUT/stack-cuts.json in the Job)."""
    return tmp_path / "core" / "stack-cuts.json"


def native_runner(tmp_path, monkeypatch, bucket, store, stack_cuts=None):
    """capture_guarded's H1 inputs: a create readback whose clock leaves time, memory under the start bound, D's
    published core attempt (native_core, with ``stack_cuts``), its commit and an upload log; returns (module, capture,
    environment, events, receipt)."""
    import test_publication as tpub
    from schedule_probe import native_capture as nc
    capture = tmp_path / "capture"
    capture.mkdir()
    (capture / "job-created.json").write_text("{}\n")
    clock = {"error": None, "job": "job", "intent": "0123456789ab",
             "creation_epoch_floor": 0, "deadline_epoch_lower_bound": 14400}
    monkeypatch.setattr(nc.tp, "job_clock", lambda *args, **kwargs: clock)
    monkeypatch.setattr(nc.time, "time_ns", lambda: 1000_000_000_000)
    monkeypatch.setattr(nc, "memory_gate", lambda: {
        "source": "/sys/fs/cgroup/memory.current", "memory_current_bytes": 0, "read_error": None,
        "cap_bytes": nc.CAP_BYTES, "max_current_bytes": nc.MAX_CURRENT, "allowed": True, "reason": None})
    receipt, _ = native_core(tmp_path, bucket, store, monkeypatch, stack_cuts)
    events = []
    monkeypatch.setattr(nc, "upload_file", lambda path, prefix: events.append(("upload", path.name)))
    env = {"HOST": "H1", "P2_CAPTURE": "1", "BET2428_PROBE": "1", "BET2428_PROBE_ALL": "1",
           "BET2428_NATIVE_CORE_REFERENCE": NATIVE_CORE, "BET2428_NATIVE_EXPECTED_COMMIT": tpub.COMMIT,
           "BET2428_NATIVE_UPLOAD_PREFIX": f"gs://theorem-build-io/{NATIVE_BUILD}/native-captures/pod",
           "BET2428_NATIVE_STACK_CUTS": str(native_core_stack_cuts(tmp_path))}
    return nc, capture, env, events, receipt


def write_native_witness(folder, stem, env, command, *, seconds=0.125):
    """A guarded command's synthetic witness output (a protocol contract, not real-oracle evidence)."""
    row, pb, sample = command[13:16]
    if row.startswith("P2"):
        stderr, stdout = native_row_stream(row, caught=row == "P2-R8", seconds=seconds)
        stderr, stdout = stderr.replace("Conv", pb), stdout.replace("Conv", pb)
    else:
        w, stdout = PortfolioLines(capture=True), ""
        for n in range(128) if sample == "search" else (None,):
            label = f"search/{n}" if n is not None else sample
            red = n if n is not None else {"K-1": 1, "K": 2, "K+1": 3, "default": 2**62, "full": 2**62}[sample]
            answer = "fuel" if red < 2 else "accepted"
            a = portfolio_attempt("bounded-entry", answer)
            a.update(conv_fuel_bound=2**62 if sample == "full" else 128, red_fuel_bound=red,
                     conversion_depth=0, reduction_depth=0, conversion_units=0, reduction_units=0)
            if answer == "fuel":
                a["why"] = f"isconv_prog Fix {1 if row == 'B09' else 2}"
            w.add("bounded-entry", {"mode": "bounded-entry", "sample": row + "/" + label, "pb": pb, "oracle": a})
            stdout += f"{row} {pb} {label} {answer}\n"
        if sample == "search":
            stdout += f"{row} {pb} K 2\n"
        stderr = w.text()
    (folder / (stem + ".stdout")).write_text(stdout)
    (folder / (stem + ".stderr")).write_text(stderr if env.get("BET2428_PROBE") == "1" else "")
    (folder / (stem + ".limits.txt")).write_text(NATIVE_LIMITS)
    return 0


def test_native_checkpoint_records_the_published_core_attempt_and_uploads_no_archive(tmp_path, monkeypatch, bucket,
                                                                                     store):
    import test_publication as tpub
    from schedule_probe import native_capture as nc
    capture = tmp_path / "capture"
    capture.mkdir()
    receipt, downloads = native_core(tmp_path, bucket, store, monkeypatch)
    events = []
    monkeypatch.setattr(nc, "upload_file", lambda path, prefix: events.append((path.name, prefix)))
    assert nc.checkpoint(capture, NATIVE_CORE, tpub.COMMIT, "gs://b/native", str(native_core_stack_cuts(tmp_path))) == (
        receipt)
    assert json.loads((capture / "before-native.json").read_text()) == receipt
    assert downloads == [NATIVE_CORE, NATIVE_HASHES]
    assert events == [(name, "gs://b/native") for name in ("core-complete.json", "core-sha256.txt", "before-native.json")]
    assert nc.GUARDED_ROWS[:4] == ("P2-R5", "P2-R5-bounded", "P2-R8", "P2-R9")


def test_native_checkpoint_carries_the_core_stack_cuts(tmp_path, monkeypatch, bucket, store):
    """Option A's rules (3) and (4) for the guarded rows: a core whose stack-cuts.json lists a stack cut is no full
    pass, and a stack cut is no witness. The checkpoint reads the record that build.sh leaves at
    BET2428_NATIVE_STACK_CUTS, with no further transfer, holds it to the published core-sha256.txt's digest and
    records it in before-native.json; native-report.json and the reader give one `stack cut: <folder> <stem>` report
    trigger each, before the commands' own, and capture_guarded exits 1 though every command is a witness. A receipt
    whose list is not the published record is refused."""
    cuts = {"schedule-probe": ["P2-R2-Conv"], "schedule-probe-gc": ["gc-full-Cumul.cap", "gc-full-Cumul.end"]}
    nc, capture, env, events, receipt = native_runner(tmp_path, monkeypatch, bucket, store, cuts)
    monkeypatch.setattr(nc, "execute", lambda root, folder, stem, env, command:
                        write_native_witness(folder, stem, env, command))
    assert nc.capture_guarded(tmp_path, capture, env) == 1
    triggers = ["stack cut: schedule-probe P2-R2-Conv", "stack cut: schedule-probe-gc gc-full-Cumul.cap",
                "stack cut: schedule-probe-gc gc-full-Cumul.end"]
    before = json.loads((capture / "before-native.json").read_text())
    assert before == receipt and before["stack_cuts"] == cuts
    report = json.loads((capture / "native-report.json").read_text())
    assert report["report_triggers"] == triggers
    assert {r["classification"]["classification"] for r in report["commands"]} == {"witness"}
    read = nc.read_capture(capture)
    assert (read["core_stack_cuts"], read["report_triggers"]) == (cuts, triggers)
    assert {r["classification"] for r in read["commands"]} == {"witness"}
    names = set(nc.tp._manifest(capture / "native-raw-sha256.txt"))
    (capture / "before-native.json").write_text(json.dumps({**before, "stack_cuts": NO_STACK_CUTS}))
    nc.tp._write_hashes(capture, names, "native-raw-sha256.txt")
    with pytest.raises(nc.tp.Refused, match=r"^stack-cuts\.json differs from core-sha256\.txt$"):
        nc.read_capture(capture)


def test_native_reader_reports_no_stack_cut_of_a_core_without_one(tmp_path, monkeypatch, bucket, store):
    """A core whose stack-cuts.json lists none adds no trigger: a capture of witnesses exits 0, and the reader gives
    the empty record."""
    nc, capture, env, events, receipt = native_runner(tmp_path, monkeypatch, bucket, store)
    monkeypatch.setattr(nc, "execute", lambda root, folder, stem, env, command:
                        write_native_witness(folder, stem, env, command))
    assert nc.capture_guarded(tmp_path, capture, env) == 0
    read = nc.read_capture(capture)
    assert (read["core_stack_cuts"], read["report_triggers"]) == (NO_STACK_CUTS, [])



def _complete_change(field, value):
    def change(store, env):
        key = f"{NATIVE_BUILD}/complete.json"
        reference = json.loads(store[key])
        reference[field] = value(reference[field])
        store[key] = json.dumps(reference).encode()
    return change


def _complete_edit(edit):
    def change(store, env):
        key = f"{NATIVE_BUILD}/complete.json"
        reference = json.loads(store[key])
        edit(reference)
        store[key] = json.dumps(reference).encode()
    return change


#: Each way a complete.json can leave publication.check_reference's form for D's build.json and commit, as an edit of
#: the reference publish wrote, with the refusal that names it.
OTHER_COMMIT = "2" * 40
REFERENCE_FORM_FAULTS = {
    "no commit": (lambda ref: ref.pop("commit"), f"{NATIVE_CORE}: reference has another form"),
    "another commit": (lambda ref: ref.update(commit=OTHER_COMMIT),
                       f"{NATIVE_CORE}: reference is of commit {OTHER_COMMIT}, not {'1' * 40}"),
    "build.json not listed": (lambda ref: ref.update(files=[f for f in ref["files"] if f != "build.json"]),
                              f"{NATIVE_CORE}: reference has another form"),
    "extra key": (lambda ref: ref.update(extra=1), f"{NATIVE_CORE}: reference has another form"),
    "another format": (lambda ref: ref.update(format=2), f"{NATIVE_CORE}: reference has another form"),
    "another marker": (lambda ref: ref.update(marker="plugin.json"), f"{NATIVE_CORE}: reference has another form"),
}


def _hashes_change(edit):
    def change(store, env):
        key = f"{NATIVE_BUILD}/attempts/core1/core-sha256.txt"
        store[key] = edit(store[key].decode()).encode()
    return change


ARCHIVE_LINE = re.compile(r"^[0-9a-f]{64}  /scratch/metarocq\.tar\.gz\n", re.M)
STACK_CUT_LINE = re.compile(r"^[0-9a-f]{64}  /scratch/out/stack-cuts\.json\n", re.M)


def _stack_cut_file(change):
    """A fault that changes the stack-cuts.json build.sh left at BET2428_NATIVE_STACK_CUTS."""
    def fault(store, env):
        change(Path(env["BET2428_NATIVE_STACK_CUTS"]))
    return fault


NATIVE_CORE_FAULTS = {
    "unset": (lambda store, env: env.pop("BET2428_NATIVE_CORE_REFERENCE"), "missing or invalid core reference"),
    "not complete.json": (lambda store, env: env.update(BET2428_NATIVE_CORE_REFERENCE=NATIVE_CORE.replace(
        "complete.json", "build.json")), "missing or invalid core reference"),
    "reference absent": (lambda store, env: store.pop(f"{NATIVE_BUILD}/complete.json"),
                         f"download of {NATIVE_CORE} failed (exit 1)"),
    "reference not JSON": (lambda store, env: store.update({f"{NATIVE_BUILD}/complete.json": b"not json\n"}),
                           "Expecting value: line 1 column 1 (char 0)"),
    **{name: (_complete_edit(edit), reason) for name, (edit, reason) in REFERENCE_FORM_FAULTS.items()},
    "expected commit unset": (lambda store, env: env.pop("BET2428_NATIVE_EXPECTED_COMMIT"),
                              "missing expected build commit"),
    "expected commit malformed": (lambda store, env: env.update(BET2428_NATIVE_EXPECTED_COMMIT="HEAD"),
                                  f"{NATIVE_CORE}: expected commit 'HEAD' is not 40 lower-case hex"),
    "archive not listed": (_complete_change("files", lambda files: [f for f in files if f != "metarocq.tar.gz"]),
                           f"{NATIVE_CORE}: reference has another form"),
    "raw hashes not listed": (_complete_change("files", lambda files: [
        f for f in files if f != "schedule-probe/raw-sha256.txt"]),
        f"{NATIVE_CORE}: attempt core1 lists no schedule-probe/raw-sha256.txt"),
    "unsafe attempt": (_complete_change("attempt", lambda _: "../core1"), f"{NATIVE_CORE}: reference has another form"),
    "core hashes not listed": (_complete_change("files", lambda files: [f for f in files if f != "core-sha256.txt"]),
                               f"{NATIVE_CORE}: attempt core1 lists no core-sha256.txt"),
    "core hashes absent": (lambda store, env: store.pop(f"{NATIVE_BUILD}/attempts/core1/core-sha256.txt"),
                           f"download of {NATIVE_HASHES} failed (exit 1)"),
    "archive line absent": (_hashes_change(lambda text: ARCHIVE_LINE.sub("", text)),
                            "core-sha256.txt lacks metarocq.tar.gz"),
    "duplicate archive line": (_hashes_change(lambda text: text + ARCHIVE_LINE.search(text).group()),
                               "core-sha256.txt:7: duplicate path /scratch/metarocq.tar.gz"),
    "malformed line": (_hashes_change(lambda text: "not a SHA-256 line\n" + text),
                       "core-sha256.txt:1: malformed SHA-256 entry"),
    "stack-cut record unset": (lambda store, env: env.pop("BET2428_NATIVE_STACK_CUTS"),
                               "missing core stack-cut record"),
    "stack-cut record absent": (_stack_cut_file(Path.unlink),
                                "core stack-cut record unreadable (No such file or directory)"),
    "stack-cut record of other bytes": (_stack_cut_file(lambda path: path.write_bytes(pr.stack_cut_bytes(
        {**NO_STACK_CUTS, "schedule-probe": ["P2-R2-Conv"]}))), "stack-cuts.json differs from core-sha256.txt"),
    "stack-cut record not listed": (_complete_change("files", lambda files: [
        f for f in files if f != "stack-cuts.json"]), f"{NATIVE_CORE}: attempt core1 lists no stack-cuts.json"),
    "stack-cut line absent": (_hashes_change(lambda text: STACK_CUT_LINE.sub("", text)),
                              "core-sha256.txt lacks stack-cuts.json"),
}


@pytest.mark.parametrize("fault", NATIVE_CORE_FAULTS)
def test_native_missing_core_reference_leaves_every_command_unrun(tmp_path, monkeypatch, bucket, store, fault):
    """A missing, unreadable or malformed core reference or core-sha256.txt, or a reference that is not publication's
    form of D's build.json and commit, blocks all 60 guarded commands as unrun with that reason; none starts,
    before-native.json records the reason, the context records the expected commit, and the reader accepts the
    unrun capture."""
    nc, capture, env, events, _ = native_runner(tmp_path, monkeypatch, bucket, store)
    change, reason = NATIVE_CORE_FAULTS[fault]
    change(store, env)

    def execute(root, folder, stem, env, command):
        pytest.fail("a guarded command started without D's core reference")
    monkeypatch.setattr(nc, "execute", execute)
    assert nc.capture_guarded(tmp_path, capture, env) == 1
    error = "core reference not established: " + reason
    assert json.loads((capture / "before-native.json").read_text()) == {
        "core_reference": env.get("BET2428_NATIVE_CORE_REFERENCE"), "error": error}
    records = [json.loads(path.read_text()) for path in sorted(capture.glob("*.record.json"))]
    assert len(records) == 60
    assert {(r["state"], r["reason"], r["exit"]) for r in records} == {("unrun", error, 125)}
    assert events.index(("upload", "before-native.json")) < events.index(("upload", "P2-R5-Conv.record.json"))
    context = json.loads((capture / "native-context.json").read_text())
    assert context["expected_commit"] == env.get("BET2428_NATIVE_EXPECTED_COMMIT")
    report = nc.read_capture(capture)
    assert len(report["commands"]) == 60
    assert {r["classification"] for r in report["commands"]} == {"unrun"}


@pytest.mark.parametrize("fault", [None, "another commit", "core hashes absent"])
def test_native_reader_reports_verified_core_identity(tmp_path, monkeypatch, bucket, store, fault):
    """Only a verified core receipt supplies the report's build identity; a reference or hash download failure
    leaves both identity fields null and preserves the receipt's error."""
    nc, capture, env, _, receipt = native_runner(tmp_path, monkeypatch, bucket, store)
    error = None
    if fault is not None:
        change, reason = NATIVE_CORE_FAULTS[fault]
        change(store, env)
        error = "core reference not established: " + reason
    monkeypatch.setattr(nc, "execute", lambda root, folder, stem, env, command:
                        write_native_witness(folder, stem, env, command))
    assert nc.capture_guarded(tmp_path, capture, env) == int(fault is not None)
    report = nc.read_capture(capture)
    assert {key: report[key] for key in ("core_commit", "core_attempt", "core_error")} == {
        "core_commit": receipt["commit"] if error is None else None,
        "core_attempt": receipt["attempt"] if error is None else None,
        "core_error": error}


@pytest.mark.parametrize("change,reason", [
    ("receipt archive hash", "core reference receipt differs from retained core reference"),
    ("retained core hashes", "core reference receipt differs from retained core reference"),
    ("retained reference unbound", "missing hash-bound core reference"),
    ("receipt error", "native command started without core reference"),
    ("context reference", "native core reference differs from capture context"),
])
def test_native_reader_verifies_the_recorded_core_reference(tmp_path, monkeypatch, bucket, store, change, reason):
    nc, capture, env, events, receipt = native_runner(tmp_path, monkeypatch, bucket, store)
    monkeypatch.setattr(nc, "execute", lambda root, folder, stem, env, command:
                        write_native_witness(folder, stem, env, command))
    assert nc.capture_guarded(tmp_path, capture, env) == 0
    assert nc.read_capture(capture)["report_triggers"] == []
    names = set(nc.tp._manifest(capture / "native-raw-sha256.txt"))
    before = capture / "before-native.json"
    if change == "receipt archive hash":
        before.write_text(json.dumps({**receipt, "sha256": {**receipt["sha256"], "metarocq.tar.gz": "0" * 64}}))
    elif change == "retained core hashes":
        hashes = capture / "core-sha256.txt"
        hashes.write_text(ARCHIVE_LINE.sub("0" * 64 + "  /scratch/metarocq.tar.gz\n", hashes.read_text()))
    elif change == "retained reference unbound":
        names.discard("core-complete.json")
    elif change == "receipt error":
        before.write_text(json.dumps({"core_reference": NATIVE_CORE, "error": "core reference not established: x"}))
    else:
        context = json.loads((capture / "native-context.json").read_text())
        context["core_reference"] = NATIVE_CORE.replace("1" * 40, "2" * 40)
        (capture / "native-context.json").write_text(json.dumps(context))
    nc.tp._write_hashes(capture, names, "native-raw-sha256.txt")
    with pytest.raises(nc.tp.Refused, match="^" + re.escape(reason) + "$"):
        nc.read_capture(capture)


@pytest.mark.parametrize("fault", [*REFERENCE_FORM_FAULTS, "context commit", "context commit absent"])
def test_native_reader_refuses_a_receipt_made_from_a_malformed_reference(tmp_path, monkeypatch, bucket, store, fault):
    """The reader applies publication.check_reference to the retained core-complete.json with the context's expected
    commit: a hash-bound capture whose before-native.json receipt stands on a reference of another form, of another
    commit, or on a context without the build's commit is refused with that reason."""
    nc, capture, env, events, receipt = native_runner(tmp_path, monkeypatch, bucket, store)
    monkeypatch.setattr(nc, "execute", lambda root, folder, stem, env, command:
                        write_native_witness(folder, stem, env, command))
    assert nc.capture_guarded(tmp_path, capture, env) == 0
    assert nc.read_capture(capture)["report_triggers"] == []
    assert json.loads((capture / "before-native.json").read_text()) == receipt
    names = set(nc.tp._manifest(capture / "native-raw-sha256.txt"))
    if fault.startswith("context"):
        context = json.loads((capture / "native-context.json").read_text())
        if fault == "context commit":
            context["expected_commit"] = OTHER_COMMIT
            reason = f"{NATIVE_CORE}: reference is of commit {'1' * 40}, not {OTHER_COMMIT}"
        else:
            del context["expected_commit"]
            reason = "missing expected build commit"
        (capture / "native-context.json").write_text(json.dumps(context))
    else:
        edit, reason = REFERENCE_FORM_FAULTS[fault]
        retained = json.loads((capture / "core-complete.json").read_text())
        edit(retained)
        (capture / "core-complete.json").write_text(json.dumps(retained))
    nc.tp._write_hashes(capture, names, "native-raw-sha256.txt")
    with pytest.raises(nc.tp.Refused, match="^" + re.escape(reason) + "$"):
        nc.read_capture(capture)


ABSENT = object()


@pytest.mark.parametrize("field,value,reason", [
    ("row_limit_seconds", ABSENT, "missing or wrong row limit"),
    ("row_limit_seconds", 599, "missing or wrong row limit"),
    ("row_limit_seconds", 600.0, "missing or wrong row limit"),
    ("native_tail_seconds", ABSENT, "missing or wrong native tail"),
    ("native_tail_seconds", 424, "missing or wrong native tail"),
    ("native_tail_seconds", True, "missing or wrong native tail"),
    ("timeout_need_seconds", ABSENT, "missing or wrong Timeout need"),
    ("timeout_need_seconds", 240, "missing or wrong Timeout need"),
    ("timeout_need_seconds", 1470, "missing or wrong Timeout need"),
    ("timeout_need_seconds", "1471", "missing or wrong Timeout need"),
])
def test_native_reader_requires_the_recorded_time_terms(tmp_path, monkeypatch, bucket, store, field, value, reason):
    """capture_guarded records the start rule's three terms in native-context.json: ROW_LIMIT 600, NATIVE_TAIL 425
    and TIMEOUT_NEED 1471; read_capture refuses a hash-bound context without one of them, or with another value."""
    nc, capture, env, events, receipt = native_runner(tmp_path, monkeypatch, bucket, store)
    monkeypatch.setattr(nc, "execute", lambda root, folder, stem, env, command:
                        write_native_witness(folder, stem, env, command))
    assert nc.capture_guarded(tmp_path, capture, env) == 0
    context = json.loads((capture / "native-context.json").read_text())
    assert (context["row_limit_seconds"], context["native_tail_seconds"], context["timeout_need_seconds"]) == (
        600, 425, 1471)
    assert "upload_margin_seconds" not in context and "timeout_reserve_seconds" not in context
    assert nc.read_capture(capture)["report_triggers"] == []
    names = set(nc.tp._manifest(capture / "native-raw-sha256.txt"))
    if value is ABSENT:
        del context[field]
    else:
        context[field] = value
    (capture / "native-context.json").write_text(json.dumps(context))
    nc.tp._write_hashes(capture, names, "native-raw-sha256.txt")
    with pytest.raises(nc.tp.Refused, match="^" + re.escape(reason) + "$"):
        nc.read_capture(capture)


@pytest.mark.parametrize("case,reason", [
    ("window of the 1,140 s margin", "native time-left receipt mismatch"),
    ("refused window", "native command started without proved guards"),
])
def test_native_reader_refuses_a_completed_command_outside_the_rule(tmp_path, monkeypatch, bucket, store, case,
                                                                     reason):
    """A completed command whose recorded start check fails the rule is refused: one checked at second 12000 under
    c8ed4542's 1,140 s margin (allowed there, refused by 600 + NATIVE_TAIL + TIMEOUT_NEED), or one whose recorded
    window under the rule itself is refused, each with its record and receipts rehashed."""
    nc, capture, env, events, receipt = native_runner(tmp_path, monkeypatch, bucket, store)
    monkeypatch.setattr(nc, "execute", lambda root, folder, stem, env, command:
                        write_native_witness(folder, stem, env, command))
    assert nc.capture_guarded(tmp_path, capture, env) == 0
    raw = set(nc.tp._manifest(capture / "native-raw-sha256.txt"))
    stem = "P2-R5-Conv"
    record = json.loads((capture / (stem + ".record.json")).read_text())
    assert record["state"] == "completed"
    clock = record["window"]["clock"]
    if case == "refused window":
        window = nc.command_window(clock, now=12000, limit=nc.ROW_LIMIT, tail=nc.NATIVE_TAIL, need=nc.TIMEOUT_NEED)
        assert window["allowed"] is False
    else:
        window = nc.tp.row_window(clock, now=12000, limit=600, margin=1140)
        assert window["allowed"] is True
    record["window"] = window
    nc.tp._write_json(capture / (stem + ".record.json"), record)
    nc.tp._write_hashes(capture, {stem + suffix for suffix in (".stdout", ".stderr", ".exit", ".record.json",
                                                                ".limits.txt")}, stem + ".sha256.txt")
    nc.tp._write_hashes(capture, raw, "native-raw-sha256.txt")
    with pytest.raises(nc.tp.Refused, match="^" + re.escape(reason) + "$"):
        nc.read_capture(capture)


#: The Job's conservative end in native_runner's clock (creation at second 0).
NATIVE_END = NATIVE_CLOCK["deadline_epoch_lower_bound"]
#: Transfers before the first start check: build.sh's readback download, the checkpoint's two downloads and three
#: uploads, then native-context.json and job-created.json.
NATIVE_HEAD_TRANSFERS = 8


def native_phase(tmp_path, monkeypatch, bucket, store, *, start, transfer, run, memory=True, fail_from=None):
    """D's native phase on an advancing clock from p2_native_rows's start at second ``start``: build.sh's readback
    download, then capture_guarded with its own downloads, uploads and commands. Each transfer takes ``transfer`` s and
    each started command ``run`` s; with ``memory`` False the memory gate refuses every start, and from second
    ``fail_from`` each upload fails after its full time. Returns (module, capture, the clock's one-element list of
    seconds, the names uploaded); the caller adds p2_native_rows's uploads after the runner."""
    nc, capture, env, _, _ = native_runner(tmp_path, monkeypatch, bucket, store)
    now, uploaded, bucket_download = [start], [], nc.download
    monkeypatch.setattr(nc.time, "time_ns", lambda: now[0] * 10**9)

    def download(uri, path):
        now[0] += transfer
        bucket_download(uri, path)

    def upload(path, prefix):
        now[0] += transfer
        nc.tp._require(fail_from is None or now[0] < fail_from, f"native evidence upload failed: {path.name} (exit 124)")
        uploaded.append(path.name)

    def execute(root, folder, stem, env, command):
        now[0] += run
        return write_native_witness(folder, stem, env, command)
    monkeypatch.setattr(nc, "download", download)
    monkeypatch.setattr(nc, "upload_file", upload)
    monkeypatch.setattr(nc, "execute", execute)
    if not memory:
        monkeypatch.setattr(nc, "memory_gate", lambda: {
            "source": "/sys/fs/cgroup/memory.current", "memory_current_bytes": 40 * 2**30, "read_error": None,
            "cap_bytes": nc.CAP_BYTES, "max_current_bytes": nc.MAX_CURRENT, "allowed": False,
            "reason": "memory start refused: memory.current exceeds 32 GiB"})
    now[0] += transfer
    if fail_from is None:
        nc.capture_guarded(tmp_path, capture, env)
    else:
        with pytest.raises(nc.tp.Refused, match="^native evidence upload failed: "):
            nc.capture_guarded(tmp_path, capture, env)
    return nc, capture, now, uploaded


def timeout_rows(tmp_path, monkeypatch, nc, now, *, transfer):
    """optional_timeout_capture right after the native phase: its readback download and TIMEOUT_START_SECONDS, then
    timeout_path.capture_timeout itself on the same clock, each receipt upload taking ``transfer`` s and each row
    that starts its whole ROW_LIMITS (with its core-limit file, so its receipt has the most files). Returns every
    row's record."""
    tp = nc.tp
    capture = tmp_path / "timeout"
    capture.mkdir()
    (capture / "job-created.json").write_text("{}\n")  # build.sh's readback download, which capture_timeout uploads
    (tmp_path / "memory.current").write_text("0\n")
    gate = tp.memory_gate(tmp_path / "memory.current")

    def upload(path, prefix):
        now[0] += transfer

    def execute(folder, row, env, command):
        now[0] += tp.ROW_LIMITS[row]
        for suffix, text in ((".stdout", ""), (".stderr", ""), (".core-limit.txt", "0\n")):
            (folder / (row + suffix)).write_text(text)
        return 0
    monkeypatch.setattr(tp, "_upload_file", upload)
    monkeypatch.setattr(tp, "_execute_row", execute)
    monkeypatch.setattr(tp, "memory_gate", lambda: dict(gate))
    now[0] += transfer + nc.TIMEOUT_START_SECONDS
    tp.capture_timeout(Path(__file__).resolve().parents[1], capture, {
        "BET2428_PROBE": "1", "BET2428_PROBE_ALL": "1", "BET2428_TIMEOUT_UPLOAD_PREFIX": "gs://b/timeout-captures/pod",
        "BET2428_TIMEOUT_DEADLINE_SECONDS": "14400", "BET2428_JOB_NAME": "job", "BET2428_INTENT": "0123456789ab"})
    return {row: json.loads((capture / (row + ".record.json")).read_text()) for row in tp.ROWS}


@pytest.mark.parametrize("case", ["early", "admitted at the edge", "refused at the edge", "last second", "review",
                                  "review at the edge", "memory refused", "uploads failing"])
def test_native_phase_leaves_the_timeout_rows_their_need(tmp_path, monkeypatch, bucket, store, case):
    """The whole native phase on an advancing clock, uploads at their full bound (30 s) and each started command at
    its full bound (600 s and the 5 s KILL grace), ends with at least TIMEOUT_NEED of the Job left, and then both C
    rows pass timeout_path.row_window and run in the actual capture_timeout. Start times: the Job's start, the last
    second at which the first command is admitted and the next one, and the last second at which the phase can still
    leave TIMEOUT_NEED (no command starts; it leaves exactly that). The review's case: the phase starts at 12,630 s,
    uploads take 10 s and a started command (P2-R5-Conv) its full 600 s; also at the second that admits P2-R5-Conv.
    A memory gate that refuses every start, and uploads that fail from second 3000, stay inside the same bound. Every
    command from the first time refusal on uploads nothing on its own, and the reader gives the same result from
    exactly the uploaded files (the bundle in place of their per-command files) as from the capture folder."""
    from schedule_probe import native_capture as nc
    review = case.startswith("review")
    transfer = 10 if review else nc.UPLOAD_SECONDS
    run = nc.ROW_LIMIT if review else nc.ROW_LIMIT + nc.KILL_AFTER
    head = NATIVE_HEAD_TRANSFERS * transfer
    if case == "review":
        start = 12630
    elif case in ("early", "memory refused", "uploads failing"):
        start = 0
    elif case == "last second":
        # No command starts: fixed transfers and local work, then exactly TIMEOUT_NEED.
        start = nc.NATIVE_LATEST_START
    else:
        # The last start check that admits a command, or the next second.
        start = NATIVE_END - nc.ROW_LIMIT - nc.NATIVE_TAIL - nc.TIMEOUT_NEED - head + (case == "refused at the edge")
    nc, capture, now, uploaded = native_phase(tmp_path, monkeypatch, bucket, store, start=start, transfer=transfer,
                                              run=run, memory=case != "memory refused",
                                              fail_from=3000 if case == "uploads failing" else None)
    runner_end = now[0]
    assert runner_end + nc.tp.UPLOAD_MARGIN + sum(nc.tp.ROW_LIMITS[r] for r in nc.tp.C_ROWS) <= NATIVE_END, \
        f"the guarded runner from phase start {start} ended at second {runner_end} of {NATIVE_END}"
    now[0] += nc.BUILD_UPLOADS * transfer + nc.NATIVE_LOCAL_SECONDS  # final uploads and the local-work allowance
    end = now[0]
    assert NATIVE_END - end >= nc.TIMEOUT_NEED
    records = json.loads((capture / "native-report.json").read_text())["commands"]
    assert len(records) == 60 and records[0]["window"]["checked_epoch_ceil"] == start + head
    started = [nc.stem_for(r["spec"]) for r in records if r["state"] == "completed"]
    first_refused = next((i for i, r in enumerate(records) if not r["window"]["allowed"]), len(records))
    deferred = [nc.stem_for(r["spec"]) for r in records[first_refused:]]
    suffixes = (".stdout", ".stderr", ".exit", ".record.json", ".limits.txt", ".sha256.txt")
    assert {stem + suffix for stem in deferred for suffix in suffixes} & set(uploaded) == set()
    if case == "uploads failing":
        assert started and not deferred and nc.UNRUN_BUNDLE not in uploaded
    else:
        assert (nc.UNRUN_BUNDLE in uploaded) == bool(deferred)
    if case in ("admitted at the edge", "review at the edge"):
        assert (started, len(deferred)) == (["P2-R5-Conv"], 59)
    elif case in ("refused at the edge", "last second", "review"):
        assert (started, len(deferred)) == ([], 60)
    elif case == "memory refused":
        assert (started, deferred) == ([], [])
    elif case == "early":
        assert started and deferred
    if case == "last second":
        assert NATIVE_END - end == nc.TIMEOUT_NEED
    rows = timeout_rows(tmp_path, monkeypatch, nc, now, transfer=transfer)
    for row in nc.tp.C_ROWS:
        assert (rows[row]["state"], rows[row]["window"]["allowed"]) == ("completed", True), rows[row]["window"]
    local = nc.read_capture(capture)
    if case != "uploads failing":
        download = tmp_path / "download"
        download.mkdir()
        for name in uploaded:
            (download / name).write_bytes((capture / name).read_bytes())
        assert nc.read_capture(download) == local


@pytest.mark.parametrize("late", [0, 1])
def test_native_latest_phase_start_preserves_both_c_timeout_windows(tmp_path, monkeypatch, bucket, store, late):
    """Even without a started command the native phase spends fifteen full transfers and its local allowance.
    Its derived latest start leaves TIMEOUT_NEED; with the reserved rounding second consumed, the last C row's
    window has exactly its process limit left. Starting one second later refuses that row."""
    from schedule_probe import native_capture as nc
    fixed_transfers = NATIVE_HEAD_TRANSFERS + 1 + len(nc.FINAL_FILES) + nc.BUILD_UPLOADS
    assert nc.NATIVE_FIXED_TRANSFERS == fixed_transfers == 15
    assert nc.NATIVE_LATEST_START == (
        nc.tp.P2_DEADLINE_SECONDS - nc.TIMEOUT_NEED
        - fixed_transfers * nc.UPLOAD_SECONDS - nc.NATIVE_LOCAL_SECONDS) == 12449
    start = nc.NATIVE_LATEST_START + late
    nc, capture, now, uploaded = native_phase(tmp_path, monkeypatch, bucket, store, start=start,
                                              transfer=nc.UPLOAD_SECONDS, run=nc.ROW_LIMIT + nc.KILL_AFTER)
    now[0] += nc.BUILD_UPLOADS * nc.UPLOAD_SECONDS + nc.NATIVE_LOCAL_SECONDS
    assert now[0] - start == fixed_transfers * nc.UPLOAD_SECONDS + nc.NATIVE_LOCAL_SECONDS == 480
    assert NATIVE_END - now[0] == nc.TIMEOUT_NEED - late
    records = json.loads((capture / "native-report.json").read_text())["commands"]
    assert len(records) == 60 and {r["state"] for r in records} == {"unrun"}
    assert uploaded[-3:] == [nc.UNRUN_BUNDLE, *nc.FINAL_FILES]
    # Read each Timeout check one nanosecond into its second to exercise row_window's ceiling.
    monkeypatch.setattr(nc.time, "time_ns", lambda: now[0] * 10**9 + 1)
    rows = timeout_rows(tmp_path, monkeypatch, nc, now, transfer=nc.UPLOAD_SECONDS)
    first, last = (rows[row] for row in nc.tp.C_ROWS)
    assert (first["state"], first["window"]["allowed"]) == ("completed", True)
    assert last["window"]["remaining_seconds"] == nc.tp.ROW_LIMITS[last["row"]] - late
    assert (last["state"], last["window"]["allowed"]) == (("completed", True) if not late else ("unrun", False))


def _bundle(path, members):
    """A tar at ``path`` of (name, bytes or a symlink target given as ("link", target)) members, in order."""
    import io
    import tarfile
    with tarfile.open(path, "w") as bundle:
        for name, data in members:
            info = tarfile.TarInfo(name)
            if isinstance(data, tuple):
                info.type, info.linkname = tarfile.SYMTYPE, data[1]
                bundle.addfile(info)
            else:
                info.size = len(data)
                bundle.addfile(info, io.BytesIO(data))


@pytest.mark.parametrize("tamper", ["none", "bundle unbound", "member altered", "member unlisted", "member in a folder",
                                    "member repeated", "member a link", "bundle absent"])
def test_native_reader_reads_the_unrun_bundle_only_under_the_raw_inventory(tmp_path, monkeypatch, bucket, store,
                                                                         tamper):
    """With an unknown Job clock every command is deferred: the uploaded files hold no per-command file, only
    native-unrun.tar, and the reader reads its members as the files of their names. Each member must be one plain
    top-level file whose bytes have its native-raw-sha256.txt digest, and the bundle itself must be hash-bound and
    present; each other bundle is refused with its reason."""
    import tarfile
    nc, capture, env, events, _ = native_runner(tmp_path, monkeypatch, bucket, store)
    clock = {"error": "readback unavailable", "job": "job", "intent": "0123456789ab"}
    monkeypatch.setattr(nc.tp, "job_clock", lambda *args, **kwargs: clock)
    monkeypatch.setattr(nc, "execute", lambda *args: pytest.fail("a command started on an unknown clock"))
    assert nc.capture_guarded(tmp_path, capture, env) == 1
    uploaded = [name for _, name in events]
    assert [name for name in uploaded if name.startswith(("P2-", "B09", "B10"))] == []
    assert uploaded[-3:] == [nc.UNRUN_BUNDLE, *nc.FINAL_FILES]
    download = tmp_path / "download"
    download.mkdir()
    for name in uploaded:
        (download / name).write_bytes((capture / name).read_bytes())
    local = nc.read_capture(capture)
    assert {r["classification"] for r in local["commands"]} == {"unrun"} and len(local["commands"]) == 60
    raw = nc.tp._manifest(download / "native-raw-sha256.txt")
    with tarfile.open(download / nc.UNRUN_BUNDLE) as bundle:
        members = [(m.name, bundle.extractfile(m).read()) for m in bundle.getmembers()]
    assert sorted(name for name, _ in members) == sorted(n for n in raw if n.startswith(("P2-", "B09", "B10")))
    stderr = "P2-R5-Conv.stderr"
    changed = {"member altered": [(stderr, b"another reason\n") if n == stderr else (n, d) for n, d in members],
               "member unlisted": [*members, ("extra.txt", b"x\n")],
               "member in a folder": [("sub/" + n, d) if n == stderr else (n, d) for n, d in members],
               "member repeated": [*members, (stderr, dict(members)[stderr])],
               "member a link": [(n, ("link", "/etc/passwd")) if n == stderr else (n, d) for n, d in members],
               "bundle unbound": members[::-1]}.get(tamper)
    reason = {"member altered": f"{stderr}: native unrun bundle differs from raw inventory",
              "member unlisted": "extra.txt: native unrun bundle differs from raw inventory",
              "member in a folder": f"native unrun bundle member 'sub/{stderr}' is not one plain file",
              "member repeated": f"native unrun bundle member '{stderr}' is not one plain file",
              "member a link": f"native unrun bundle member '{stderr}' is not one plain file",
              "bundle unbound": "native unrun bundle is not hash-bound"}.get(tamper)
    if changed is not None:
        _bundle(download / nc.UNRUN_BUNDLE, changed)
        if tamper != "bundle unbound":
            raw[nc.UNRUN_BUNDLE] = hashlib.sha256((download / nc.UNRUN_BUNDLE).read_bytes()).hexdigest()
            (download / "native-raw-sha256.txt").write_text("".join(f"{d}  {n}\n" for n, d in sorted(raw.items())))
    elif tamper == "bundle absent":
        (download / nc.UNRUN_BUNDLE).unlink()
        reason = next(n for n in raw if not (download / n).exists()) + ": listed native raw file is absent"
    if reason is None:
        assert nc.read_capture(download) == local
    else:
        with pytest.raises(nc.tp.Refused, match="^" + re.escape(reason) + "$"):
            nc.read_capture(download)



GUARDED = {"P2-R5", "P2-R5-bounded", "P2-R8", "P2-R9", "B09", "B10"}
UNGUARDED = {"P2-R1", "P2-R2", "P2-R3", "P2-R4a", "P2-R4b-direct", "P2-R4b-nested", "P2-R6", "P2-R7-direct",
             "P2-R7-nested", *(f"B{i:02}" for i in (*range(1, 9), *range(11, 15)))}


#: A stand-in schedule_probe.exe for the Makefile's actual recipes, never the checker: it appends its row, its problem
#: and the soft and hard stack it runs at (`ulimit -Ss`, `ulimit -Hs`, in KiB) to $CALLS. For each ROW/PB/OBS[/EXIT]
#: word of $OVERFLOW that names its row, its problem and its observation (`on` under BET2428_PROBE=1, `off` without
#: it), it writes $OVERFLOW_LINE to its stderr, then exits EXIT (2 when absent), or goes on when EXIT is 0. It exits
#: $FAILING_EXIT (1 when unset) as $FAILING_ROW and 2 for a BET2428_CAPTURE_SHORT_STEPS that the real harness refuses
#: at startup, and prints its answer otherwise.
PROBE_STAND_IN = (
    '#!/bin/bash\nprintf "%s %s %s %s\\n" "$1" "$2" "$(ulimit -Ss)" "$(ulimit -Hs)" >> "$CALLS"\n'
    'observation=off; [ "${BET2428_PROBE-}" = 1 ] && observation=on\n'
    'for word in ${OVERFLOW-}; do\n'
    '  IFS=/ read -r row pb obs code <<< "$word"\n'
    '  if [ "$row/$pb/$obs" = "$1/$2/$observation" ]; then\n'
    '    printf "%s\\n" "$OVERFLOW_LINE" >&2; [ "${code:-2}" = 0 ] || exit "${code:-2}"\n'
    '  fi\ndone\n'
    '[ "$1" = "$FAILING_ROW" ] && exit "${FAILING_EXIT-1}"\n'
    'if [ "${BET2428_CAPTURE_SHORT_STEPS+set}" = set ]; then\n'
    '  case "${BET2428_CAPTURE-}/$BET2428_CAPTURE_SHORT_STEPS" in 1/0|1/1000000) ;; *) exit 2 ;; esac\n'
    'fi\nprintf "%s %s answered\\n" "$1" "$2"\n')

#: A stand-in timeout for `capture-gc` that kills nothing: it appends its first argument to $TIMEOUTS, requires
#: --foreground and runs the command; a command that exits 0 gives 124 for any limit but $GC_END, as a real cap run
#: ends, and one that fails ended before its limit, so its exit is timeout's.
TIMEOUT_STAND_IN = ('#!/bin/bash\nprintf "%s\\n" "$1" >> "$TIMEOUTS"\n[ "$1" = --foreground ] || exit 99\n'
                    'limit=$3\nshift 3\n"$@"\nrc=$?\n[ "$limit" = "$GC_END" ] || [ $rc != 0 ] || rc=124\nexit $rc\n')


def _script(path, text):
    path.write_text(text)
    path.chmod(0o755)


def _make_value(folder, variable):
    """``variable`` of the Makefile in ``folder``, as make expands it, on one line."""
    return subprocess.run(["make", "-s", "--no-print-directory", "-C", str(folder), "--eval",
                           f'bet2428-value: ; @printf "%s\\n" "$({variable})"', "bet2428-value"],
                          capture_output=True, text=True, timeout=30, stdin=subprocess.DEVNULL, check=True).stdout


def _capture_tree(tmp_path):
    """A copy of bench/schedule_probe/Makefile in a tree that holds a placeholder for each of its CAPTURE_SOURCES, with
    PROBE_STAND_IN as its schedule_probe.exe, and an empty bin directory for the stand-ins of other commands. Returns
    (the Makefile's folder, the bin directory)."""
    folder = tmp_path / "tree/bench/schedule_probe"
    folder.mkdir(parents=True)
    (folder / "Makefile").write_bytes((Path(__file__).resolve().parent / "schedule_probe/Makefile").read_bytes())
    for name in _make_value(folder, "CAPTURE_SOURCES").split():
        path = folder / name
        path.parent.mkdir(parents=True, exist_ok=True)
        if not path.exists():
            path.write_text("capture source\n")
    _script(folder / "schedule_probe.exe", PROBE_STAND_IN)
    bin_dir = tmp_path / "bin"
    bin_dir.mkdir()
    return folder, bin_dir


@pytest.mark.parametrize("failing_row,code", [(None, 0), ("P2-R5", 0), ("B09", 0), ("P2-R1", 2)])
def test_native_rows_are_left_out_of_capture_and_of_its_exit(tmp_path, failing_row, code):
    """The Makefile's actual `capture` recipe, run by make in a copy of the tree that holds every capture source, with
    the checker, rocq and python3 replaced by scripts: no guarded row and no native runner runs, a guarded row's
    failure cannot reach the exit, and a failing unguarded row fails it."""
    folder, bin_dir = _capture_tree(tmp_path)
    _script(bin_dir / "rocq", "#!/bin/bash\nexit 0\n")
    _script(bin_dir / "python3", '#!/bin/bash\necho "python3 $*" >> "$CALLS"\nexit 1\n')
    out, calls = tmp_path / "out", tmp_path / "calls"
    done = subprocess.run(["make", "-C", str(folder), "-o", "schedule_probe.exe", "capture", f"CAPTURE_DIR={out}"],
                          capture_output=True, text=True, timeout=120, stdin=subprocess.DEVNULL,
                          env={"PATH": f"{bin_dir}:{os.environ['PATH']}", "BET2428_PROBE": "1",
                               "BET2428_PROBE_ALL": "1", "CALLS": str(calls), "FAILING_ROW": failing_row or ""})
    assert done.returncode == code, done.stdout + done.stderr
    lines = calls.read_text().splitlines()
    assert [line for line in lines if line.startswith("python3 ")] == []
    rows = {line.split()[0] for line in lines}
    assert rows == UNGUARDED | {"identity", "sampling-ok", "sampling-fail"} and not rows & GUARDED
    assert (out / "raw-sha256.txt").is_file()


#: The two stack lines of NATIVE_LIMITS, without its core and address-space lines: the effective soft and hard stack
#: that `capture` and `capture-gc` record for each native command.
CAPTURE_LIMITS = "".join(NATIVE_LIMITS.splitlines(keepends=True)[2:])


def _native_env(tmp_path, bin_dir, **names):
    """The environment build.sh runs both capture targets in, with ``bin_dir`` first on PATH, $CALLS and $FAILING_ROW
    for PROBE_STAND_IN, and each of ``names``."""
    return {"PATH": f"{bin_dir}:{os.environ['PATH']}", "BET2428_PROBE": "1", "BET2428_PROBE_ALL": "1",
            "CALLS": str(tmp_path / "calls"), "FAILING_ROW": "", **names}


def _make_at_harness_stack(folder, env, *args):
    """make ``args`` in ``folder``, schedule_probe.exe taken as made (-o: nothing compiles), from the stack that
    build.sh starts both capture targets at: harness_env's `ulimit -s unlimited`."""
    return subprocess.run(["bash", "-c", 'ulimit -s unlimited && exec make "$@"', "make", "-C", str(folder),
                           "-o", "schedule_probe.exe", *args], capture_output=True, text=True, timeout=120,
                          stdin=subprocess.DEVNULL, env=env)


def _rerun(lines, folder, capture, env):
    """Each of ``lines`` of a commands.txt run again by bash in the Makefile's folder, from this process's stack, once
    every limits file of ``capture`` and every recorded call are removed: the calls they make."""
    for path in capture.glob("*.limits.txt"):
        path.unlink()
    calls = Path(env["CALLS"])
    calls.unlink()
    for line in lines:
        subprocess.run(["bash", "-c", line], cwd=folder, env=env, capture_output=True, timeout=30,
                       stdin=subprocess.DEVNULL)
    return calls.read_text().splitlines()


def test_capture_runs_every_native_command_at_the_grade_stack(tmp_path):
    """BET-59's condition 2 for `capture` (plan v70): the Makefile's actual recipe, with PROBE_STAND_IN and a rocq that
    writes the stack it runs at, from harness_env's unlimited stack. Every native command (each row and its off twin,
    each startup control, the refused ones included, identity and sampling) runs at native_capture.STACK_BYTES soft
    and hard, and its effective stack is in its own hash-bound limits file, which read_capture_limits accepts; tiny.v's
    rocq compile keeps the unlimited stack and has none. Each native line of commands.txt, run again, makes the same
    call at the same stack and writes the same limits file."""
    from schedule_probe import native_capture as nc
    folder, bin_dir = _capture_tree(tmp_path)
    _script(bin_dir / "rocq", '#!/bin/bash\nprintf "%s %s\\n" "$(ulimit -Ss)" "$(ulimit -Hs)" > "$ROCQ_STACK"\n')
    out, env = tmp_path / "out", _native_env(tmp_path, bin_dir, ROCQ_STACK=str(tmp_path / "rocq-stack"))
    done = _make_at_harness_stack(folder, env, "capture", f"CAPTURE_DIR={out}")
    assert done.returncode == 0, done.stdout + done.stderr
    assert (tmp_path / "rocq-stack").read_text() == "unlimited unlimited\n"
    assert not (out / "tiny.limits.txt").exists()
    calls = (tmp_path / "calls").read_text().splitlines()
    kib = str(nc.STACK_BYTES // 1024)
    assert calls and {tuple(call.split()[2:]) for call in calls} == {(kib, kib)}
    limits = pr.read_capture_limits(out)
    stems = limits.native
    assert stems == sorted({path.name.removesuffix(".exit") for path in out.glob("*.exit")} - {"tiny"})
    assert len(stems) == len(calls)
    assert limits.stack_cuts == [] and (out / "stack-cuts.txt").read_bytes() == b""
    assert {(out / f"{stem}.limits.txt").read_text() for stem in stems} == {CAPTURE_LIMITS}
    refused = [stem for stem in stems if (out / f"{stem}.exit").read_text() != "0\n"]
    assert refused and all(stem.startswith("short-steps-") and not (out / f"{stem}.stdout").read_bytes()
                           for stem in refused)
    lines = (out / "commands.txt").read_text().splitlines()
    assert _rerun(lines[1:], folder, out, env) == calls
    assert pr.read_capture_limits(out) == limits


def test_capture_gc_runs_every_native_command_at_the_grade_stack(tmp_path):
    """BET-59's condition 2 for `capture-gc`: the Makefile's actual recipe from harness_env's unlimited stack, with
    PROBE_STAND_IN and TIMEOUT_STAND_IN, a timeout that kills nothing. Each mode's end and cap run at both problems
    runs inside its timeout at native_capture.STACK_BYTES soft and hard, with its hash-bound limits file, and the
    recipe's exit policy (end 0, cap 124) holds; each line of commands.txt, run again, makes the same call at the same
    stack and writes the same limits file. A cap run's limits file at the unlimited stack is refused by name."""
    from schedule_probe import native_capture as nc
    folder, bin_dir = _capture_tree(tmp_path)
    _script(bin_dir / "timeout", TIMEOUT_STAND_IN)
    out, timeouts = tmp_path / "out", tmp_path / "timeouts"
    env = _native_env(tmp_path, bin_dir, TIMEOUTS=str(timeouts), GC_END=_make_value(folder, "GC_LIMIT").strip())
    done = _make_at_harness_stack(folder, env, "capture-gc", f"GC_CAPTURE_DIR={out}")
    assert done.returncode == 0, done.stdout + done.stderr
    calls = (tmp_path / "calls").read_text().splitlines()
    kib = str(nc.STACK_BYTES // 1024)
    assert calls and {tuple(call.split()[2:]) for call in calls} == {(kib, kib)}
    assert timeouts.read_text().splitlines() == ["--foreground"] * len(calls)
    limits = pr.read_capture_limits(out)
    stems = limits.native
    assert stems == sorted(path.name.removesuffix(".exit") for path in out.glob("*.exit"))
    assert len(stems) == len(calls)
    assert limits.stack_cuts == [] and (out / "stack-cuts.txt").read_bytes() == b""
    assert {(out / f"{stem}.limits.txt").read_text() for stem in stems} == {CAPTURE_LIMITS}
    assert {(stem.rsplit(".", 1)[1], (out / f"{stem}.exit").read_text()) for stem in stems} == {
        ("end", "0\n"), ("cap", "124\n")}
    lines = (out / "commands.txt").read_text().splitlines()
    assert _rerun(lines, folder, out, env) == calls
    assert pr.read_capture_limits(out) == limits
    cap = next(stem for stem in stems if stem.endswith(".cap"))
    _listed(out, f"{cap}.limits.txt", b"stack_soft_bytes=unlimited\nstack_hard_bytes=unlimited\n")
    with pytest.raises(pr.Refused, match=rf"^{re.escape(cap)}: "):
        pr.read_capture_limits(out)


@pytest.fixture(scope="module")
def capture_folder(tmp_path_factory):
    """One `capture` folder of the Makefile's actual recipe, made as in
    test_capture_runs_every_native_command_at_the_grade_stack; each refusal case changes a copy."""
    tmp_path = tmp_path_factory.mktemp("capture")
    folder, bin_dir = _capture_tree(tmp_path)
    _script(bin_dir / "rocq", "#!/bin/bash\nexit 0\n")
    out = tmp_path / "out"
    done = _make_at_harness_stack(folder, _native_env(tmp_path, bin_dir), "capture", f"CAPTURE_DIR={out}")
    assert done.returncode == 0, done.stdout + done.stderr
    return out


def _unlisted(capture, name):
    """raw-sha256.txt without its entry for ``name``."""
    raw = capture / "raw-sha256.txt"
    raw.write_text("".join(f"{line}\n" for line in raw.read_text().splitlines() if not line.endswith("/" + name)))


def _listed(capture, name, data=None):
    """``name``, its bytes made ``data`` when given, listed in raw-sha256.txt at their sha256 in place of any earlier
    entry, in the folder that the other entries name: only the limits rule can refuse it."""
    if data is not None:
        (capture / name).write_bytes(data)
    _unlisted(capture, name)
    raw = capture / "raw-sha256.txt"
    directory = raw.read_text().splitlines()[0].split("  ", 1)[1].rsplit("/", 1)[0]
    with raw.open("a") as out:
        out.write(f"{hashlib.sha256((capture / name).read_bytes()).hexdigest()}  {directory}/{name}\n")


def _absent(capture, name):
    """The command that ``name`` belongs to ran without the wrapper: no limits file and no entry for one."""
    _unlisted(capture, name)
    (capture / name).unlink()


#: Each refusal of read_capture_limits: the stem it names, and the change of that stem's limits file that it refuses.
LIMITS_REFUSALS = {
    "absent": ("P2-R1-Conv", _absent),
    "absent but listed": ("P2-R1-Conv", lambda capture, name: (capture / name).unlink()),
    "unreadable": ("P2-R1-Conv", lambda capture, name: ((capture / name).unlink(), (capture / name).mkdir())),
    "empty": ("P2-R1-Conv", lambda capture, name: _listed(capture, name, b"")),
    "malformed": ("P2-R1-Conv", lambda capture, name: _listed(capture, name, b"stack=16GiB\n")),
    "not text": ("P2-R1-Conv", lambda capture, name: _listed(capture, name, b"\xff\n")),
    "no hard stack": ("P2-R1-Conv", lambda capture, name: _listed(
        capture, name, CAPTURE_LIMITS.splitlines(keepends=True)[0].encode())),
    "8 MiB soft": ("P2-R1-Conv", lambda capture, name: _listed(capture, name, CAPTURE_LIMITS.replace(
        "stack_soft_bytes=17179869184", "stack_soft_bytes=8388608").encode())),
    "unlimited hard": ("P2-R1-Conv", lambda capture, name: _listed(capture, name, CAPTURE_LIMITS.replace(
        "stack_hard_bytes=17179869184", "stack_hard_bytes=unlimited").encode())),
    "unlimited": ("P2-R1-Conv", lambda capture, name: _listed(
        capture, name, b"stack_soft_bytes=unlimited\nstack_hard_bytes=unlimited\n")),
    "extra line": ("P2-R1-Conv", lambda capture, name: _listed(
        capture, name, (CAPTURE_LIMITS + "as_bytes=25769803776\n").encode())),
    "not listed": ("P2-R1-Conv", _unlisted),
    "changed bytes": ("P2-R1-Conv", lambda capture, name: (capture / name).write_text(CAPTURE_LIMITS.replace(
        "stack_soft_bytes=17179869184", "stack_soft_bytes=8388608"))),
    "off twin": ("P2-R1-Conv.off", _absent),
    "refused startup control": ("short-steps-capture-empty-Conv", _absent),
    "startup control without the probe": ("short-steps-without-capture-negative-Cumul.off", _absent),
    "identity": ("identity-Conv", _absent),
    "sampling": ("sampling-fail-Cumul", _absent),
    "tiny, listed": ("tiny", lambda capture, name: _listed(capture, name, CAPTURE_LIMITS.encode())),
    "tiny, not listed": ("tiny", lambda capture, name: (capture / name).write_text(CAPTURE_LIMITS)),
}


@pytest.mark.parametrize("case", ["grade stack", *LIMITS_REFUSALS])
def test_capture_limits_refuse_by_stem(tmp_path, capture_folder, case):
    """read_capture_limits over a copy of a `capture` folder of the actual recipe, at most one limits file changed: the
    grade stack in each native command's hash-bound file reads; a native command (a row, its off twin, a refused
    startup control, one without the probe, identity or sampling) whose file is absent, unreadable, empty, malformed,
    at 8 MiB or unlimited, without its hard stack, not in raw-sha256.txt or not of its listed bytes is refused by its
    stem, and so is a limits file for tiny.v's rocq compile."""
    capture = tmp_path / "capture"
    shutil.copytree(capture_folder, capture)
    if case == "grade stack":
        stems = pr.read_capture_limits(capture).native
        assert {"P2-R1-Conv", "P2-R1-Conv.off", "short-steps-capture-empty-Conv", "tiny"} & set(stems) == {
            "P2-R1-Conv", "P2-R1-Conv.off", "short-steps-capture-empty-Conv"}
        return
    stem, change = LIMITS_REFUSALS[case]
    assert (capture / f"{stem}.limits.txt").exists() is (stem != "tiny")
    change(capture, f"{stem}.limits.txt")
    with pytest.raises(pr.Refused, match=rf"^{re.escape(stem)}(\.limits\.txt)?: "):
        pr.read_capture_limits(capture)


def _capture_run(tmp_path, target, out, **names):
    """make ``target``, `capture` or `capture-gc`, of the Makefile's actual recipe into ``out``, from harness_env's
    stack, in a _capture_tree under ``tmp_path`` with PROBE_STAND_IN, a rocq that succeeds and TIMEOUT_STAND_IN, and
    with $OVERFLOW_LINE probe_read.STACK_OVERFLOW_LINE and ``names`` (OVERFLOW, OVERFLOW_LINE, FAILING_ROW,
    FAILING_EXIT) in its environment. Returns make's result."""
    folder, bin_dir = _capture_tree(tmp_path)
    _script(bin_dir / "rocq", "#!/bin/bash\nexit 0\n")
    _script(bin_dir / "timeout", TIMEOUT_STAND_IN)
    names = {"OVERFLOW_LINE": pr.STACK_OVERFLOW_LINE, **names}
    env = _native_env(tmp_path, bin_dir, TIMEOUTS=str(tmp_path / "timeouts"),
                      GC_END=_make_value(folder, "GC_LIMIT").strip(), **names)
    directory = "GC_CAPTURE_DIR" if target == "capture-gc" else "CAPTURE_DIR"
    return _make_at_harness_stack(folder, env, target, f"{directory}={out}")


def _raw_names(capture):
    """The names of the files that ``capture``'s raw-sha256.txt lists."""
    return {line.split("  ", 1)[1].rsplit("/", 1)[1] for line in (capture / "raw-sha256.txt").read_text().splitlines()}


def test_stack_overflow_line_has_one_owner(tmp_path):
    """probe_read.STACK_OVERFLOW_LINE is OCaml's line for an uncaught Stack_overflow, the one text of a stack cut:
    classify_portfolio_row's for a guarded command and the Makefile's STACK_OVERFLOW_LINE, which `capture` and
    `capture-gc` match. stack_overflow finds it only as a whole line of standard error: P2-R9's real overflow holds it,
    and so does a stream that ends with it; another exception's name, a longer line or a line with a trailing space
    does not."""
    folder, _ = _capture_tree(tmp_path)
    assert _make_value(folder, "STACK_OVERFLOW_LINE") == pr.STACK_OVERFLOW_LINE + "\n"
    assert pr.STACK_OVERFLOW_LINE == "Fatal error: exception Stack overflow"
    assert pr.stack_overflow(P2_R9_STACK_OVERFLOW)
    assert pr.stack_overflow("BET2428-PROBE {}\n" + pr.STACK_OVERFLOW_LINE)
    for text in ("Fatal error: exception Stack_overflow\n", "E: " + pr.STACK_OVERFLOW_LINE + "\n",
                 pr.STACK_OVERFLOW_LINE + " \n", pr.STACK_OVERFLOW_LINE + ".\n", ""):
        assert not pr.stack_overflow(text)
    result = pr.classify_portfolio_row("P2-R9", "Conv", "", "Fatal error: exception Stack_overflow\n", 2)
    assert result["cut_kind"] is None


#: SETTINGS of `capture`'s startup controls, in the recipe's order.
SHORT_STEPS_SETTINGS = ("unset", "empty", "zero", "positive", "negative", "minus-zero", "fractional", "nan",
                        "infinite", "malformed", "overflow")
#: Each stack cut of `capture` and `capture-gc` (option A under plan v70): the target, PROBE_STAND_IN's $OVERFLOW,
#: and the stems that stack-cuts.txt lists, in the order the recipe ran them.
STACK_CUTS = {
    "row": ("capture", "P2-R2/Conv/on", ["P2-R2-Conv"]),
    "off twin": ("capture", "P2-R2/Conv/off", ["P2-R2-Conv.off"]),
    "row and off twin": ("capture", "P2-R2/Conv/on P2-R2/Conv/off", ["P2-R2-Conv", "P2-R2-Conv.off"]),
    "bounded-entry rows": ("capture", "B14/Conv/off B01/Cumul/on", ["B01-Cumul", "B14-Conv.off"]),
    "startup controls": ("capture", "P2-R1/Cumul/off", ["P2-R1-Cumul.off", *(
        f"short-steps-{mode}-{setting}-Cumul.off" for mode in ("capture", "without-capture")
        for setting in SHORT_STEPS_SETTINGS)]),
    "identity and sampling": ("capture", "identity/Conv/on sampling-fail/Cumul/on",
                              ["identity-Conv", "sampling-fail-Cumul"]),
    "GC end and cap run": ("capture-gc", "gc-full/Cumul/on", ["gc-full-Cumul.end", "gc-full-Cumul.cap"]),
}


@pytest.mark.parametrize("case", STACK_CUTS)
def test_capture_stack_overflow_is_a_listed_stack_cut(tmp_path, case):
    """Option A's rules (1) and (2) (plan v70: "A stack overflow in any native row is a cut of kind stack"): a native
    command of `capture` or `capture-gc` that exits 2 with OCaml's exact line in its stderr does not fail the recipe,
    whatever its kind: a row, its off twin or both, a bounded-entry row, every startup control, the refused ones
    included, identity, sampling, a GC end and cap run. Its stem is in stack-cuts.txt, in the order it ran; its
    stdout, stderr, exit and limits file at the grade stack are kept and hashed in raw-sha256.txt, as the list is, and
    read_capture_limits returns the list. Parity: a pair with a cut compares no stdout, since a cut has no witness (a
    cut row's empty stdout is not its twin's answer), and only a twin that is not cut must have an empty stderr."""
    target, overflow, cuts = STACK_CUTS[case]
    out = tmp_path / "out"
    done = _capture_run(tmp_path, target, out, OVERFLOW=overflow)
    assert done.returncode == 0, done.stdout + done.stderr
    assert (out / "stack-cuts.txt").read_text().splitlines() == cuts
    limits = pr.read_capture_limits(out)
    assert limits.stack_cuts == sorted(cuts) and set(cuts) <= set(limits.native)
    raw = _raw_names(out)
    assert "stack-cuts.txt" in raw
    for stem in cuts:
        assert (out / f"{stem}.exit").read_text() == "2\n"
        assert (out / f"{stem}.stderr").read_text() == pr.STACK_OVERFLOW_LINE + "\n"
        assert (out / f"{stem}.stdout").read_text() == ""
        assert (out / f"{stem}.limits.txt").read_text() == CAPTURE_LIMITS
        assert {stem + suffix for suffix in (".stdout", ".stderr", ".exit", ".limits.txt")} <= raw
        twin = stem.removesuffix(".off") if stem.endswith(".off") else stem + ".off"
        if not stem.startswith("short-steps-") and (out / f"{twin}.exit").is_file() and twin not in cuts:
            assert (out / f"{twin}.exit").read_text() == "0\n" and (out / f"{twin}.stdout").read_text()


#: Each failure that is no stack cut: the target, PROBE_STAND_IN's environment, make's exit, and what stack-cuts.txt
#: lists.
NOT_STACK_CUTS = {
    "exit 2 without the line": ("capture", {"FAILING_ROW": "P2-R2", "FAILING_EXIT": "2"}, 2, []),
    "another exception's name": ("capture", {"OVERFLOW": "P2-R2/Conv/on",
                                             "OVERFLOW_LINE": "Fatal error: exception Stack_overflow"}, 2, []),
    "the line inside a longer line": ("capture", {"OVERFLOW": "P2-R2/Conv/on",
                                                  "OVERFLOW_LINE": "E: Fatal error: exception Stack overflow"}, 2, []),
    "the line in a row that exits 0": ("capture", {"OVERFLOW": "P2-R2/Conv/on/0"}, 0, []),
    "the line in an off twin that exits 0": ("capture", {"OVERFLOW": "P2-R2/Conv/off/0"}, 2, []),
    "the off twin of a cut row with stderr": ("capture", {"OVERFLOW": "P2-R2/Conv/on P2-R2/Conv/off/0"}, 2,
                                              ["P2-R2-Conv"]),
    "GC exit 2 without the line": ("capture-gc", {"FAILING_ROW": "gc-full", "FAILING_EXIT": "2"}, 2, []),
    "GC another text": ("capture-gc", {"OVERFLOW": "gc-full/Conv/on",
                                       "OVERFLOW_LINE": "Fatal error: exception Stack overflow."}, 2, []),
}


@pytest.mark.parametrize("case", NOT_STACK_CUTS)
def test_capture_failure_without_the_overflow_line_fails_as_before(tmp_path, case):
    """Option A's rule (1): only a native command that exits nonzero with OCaml's exact line as a whole line of its
    stderr is a stack cut. Exit 2 without it, with another exception's name, with the line inside a longer line, or a
    GC run's other text fails the recipe as before; the line in a row that exits 0 is no cut, and the row passes as
    before; in an off twin that exits 0 it fails parity's empty stderr as before, a cut row's twin included. No such
    command is listed, and read_capture_limits reads each folder, the failed ones included."""
    target, names, code, cuts = NOT_STACK_CUTS[case]
    out = tmp_path / "out"
    done = _capture_run(tmp_path, target, out, **names)
    assert done.returncode == code, done.stdout + done.stderr
    assert (out / "stack-cuts.txt").read_text().splitlines() == cuts
    assert pr.read_capture_limits(out).stack_cuts == cuts


@pytest.fixture(scope="module")
def stack_cut_folder(tmp_path_factory):
    """One `capture` folder of the actual recipe with one stack cut, P2-R2-Conv, and P2-R2-Cumul, whose stderr holds
    the line although it exits 0 (no cut); each refusal case changes a copy."""
    tmp_path = tmp_path_factory.mktemp("stack-cut")
    out = tmp_path / "out"
    done = _capture_run(tmp_path, "capture", out, OVERFLOW="P2-R2/Conv/on P2-R2/Cumul/on/0")
    assert done.returncode == 0, done.stdout + done.stderr
    return out


#: Each refusal of read_capture_limits's stack-cut rule: the stem or file it names, and the change it refuses.
STACK_CUT_REFUSALS = {
    "a cut without its limits file": ("P2-R2-Conv", lambda capture: _absent(capture, "P2-R2-Conv.limits.txt")),
    "a cut at 8 MiB": ("P2-R2-Conv", lambda capture: _listed(capture, "P2-R2-Conv.limits.txt", CAPTURE_LIMITS.replace(
        "stack_soft_bytes=17179869184", "stack_soft_bytes=8388608").encode())),
    "an unlisted overflow": ("P2-R2-Conv", lambda capture: _listed(capture, "stack-cuts.txt", b"")),
    "a listed stem without the line": ("P2-R3-Conv", lambda capture: _listed(
        capture, "stack-cuts.txt", b"P2-R2-Conv\nP2-R3-Conv\n")),
    "a listed stem that exits 0": ("P2-R2-Cumul", lambda capture: _listed(
        capture, "stack-cuts.txt", b"P2-R2-Conv\nP2-R2-Cumul\n")),
    "a cut whose line is gone": ("P2-R2-Conv", lambda capture: _listed(capture, "P2-R2-Conv.stderr", b"")),
    "a stem listed twice": ("P2-R2-Conv", lambda capture: _listed(
        capture, "stack-cuts.txt", b"P2-R2-Conv\nP2-R2-Conv\n")),
    "tiny listed": ("tiny", lambda capture: _listed(capture, "stack-cuts.txt", b"P2-R2-Conv\ntiny\n")),
    "a guarded row listed": ("P2-R5-Conv", lambda capture: _listed(
        capture, "stack-cuts.txt", b"P2-R2-Conv\nP2-R5-Conv\n")),
    "the list not in raw-sha256.txt": ("stack-cuts.txt", lambda capture: _unlisted(capture, "stack-cuts.txt")),
    "the list absent": ("stack-cuts.txt", lambda capture: _absent(capture, "stack-cuts.txt")),
    "the list of other bytes": ("stack-cuts.txt", lambda capture: (capture / "stack-cuts.txt").write_text("")),
    "the list without its last newline": ("stack-cuts.txt", lambda capture: _listed(
        capture, "stack-cuts.txt", b"P2-R2-Conv")),
    "an empty line": ("stack-cuts.txt", lambda capture: _listed(capture, "stack-cuts.txt", b"P2-R2-Conv\n\n")),
}


@pytest.mark.parametrize("case", ["consistent", *STACK_CUT_REFUSALS])
def test_capture_stack_cuts_refuse_by_stem(tmp_path, stack_cut_folder, case):
    """Option A's rule (2) in read_capture_limits over a copy of a `capture` folder with one stack cut: every stem of
    stack-cuts.txt is a native command that exits nonzero with the line in its stderr, every such command is listed,
    once, and a cut still needs its hash-bound limits file at the grade stack; the list itself is one stem per line,
    hash-bound in raw-sha256.txt. Each refusal names the stem, or stack-cuts.txt."""
    capture = tmp_path / "capture"
    shutil.copytree(stack_cut_folder, capture)
    if case == "consistent":
        limits = pr.read_capture_limits(capture)
        assert limits.stack_cuts == ["P2-R2-Conv"] and "P2-R2-Cumul" in limits.native
        assert pr.STACK_OVERFLOW_LINE in (capture / "P2-R2-Cumul.stderr").read_text()
        return
    name, change = STACK_CUT_REFUSALS[case]
    change(capture)
    with pytest.raises(pr.Refused, match=rf"^{re.escape(name)}(\.limits\.txt|:\d+)?: "):
        pr.read_capture_limits(capture)


#: The core stack-cut record of no cut.
NO_STACK_CUTS = {"schedule-probe": [], "schedule-probe-gc": []}


def test_core_stack_cut_record_lists_both_folders_cuts(tmp_path, capsys):
    """Option A's rules (3) and (4): write_stack_cuts, which build.sh's P2 python-checks runs over $OUT after both
    captures, reads each folder with read_capture_limits and writes the core's stack-cuts.json, every stack cut of
    both folders by name, in stack_cut_bytes's one form; it prints one `stack cut: <folder> <stem>` report trigger
    each (stack_cut_triggers), and read_core_stack_cuts reads those bytes back. A folder the reader refuses leaves no
    record."""
    out = tmp_path / "out"
    done = _capture_run(tmp_path / "capture", "capture", out / "schedule-probe", OVERFLOW="P2-R2/Conv/on B01/Cumul/off")
    assert done.returncode == 0, done.stdout + done.stderr
    done = _capture_run(tmp_path / "capture-gc", "capture-gc", out / "schedule-probe-gc", OVERFLOW="gc-full/Cumul/on")
    assert done.returncode == 0, done.stdout + done.stderr
    expected = {"schedule-probe": ["B01-Cumul.off", "P2-R2-Conv"],
                "schedule-probe-gc": ["gc-full-Cumul.cap", "gc-full-Cumul.end"]}
    assert pr.write_stack_cuts(out) == expected
    data = (out / "stack-cuts.json").read_bytes()
    assert data == pr.stack_cut_bytes(expected) == (json.dumps(expected, indent=2, sort_keys=True) + "\n").encode()
    assert pr.read_core_stack_cuts(data) == expected
    triggers = ["stack cut: schedule-probe B01-Cumul.off", "stack cut: schedule-probe P2-R2-Conv",
                "stack cut: schedule-probe-gc gc-full-Cumul.cap", "stack cut: schedule-probe-gc gc-full-Cumul.end"]
    assert capsys.readouterr().out.splitlines() == triggers == pr.stack_cut_triggers(expected)
    assert pr.stack_cut_triggers(NO_STACK_CUTS) == []
    (out / "stack-cuts.json").unlink()
    _listed(out / "schedule-probe-gc", "stack-cuts.txt", b"gc-full-Cumul.end\n")
    with pytest.raises(pr.Refused, match=r"^gc-full-Cumul\.cap: "):
        pr.write_stack_cuts(out)
    assert not (out / "stack-cuts.json").exists()


#: Each stack-cuts.json that read_core_stack_cuts refuses, made at call time.
STACK_CUT_RECORD_FAULTS = {
    "empty": lambda: b"",
    "no folder": lambda: b"{}\n",
    "not JSON": lambda: b"not json\n",
    "not UTF-8": lambda: b"\xff\n",
    "another layout": lambda: (json.dumps(NO_STACK_CUTS) + "\n").encode(),
    "one folder": lambda: pr.stack_cut_bytes({"schedule-probe": []}),
    "a third folder": lambda: pr.stack_cut_bytes({**NO_STACK_CUTS, "schedule-probe-timeout": []}),
    "unsorted": lambda: pr.stack_cut_bytes({**NO_STACK_CUTS, "schedule-probe": ["P2-R2-Conv", "B01-Cumul"]}),
    "duplicate": lambda: pr.stack_cut_bytes({**NO_STACK_CUTS, "schedule-probe": ["P2-R2-Conv", "P2-R2-Conv"]}),
    "not a string": lambda: pr.stack_cut_bytes({**NO_STACK_CUTS, "schedule-probe": [1]}),
    "an empty stem": lambda: pr.stack_cut_bytes({**NO_STACK_CUTS, "schedule-probe": [""]}),
    "a path": lambda: pr.stack_cut_bytes({**NO_STACK_CUTS, "schedule-probe": ["../P2-R2-Conv"]}),
    "not a list": lambda: pr.stack_cut_bytes({**NO_STACK_CUTS, "schedule-probe": "P2-R2-Conv"}),
    "not an object": lambda: pr.stack_cut_bytes([]),
}


@pytest.mark.parametrize("case", ["no cut", *STACK_CUT_RECORD_FAULTS])
def test_core_stack_cut_record_has_one_form(case):
    """read_core_stack_cuts reads only stack_cut_bytes's form of both folders' sorted, duplicate-free stem lists, and
    refuses any other stack-cuts.json by that name."""
    if case == "no cut":
        assert pr.read_core_stack_cuts(pr.stack_cut_bytes(NO_STACK_CUTS)) == NO_STACK_CUTS
        return
    with pytest.raises(pr.Refused, match=r"^stack-cuts\.json: "):
        pr.read_core_stack_cuts(STACK_CUT_RECORD_FAULTS[case]())


def test_format5_folders_keep_their_contract_without_limits():
    """P1's real format-5 folders predate the native stack: their raw inventory still reads under its own frozen rule
    (_hashes) and lists no limits file, and read_capture_limits, format 6's rule, refuses each by its first native
    stem."""
    for gc in (False, True):
        folder = format5_folder(gc=gc)
        listed = _hashes(folder)
        assert not [name for name in listed if name.endswith(".limits.txt")]
        first = min(name.removesuffix(".exit") for name in listed if name.endswith(".exit") and name != "tiny.exit")
        with pytest.raises(pr.Refused, match=rf"^{re.escape(first)}: "):
            pr.read_capture_limits(folder)


def format6_folder(*, gc=False):
    variable = "BET2428_FORMAT6_GC_CAPTURE" if gc else "BET2428_FORMAT6_CAPTURE"
    value = os.environ.get(variable)
    if not value or not Path(value).is_dir():
        target = "capture-gc GC_CAPTURE_DIR=/scratch/out/schedule-probe-gc" if gc else (
            "capture CAPTURE_DIR=/scratch/out/schedule-probe")
        pytest.fail(f"Missing real format-6 captures: D's H1 build runs BET2428_PROBE=1 BET2428_PROBE_ALL=1 make -C "
                    f"bench/schedule_probe {target}, and its P2 python-checks set {variable} to that folder; "
                    f"elsewhere set {variable} to that build's downloaded folder. Do not synthesize captures.")
    return Path(value)


def test_format6_capture_limits():
    """H1's P2 python-checks node (build.sh) over the build's own `capture` and `capture-gc` folders: every native
    command ran at the grade runner's stack, recorded in its hash-bound limits file, tiny.v's rocq compile has none,
    and the stack-cut list names exactly the commands that overflowed (read_capture_limits)."""
    for gc in (False, True):
        assert pr.read_capture_limits(format6_folder(gc=gc)).native


def test_native_guarded_capture_manifest_and_fixture_inputs():
    root = Path(__file__).resolve().parents[1]
    makefile = (root / "bench/schedule_probe/Makefile").read_text()
    assert "BOUNDED_ENTRY_ROWS = P2-R5-bounded P2-R8" in makefile
    assert "GUARDED_ROWS = P2-R5 P2-R5-bounded P2-R8 P2-R9 B09 B10" in makefile
    assert "capture-guarded" in makefile and "native_capture.py" in makefile
    harness = (root / "bench/schedule_probe/schedule_probe.ml").read_text()
    assert "capture_bounded_entry" in harness and "native_r9_result" in harness
    fixtures = (root / "bench/schedule_probe/FixtureExport.v").read_text()
    # utils re-exports bytestring's String Notation and BinNat's N notation.
    # Importing eta_cbn_portfolio alone does not import either notation here.
    assert "From MetaRocq.Utils Require Import utils." in fixtures
    assert re.search(
        r"Definition native_cfu_full_result pb :=\s*"
        r"SafeTemplateCheckerEtaConv\.eta_oracle_conv native_impl native_schedule_X nil pb\s*"
        r"native_cfu_t eta_cbn_portfolio\.cfu_ht eta_cbn_portfolio\.cfu_u eta_cbn_portfolio\.cfu_hu\.",
        fixtures,
    )
    for name in ("schedule_heta_l", "schedule_heta_r", "r8_ht", "r8_hu", "r9_ht", "r9_hu", "r9_X"):
        assert name in fixtures
    # The last four are closed values that OCaml would evaluate when the extracted module loads, each a search over
    # 64 machine runs (budget) or 64 bounded-oracle calls (cfu, rfu) outside every conversion the harness prints, so
    # no printed conversion would show that work (FixtureExport.v's export comment).
    for removed in ("real_full_oracle_accepts_eta", "real_bounded_oracle_accepts_eta",
                    "R3_bounded_oracle_only", "R8_caught_exhaustion_succeeds",
                    "R9_bounded_ordinary_after_exhaustion", "R9_real_bounded_then_full_machine",
                    "B09_boundary", "B10_boundary",
                    "native_budget_K", "native_budget_shared_K", "native_cfu_K", "native_rfu_K"):
        assert removed not in fixtures and removed not in harness
    # Renaming the export must not bring back the same load-time searches. Match whole qualified names, not
    # budget_K_minus_1-style identifiers or the possessive "eta_cbn_portfolio's budget_K" in the export comment.
    for removed in ("budget_K", "budget_shared_K", "cfu_K", "rfu_K"):
        assert not re.search(rf"\beta_cbn_portfolio\.{removed}(?![\w'])", fixtures)


def _split_depth0(text, separator):
    """``text`` cut at each ``separator`` that stands outside every parenthesis, bracket and brace."""
    parts, depth, start, i = [], 0, 0, 0
    while i < len(text):
        if text[i] in "([{":
            depth += 1
        elif text[i] in ")]}":
            depth -= 1
        elif depth == 0 and text.startswith(separator, i):
            parts.append(text[start:i])
            i = start = i + len(separator)
            continue
        i += 1
    return [*parts, text[start:]]


def _unwrap(text):
    """``text`` without one pair of parentheses that encloses all of it, or ``text`` itself."""
    depth = 0
    for i, char in enumerate(text):
        depth += (char == "(") - (char == ")")
        if depth == 0:
            return text[1:-1] if i == len(text) - 1 and i > 0 else text
    return text


def _record_field_arities(interface, record):
    """The argument count of each function-typed field of ``type record = { ... }`` in an extracted ``.mli``: the
    arrows outside parentheses in the field's type, once its own outer parentheses are removed."""
    match = re.search(rf"^type {re.escape(record)} = \{{(.*?)\}}", interface, re.M | re.S)
    assert match, f"no record type {record}"
    arities = {}
    for field in filter(str.strip, _split_depth0(match.group(1), ";")):
        name, type_text = (part.strip() for part in field.split(":", 1))
        arities[name] = len(_split_depth0(_unwrap(type_text), "->")) - 1
    return arities


def _ocaml_code(text):
    """``text`` with every (nested) OCaml comment blanked out, its newlines kept, so line numbers stay."""
    out, depth, i = [], 0, 0
    while i < len(text):
        step = 2 if text.startswith("(*", i) or (depth and text.startswith("*)", i)) else 1
        if step == 2:
            depth += 1 if text[i] == "(" else -1
        chunk = text[i:i + step]
        out.append(chunk if step == 1 and not depth else re.sub(r"[^\n]", " ", chunk))
        i += step
    return "".join(out)


def test_native_harness_oracle_lambdas_take_every_extracted_argument():
    """C's real extracted ``conv_oracle`` (``pCUICTypeCheckerEta.mli``, pinned by ``test_probe_patch``) gives the
    record field ``oracle_conv`` 8 arguments and ``oracle_conv_bounded`` 10, the erased typing witnesses included.
    Every use of either field in a harness ``.ml`` under ``bench/schedule_probe`` must be ``FIELD = (fun P1 .. Pn ->``
    with exactly that many parameters before the body; any other form of use is refused, not passed."""
    import test_probe_patch as tpp
    interface_path = tpp.CANDIDATE_SRC / "pCUICTypeCheckerEta.mli"
    interface = interface_path.read_bytes()
    assert hashlib.sha256(interface).hexdigest() == tpp.CANDIDATE_SHA256["pCUICTypeCheckerEta.mli"]
    arities = _record_field_arities(interface.decode(), "conv_oracle")
    assert arities == {"oracle_conv": 8, "oracle_conv_bounded": 10}
    field = re.compile(r"\b(" + "|".join(sorted(arities, key=len, reverse=True)) + r")\b")
    lam = re.compile(r"\s*=\s*\(fun((?:\s+[a-z_][A-Za-z0-9_']*)+)\s*->")
    sites = {}
    for path in sorted((Path(__file__).resolve().parent / "schedule_probe").glob("*.ml")):
        text = _ocaml_code(path.read_text())
        for use in field.finditer(text):
            where = f"{path.name}:{text.count(chr(10), 0, use.start()) + 1}"
            fun = lam.match(text, use.end())
            assert fun, f"{where}: {use.group(1)} is used in a form other than `= (fun ... ->`"
            sites[where] = (use.group(1), len(fun.group(1).split()))
    assert sites, "no harness use of a conv_oracle field"
    assert {where: arity for where, (name, arity) in sites.items() if arity != arities[name]} == {}


@pytest.mark.parametrize("k", [None, 0, 128])
def test_native_search_never_invents_positive_k(k):
    w = PortfolioLines(capture=True)
    stdout = ""
    for n in range(128):
        answer = "accepted" if k is not None and n >= k else "fuel"
        a = portfolio_attempt("bounded-entry", answer)
        a.update(conv_fuel_bound=128, red_fuel_bound=n, conversion_depth=0, reduction_depth=0,
                 conversion_units=0, reduction_units=0)
        w.add("bounded-entry", {"mode": "bounded-entry", "sample": f"B09/search/{n}", "pb": "Conv", "oracle": a})
        stdout += f"B09 Conv search/{n} {answer}\n"
    if k is not None:
        stdout += f"B09 Conv K {k}\n"
    result = pr.classify_portfolio_row("B09", "Conv", stdout, w.text(), 0, sample="search")
    assert result["classification"] == "wrong answer" and result["report_triggers"]


def test_native_runner_roundtrip_and_missing_receipt_refusal(tmp_path, monkeypatch, bucket, store):
    nc, capture, env, events, receipt = native_runner(tmp_path, monkeypatch, bucket, store)

    def execute(root, folder, stem, env, command):
        if any(event[0] == "execute" for event in events):
            previous = [event[1] for event in events if event[0] == "execute"][-1]
            assert ("upload", previous + ".sha256.txt") in events
        events.append(("execute", stem))
        return write_native_witness(folder, stem, env, command)
    monkeypatch.setattr(nc, "execute", execute)
    assert nc.capture_guarded(tmp_path, capture, env) == 0
    assert events.index(("upload", "before-native.json")) < events.index(("execute", "P2-R5-Conv"))
    assert ("upload", "metarocq.tar.gz") not in events
    assert json.loads((capture / "before-native.json").read_text()) == receipt
    report = nc.read_capture(capture)
    assert len(report["commands"]) == 60
    assert not report["report_triggers"]
    manifest = capture / "native-raw-sha256.txt"
    manifest.write_text("".join(line for line in manifest.read_text().splitlines(keepends=True)
                                if "P2-R5-Conv.record.json" not in line))
    with pytest.raises(nc.tp.Refused, match="missing|inventory"):
        nc.read_capture(capture)


def test_native_reader_requires_the_grade_stack_in_every_limits_file(tmp_path, monkeypatch, bucket, store):
    """A hash-bound capture whose commands recorded the limits of the form before BET-59's condition 2 (no stack
    lines) reads every completed command as `effective process limits not established`: the reader recomputes each
    classification with the same rule. No B09/B10 search is a witness, so their boundary samples are unrun."""
    nc, capture, env, _, _ = native_runner(tmp_path, monkeypatch, bucket, store)

    def execute(root, folder, stem, env, command):
        code = write_native_witness(folder, stem, env, command)
        (folder / (stem + ".limits.txt")).write_text("core_blocks=0\nas_bytes=25769803776\n")
        return code
    monkeypatch.setattr(nc, "execute", execute)
    assert nc.capture_guarded(tmp_path, capture, env) == 1
    report = nc.read_capture(capture)
    assert len(report["commands"]) == 60
    assert {(r["classification"], r["reason"]) for r in report["commands"]} == {
        ("wrong answer", "effective process limits not established"), ("unrun", "native search did not establish K")}
    assert "P2-R9-Conv: effective process limits not established" in report["report_triggers"]



@pytest.mark.parametrize("clock,terms,reason", [
    (NATIVE_CLOCK, {}, None),
    ({"error": "unreadable"}, {}, "unrun: unreadable"),
    ({"error": None}, {}, "unrun: noninteger clock bound"),
    (NATIVE_CLOCK, {"limit": None}, "unrun: missing or invalid row limit"),
    (NATIVE_CLOCK, {"limit": 599}, "unrun: missing or invalid row limit"),
    (NATIVE_CLOCK, {"limit": 600.0}, "unrun: missing or invalid row limit"),
    (NATIVE_CLOCK, {"tail": None}, "unrun: missing or invalid native tail"),
    (NATIVE_CLOCK, {"tail": 424}, "unrun: missing or invalid native tail"),
    (NATIVE_CLOCK, {"tail": True}, "unrun: missing or invalid native tail"),
    (NATIVE_CLOCK, {"tail": "425"}, "unrun: missing or invalid native tail"),
    (NATIVE_CLOCK, {"need": None}, "unrun: missing or invalid Timeout need"),
    (NATIVE_CLOCK, {"need": 240}, "unrun: missing or invalid Timeout need"),
    (NATIVE_CLOCK, {"need": 1472}, "unrun: missing or invalid Timeout need"),
    (NATIVE_CLOCK, {"need": "1471"}, "unrun: missing or invalid Timeout need"),
])
def test_native_unknown_bound_or_term_leaves_unrun(clock, terms, reason):
    """Only ROW_LIMIT 600, NATIVE_TAIL 425 and TIMEOUT_NEED 1471 open a window; any other value of one (absent,
    another int, a float, a bool, a string, c8ed4542's 240 s reserve) or an unknown bound leaves the command unrun
    with that reason."""
    from schedule_probe import native_capture as nc
    window = nc.command_window(clock, now=1000, **{"limit": 600, "tail": 425, "need": 1471, **terms})
    assert (window["allowed"], window["reason"]) == (reason is None, reason)


def test_native_search_off_keeps_no_k_and_off_does_not_duplicate_1s_trigger(tmp_path, monkeypatch, bucket, store):
    nc, capture, env, _, _ = native_runner(tmp_path, monkeypatch, bucket, store)
    seen_commands = {}

    def execute(root, folder, stem, env, command):
        seen_commands[stem] = list(command)
        seconds = 1.5 if command[13:15] == ["P2-R5-bounded", "Conv"] else 0.1
        return write_native_witness(folder, stem, env, command, seconds=seconds)
    monkeypatch.setattr(nc, "execute", execute)
    assert nc.capture_guarded(tmp_path, capture, env) == 0
    assert seen_commands["B09-Conv-search"][12:] == ["./schedule_probe.exe", "B09", "Conv", "search"]
    assert seen_commands["B09-Conv-search.off"][12:] == ["./schedule_probe.exe", "B09", "Conv", "search"]
    report = nc.read_capture(capture)
    wall_triggers = [t for t in report["report_triggers"] if "exceeded 1 s wall" in t]
    assert wall_triggers == ["P2-R5-bounded Conv: real bounded attempt exceeded 1 s wall"]
