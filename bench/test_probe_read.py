"""``probe_read.py``: ``read_probe`` one case per row of plan.md v20, 5.4, ``profile_md``, and T2's first real probe
run.

The real run (``test_read_probe_on_the_first_real_probe_run``) is an accepted run of 31 s: it has no cap, no refusal
and no ``gc`` line. The rows it cannot show are tested on outputs constructed, line by line, in the exact form of the
probe's writer (``safechecker-plugin/src/bet2428_probe.ml``: compact JSON, keys in ``bench/PROBE.md``'s order, seconds
with 6 decimals, counts as integers; :class:`ProbeLines`). The records are ``check_run.record_doc``'s (the runner's own
writer) and the samples ``check_run.Sampler``'s (its own writer, over a fake ``/proc``). Constructed declaration names
are invented (``Diag.example.*``), never an r188 name; the real run is read from the private fixture store's
``probe/first-run/``.
"""

from __future__ import annotations

import json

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
    with pytest.raises(pr.Refused, match="^probe line 1 is not the probe line of format 2 at seq 0$"):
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
