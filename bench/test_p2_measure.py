"""Synthetic semantic P2 cases, not native captures or measured benchmark evidence.

CLI tests cover both explicit normalized-format-6 input and raw protocol-contract
unit streams decoded by probe_read. Real H1 captured fixtures will be verified on D's build.
"""
from __future__ import annotations

import copy
import hashlib
import json
from fractions import Fraction

import pytest

import check_run
import p2_measure as p2


OBJECTS = (
    "Checker_basic_properties_directed_both_ca_total",
    "Checker_basic_properties_directed_both_cb_total",
    "Checker_fuzzdecoder_both_ca_iff",
    "Checker_fuzzdecoder_both_ca_total",
    "Checker_fuzzdecoder_both_cb_iff",
    "Checker_fuzzdecoder_both_cb_total",
    "Checker_basic_properties_directed_both",
    "Checker_fuzzdecoder_both",
    "Checker_json_fuzzer_both_ca_total",
)
SITES = (
    ("Igraph.ClMemset.memset304_run",),
    ("Igraph.ClMemset.memset304_run",),
    ("Opendnp3.Clf0Memset.memset304_run",),
    ("Opendnp3.Clf0Memset.memset304_run",),
    ("Opendnp3.Clf0Memset.memset304_run",),
    ("Opendnp3.Clf0Memset.memset304_run",),
    ("Igraph.MallocNodesU.brk_grow_ok_aligned_elim", "Igraph.MallocInv.size_to_class_range"),
    ("Opendnp3.Common.PropExec.wrap_above_sp", "Opendnp3.RefMemset.memset304_ws_cover",
     "Opendnp3.CExecSound2.aligned_sound", "Opendnp3.RefIosHole.RefIosRun.ios_run_eq",
     "Opendnp3.RefStartup4.fin_c9"),
    ("LinuxProcessSemantics.LinuxProcessSem.Checks.Witness.Fs.Namei.unlinkat_body_witness_ok",
     "LinuxProcessSemantics.LinuxProcessSem.Checks.Sys.Fs.Namei.check_unlinkat_body_complete_ok",
     "LinuxProcessSemantics.LinuxProcessSem.Checks.Sys.Fs.Namei.check_unlinkat_body_complete_unmodeled",
     "LinuxProcessSemantics.LinuxProcessSem.Checks.Sys.Fs.Pipe.check_pipe2_complete_ok",
     "YajlRuby.Clf.C_Startup_B.C_memset.memset_body"),
)
PREFIX = "Harness.Submission."
SHA = "a" * 64
COMMITS = {"BASE": "66799c56d6f73adcaef876c1328b96e2180c5837", "C": "c" * 40,
           "D": "d" * 40, "TOOLS": "a" * 40, "READER": "b" * 40,
           "FCASE": "e" * 40, "FPROBE": "5b1a7a05a01bcda888ec76ccb9f6c4bc15d985ca"}
GATES = dict.fromkeys(("native", "proof", "axiom", "default_specialization", "full_fallback", "extraction"), True)


def attempt(stage, answer=None):
    answers = {"syntactic": "different", "short-machine": "CbnFail", "bounded-oracle": "accepted",
               "full-machine": "CbnFail", "full-oracle": "accepted"}
    answer = answer or answers[stage]
    fuel = None
    if stage.endswith("oracle"):
        fuel = {"conversion": 1278 if stage == "bounded-oracle" else 1 << 62,
                "reduction": 1760 if stage == "bounded-oracle" else 1 << 62,
                "conversion_depth": 2, "reduction_depth": 3, "conversion_units": 2,
                "reduction_units": 3, "conversion_fuel_o": 0, "reduction_fuel_o": 0,
                "reducer_entries": 1, "nested_fuel": False, "caught_exhaustion": False}
    machine = stage.endswith("machine")
    return {"stage": stage, "answer": answer,
            "why": "CbnWSteps" if machine and answer == "CbnFail" else None,
            "budget": (1_000_000 if stage == "short-machine" else 4_000_000_000) if machine else None,
            "steps": (1_000_000 if stage == "short-machine" else 4_000_000_000) if machine else None,
            "seconds": 1, "cpu_s": 1, "fuel": fuel}


def call(last="bounded-oracle", answer=None, idx=0):
    attempts = [attempt(s) for s in p2.STAGES[:p2.STAGES.index(last) + 1]]
    for a in attempts[:-1]:
        if a["stage"].endswith("oracle"):
            a["answer"] = "error"
    if answer:
        attempts[-1] = attempt(last, answer)
    ok = attempts[-1]["answer"] in ("equal", "CbnYes", "accepted")
    return {"idx": idx, "attempts": attempts, "seconds": len(attempts), "cpu_s": len(attempts),
            "result": "ok" if ok else "refused", "fuel": attempts[-1]["answer"] == "fuel"}


def site(name, last="bounded-oracle"):
    return {"name": PREFIX + name, "status": "completed" if last == "bounded-oracle" else
            "completed-without-bounded-stage", "calls": [call(last, "CbnYes" if last == "short-machine" else None)],
            "open_calls": [], "conversion_count": 1}


def run(name=OBJECTS[0], role="D", sample=1, wall=100):
    source = {"plain_F": "BASE", "plain_C": "C", "observed_D": "D"}.get(role, role)
    identity = {"build_commit": COMMITS[source], "tools_commit": COMMITS["TOOLS"],
                "reader_commit": COMMITS["READER"], "build_sha256": SHA, "tree_sha256": SHA,
                "image_digest": "sha256:" + SHA, "check_file_sha256": SHA,
                "driver": dict.fromkeys(check_run.DRIVER_FILES, SHA), "flags": ["-native-compiler", "no"],
                "caps": {"time_seconds": 7200 if role == "FPROBE" or sample in (1001, 1002, 1003) else 19780,
                         "memory_bytes": 253952000000},
                "resource_policy": {"cpu": 1, "memory_bytes": 253952000000},
                "cache_policy": {"process": "fresh", "tree": "fresh-unpacked", "host_cache": "not-cleared"},
                "instance_type": "c3-highmem-8", "node_cpu": {"model": "test CPU", "cpus": 8},
                "started_at": "2026-12-09T01:00:00Z", "ended_at": "2026-12-09T02:00:00Z"}
    result = {"format": 6, "object": name, "role": role, "sample": sample,
              "kind": "declaration" if sample in (1001, 1002, 1003) else "object",
              "declaration": PREFIX + SITES[8][3] if sample in (1001, 1002, 1003) else None,
              "profile": "none", "status": "accepted", "verdict": "accepted", "exit_status": 0,
              "capture": False, "shadow": False, "domain": dict(p2.DOMAIN), "identity": identity,
              "wall_seconds": wall, "cpu_seconds": wall, "memory_peak_bytes": 100,
              "plain_output": "Environment is well-formed\n", "expected_output": "Environment is well-formed\n",
              "sites": [], "kernames": [],
              "captured_m1": [], "captured_open": [], "unknown": [], "active_phase": None}
    return result


def runs():
    result = []
    for i, name in enumerate(OBJECTS):
        r = run(name)
        r["sites"] = [site(s) for s in SITES[i]]
        if i < 2:
            r["captured_m1"] = [{"name": r["sites"][0]["name"], "idx": 0}]
        elif i < 6:
            extra = site("Opendnp3.RefStartup4.tls_c4")
            r["sites"].append(extra)
            r["captured_open"] = [extra["name"]]
        r["kernames"] = [s["name"] for s in r["sites"]]
        result.append(r)
    return result


def controls():
    return [run(name, role, 2001) for name in p2.FAST_OBJECTS for role in p2.PREFLIGHT_ROLES]


def arms(f=(100, 100, 100), d=(100, 100, 100)):
    name = OBJECTS[8]
    return ([run(name, "FPROBE", n, w) for n, w in zip((1001, 1002, 1003), f)],
            [run(name, "D", n, w) for n, w in zip((1001, 1002, 1003), d)])


def decision(rs=None, **kwargs):
    f, d = arms()
    defaults = {"controls": controls(), "pipe2": p2.pipe2_compare(f, d), "gates": GATES,
                "identities": COMMITS}
    defaults.update(kwargs)
    return p2.decide(runs() if rs is None else rs, **defaults)


def row(result, tag):
    return next(r for r in result["rows"] if r["row"] == tag)


@pytest.mark.parametrize("case", ("exact", "missing", "duplicate", "substitution", "extra", "order", "sites",
                                  "ambiguity", "unreached", "open", "bypass", "captures", "all-calls"))
def test_inventory_rows(case):
    rs = runs()
    assert p2.OBJECTS == OBJECTS
    assert tuple(p2.REQUIRED_SITES[n] for n in OBJECTS) == SITES
    assert (p2.SHORT_BUDGET, p2.CONV_FUEL, p2.RED_FUEL) == (1000000, 1278, 1760)
    if case in ("missing", "duplicate", "substitution", "extra", "order"):
        if case == "missing":
            rs.pop()
        elif case == "duplicate":
            rs[-1] = rs[0]
        elif case == "substitution":
            rs[0]["object"] = "Checker_wrong"
        elif case == "extra":
            rs.append(copy.deepcopy(rs[0]))
        else:
            rs.reverse()
        with pytest.raises(p2.Refused, match="O1.O9"):
            p2.inventory(rs)
        return
    if case == "ambiguity":
        rs[6]["kernames"].append("Other." + SITES[6][0])
        with pytest.raises(p2.Refused, match="ambiguous"):
            p2.inventory(rs)
        return
    if case in ("unreached", "sites"):
        rs[6]["sites"].pop(0)
    elif case == "open":
        s = rs[6]["sites"][0]
        c = s["calls"].pop()
        c["attempts"][-1]["answer"] = None
        c.update(active_stage="bounded-oracle", result=None, fuel=False)
        s.update(status="reached-open", open_calls=[c], conversion_count=None)
        rs[6].update(status="time cap", verdict="time cap", exit_status=None)
    elif case == "bypass":
        rs[6]["sites"][0] = site(SITES[6][0], "short-machine")
    elif case == "captures":
        rs[0]["captured_m1"].append({"name": PREFIX + "Igraph.Extra.m1", "idx": 9})
        rs[3]["captured_open"] = []
    elif case == "all-calls":
        rs[8]["sites"][0]["calls"].append(call("full-oracle", idx=1))
        rs[8]["sites"][0]["conversion_count"] = 2
    result = p2.inventory(rs)
    assert [o["object"] for o in result["objects"]] == list(OBJECTS)
    s = result["objects"][6]["sites"][0]
    assert s["suffix"] == SITES[6][0]
    assert s["name"] == PREFIX + SITES[6][0]
    if case in ("unreached", "sites", "open", "captures"):
        assert result["coverage_complete"] is False
    else:
        assert result["coverage_complete"] is True
    if case == "bypass":
        assert s["status"] == "completed-without-bounded-stage" and not s["unknown"]
    if case == "all-calls":
        assert len(result["objects"][8]["sites"][0]["calls"]) == 2
        assert result["objects"][8]["sites"][0]["memory_bound_basis"] == "object cgroup peak upper bound, not per-call peak"


@pytest.mark.parametrize("ratio,expected", ((Fraction(89999, 100000), "unmatched/unknown"),
    (Fraction(9, 10), "pass"), (Fraction(1), "pass"), (Fraction(11, 10), "pass"),
    (Fraction(110001, 100000), "fail")))
def test_preflight_ratio_boundaries(ratio, expected):
    cs = controls()
    for c in cs:
        if c["role"] == "observed_D":
            c["wall_seconds"] = 100 * ratio
    result = p2.preflight(cs)
    assert result["status"] == expected
    assert result["passed"] is (expected == "pass")
    assert all(r["d_over_c"] == ratio for r in result["checks"])


@pytest.mark.parametrize("case", ("all", "missing", "second-control", "bad-wall", "role", "hash", "hardware",
                                  "date", "skipped", "cap", "error", "output", "baseline", "diagnostics", "cf"))
def test_preflight_rows(case):
    cs = controls()
    if case == "missing":
        cs.pop()
    elif case == "second-control":
        extra = copy.deepcopy(cs)
        for c in cs:
            c["control_id"] = "first"
        for c in extra:
            c["control_id"] = "second"
        extra[-1]["plain_output"] = "different\n"
        cs += extra
    elif case == "bad-wall":
        for bad in (None, True, -1, float("nan"), float("inf"), "wrong"):
            changed = copy.deepcopy(cs)
            changed[-1]["wall_seconds"] = bad
            assert p2.preflight(changed)["passed"] is False
        return
    elif case == "role":
        cs[-1]["role"] = "D"
    elif case == "hash":
        cs[-1]["identity"]["driver"]["runner.py"] = "b" * 64
    elif case == "hardware":
        cs[-1]["identity"]["node_cpu"]["model"] = "unknown"
    elif case == "date":
        cs[-1]["identity"]["ended_at"] = "2026-12-10T00:00:00Z"
    elif case in ("skipped", "cap", "error"):
        cs[-1].update(status={"skipped": "skipped", "cap": "time cap", "error": "refused"}[case],
                      verdict="refused", exit_status=1)
    elif case == "output":
        cs[-1]["plain_output"] = "other\n"
    elif case == "baseline":
        for c in cs:
            if c["object"] == p2.FAST_OBJECTS[-1]:
                c["plain_output"] = "same wrong output\n"
    elif case == "diagnostics":
        cs[-1]["plain_output"] += 'BET2428-PROBE {"ev":"probe","format":6}\n'
    elif case == "cf":
        for c in cs:
            if c["role"] == "plain_F":
                c["wall_seconds"] = Fraction(1, 1000)
    result = p2.preflight(cs)
    assert result["passed"] is (case in ("all", "diagnostics", "cf"))
    if case == "second-control":
        assert len(result["checks"]) == 6
    assert result["measured_benefit"] is False


@pytest.mark.parametrize("delta", (-1, 0, 1))
@pytest.mark.parametrize("shape", ("disjoint", "touching", "overlapping"))
def test_pipe2_strict_boundaries(delta, shape):
    median = Fraction(110000 + delta, 1000)
    f = (99, 100, 101)
    d = (median - 1, median, median + 1)
    if shape == "touching":
        d = (101, median, median + 1)
    elif shape == "overlapping":
        d = (100, median, median + 1)
    result = p2.pipe2_compare(*arms(f, d))
    assert result["regression"] is (delta > 0 and shape == "disjoint")
    assert result["speedup"] is None
    assert result["d_median"] == median


@pytest.mark.parametrize("case", ("d-cap", "f-cap", "mixed", "both-cap", "hardware", "date", "cache", "hash",
                                  "missing", "duplicate", "renumbered", "skipped", "all-reasons"))
def test_pipe2_censoring_and_matching(case):
    f, d = arms()
    if case in ("d-cap", "both-cap"):
        d[0].update(status="time cap", verdict="time cap", exit_status=None, wall_seconds=7200)
    if case in ("f-cap", "mixed", "both-cap"):
        for c in f[:1 if case == "mixed" else 3]:
            c.update(status="time cap", verdict="time cap", exit_status=None, wall_seconds=7200)
    if case in ("hardware", "all-reasons"):
        d[0]["identity"]["node_cpu"]["cpus"] = 16
    if case in ("date", "all-reasons"):
        d[1]["identity"]["ended_at"] = "2026-12-10T01:00:00Z"
    if case in ("cache", "all-reasons"):
        d[2]["identity"]["cache_policy"]["tree"] = "reused"
    if case == "hash":
        d[0]["identity"]["driver"]["check_run.py"] = "b" * 64
    if case in ("missing", "all-reasons"):
        f.pop()
    if case == "duplicate":
        d[-1] = copy.deepcopy(d[0])
    if case == "renumbered":
        d[-1]["sample"] = 1004
    if case == "skipped":
        d[-1].update(status="skipped", verdict="skipped", exit_status=None)
    result = p2.pipe2_compare(f, d)
    assert result["regression"] is (True if case == "d-cap" else None)
    if case == "f-cap":
        assert result["status"] == "F-lower-bound"
        assert result["f_median"] is None and len(result["f_lower_bounds"]) == 3
    elif case != "d-cap":
        assert result["status"] == "inconclusive"
    if case == "all-reasons":
        assert len(result["reasons"]) >= 4
    assert result["speedup"] is None


@pytest.mark.parametrize("delta", (-1, 0, 1))
@pytest.mark.parametrize("dimension", ("wall", "peak"))
def test_absolute_boundaries(delta, dimension):
    rs = runs()
    if dimension == "wall":
        rs[0]["wall_seconds"] = Fraction(9890000 + delta, 1000)
    else:
        rs[0]["memory_peak_bytes"] = 126976000000 + delta
    result = decision(rs)
    assert result["objects"][0]["absolute_target_met"] is (delta <= 0)
    assert row(result, "Q6" if delta <= 0 else "Q7")["applies"] is True


@pytest.mark.parametrize("tag", tuple(f"Q{i}" for i in range(1, 16)))
def test_outcome_rows(tag):
    rs = runs()
    kwargs = {}
    if tag == "Q1":
        kwargs["gates"] = {**GATES, "full_fallback": False}
    elif tag == "Q2":
        kwargs["identities"] = {**COMMITS, "TOOLS": "bad"}
    elif tag == "Q3":
        rs[0]["memory_peak_bytes"] = True
    elif tag == "Q4":
        rs[0].update(status="skipped", verdict="skipped", exit_status=None)
    elif tag == "Q5":
        rs[0].update(status="checker-oom", verdict="checker-oom", exit_status=1)
    elif tag == "Q7":
        rs[0]["wall_seconds"] = Fraction(9890001, 1000)
    elif tag == "Q8":
        rs[6]["sites"].pop()
    elif tag == "Q9":
        rs[6]["sites"][0] = site(SITES[6][0], "short-machine")
    elif tag == "Q10":
        kwargs["pipe2"] = p2.pipe2_compare(*arms(d=(112, 113, 114)))
    elif tag == "Q11":
        kwargs["pipe2"] = p2.pipe2_compare(*arms(d=(110, 110, 110)))
    elif tag == "Q12":
        f, d = arms()
        for c in f:
            c.update(status="time cap", verdict="time cap", exit_status=None, wall_seconds=7200)
        kwargs["pipe2"] = p2.pipe2_compare(f, d)
    elif tag == "Q13":
        f, d = arms()
        f.pop()
        kwargs["pipe2"] = p2.pipe2_compare(f, d)
    elif tag == "Q15":
        kwargs["reservation_exhausted"] = True
    result = decision(rs, **kwargs)
    assert [r["row"] for r in result["rows"]] == [f"Q{i}" for i in range(1, 16)]
    assert row(result, tag)["applies"] is True
    assert result["milestone"] == "G1"
    assert result["r2_exclusion"] is result["ac_established"] is result["shipping_authorized"] is False
    assert "cause_class" not in json.dumps(p2.jsonable(result))
    if tag != "Q14" and tag in ("Q1", "Q2", "Q3", "Q4", "Q5", "Q7", "Q8", "Q10", "Q13", "Q15"):
        assert result["candidate_ready"] is False


@pytest.mark.parametrize("status", ("time cap", "memory kill", "checker-oom", "checker-anomaly", "refused",
                                    "fuel-refusal-direct", "fuel-refusal-nested"))
def test_distinct_endings(status):
    rs = runs()
    rs[0].update(status=status, verdict=status, exit_status=None if status in ("time cap", "memory kill") else 1,
                 active_phase="full-oracle")
    result = decision(rs)
    assert result["objects"][0]["ending"] == status
    assert result["objects"][0]["active_phase"] == "full-oracle"
    assert row(result, "Q5")["applies"]


@pytest.mark.parametrize("case", ("order", "capture", "shadow", "domain", "negative", "missing", "nan",
                                  "bad-commit", "bad-tooling", "missing-gate", "unprinted", "caught"))
def test_strict_semantic_validation(case):
    rs = runs()
    c = rs[0]["sites"][0]["calls"][0]
    if case == "order":
        c["attempts"].reverse()
    elif case in ("capture", "shadow"):
        rs[0][case] = True
    elif case == "domain":
        rs[0]["domain"]["conversion_fuel"] += 1
    elif case in ("negative", "missing", "nan"):
        c["attempts"][0]["seconds"] = {"negative": -1, "missing": None, "nan": float("nan")}[case]
    elif case == "bad-commit":
        rs[0]["identity"]["build_commit"] = "c" * 40
    elif case == "bad-tooling":
        rs[0]["identity"]["tools_commit"] = "short"
    elif case == "missing-gate":
        assert not decision(rs, gates={})["candidate_ready"]
        return
    elif case == "unprinted":
        rs[0]["sites"][0]["conversion_count"] += 1
    elif case == "caught":
        c["attempts"][-1]["fuel"].update(conversion_fuel_o=1, caught_exhaustion=True)
    result = decision(rs)
    if case == "caught":
        assert result["objects"][0]["absolute_target_met"]
        assert result["inventory"]["objects"][0]["sites"][0]["calls"][0]["result"] == "ok"
    else:
        assert not result["candidate_ready"]
        assert row(result, "Q8" if case == "unprinted" else "Q2" if case in
                   ("capture", "shadow", "bad-commit", "bad-tooling") else "Q3")["applies"]


@pytest.mark.parametrize("field", ("wall_seconds", "cpu_seconds", "memory_peak_bytes"))
@pytest.mark.parametrize("bad", (None, True, False, -1, float("inf"), float("-inf"), float("nan")))
def test_invalid_measurements_never_pass(field, bad):
    rs = runs()
    rs[0][field] = bad
    result = decision(rs)
    assert row(result, "Q3")["applies"]
    assert not result["candidate_ready"]


@pytest.mark.parametrize("field,bad", (("instance_type", None), ("instance_type", True),
    ("instance_type", "unknown"), ("node_cpu", None), ("node_cpu", {"model": None, "cpus": 8}),
    ("node_cpu", {"model": "test CPU", "cpus": True}), ("driver", {}), ("image_digest", "mutable:latest")))
def test_invalid_hardware_and_identity_hold_preflight(field, bad):
    cs = controls()
    cs[-1]["identity"][field] = bad
    assert not p2.preflight(cs)["passed"]


def test_false_acceptance_is_correctness_failure():
    result = decision(gates={**GATES, "false_acceptance": True})
    assert row(result, "Q1")["applies"] and not result["candidate_ready"]


def test_open_site_never_claims_m1_preservation():
    rs = runs()
    s = rs[0]["sites"][0]
    s.update(status="reached-open", conversion_count=None)
    result = p2.inventory(rs)
    retained = result["objects"][0]["sites"][0]
    assert retained["captured_m1"] == [{"idx": 0, "preservation": "unknown"}]
    assert not result["coverage_complete"]


@pytest.mark.parametrize("ending,output,cap,memory", (
    ("accepted", "Environment is well-formed and Diag.example.top has type False\n", False, False),
    ("memory kill", "Killed\n", False, True),
    ("memory kill", "Killed\n", True, True),
    ("time cap", "unfinished\n", True, False),
    ("checker-oom", "Fatal error: exception Out of memory\n", False, False),
    ("checker-anomaly", "Anomaly: unexpected exception\n", False, False),
    ("fuel-refusal-direct", "Error: Refused: the checker ran out of fuel in isconv_full\n", False, False),
    ("fuel-refusal-nested", "Error: Refused: the checker ran out of fuel in reduce_stack, while checking Test.x\n", False, False),
    ("refused", "Error: Not convertible\n", False, False)))
def test_raw_endings_remain_distinct(ending, output, cap, memory):
    raw = {"exit_status": 0 if ending == "accepted" else 1, "time_cap": cap, "oom_killed": memory,
           "input_refused": None, "setup_failed": None}
    assert p2._ending(raw, output) == ending


@pytest.mark.parametrize("gate", tuple(GATES))
def test_every_correctness_gate_is_required(gate):
    absent = dict(GATES)
    del absent[gate]
    assert not decision(gates=absent)["candidate_ready"]
    failed = decision(gates={**GATES, gate: False})
    assert row(failed, "Q1")["applies"] and not failed["candidate_ready"]


def test_missing_suffix_is_retained_as_unreached():
    rs = runs()
    name = rs[6]["sites"].pop(0)["name"]
    rs[6]["kernames"].remove(name)
    result = p2.inventory(rs)
    retained = result["objects"][6]["sites"][0]
    assert retained["suffix"] == SITES[6][0] and retained["name"] is None
    assert retained["status"] == "unreached" and retained["unknown"]


def test_non_sentinel_above_b_call_is_retained():
    rs = runs()
    extra = site("Igraph.Extra.large")
    large = call("full-oracle")
    large["attempts"][1].update(answer="CbnNoRule", why=None, steps=1)
    extra["calls"] = [large]
    rs[6]["sites"].append(extra)
    result = p2.inventory(rs)
    retained = result["objects"][6]["sites"][-1]
    assert retained["name"] == extra["name"] and retained["calls"] == [large]


def pinned(directory, name, data):
    path = directory / name
    path.write_bytes(data if isinstance(data, bytes) else json.dumps(data).encode())
    return {"path": name, "sha256": hashlib.sha256(path.read_bytes()).hexdigest()}


def source_index(directory, r=None, *, output=None, probe_kind="normalized-format-6"):
    directory.mkdir(exist_ok=True)
    r = r or runs()[0]
    output = r["plain_output"] if output is None else output
    identity = r["identity"]
    rid = check_run.run_id(identity["build_commit"], r["object"], r["kind"], r["declaration"], "none",
                            identity["caps"]["time_seconds"], sample=r["sample"])
    record = dict.fromkeys(check_run.RECORD_KEYS)
    record.update(format=3, run_id=rid, pod="pod", job="job", intent="intent", object=r["object"], kind=r["kind"],
                  declaration=r["declaration"], profile="none", probe=r["role"] in ("D", "observed_D", "FPROBE"),
                  build_commit=identity["build_commit"], build_sha256=SHA, tree_sha256=SHA, objects_sha256=SHA,
                  f_rows_sha256=SHA, image_digest=identity["image_digest"], driver=identity["driver"],
                  caps=identity["caps"], node="node", instance_type=identity["instance_type"],
                  node_cpu={**identity["node_cpu"], "mem_total_kb": 1, "errors": {}},
                  check_file_sha256=SHA, argv=["rocq", *identity["flags"]], executable="rocq",
                  exit_status=r["exit_status"], time_cap=r["status"] == "time cap",
                  oom_killed=r["status"] == "memory kill", wall_seconds=r["wall_seconds"],
                  cpu_seconds=r["cpu_seconds"], memory_peak_bytes=r["memory_peak_bytes"],
                  started_at=identity["started_at"], ended_at=identity["ended_at"], sample=r["sample"],
                  facts={"output_sha256": hashlib.sha256(output.encode()).hexdigest()})
    context = {"identity": identity, "expected_output": r["expected_output"],
               "captured_m1": r["captured_m1"], "captured_open": r["captured_open"], "kernames": r["kernames"]}
    payload = {k: r[k] for k in ("format", "capture", "shadow", "domain", "sites", "kernames")}
    index = {"format": 1, "kind": "p2-source", "role": r["role"],
             "record": pinned(directory, "record.json", record),
             "output": pinned(directory, "output.txt", output.encode()),
             "context": pinned(directory, "context.json", context),
             "probe": {"kind": probe_kind, "file": pinned(directory, "probe.json", payload)} if record["probe"] else None}
    (directory / "index.json").write_text(json.dumps(index))
    return directory / "index.json", record, index


def rewrite_index(path, index):
    path.write_text(json.dumps(index))


@pytest.mark.parametrize("case", ("hash", "accept-exit", "exit-no-accept", "existing", "capture", "shadow",
                                  "malformed", "wrong-format", "escape", "raw-delegation"))
def test_read_one_cli_refusals(case, tmp_path, capsys, monkeypatch):
    path, record, index = source_index(tmp_path)
    out = tmp_path / "normalized.json"
    if case == "hash":
        (tmp_path / "output.txt").write_text("tampered\n")
    elif case == "accept-exit":
        record["exit_status"] = 1
        index["record"] = pinned(tmp_path, "record.json", record)
    elif case == "exit-no-accept":
        index["output"] = pinned(tmp_path, "output.txt", b"no verdict\n")
        record["facts"]["output_sha256"] = index["output"]["sha256"]
        index["record"] = pinned(tmp_path, "record.json", record)
    elif case == "existing":
        out.write_text("keep\n")
    elif case in ("capture", "shadow", "wrong-format"):
        payload = json.loads((tmp_path / "probe.json").read_text())
        payload["format" if case == "wrong-format" else case] = 5 if case == "wrong-format" else True
        index["probe"]["file"] = pinned(tmp_path, "probe.json", payload)
    elif case == "malformed":
        output = 'BET2428-PROBE {broken\nEnvironment is well-formed\n'
        index["output"] = pinned(tmp_path, "output.txt", output.encode())
        record["facts"]["output_sha256"] = index["output"]["sha256"]
        index["record"] = pinned(tmp_path, "record.json", record)
    elif case == "escape":
        index["record"]["path"] = "../record.json"
    elif case == "raw-delegation":
        index["probe"] = {"kind": "raw-output", "file": index["output"]}
        called = []
        def reject(*args):
            called.append(True)
            raise p2.pr.Refused("format 6 observer pending")
        monkeypatch.setattr(p2.pr, "read_probe", reject)
    rewrite_index(path, index)
    assert p2.main(["read-one", "--index", str(path), "--out", str(out)]) == 1
    assert "refused" in capsys.readouterr().err
    if case == "existing":
        assert out.read_text() == "keep\n"
    else:
        assert not out.exists()
    if case == "raw-delegation":
        assert called == [True]


def test_raw_format_six_incomplete_header_is_refused(tmp_path):
    # Protocol-contract unit test: required header keys are absent, not a native captured fixture.
    output = 'BET2428-PROBE {"ev":"probe","format":6,"seq":0,"t":0}\nEnvironment is well-formed\n'
    path, _, index = source_index(tmp_path, output=output)
    index["probe"] = {"kind": "raw-output", "file": index["output"]}
    rewrite_index(path, index)
    with pytest.raises(p2.Refused, match="probe.*format"):
        p2.read_one(path)


def test_explicit_raw_decoder_hook_is_not_native_parity(tmp_path):
    path, _, index = source_index(tmp_path)
    payload = json.loads((tmp_path / "probe.json").read_text())
    index["probe"] = {"kind": "raw-output", "file": index["output"]}
    rewrite_index(path, index)
    normalized = p2.read_one(path, raw_decoder=lambda output, samples, record: payload)
    assert normalized["format"] == 6
    assert normalized["source"]["probe_input_kind"] == "raw-output"
    assert normalized["source"]["native_wire_parity_established"] is False


@pytest.mark.parametrize("case", (
    "bounded", "syntactic", "short", "full-rescue", "bounded-open", "full-open", "machine-open",
    "unknown-machine-steps", "closed-bounded", "closed-full", "idle", "stale-gc", "outside",
    "format5", "capture", "entry", "fault", "gap",
))
def test_read_one_format6_raw_probe(case, tmp_path):
    """Protocol-contract unit test through read-one; real H1 captured fixtures will be verified on D's build."""
    from test_probe_read import PortfolioLines, portfolio_attempt, portfolio_call, portfolio_gc

    r = run()
    name = PREFIX + SITES[0][0]
    w = PortfolioLines(capture=case == "capture")
    w.phase_start("checking")
    if case != "outside":
        w.decl_start(name, 0)
    stage = {"syntactic": "syntactic", "short": "short-machine", "full-rescue": "full-oracle"}.get(case, "bounded-oracle")
    c = portfolio_call(stage, decl=None if case == "outside" else name, pos=None if case == "outside" else 0)
    opened = case in ("bounded-open", "full-open", "machine-open", "unknown-machine-steps",
                      "closed-bounded", "closed-full", "idle")
    if opened:
        stage = {"bounded-open": "bounded-oracle", "closed-bounded": "bounded-oracle",
                 "machine-open": "full-machine", "closed-full": "full-machine",
                 "unknown-machine-steps": "short-machine"}.get(case, "full-oracle")
        g = portfolio_gc(stage, closed=case.startswith("closed-"), decl=name)
        if case == "unknown-machine-steps":
            g["conv_steps"] -= g["active_attempt"]["steps"]
            g["decl_steps"] -= g["active_attempt"]["steps"]
            g["active_attempt"]["steps"] = None
        if case == "idle":
            from test_probe_read import portfolio_aggregate
            g.update(idx=None, key=None, conv_stage=None, conv_s=None, conv_stage_s=None, conv_steps=None,
                     attempts=[], active_attempt=None, conv_lhs_head=None, conv_rhs_head=None,
                     decl_conv=portfolio_aggregate(), decl_steps=0)
        w.add("gc", g)
        r.update(status="time cap", verdict="time cap", exit_status=None, plain_output="unfinished\n")
    else:
        if case == "stale-gc":
            w.add("gc", portfolio_gc(decl=name))
        w.add("convert", c)
        if case != "outside":
            w.decl_end(name, 0, calls=[c])
        w.phase_end("checking", calls=[c] if case == "outside" else [])
    if case == "entry":
        w.add("bounded-entry", {"mode": "bounded-entry", "sample": "unit", "pb": "Conv",
                                "oracle": portfolio_attempt("bounded-entry")})
    output = w.text([r["plain_output"].rstrip("\n")])
    if case in ("format5", "fault", "gap"):
        events = [json.loads(line[len(check_run.PROBE_PREFIX):]) for line in w.lines]
        if case == "format5":
            events[0] = {"ev": "probe", "seq": 0, "t": 0, "format": 5, "pid": 1, "ocaml": "4.14.2",
                         "observer_fault": False, "capture": False, "all": False, "short_steps": None,
                         "oracle_cut_s": 1800, "shadow_threshold_s": 1, "shadow_cut_s": None,
                         "timer_interval": 4096, "idx_base": 0, "key_meaningful": 1000, "key_total": 100000}
            events = events[:1]
        elif case == "fault":
            events[-1]["observer_fault"] = True
        else:
            events[-1]["seq"] += 1
        output = "".join(check_run.PROBE_PREFIX + json.dumps(e) + "\n" for e in events) + r["plain_output"]
    path, _, index = source_index(tmp_path, r, output=output)
    index["probe"] = {"kind": "raw-output", "file": index["output"]}
    rewrite_index(path, index)
    out = tmp_path / "raw-normalized.json"
    if case in ("format5", "capture", "entry", "fault", "gap"):
        with pytest.raises(p2.Refused):
            p2.read_one(path)
        return
    assert p2.main(["read-one", "--index", str(path), "--out", str(out)]) == 0
    normalized = json.loads(out.read_text())
    assert normalized["format"] == 6 and normalized["domain"] == p2.DOMAIN
    assert normalized["capture"] is normalized["shadow"] is False
    assert normalized["source"]["probe_input_kind"] == "raw-output"
    assert normalized["source"]["native_wire_parity_established"] is False
    if case == "outside":
        assert normalized["sites"] == []
        assert normalized["outside_conversions"][0]["outside_epoch"] == 0
        return
    (s,) = normalized["sites"]
    assert s["name"] == name
    if opened:
        assert s["status"] == "reached-open" and s["calls"] == []
        if case == "idle":
            assert s["open_calls"] == []
            return
        (actual,) = s["open_calls"]
        assert normalized["status"] == "time cap" and actual["active_stage"] == stage
        assert actual["result"] is actual["fuel"] is None
        assert actual["active_attempt_closed"] is case.startswith("closed-")
        if not case.startswith("closed-") and stage.endswith("oracle"):
            assert actual["attempts"][-1]["fuel"]["nested_fuel"] is None
            assert actual["attempts"][-1]["fuel"]["caught_exhaustion"] is None
        if case == "unknown-machine-steps":
            assert actual["attempts"][-1]["steps"] is None
    else:
        assert s["status"] == ("completed-without-bounded-stage" if stage in p2.STAGES[:2] else "completed")
        assert s["conversion_count"] == 1 and s["open_calls"] == []
        (actual,) = s["calls"]
        assert actual["seconds"] == c["s"] and actual["result"] == "ok"
        assert actual["attempts"][0]["cpu_s"] is None
        assert "syntactic CPU unmeasured" in actual["cpu_basis"]
        if stage not in p2.STAGES[:2]:
            assert actual["attempts"][2]["fuel"]["conversion"] == 1278
            assert actual["attempts"][2]["fuel"]["reduction"] == 1760


def report_index(tmp_path):
    normalized = []
    all_runs = runs()
    f, d = arms()
    for i, r in enumerate(all_runs + controls() + f + d):
        directory = tmp_path / f"source-{i}"
        path, _, _ = source_index(directory, r)
        out = directory / "normalized.json"
        assert p2.main(["read-one", "--index", str(path), "--out", str(out)]) == 0
        normalized.append({"path": str(out.relative_to(tmp_path)), "sha256": hashlib.sha256(out.read_bytes()).hexdigest()})
    evidence = {"identities": COMMITS, "gates": GATES, "reservation_exhausted": False,
                "native_captures": ["synthetic-unit-evidence-not-captures"], "proof_evidence": [],
                "extraction_comparison": None, "ledger_snapshot": None, "final_measurements": None}
    index = {"format": 1, "kind": "p2-report", "objects": normalized[:9], "controls": normalized[9:18],
             "f_samples": normalized[18:21], "d_samples": normalized[21:24],
             "evidence": pinned(tmp_path, "evidence.json", evidence)}
    path = tmp_path / "report-index.json"
    rewrite_index(path, index)
    return path, index


def test_report_cli_round_trip(tmp_path):
    path, _ = report_index(tmp_path)
    out = tmp_path / "report"
    assert p2.main(["report", "--index", str(path), "--out", str(out)]) == 0
    receipt = json.loads((out / "receipt.json").read_text())
    assert receipt["decision"]["milestone"] == "G1"
    assert receipt["preflight"]["passed"] is True
    assert len(receipt["inventory"]["objects"]) == 9
    assert len(receipt["pipe2"]["f_samples"]) == len(receipt["pipe2"]["d_samples"]) == 3
    assert "G1" in (out / "p2-direct.md").read_text()
    assert not receipt["decision"]["shipping_authorized"]


@pytest.mark.parametrize("case", ("hash", "control-hash", "existing", "format", "absent-control"))
def test_report_cli_refusals(case, tmp_path, capsys):
    path, index = report_index(tmp_path)
    out = tmp_path / "report"
    if case in ("hash", "control-hash"):
        ref = index["objects" if case == "hash" else "controls"][0]
        (tmp_path / ref["path"]).write_text("tampered\n")
    elif case == "existing":
        out.mkdir()
        (out / "keep").write_text("keep")
    elif case == "format":
        index["format"] = True
    elif case == "absent-control":
        index["controls"].pop()
    rewrite_index(path, index)
    code = p2.main(["report", "--index", str(path), "--out", str(out)])
    if case == "absent-control":
        assert code == 0
        receipt = json.loads((out / "receipt.json").read_text())
        assert not receipt["preflight"]["passed"]
        assert not receipt["decision"]["candidate_ready"]
    else:
        assert code == 1
        assert "refused" in capsys.readouterr().err
        if case == "existing":
            assert (out / "keep").read_text() == "keep"
        else:
            assert not out.exists()
