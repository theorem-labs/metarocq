#!/usr/bin/env python3
"""P1 exploratory candidate nomination, never R2 exclusion or a performance pass.

``decide(runs, *, reserved_rerun_used=False)`` is pure. Each semantic run has
``object, identity, status, capture, calls, open_calls, unknown, milestone``.
``calls`` are completed format-5 normalized conversions; ``open_calls`` are the
last GC snapshots of still-open conversions, never completed conversions again.
Identity is opaque provenance retained verbatim (unit tests label synthetic semantic
perturbations explicitly). Status is finished/time cap/memory kill/lost/no finished
record/excluded/incomplete. Missing runs retain identity, not a score. Unknown entries name a
cause and keep possible savings unknown. Only the CLI establishes raw provenance.

CLI: ``python3 bench/m2_shadow.py --index INDEX --out REPORT``. REPORT is a new JSON
file. The exact format-1 index contract is in PROBE.md. Paths are relative to INDEX;
every referenced file is SHA-256 checked before decoding. Native folds cannot be
substituted for real record-bound reads. The command never writes a grade record.
"""
from __future__ import annotations

import argparse
import hashlib
import itertools
import json
import re
import sys
from collections import Counter, defaultdict
from collections.abc import Mapping, Sequence
from fractions import Fraction
from pathlib import Path

import check_run
import probe_read as pr

OBJECTS = ("directed_both_ca_total", "fuzzdecoder_both_cb_total", "fuzzdecoder_both",
           "json_fuzzer_both_ca_total")
NOMINATORS = OBJECTS[:2]
NEEDS = dict(zip(NOMINATORS, (Fraction(439, 1000), Fraction(372, 1000))))
BUDGETS = (1_000_000, 3_000_000, 10_000_000, 26_000_000)
COVERAGE = 2500
QUANTILES = (Fraction(90, 100), Fraction(99, 100), Fraction(1))
STATUSES = ("finished", "time cap", "memory kill", "lost", "no finished record", "excluded", "incomplete")
LIMITATIONS = {
    "alternate_fuel_paths": "admissible; unmeasured",
    "outside_grid": "admissible; unmeasured",
    "short_cost": "m*b/n estimate; neither upper nor lower bound",
    "omitted_work": "unknown; may contain required savings",
    "milestone_speed_factor": "unmeasured; shadow work perturbs GC/cache and wall time",
    "equal_keys": "upper bound on repeats, not equality or reusable answers",
}
_SHA = re.compile(r"[0-9a-f]{64}")
_COMMIT = re.compile(r"[0-9a-f]{40}")
_CAPTURE_CONTROLS = ("BET2428_CAPTURE", "BET2428_CAPTURE_SHORT_STEPS",
                     "BET2428_CAPTURE_SHADOW_THRESHOLD", "BET2428_CAPTURE_SHADOW_CUT")


class Refused(ValueError):
    """Invalid input, with its cause. No numeric score is returned for it."""


def _require(condition, cause):
    if not condition:
        raise Refused(cause)


def _number(value, what):
    try:
        pr._secs(value)
    except pr._Bad as error:
        raise Refused(f"{what}: {error}") from None
    return Fraction(str(value))


def _sum(values):
    return sum(values, Fraction(0))


def _float(value, what):
    try:
        return pr._finite(float(value), what)
    except (OverflowError, pr.Refused):
        raise Refused(f"{what}: outside the finite numeric range") from None


def _call_identity(call):
    return {key: call[key] for key in ("decl", "pos", "idx", "key", "outside_epoch") if key in call}


def _m1(call):
    return any(a["stage"] == "short-machine" and a["answer"] == "CbnFail"
               and a["why"] == "CbnWSteps" for a in call["attempts"])


def _validated_run(run):
    _require(isinstance(run, Mapping) and run.get("object") in OBJECTS, "run object is not a P1 object")
    name = run["object"]
    _require(isinstance(run.get("identity"), Mapping) and bool(run["identity"]), f"{name}: missing identity")
    _require(run.get("status") in STATUSES, f"{name}: invalid status")
    _require(type(run.get("capture")) is bool, f"{name}: capture is not a bool")
    _require(not run["capture"], f"{name}: capture mode cannot nominate performance candidates")
    for key in ("calls", "open_calls", "unknown", "milestone"):
        _require(isinstance(run.get(key), list), f"{name}: {key} is not a list")
    for item in run["unknown"]:
        _require(isinstance(item, Mapping) and isinstance(item.get("cause"), str)
                 and item.get("savings") == "unknown", f"{name}: unknown work lacks cause/unknown savings")
    if run["status"] not in ("finished", "time cap", "memory kill"):
        _require(not run["calls"] and not run["open_calls"], f"{name}: incomplete run cannot supply scored calls")
    seen = set()
    for call in run["calls"]:
        _require(isinstance(call, Mapping), f"{name}: conversion is not an object")
        _require(not call.get("observer_fault", False), f"{name}: observer_fault")
        attempts = call.get("attempts")
        _require(isinstance(attempts, list), f"{name}: attempts is not a list")
        _require(all(isinstance(a, Mapping) for a in attempts), f"{name}: attempt is not an object")
        if call.get("shadow") is not None:
            _require(len(attempts) >= 2 and attempts[1].get("stage") == "short-machine",
                     f"{name}: missing paired machine")
        try:
            pr._str(call["decl"], null=True)
            pr._int(call["pos"], null=True)
            if "observer_fault" in call:
                pr._bool(call["observer_fault"], "observer_fault")
            for key in ("s", "syntactic_s", "machine_s", "oracle_s"):
                pr._secs(call[key], null=key in ("machine_s", "oracle_s"))
            pr._bool(call["fuel"], "fuel")
            pr._conversion5(call)
        except (pr._Bad, KeyError, TypeError, IndexError) as error:
            raise Refused(f"{name}: conversion: {error}") from None
        identity = (call["decl"], call["pos"], call.get("outside_epoch"), call["idx"])
        _require(identity not in seen, f"{name}: repeated idx {identity}")
        seen.add(identity)
    for call in run["open_calls"]:
        _require(isinstance(call, Mapping), f"{name}: open conversion is not an object")
        _require(not call.get("observer_fault", False), f"{name}: observer_fault")
        try:
            pr._str(call["decl"], null=True)
            pr._int(call["pos"], null=True)
            pr._gc_conversion5(call)
        except (pr._Bad, KeyError, TypeError, IndexError, ValueError) as error:
            raise Refused(f"{name}: open conversion: {error}") from None
        identity = (call["decl"], call["pos"], call.get("outside_epoch"), call["idx"])
        _require(identity not in seen, f"{name}: repeated idx {identity}")
        seen.add(identity)
    return run


def _summarize(run, reserved_rerun_used):
    pairs, m1, unknown = [], [], list(run["unknown"])
    allocations = {stage: {"minor_words": 0, "major_words": 0, "attempts": 0}
                   for stage in (*pr.MACHINE_STAGES, "oracle", "shadow-oracle")}
    keys = defaultdict(Counter)
    normal_cpu, shadow_cpu, shadow_wall = Fraction(0), Fraction(0), Fraction(0)
    reasons = Counter()
    for call, opened in itertools.chain(((c, False) for c in run["calls"]),
                                       ((c, True) for c in run["open_calls"])):
        identity = _call_identity(call)
        if call["key"] is not None:
            keys[call["key"]][(call["decl"], call["pos"], call.get("outside_epoch"))] += 1
        shadow = call["shadow"]
        for a in call["attempts"] + ([shadow] if shadow is not None and shadow["answer"] is not None else []):
            if a["stage"] == "syntactic":
                continue
            for word in ("minor_words", "major_words"):
                allocations[a["stage"]][word] += a[word]
            allocations[a["stage"]]["attempts"] += 1
            if a["stage"] == "shadow-oracle":
                shadow_cpu += _number(a["cpu_s"], "shadow CPU")
                shadow_wall += _number(a["seconds"], "shadow wall")
            else:
                normal_cpu += _number(a["cpu_s"], "normal CPU")
            if a["stage"] in pr.MACHINE_STAGES:
                reasons[(a["stage"], a["answer"], a["why"])] += 1
        if shadow is not None and not opened:
            machine = call["attempts"][1]
            pairs.append((machine, shadow))
            if shadow["answer"] != "accepted":
                unknown.append({**identity, "cause": f"shadow {shadow['answer']}; other fuel paths unknown",
                                "savings": "unknown"})
        if _m1(call):
            oracle = next((a for a in call["attempts"] if a["stage"] == "oracle"), None)
            entry = {**identity, "oracle": oracle, "preservation": "observed success" if oracle is not None
                     and oracle["answer"] == "accepted" else "unknown"}
            m1.append(entry)
        if opened:
            cause = "open shadow" if shadow is not None and shadow["answer"] is None else "open normal work"
            unknown.append({**identity, "cause": cause, "savings": "unknown", "snapshot": call})
    repeats = []
    for key, declarations in sorted(keys.items()):
        count = sum(declarations.values())
        repeats.append({"key": key, "observations": count,
                        "within_declaration_pairs": sum(n * (n - 1) // 2 for n in declarations.values()),
                        "across_declaration_pairs": (count * count - sum(n * n for n in declarations.values())) // 2,
                        "declarations": [{"decl": d, "pos": p, "outside_epoch": e, "observations": n}
                                         for (d, p, e), n in sorted(declarations.items(), key=lambda item: str(item[0]))]})
    # Pairs are eligible only after both actual attempts closed, never from a GC live sample.
    cpu = _sum(_number(m["cpu_s"], "paired machine CPU") for m, _ in pairs)
    measured = run["status"] in ("finished", "time cap", "memory kill")
    report = {"object": run["object"], "identity": run["identity"], "status": run["status"],
              "censored": run["status"] in ("time cap", "memory kill"),
              "rerun": None if run["status"] not in ("lost", "no finished record") else
              "revised reservation required" if reserved_rerun_used else
              "one reserved rerun slot available for this wave",
              "observed_paired_machine_cpu_s": _float(cpu, "paired machine CPU") if measured else None,
              "paired_calls": len(pairs) if measured else None, "unknown": unknown, "M1": m1,
              "allocations": allocations if measured else None,
              "candidate_key_repeats": repeats, "unobserved_alternate_paths": True,
              "machine_reasons": [{"stage": stage, "answer": answer, "why": why, "n": n}
                                  for (stage, answer, why), n in sorted(reasons.items(), key=lambda item: str(item[0]))],
              "milestone": run["milestone"], "instrumentation": {
                  "completed_shadow_cpu_s": _float(shadow_cpu, "shadow CPU"),
                  "completed_shadow_wall_s": _float(shadow_wall, "shadow wall"),
                  "completed_normal_cpu_s": _float(normal_cpu, "normal CPU"),
                  "other_observer_overhead_s": None, "milestone_speed_factor": None,
                  "note": "raw diagnostic timing; shadow allocation perturbs GC/cache; other overhead unmeasured"}}
    if not measured:
        report["instrumentation"] = None
    return report, pairs, cpu


def _depths(pairs, dimension):
    weighted = sorted((a[f"{dimension}_depth"], _number(m["cpu_s"], "machine CPU"))
                      for m, a in pairs if a["answer"] == "accepted")
    total = _sum(weight for _, weight in weighted)
    if total == 0:
        return set()
    depths = set()
    for q in QUANTILES:
        cumulative = Fraction(0)
        for depth, weight in weighted:
            cumulative += weight
            if cumulative >= total * q:
                depths.add(depth)
                break
    return depths


def decide(runs, *, reserved_rerun_used=False):
    """Apply A1-A18 to semantic observations. No I/O, mutation, retries or exclusion.

    The two nomination objects contribute independent machine-CPU-weighted depth
    quantiles to one common Cartesian grid. Every observed M1 exhaustion across all
    four objects constrains preservation. Prefix/omission uncertainty does not forbid
    a positive nomination, but a missing run or unknown M1 preservation does.
    """
    _require(isinstance(runs, Sequence) and not isinstance(runs, (str, bytes, Mapping)), "runs is not a sequence")
    _require(type(reserved_rerun_used) is bool, "reserved_rerun_used is not a bool")
    validated = [_validated_run(run) for run in runs]
    names = [run["object"] for run in validated]
    _require(len(names) == len(set(names)), "duplicate object identity")
    summarized = [_summarize(run, reserved_rerun_used) for run in validated]
    sources = [item[0] for item in summarized]
    by_object = {report["object"]: (report, pairs, cpu) for report, pairs, cpu in summarized}
    missing = [name for name in OBJECTS if name not in by_object]
    incomplete = bool(missing) or any(run["status"] not in ("finished", "time cap", "memory kill") for run in validated)
    conversions, reductions = set(), set()
    for name in NOMINATORS:
        if name in by_object:
            pairs = by_object[name][1]
            conversions.update(_depths(pairs, "conversion"))
            reductions.update(_depths(pairs, "reduction"))
    all_m1 = [entry for report in sources for entry in report["M1"]]
    scoring_pairs = {
        name: [(_number(m["cpu_s"], "machine CPU"), m["steps"], _number(o["cpu_s"], "shadow CPU"),
                o["answer"] == "accepted", o["conversion_depth"], o["reduction_depth"]) for m, o in pairs]
        for name, (_, pairs, _) in by_object.items() if name in NOMINATORS
    }
    grid, eligible = [], []
    for c, d, b in itertools.product(sorted(conversions), sorted(reductions), BUDGETS):
        row = {"conversion_depth": c, "reduction_depth": d, "short_budget": b, "objects": {}}
        scores = []
        for name in NOMINATORS:
            if name not in by_object:
                row["objects"][name] = {"score": None, "reason": "missing object", "machine_cpu_s": None,
                                         "estimated_short_cpu_s": None, "estimated_savings_cpu_s": None}
                continue
            _, pairs, cpu = by_object[name]
            savings, cost = Fraction(0), Fraction(0)
            for m, n, o, success, conversion_depth, reduction_depth in scoring_pairs[name]:
                if n <= b:
                    continue
                short = m * b / n
                cost += short
                savings -= short
                if success and conversion_depth <= c and reduction_depth <= d:
                    savings += m - o
            score = savings / cpu if cpu else None
            reason = "insufficient coverage" if cpu < COVERAGE else (
                "below nomination target" if score < NEEDS[name] else "eligible")
            row["objects"][name] = {"score": None if score is None else _float(score, "score"),
                                     "reason": reason, "machine_cpu_s": _float(cpu, "machine CPU"),
                                     "need_share": float(NEEDS[name]),
                                     "estimated_short_cpu_s": _float(cost, "short cost"),
                                     "estimated_savings_cpu_s": _float(savings, "savings")}
            if score is not None:
                scores.append(score)
        if incomplete:
            reason = "incomplete inputs"
        elif any(entry["preservation"] == "unknown" for entry in all_m1):
            reason = "M1 preservation unknown"
        elif any(entry["oracle"]["conversion_depth"] > c or entry["oracle"]["reduction_depth"] > d for entry in all_m1):
            reason = "M1 depth exceeded"
        else:
            reasons = [row["objects"][name]["reason"] for name in NOMINATORS]
            reason = "insufficient coverage" if "insufficient coverage" in reasons else (
                "below nomination target" if "below nomination target" in reasons else "eligible")
        row["reason"] = reason
        row["minimum_score"] = _float(min(scores), "minimum score") if len(scores) == 2 else None
        grid.append(row)
        if reason == "eligible":
            eligible.append((min(scores), -c, -d, b, row))
    chosen = max(eligible, key=lambda item: item[:4])[-1] if eligible else None
    return {"outcome": "candidate" if chosen else "not measured",
            "reason": "common candidate" if chosen else "incomplete inputs" if incomplete else "no common candidate",
            "candidate": {k: chosen[k] for k in ("conversion_depth", "reduction_depth", "short_budget")} if chosen else None,
            "sources": sources, "missing_objects": missing, "grid": grid,
            "grid_depths": {"conversion": sorted(conversions), "reduction": sorted(reductions)},
            "exclusion": False, "performance_pass": False, "limitations": dict(LIMITATIONS),
            "next_action": "review exact P2 bounded measurement domain" if chosen else
            "review revised direct bounded replay or another instrument; no P3 authorization"}


# Raw provenance is separate from the pure selector. None of these readers writes inputs.
def _json(data, what):
    try:
        return json.loads(data)
    except (ValueError, UnicodeError, TypeError) as error:
        raise Refused(f"{what}: not JSON: {error}") from None


def _keys(doc, keys, what):
    _require(isinstance(doc, dict) and set(doc) == set(keys), f"{what}: keys must be {sorted(keys)}")
    return doc


def _pinned(ref, base, what):
    _keys(ref, ("path", "sha256"), what)
    _require(isinstance(ref["path"], str) and bool(ref["path"]), f"{what}: path is empty")
    _require(isinstance(ref["sha256"], str) and _SHA.fullmatch(ref["sha256"]), f"{what}: sha256 is not full 64 hex")
    path = base / ref["path"]
    try:
        data = path.read_bytes()
    except OSError as error:
        raise Refused(f"{what} {path}: unreadable: {error}") from None
    digest = hashlib.sha256(data).hexdigest()
    _require(digest == ref["sha256"], f"{what} {path}: sha256 {digest}, not {ref['sha256']}")
    return data


def _text(data, what):
    try:
        return data.decode("utf-8")
    except UnicodeError:
        raise Refused(f"{what}: not UTF-8") from None


def _container(manifest, what):
    try:
        _require(manifest["kind"] == "Job", f"{what}: not a Job")
        containers = manifest["spec"]["template"]["spec"]["containers"]
        _require(len(containers) == 1, f"{what}: expected one container")
        container = containers[0]
        _require(not container.get("envFrom"), f"{what}: inherited control provenance is unknown")
        entries = container["env"]
        names = [e["name"] for e in entries]
        _require(len(names) == len(set(names)), f"{what}: duplicate environment key")
        env = {e["name"]: e.get("value") for e in entries}
        return container, env
    except (KeyError, TypeError, IndexError) as error:
        raise Refused(f"{what}: malformed Job: {error}") from None


def _benchmark_controls(env, what):
    _require(not any(k in env for k in _CAPTURE_CONTROLS), f"{what}: native capture control in benchmark Job")
    _require(env.get("BET2428_PROBE") == "1", f"{what}: observation is not enabled")
    _require("BET2428_ORACLE_CUT" not in env or env["BET2428_ORACLE_CUT"] == "1800",
             f"{what}: benchmark must use default oracle limit 1800")


def _observation(read, identity, source_objects):
    _require(read.get("format") == 5, "selection needs format 5")
    probe = read["probe"]
    _require(not probe["capture"], "capture mode cannot nominate performance candidates")
    _require(probe["short_steps"] is None and probe["oracle_cut_s"] == 1800
             and probe["shadow_threshold_s"] == 1 and probe["shadow_cut_s"] is None,
             "non-default benchmark controls")
    calls = [c for d in read["declarations"] for c in d["conversions"]] + read["outside_conversions"]
    for call in calls:
        for a in call["attempts"]:
            if a["stage"] == "short-machine":
                _require(a["budget"] == 2_000_000_000, "benchmark machine budget is not evaluated 2e9")
    open_calls, unknown, milestone = [], [], []
    for d in read["declarations"]:
        gc = d["last_gc"]
        if d["end_line"] is None:
            unknown.append({"decl": d["name"], "pos": d["pos"], "cause": "open declaration and unobserved suffix",
                            "savings": "unknown"})
            if gc is not None and gc["conv_stage"] is not None and not any(c["idx"] == gc["idx"] for c in d["conversions"]):
                open_calls.append(gc)
        count = (d["conv"] or {}).get("n")
        printed = len(d["conversions"])
        if count is None or count > printed:
            unknown.append({"decl": d["name"], "pos": d["pos"], "cause": "unprinted conversions",
                            "count": None if count is None else count - printed, "savings": "unknown"})
        milestone.append({key: d[key] for key in ("name", "pos", "result", "start_t", "end_line", "wall_s",
                                                   "cpu_s", "timing_basis", "timing_line", "conv")})
    gc = read["outside_gc"]
    closed_epochs = {p["outside_epoch"] for p in read["phases"]}
    if gc is not None and gc["outside_epoch"] not in closed_epochs and gc["conv_stage"] is not None and not any(
            c["outside_epoch"] == gc["outside_epoch"] and c["idx"] == gc["idx"] and c["line"] > gc["line"]
            for c in read["outside_conversions"]):
        open_calls.append(gc)
    for phase in read["phases"]:
        epoch = phase["outside_epoch"]
        printed = sum(c["outside_epoch"] == epoch for c in read["outside_conversions"])
        missing = phase["outside"]["conv"]["n"] - printed
        if missing:
            unknown.append({"outside_epoch": epoch, "cause": "unprinted outside conversions",
                            "count": missing, "savings": "unknown"})
    ended = read["ended"]
    status = "time cap" if ended["time_cap"] else "memory kill" if ended["oom_killed"] else "finished"
    if status != "finished":
        unknown.append({"cause": "censored unreached suffix", "savings": "unknown"})
    if status == "finished" and (ended["exit_status"] != 0 or ended["verdict"] != "accepted"):
        status = "incomplete"
        unknown.append({"cause": "unfinished or unsuccessful diagnostic; repair cause before another run",
                        "savings": "unknown"})
    return {"object": next(name for name, source in source_objects.items() if source == read["object"]),
            "identity": identity, "status": status, "capture": False,
            "calls": calls if status != "incomplete" else [], "open_calls": open_calls if status != "incomplete" else [],
            "unknown": unknown, "milestone": milestone}


def read_index(path):
    """Hash-bind exact build/Job manifests, real records/output and optional samples, then call read_probe."""
    path = Path(path)
    try:
        data = path.read_bytes()
    except OSError as error:
        raise Refused(f"index {path}: unreadable: {error}") from None
    index = _keys(_json(data, "index"), ("format", "objects", "build", "build_manifest", "runs",
                                       "exclusions", "reserved_rerun_used"), "index")
    _require(type(index["format"]) is int and index["format"] == 1, "index: unsupported format")
    _require(type(index["reserved_rerun_used"]) is bool, "index: reserved_rerun_used is not a bool")
    _require(isinstance(index["runs"], list), "index: runs is not a list")
    _require(isinstance(index["exclusions"], list), "index: exclusions is not a list")
    base = path.parent
    objects_data = _pinned(index["objects"], base, "objects.json")
    _require(hashlib.sha256(objects_data).hexdigest() == check_run.OBJECTS_SHA256, "objects.json: wrong r188 inventory")
    try:
        inventory = check_run.read_objects(objects_data)
    except ValueError as error:
        raise Refused(f"objects.json: {error}") from None
    source_objects = {}
    for label in OBJECTS:
        matched = [name for name in inventory if name.endswith("_" + label)]
        _require(len(matched) == 1, f"objects.json: expected one real object for {label}")
        source_objects[label] = matched[0]
    names = [entry.get("object") for entry in index["runs"] if isinstance(entry, dict)]
    _require(len(names) == 4 and set(names) == set(source_objects.values()),
             "index: list all four real source objects once, including missing/excluded runs")
    for exclusion in index["exclusions"]:
        _keys(exclusion, ("object", "reason"), "exclusion")
        _require(exclusion["object"] in source_objects.values() and isinstance(exclusion["reason"], str) and exclusion["reason"],
                 "exclusion: missing object or reason")
    excluded = [e["object"] for e in index["exclusions"]]
    _require(len(excluded) == len(set(excluded)) and set(excluded) ==
             {e["object"] for e in index["runs"] if e.get("status") == "excluded"},
             "index: declared exclusions must match explicit excluded source entries")
    build_data = _pinned(index["build"], base, "build.json")
    build = _json(build_data, "build.json")
    _require(isinstance(build, dict) and build.get("format") == 1 and build.get("tarball") == "metarocq.tar.gz",
             "build.json: not the real completed build schema")
    commit, image = build.get("commit"), build.get("host_image_digest")
    _require(isinstance(commit, str) and _COMMIT.fullmatch(commit), "build.json: invalid commit")
    _require(image == check_run.H1_IMAGE_DIGEST, "build.json: wrong H1 image")
    build_manifest = _json(_pinned(index["build_manifest"], base, "build manifest"), "build manifest")
    container, env = _container(build_manifest, "build manifest")
    _require(env.get("COMMIT") == commit and env.get("IMAGE_DIGEST") == image
             and env.get("SCHEDULE_CAPTURE") == "1" and env.get("PATCH") == "none",
             "build manifest: commit/image/P1 controls inconsistent with build.json")
    _require(container.get("image", "").endswith("@" + image), "build manifest: container image mismatch")
    observations, provenance = [], []
    shared = None
    for number, entry in enumerate(index["runs"], 1):
        what = f"index run {number}"
        _keys(entry, ("object", "run_id", "sample", "status", "record", "output", "samples", "manifest"), what)
        _require(entry["object"] in source_objects.values() and entry["sample"] == 1 and type(entry["sample"]) is int,
                 f"{what}: object/sample is not approved")
        _require(entry["status"] in ("finished", "lost", "no finished record", "excluded"), f"{what}: invalid status")
        try:
            rid = check_run.check_identity(entry["run_id"], entry["sample"])
        except ValueError as error:
            raise Refused(f"{what}: identity: {error}") from None
        _require((rid.commit12, rid.object, rid.kind, rid.declaration12, rid.profile, rid.cap) ==
                 (commit[:12], entry["object"], "object", "none", "none", 19780), f"{what}: run identity mismatch")
        manifest = _json(_pinned(entry["manifest"], base, f"{what} manifest"), f"{what} manifest")
        container, env = _container(manifest, what)
        _benchmark_controls(env, what)
        _require(container.get("image", "").endswith("@" + image), f"{what}: container image mismatch")
        config = _json(env.get(check_run.CONFIG_ENV, ""), f"{what} config")
        try:
            check_run.parse_config(json.dumps(config))
        except (check_run.ConfigRefused, TypeError) as error:
            raise Refused(f"{what}: config: {error}") from None
        _require(config["image_digest"] == image and config["build"]["commit"] == commit,
                 f"{what}: build/image identity mismatch")
        _require(config["tree"]["sha256"] == check_run.TREE_SHA256, f"{what}: wrong r188 tree")
        _require(len(config["runs"]) == 1 and manifest["spec"]["activeDeadlineSeconds"] == 21580,
                 f"{what}: not the approved one-object diagnostic Job/deadline")
        _require(config["build"]["build_json_sha256"] == hashlib.sha256(build_data).hexdigest(),
                 f"{what}: build.json hash mismatch")
        matched = [run for run in config["runs"] if run["run_id"] == entry["run_id"]]
        _require(len(matched) == 1, f"{what}: run absent or duplicated in manifest")
        planned = matched[0]
        _require(planned["object"] == entry["object"] and planned["sample"] == entry["sample"]
                 and planned["kind"] == "object" and planned["profile"] == "none" and planned["declaration"] is None
                 and planned["caps"]["time_seconds"] == 19780, f"{what}: object/sample/kind/profile/cap mismatch")
        common = {key: config[key] for key in ("image_digest", "build", "tree", "driver", "child_env", "objects", "f_rows")}
        _require(shared is None or shared == common, f"{what}: inconsistent build/tree/driver/child controls")
        shared = common
        identity = {key: entry[key] for key in ("object", "run_id", "sample", "manifest", "record", "output", "samples")}
        if entry["status"] != "finished":
            _require(entry["record"] is None, f"{what}: unfinished identity has a finished record")
            # Retain available bytes by their real hashes, but never manufacture a record for them.
            if entry["output"] is not None:
                _pinned(entry["output"], base, f"{what} unfinished output")
            if entry["samples"] is not None:
                _pinned(entry["samples"], base, f"{what} unfinished samples")
            label = next(name for name, source in source_objects.items() if source == entry["object"])
            observations.append({"object": label, "identity": identity, "status": entry["status"],
                                 "capture": False, "calls": [], "open_calls": [], "milestone": [],
                                 "unknown": [{"cause": entry["status"], "savings": "unknown"}]})
            provenance.append({"identity": identity, "record": None, "read": None})
            continue
        raw = _pinned(entry["record"], base, f"{what} record")
        output = _text(_pinned(entry["output"], base, f"{what} output"), f"{what} output")
        samples = None if entry["samples"] is None else _text(
            _pinned(entry["samples"], base, f"{what} samples"), f"{what} samples")
        try:
            record = check_run.read_record(raw)
            read = pr.read_probe(output, samples, raw)
        except (ValueError, pr.Refused) as error:
            raise Refused(f"{what}: {error}") from None
        expected = {"run_id": entry["run_id"], "sample": entry["sample"], "object": entry["object"],
                    "build_commit": commit, "build_sha256": config["build"]["sha256"], "image_digest": image,
                    "tree_sha256": config["tree"]["sha256"], "objects_sha256": config["objects"]["sha256"],
                    "f_rows_sha256": config["f_rows"]["sha256"], "kind": "object", "profile": "none",
                    "caps": planned["caps"], "declaration": None, "probe": True,
                    "driver": {name: ref["sha256"] for name, ref in config["driver"].items()}}
        for key, value in expected.items():
            _require(record[key] == value, f"{what}: inconsistent identity/control {key}")
        _require(record["job"] == manifest["metadata"]["name"] and record["intent"] ==
                 manifest["metadata"]["labels"]["theorem.dev/bench-intent"],
                 f"{what}: record Job/intent differs from manifest")
        _require(record["planted"] is None and record["perf"] is None, f"{what}: planted/profile controls")
        _require(isinstance(record["facts"], dict), f"{what}: record facts is not an object")
        _require(record["facts"].get("output_sha256") == entry["output"]["sha256"], f"{what}: record output hash mismatch")
        observations.append(_observation(read, identity, source_objects))
        provenance.append({"identity": identity, "record": record, "read": read})
    return index, observations, {"index": {"path": str(path), "sha256": hashlib.sha256(data).hexdigest()},
                                  "objects": index["objects"],
                                  "build": index["build"], "build_manifest": index["build_manifest"],
                                  "sources": provenance, "declared_exclusions": index["exclusions"]}


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0], allow_abbrev=False)
    parser.add_argument("--index", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args(argv)
    try:
        index, observations, provenance = read_index(args.index)
        result = decide(observations, reserved_rerun_used=index["reserved_rerun_used"])
        report = {"format": 1, "decision": result, "provenance": provenance}
        with args.out.open("x", encoding="utf-8") as handle:
            json.dump(report, handle, indent=2, sort_keys=True, allow_nan=False)
            handle.write("\n")
    except (Refused, OSError, ValueError, KeyError, TypeError, OverflowError) as error:
        print(f"m2_shadow.py: refused: {error}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
