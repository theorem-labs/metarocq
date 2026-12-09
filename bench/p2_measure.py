#!/usr/bin/env python3
"""P2 direct diagnostic measurements, restricted to the G1 milestone (plan v59).

The pure API accepts format-6 *normalized* D/plain runs and format-2 FPROBE
comparison envelopes, not native wire captures. A run
has object/role/sample/kind/profile, status/verdict/exit_status, exact nonnegative
wall_seconds/cpu_seconds and integer memory_peak_bytes, plain_output and
expected_output, identity, domain, capture=False, shadow=False, sites, kernames,
captured_m1, captured_open, unknown and active_phase. Identity binds full
build_commit/tools_commit/reader_commit, build/tree/check-file SHA-256, image,
staged driver hashes, flags, caps, resource/cache policies, hardware and UTC
start/end timestamps. Site entries retain name, status, conversion_count, calls
and open_calls. Calls retain idx, attempts, seconds, cpu_s, result and fuel;
open calls also name active_stage. Attempts retain stage, answer, why, budget,
steps, seconds, cpu_s and fuel. Oracle fuel counters are validated by _attempt.
All decimal arithmetic is exact. JSON fractions are stored as integer or exact
numerator/denominator strings; no float rounding is used to decide a boundary.

CLI source index (format 1, kind p2-source): role, record/output/context pinned
references, and probe (null for plain runs, otherwise {kind, file}). Every file
reference is exactly {path, sha256}; paths are relative to the index and cannot
escape it. Context supplies identity, expected_output, captured_m1, captured_open
and kernames. Record is check_run's unchanged record.json, not a replacement
schema. Probe kind raw-output delegates to probe_read.read_probe: D/observed_D
require format 6; the pinned FPROBE requires its retained format 2. FPROBE keeps
the unchanged legacy fold in legacy_probe, format=2, domain=null and no P2 sites
or attempts. Kind normalized-format-6 explicitly selects already normalized D
probe JSON with format/capture/shadow/domain/sites/kernames. This option establishes
no native replay or wire parity. Historical format-2--5 decoders remain unchanged.
Context may also pin node_facts, a list of node_types snapshots. Its identity
mirrors the raw instance_type, including null; only the normalized identity is
enriched by lookup of the raw record's node. Snapshot pins and resolution remain
in source, never in the raw record. CLI comparisons require resolved snapshots.

Report index (format 1, kind p2-report): objects, controls, f_samples, d_samples
are lists of pinned read-one output files; evidence is one pinned JSON file.
Evidence retains identities, gates, reservation_exhausted, final_measurements
and source references for captures/proofs/extraction/ledger. A receipt retains
all supplied normalized sources and evidence, including every unknown reason.
Outputs are create-only: read-one writes one small JSON file; report creates
receipt.json and p2-direct.md in a new directory. No grade or R2 record is written.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import re
import sys
from collections import defaultdict
from collections.abc import Mapping, Sequence
from datetime import datetime, timezone
from decimal import Decimal
from fractions import Fraction
from pathlib import Path
from typing import Callable

import bet1402
import check_run
import node_types
import probe_read as pr

SHORT_BUDGET = 1_000_000
CONV_FUEL = 1_278
RED_FUEL = 1_760
FULL_BUDGET = 4_000_000_000
FULL_FUEL = 1 << 62
WALL_LIMIT = 9890
PEAK_LIMIT = 126_976_000_000
DOMAIN = {"short_budget": SHORT_BUDGET, "conversion_fuel": CONV_FUEL, "reduction_fuel": RED_FUEL}
STAGES = ("syntactic", "short-machine", "bounded-oracle", "full-machine", "full-oracle")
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
REQUIRED_SITES = dict(zip(OBJECTS, (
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
)))
PIPE2_SUFFIX = REQUIRED_SITES[OBJECTS[8]][3]
FAST_OBJECTS = ("Checker_basic_properties_directed_asan", "Checker_fuzzdecoder_asan", "Checker_json_fuzzer_asan")
PREFLIGHT_ROLES = ("plain_F", "plain_C", "observed_D")
PIPE2_SAMPLES = (1001, 1002, 1003)
SITE_STATUSES = ("unreached", "reached-open", "completed", "completed-without-bounded-stage")
NO_OBSERVATION = ("skipped", "duplicate finished pods", "input failure", "load failure", "setup failure", "lost")
FAILURE_ENDINGS = ("time cap", "memory kill", "checker-oom", "checker-anomaly", "refused",
                   "fuel-refusal", "fuel-refusal-direct", "fuel-refusal-nested")
STATUSES = ("accepted", *NO_OBSERVATION, *FAILURE_ENDINGS)
GATES = ("native", "proof", "axiom", "default_specialization", "full_fallback", "extraction")
BASE = "66799c56d6f73adcaef876c1328b96e2180c5837"
FPROBE = "5b1a7a05a01bcda888ec76ccb9f6c4bc15d985ca"
_SHA = re.compile(r"[0-9a-f]{64}")
_COMMIT = re.compile(r"[0-9a-f]{40}")
_KERNAME = re.compile(r"[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)+")
_UNKNOWN = ("", "unknown", "not served", "unavailable", "none")
_COMMON_IDENTITY = ("tree_sha256", "image_digest", "flags", "driver", "caps", "resource_policy", "cache_policy")
_MAX_INPUT = 100 * 1024 * 1024
_MAX_NORMALIZED = 4 * 1024 * 1024


class Refused(ValueError):
    """Invalid evidence; row names its G1 invalid-input class, never a zero score."""

    def __init__(self, cause, row="Q2"):
        super().__init__(cause)
        self.row = row


def _require(condition, cause, row="Q2"):
    if not condition:
        raise Refused(cause, row)


def _mapping(value, what):
    _require(isinstance(value, Mapping), f"{what}: not an object")
    return value


def _list(value, what):
    _require(isinstance(value, list), f"{what}: not a list")
    return value


def _text(value, what):
    _require(isinstance(value, str) and bool(value), f"{what}: missing text")
    return value


def _whole(value, what, *, positive=False):
    _require(type(value) is int and value >= (1 if positive else 0), f"{what}: not a nonnegative integer", "Q3")
    return value


def _number(value, what):
    _require(not isinstance(value, bool) and isinstance(value, (int, float, Fraction, Decimal, str)),
             f"{what}: missing or invalid number", "Q3")
    try:
        result = Fraction(str(value)) if not isinstance(value, Fraction) else value
    except (ValueError, TypeError, ZeroDivisionError, OverflowError):
        raise Refused(f"{what}: not a finite number", "Q3") from None
    _require(result >= 0, f"{what}: negative number", "Q3")
    return result


def _hash(value, what, *, commit=False):
    pattern = _COMMIT if commit else _SHA
    _require(isinstance(value, str) and pattern.fullmatch(value) is not None,
             f"{what}: not a full {'commit' if commit else 'SHA-256'} identity")


def _domain(domain):
    _require(isinstance(domain, Mapping) and set(domain) == set(DOMAIN) and
             all(type(domain[k]) is int and domain[k] == v for k, v in DOMAIN.items()),
             "bounds outside the singleton domain", "Q3")


def _name(value, what="kername"):
    _require(isinstance(value, str) and _KERNAME.fullmatch(value) is not None, f"{what}: invalid full kername")
    return value


def resolve_suffix(suffix, kernames):
    """Keep the unique full name, including any submission-module prefix; absence stays unknown."""
    _name(suffix, "site suffix")
    names = {_name(n) for n in kernames}
    matches = sorted(n for n in names if n == suffix or n.endswith("." + suffix))
    _require(len(matches) <= 1, f"ambiguous site suffix {suffix}: {matches}")
    return matches[0] if matches else None


def _timestamps(identity):
    values = []
    for key in ("started_at", "ended_at"):
        value = _text(identity.get(key), key)
        try:
            dt = datetime.fromisoformat(value.replace("Z", "+00:00"))
        except ValueError:
            raise Refused(f"{key}: invalid UTC timestamp") from None
        _require(dt.tzinfo is not None and dt.utcoffset() == timezone.utc.utcoffset(dt), f"{key}: not UTC")
        values.append(dt)
    _require(values[0] <= values[1], "end precedes start")
    return tuple(values)


def _utc(identity):
    start, end = _timestamps(identity)
    _require(start.date() == end.date(), "start/end UTC date mismatch")
    return start.date().isoformat()


def _identity(identity):
    _mapping(identity, "identity")
    for key in ("build_commit", "tools_commit", "reader_commit"):
        _hash(identity.get(key), key, commit=True)
    for key in ("build_sha256", "tree_sha256", "check_file_sha256"):
        _hash(identity.get(key), key)
    image = identity.get("image_digest")
    _require(isinstance(image, str) and image.startswith("sha256:"), "missing immutable image digest")
    _hash(image[7:], "image digest")
    driver = _mapping(identity.get("driver"), "staged driver hashes")
    _require(set(check_run.DRIVER_FILES) <= set(driver), "missing staged check/runner/setup/reporter hashes")
    for key, value in driver.items():
        _text(key, "driver name")
        _hash(value, f"driver {key}")
    flags = _list(identity.get("flags"), "flags")
    _require(all(isinstance(v, str) for v in flags), "invalid load flags")
    caps = _mapping(identity.get("caps"), "caps")
    for key in ("time_seconds", "memory_bytes"):
        _whole(caps.get(key), f"caps {key}", positive=True)
    for key in ("resource_policy", "cache_policy"):
        _require(bool(_mapping(identity.get(key), key)), f"missing {key}")
    cache = identity["cache_policy"]
    for key, expected in (("process", "fresh"), ("tree", "fresh-unpacked"), ("host_cache", "not-cleared")):
        _require(cache.get(key) == expected, f"cache_policy {key}: requires {expected}")
    instance = identity.get("instance_type")
    _require(isinstance(instance, str) and instance.strip().lower() not in _UNKNOWN, "unknown instance type")
    node = _mapping(identity.get("node_cpu"), "node_cpu")
    _require(isinstance(node.get("model"), str) and node["model"].strip().lower() not in _UNKNOWN,
             "unknown CPU model")
    _whole(node.get("cpus"), "CPU count", positive=True)
    return _timestamps(identity)


def _attempt(a, stage, *, active=False):
    _mapping(a, "attempt")
    _require(a.get("stage") == stage, "impossible stage order", "Q3")
    _number(a.get("seconds"), f"{stage} seconds")
    if stage != "syntactic" or a.get("cpu_s") is not None:
        _number(a.get("cpu_s"), f"{stage} cpu_s")
    answer = a.get("answer")
    machine, oracle = stage.endswith("machine"), stage.endswith("oracle")
    if machine:
        expected = SHORT_BUDGET if stage == "short-machine" else FULL_BUDGET
        _require(type(a.get("budget")) is int and a["budget"] == expected, f"{stage}: wrong bounds", "Q3")
        if a.get("steps") is not None:
            _whole(a["steps"], f"{stage} steps")
            _require(a["steps"] <= expected, f"{stage}: steps above budget", "Q3")
        elif not active and (answer != "CbnFail" or a.get("why") == "CbnWSteps"):
            raise Refused(f"{stage}: missing steps", "Q3")
        if not active:
            _require(answer in pr.ANSWERS, f"{stage}: invalid machine answer")
            _require(a.get("why") in pr.WHYS if answer == "CbnFail" else a.get("why") is None,
                     f"{stage}: inconsistent machine reason")
    else:
        _require(a.get("budget") is None and a.get("steps") is None, f"{stage}: unexpected machine bounds", "Q3")
    fuel = a.get("fuel")
    if oracle:
        f = _mapping(fuel, f"{stage} fuel")
        expected = (CONV_FUEL, RED_FUEL) if stage == "bounded-oracle" else (FULL_FUEL, FULL_FUEL)
        for key, bound in zip(("conversion", "reduction"), expected):
            _require(type(f.get(key)) is int and f[key] == bound, f"{stage}: wrong {key} bounds", "Q3")
            for suffix in ("depth", "units", "fuel_o"):
                _whole(f.get(f"{key}_{suffix}"), f"{stage} {key}_{suffix}")
            _require(f[f"{key}_depth"] <= bound and f[f"{key}_depth"] <= f[f"{key}_units"],
                     f"{stage}: impossible supplied fuel depth", "Q3")
        _whole(f.get("reducer_entries"), f"{stage} reducer entries")
        _require(f["reducer_entries"] != 0 or all(f[k] == 0 for k in
                 ("reduction_depth", "reduction_units", "reduction_fuel_o")),
                 "reduction work without reducer entries")
        for key in ("nested_fuel", "caught_exhaustion"):
            _require(f.get(key) is None if active else type(f.get(key)) is bool,
                     f"{stage}: {key} must be {'null' if active else 'boolean'}")
        exhausted = f["conversion_fuel_o"] + f["reduction_fuel_o"] > 0
        if not active:
            _require(answer in ("accepted", "error", "fuel"), f"{stage}: unsupported oracle answer")
            _require(answer != "fuel" or exhausted, "fuel refusal without FuelO")
            _require(f["caught_exhaustion"] == (answer == "accepted" and exhausted),
                     "caught exhaustion contradicts answer and FuelO")
            _require(answer == "fuel" or not f["nested_fuel"], "nested fuel without fuel answer")
    else:
        _require(fuel is None, f"{stage}: non-oracle fuel counters")
    if stage == "syntactic" and not active:
        _require(answer in ("equal", "different"), "invalid syntactic answer")
        _require(a.get("why") is None, "syntactic reason is not null")
    if active:
        _require(answer is None and a.get("why") is None, "active attempt has completed answer/reason")
    return a


def _continues(a):
    return a["answer"] in {"syntactic": ("different",), "short-machine": ("CbnNoRule", "CbnFail"),
                           "bounded-oracle": ("error", "fuel"), "full-machine": ("CbnNoRule", "CbnFail"),
                           "full-oracle": ()}[a["stage"]]


def _call(c, *, opened=False):
    _mapping(c, "conversion")
    _whole(c.get("idx"), "conversion idx")
    _require(not c.get("shadow"), "P1 shadow conversion is not P2 evidence")
    attempts = _list(c.get("attempts"), "attempts")
    closed = c.get("active_attempt_closed", False)
    _require(type(closed) is bool and (opened or not closed), "invalid closed-attempt snapshot")
    _require(1 <= len(attempts) <= len(STAGES), "missing attempts or impossible stage order", "Q3")
    for i, a in enumerate(attempts):
        active = opened and not closed and i == len(attempts) - 1
        _attempt(a, STAGES[i], active=active)
        if i < len(attempts) - 1:
            _require(_continues(a), "impossible stage order: continued after success", "Q3")
    if opened:
        _require(c.get("active_stage") == attempts[-1]["stage"] and c.get("result") is None,
                 "open conversion active stage/result contradiction", "Q3")
    else:
        last = attempts[-1]
        _require(not _continues(last), "completed conversion stops before required fallback", "Q3")
        accepted = last["answer"] in ("equal", "CbnYes", "accepted")
        _require(c.get("result") == ("ok" if accepted else "refused"), "contradictory conversion result")
        _require(type(c.get("fuel")) is bool and c["fuel"] == (last["answer"] == "fuel"),
                 "contradictory final fuel result")
    for key, part in (("seconds", "seconds"), ("cpu_s", "cpu_s")):
        total = _number(c.get(key), f"whole conversion {key}")
        parts = sum((_number(a[part], part) for a in attempts if a[part] is not None), Fraction())
        # The observer rounds each measurement independently to six decimals.
        _require(abs(total - parts) <= Fraction(len(attempts) + 1, 2_000_000),
                 f"whole conversion {key} disagrees with attempts", "Q3")
    return c


def _site(s):
    _mapping(s, "site")
    _name(s.get("name"))
    _require(s.get("status") in SITE_STATUSES, "invalid site status")
    calls = _list(s.get("calls"), "site calls")
    opened = _list(s.get("open_calls"), "site open_calls")
    ids = []
    for group, active in ((calls, False), (opened, True)):
        for c in group:
            _call(c, opened=active)
            ids.append(c["idx"])
    _require(len(ids) == len(set(ids)), "repeated conversion identity")
    count = s.get("conversion_count")
    if count is not None:
        _whole(count, "conversion_count")
        _require(count >= len(calls), "conversion count below printed calls", "Q3")
    status = s["status"]
    _require(status != "unreached" or not calls and not opened and count is None,
             "unreached site claims observed work")
    _require(status in ("unreached", "reached-open") or not opened, "completed site has open conversion")
    if status == "completed-without-bounded-stage":
        _require(count is not None and count == len(calls) and all(c["result"] == "ok" and
                 c["attempts"][-1]["stage"] in STAGES[:2] for c in calls), "invalid bounded-stage bypass")
    if status == "completed":
        _require(any(any(a["stage"] == "bounded-oracle" for a in c["attempts"]) for c in calls)
                 or count is None or count > len(calls), "completed site without bounded attempt must record bypass")
    return s


def _run(r, *, measurements=True, sites=True):
    _mapping(r, "run")
    legacy = r.get("role") == "FPROBE"
    _require(type(r.get("format")) is int and r["format"] == (2 if legacy else 6),
             "unsupported normalized format for role (FPROBE requires 2; D/plain requires 6)")
    _require(r.get("capture") is False, "capture mode is not benchmark evidence")
    _require(r.get("shadow") is False, "P1 shadow run is not P2 evidence")
    if legacy:
        _require(r.get("domain") is None and r.get("sites") == [] and
                 r.get("captured_m1") == [] and r.get("captured_open") == [],
                 "FPROBE cannot supply P2 bounds or site evidence")
        _require(_mapping(r.get("identity"), "identity").get("build_commit") == FPROBE,
                 "FPROBE requires retained F-order commit")
    else:
        _domain(r.get("domain"))
    _text(r.get("object"), "object")
    _text(r.get("role"), "role")
    _whole(r.get("sample"), "sample", positive=True)
    _require(r.get("kind") in ("object", "declaration") and r.get("profile") == "none", "wrong kind/profile")
    if r["kind"] == "declaration":
        _name(r.get("declaration"), "declaration")
    else:
        _require(r.get("declaration") is None, "object run names a declaration")
    _identity(r.get("identity"))
    status = r.get("status")
    _require(status in STATUSES, "unsupported ending")
    if status == "accepted":
        _require(r.get("verdict") == "accepted" and type(r.get("exit_status")) is int and r["exit_status"] == 0,
                 "contradictory acceptance versus exit")
    else:
        _require(r.get("verdict") != "accepted", "contradictory acceptance versus ending")
        if status in FAILURE_ENDINGS and status not in ("time cap", "memory kill"):
            _require(type(r.get("exit_status")) is int and r["exit_status"] != 0,
                     "contradictory refusal/anomaly versus exit")
    if measurements and status not in NO_OBSERVATION:
        for key in ("wall_seconds", "cpu_seconds"):
            _number(r.get(key), key)
        _whole(r.get("memory_peak_bytes"), "memory_peak_bytes")
    for key in ("plain_output", "expected_output"):
        _require(isinstance(r.get(key), str), f"missing {key}")
    if sites:
        values = _list(r.get("sites"), "sites")
        names = [_site(s)["name"] for s in values]
        _require(len(names) == len(set(names)), "repeated site entry")
        for n in _list(r.get("kernames"), "kernames"):
            _name(n)
        _list(r.get("unknown"), "unknown")
        _list(r.get("captured_m1"), "captured_m1")
        _list(r.get("captured_open"), "captured_open")
    return r


def _diagnostic_output(text, *, probe_format=6):
    """Strip only well-formed diagnostic lines; malformed diagnostics are invalid."""
    _require(isinstance(text, str), "output is not text")
    result = []
    for line in text.splitlines(keepends=True):
        if line.startswith(check_run.PROBE_PREFIX):
            event = _json(line[len(check_run.PROBE_PREFIX):], "diagnostic event")
            _require(isinstance(event, dict) and isinstance(event.get("ev"), str), "malformed diagnostic event")
            _require(event["ev"] in ("probe", "phase", "decl-start", "decl-end", "convert", "gc"),
                     "unsupported or capture-only diagnostic event")
            _require(event.get("observer_fault", False) is False, "observer fault invalidates diagnostic event")
            if "seq" in event:
                _whole(event["seq"], "diagnostic seq")
            if "t" in event:
                _number(event["t"], "diagnostic time")
            _require(not event.get("capture") and not event.get("shadow") and
                     not any("shadow" in key for key in event), "capture/shadow diagnostic event")
            if event["ev"] == "probe":
                _require(type(event.get("format")) is int and event["format"] == probe_format,
                         f"unsupported probe format for role (requires {probe_format})")
        else:
            result.append(line)
    return "".join(result)


def _match(runs, *, check_file=True):
    """Retain all match failures, not just the first hardware/policy/date conflict."""
    reasons = []
    if not runs:
        return ["no eligible observations"]
    first = runs[0]
    for i, r in enumerate(runs):
        if "source" in r:
            source = r["source"]
            resolution = source.get("node_type_resolution") if isinstance(source, Mapping) else None
            if not isinstance(resolution, Mapping) or resolution.get("instance_type") != r["identity"]["instance_type"]:
                reasons.append(f"sample {i}: instance type lacks pinned node snapshot resolution")
    keys = (*_COMMON_IDENTITY, *(("check_file_sha256",) if check_file else ()))
    for key in keys:
        if any(r["identity"].get(key) != first["identity"].get(key) for r in runs[1:]):
            reasons.append(f"{key} mismatch")
    for key in ("instance_type", "node_cpu"):
        if key == "node_cpu":
            values = [(r["identity"][key].get("model"), r["identity"][key].get("cpus")) for r in runs]
        else:
            values = [r["identity"].get(key) for r in runs]
        if any(v != values[0] for v in values[1:]):
            reasons.append(f"{key} hardware mismatch")
    dates = []
    for i, r in enumerate(runs):
        try:
            dates.append(_utc(r["identity"]))
        except Refused as error:
            reasons.append(f"sample {i}: {error}")
    if len(set(dates)) > 1:
        reasons.append("common UTC date mismatch")
    return reasons


def preflight(controls):
    """Evaluate every supplied eligible batch, every object, and all three roles."""
    checks, reasons, groups = [], [], defaultdict(list)
    if not isinstance(controls, Sequence) or isinstance(controls, (str, bytes, Mapping)):
        controls = []
        reasons.append("controls is not a sequence")
    for i, control in enumerate(controls):
        if not isinstance(control, Mapping):
            reasons.append(f"control {i}: not an object")
            continue
        if control.get("eligible", True) is not True:
            reasons.append(f"control {i}: eligibility is absent/false; no positive evidence")
            continue
        batch = control.get("control_id", "default")
        if not isinstance(batch, str) or not batch:
            reasons.append(f"control {i}: invalid control_id")
            continue
        groups[batch].append(control)
    if not groups:
        reasons.append("missing all eligible preflight controls")
    for batch, supplied in groups.items():
        valid = []
        errors = []
        for i, c in enumerate(supplied):
            try:
                _run(c)
                _require(c["object"] in FAST_OBJECTS and c["role"] in PREFLIGHT_ROLES and
                         c["sample"] == 2001 and c["kind"] == "object", "wrong preflight object/role/sample/kind")
                _require(c["status"] == "accepted", f"preflight ending {c['status']}")
                valid.append(c)
            except Refused as error:
                errors.append(f"{batch} control {i}: {error}")
        errors.extend(f"{batch}: {reason}" for reason in _match(valid, check_file=False))
        for name in FAST_OBJECTS:
            check = {"control_id": batch, "object": name, "status": "invalid/unmatched", "passed": False,
                     "reasons": list(errors), "d_over_c": None, "c_over_f": None, "sources": []}
            chosen = {}
            for role in PREFLIGHT_ROLES:
                matched = [c for c in supplied if c.get("object") == name and c.get("role") == role]
                check["sources"].extend(matched)
                if len(matched) != 1:
                    check["reasons"].append(f"{role}: expected exactly one eligible sample 2001, got {len(matched)}")
                elif any(matched[0] is c for c in valid):
                    chosen[role] = matched[0]
            if len(chosen) == 3:
                f, c, d = (chosen[role] for role in PREFLIGHT_ROLES)
                check["reasons"].extend(_match([f, c, d]))
                try:
                    outputs = [_diagnostic_output(x["plain_output"]) for x in (f, c, d)]
                    _require(outputs[0] == outputs[1] == outputs[2], "F/C/D plain output disagreement")
                    _require(all(x["expected_output"] == outputs[0] for x in (f, c, d)),
                             "plain F expected output/verdict not preserved")
                    fw, cw, dw = (_number(x["wall_seconds"], "preflight wall") for x in (f, c, d))
                    _require(fw > 0 and cw > 0, "zero reference wall: ratio unknown", "Q3")
                    check["c_over_f"], check["d_over_c"] = cw / fw, dw / cw
                except Refused as error:
                    check["reasons"].append(str(error))
                if not check["reasons"]:
                    ratio = check["d_over_c"]
                    check["status"] = "fail" if ratio > Fraction(11, 10) else (
                        "unmatched/unknown" if ratio < Fraction(9, 10) else "pass")
                    check["passed"] = check["status"] == "pass"
                    if ratio > Fraction(11, 10):
                        check["reasons"].append("D/C overhead above 1.1 tolerance")
                    elif ratio < Fraction(9, 10):
                        check["reasons"].append("D/C below 0.9 is unmatched/unknown, not a benefit")
            checks.append(check)
    reasons.extend(f"{c['control_id']} {c['object']}: {r}" for c in checks for r in c["reasons"])
    passed = bool(checks) and all(c["passed"] for c in checks) and not reasons
    status = "pass" if passed else "fail" if any(c["status"] == "fail" for c in checks) else (
        "unmatched/unknown" if checks and all(c["status"] in ("pass", "unmatched/unknown") for c in checks)
        else "invalid/unmatched")
    return {"passed": passed, "status": status, "hold_long_probes": not passed, "checks": checks,
            "reasons": reasons, "measured_benefit": False, "sample": 2001}


def inventory(runs):
    """Frozen O1--O9 and every sentinel, captured M1 call and former open site."""
    _require(isinstance(runs, Sequence) and not isinstance(runs, (str, bytes, Mapping)), "O1-O9 must be a sequence")
    names = [r.get("object") if isinstance(r, Mapping) else None for r in runs]
    _require(names == list(OBJECTS), "O1-O9 inventory must match exact ordered objects, once each")
    objects = []
    for r in runs:
        _run(r)
        _require(r["role"] == "D" and r["kind"] == "object" and r["sample"] == 1,
                 "O1-O9 require D object sample 1")
        _require(r["identity"]["caps"]["time_seconds"] == 19780, "O1-O9 cap must be 19780 seconds", "Q3")
        actual = {s["name"]: s for s in r["sites"]}
        kernames = list(r["kernames"]) + list(actual)
        requests = [(s, None) for s in REQUIRED_SITES[r["object"]]]
        object_unknown = list(r["unknown"])
        m1 = r["captured_m1"]
        opened = r["captured_open"]
        if r["object"] in OBJECTS[:2] and not m1:
            object_unknown.append("captured M1 call inventory absent; preservation unknown")
        if r["object"] in OBJECTS[2:6] and not opened:
            object_unknown.append("captured tls_c4/tls_c5/fin_c8 open declaration absent")
        for entry in m1:
            _mapping(entry, "captured M1 identity")
            _name(entry.get("name"), "captured M1 name")
            _whole(entry.get("idx"), "captured M1 idx")
            requests.append((entry["name"], entry["idx"]))
        for name in opened:
            _name(name, "captured open declaration")
            _require(name.rsplit(".", 1)[-1] in ("tls_c4", "tls_c5", "fin_c8"),
                     "captured open declaration is not tls_c4/tls_c5/fin_c8")
            requests.append((name, None))
        # All observed above-b and M1 calls remain, including non-sentinel sites.
        for name, s in actual.items():
            if any(any(a["stage"].endswith("machine") and (
                       (a.get("steps") or 0) > SHORT_BUDGET or a["stage"] == "short-machine"
                       and a["answer"] == "CbnFail" and a["why"] == "CbnWSteps") for a in c["attempts"])
                   for c in s["calls"] + s["open_calls"]):
                requests.append((name, None))
        entries = []
        by_name = {}
        for suffix, idx in requests:
            name = resolve_suffix(suffix, kernames)
            s = actual.get(name)
            if name in by_name and name is not None:
                entry = by_name[name]
            else:
                status = s["status"] if s else "unreached"
                calls, open_calls = (s["calls"], s["open_calls"]) if s else ([], [])
                unknown = []
                if status in ("unreached", "reached-open"):
                    unknown.append(f"required site {status}; work and M1 preservation unknown")
                if s and status not in ("unreached", "reached-open") and (
                        s["conversion_count"] is None or s["conversion_count"] > len(calls)):
                    unknown.append("required attempts unprinted/absent; coverage unknown")
                entry = {"suffix": suffix, "name": name, "status": status, "calls": calls,
                         "open_calls": open_calls, "unknown": unknown, "captured_m1": [],
                         "memory_peak_upper_bound_bytes": r["memory_peak_bytes"] if s and (calls or open_calls)
                         and r["status"] not in NO_OBSERVATION else None,
                         "memory_bound_basis": "object cgroup peak upper bound, not per-call peak",
                         "memory_bound_applies_to": "completed observed attempts only, not unfinished/future work",
                         "unobserved_future_bound": None}
                entries.append(entry)
                if name is not None:
                    by_name[name] = entry
            if idx is not None:
                matches = [c for c in entry["calls"] if c["idx"] == idx]
                preserved = entry["status"].startswith("completed") and len(matches) == 1 and matches[0]["result"] == "ok"
                entry["captured_m1"].append({"idx": idx, "preservation": "observed success" if preserved else "unknown"})
                if not preserved:
                    entry["unknown"].append(f"captured M1 call {idx} not completed successfully; preservation unknown")
        objects.append({"object": r["object"], "identity": r["identity"], "ending": r["status"], "sites": entries,
                        "unknown": object_unknown, "coverage_complete": not object_unknown and
                        not any(e["unknown"] for e in entries)})
    return {"objects": objects, "coverage_complete": all(o["coverage_complete"] for o in objects),
            "domain": dict(DOMAIN)}


def _median(values):
    ordered = sorted(values)
    n = len(ordered)
    return ordered[n // 2] if n % 2 else (ordered[n // 2 - 1] + ordered[n // 2]) / 2


def pipe2_compare(f_samples, d_samples):
    """Exact raw-process walls; censoring is never a fictitious completion/speedup."""
    result = {"status": "inconclusive", "regression": None, "speedup": None, "reasons": [],
              "f_samples": f_samples, "d_samples": d_samples, "f_median": None, "d_median": None,
              "f_range": None, "d_range": None, "d_over_f": None, "f_lower_bounds": [],
              "measure": "raw Rocq-process wall_seconds", "matched": False}
    valid = []
    for label, samples, role in (("F", f_samples, "FPROBE"), ("D", d_samples, "D")):
        if not isinstance(samples, list):
            result["reasons"].append(f"{label}: samples not a list")
            continue
        ids = [r.get("sample") if isinstance(r, Mapping) else None for r in samples]
        if sorted(str(i) for i in ids) != [str(i) for i in PIPE2_SAMPLES] or any(type(i) is not int for i in ids):
            result["reasons"].append(f"{label}: exact samples 1001, 1002, 1003 missing/repeated/renumbered")
        for i, r in enumerate(samples):
            try:
                _run(r)
                _require(r["object"] == OBJECTS[8] and r["role"] == role and r["kind"] == "declaration",
                         "wrong pipe2 object/role/kind")
                _require(r["declaration"] == PIPE2_SUFFIX or r["declaration"].endswith("." + PIPE2_SUFFIX),
                         "not the admitted pipe2 declaration")
                _require(r["identity"]["caps"]["time_seconds"] == 7200, "pipe2 cap is not 7200", "Q3")
                _require(r["status"] in ("accepted", "time cap"), f"not an executed accepted/capped sample: {r['status']}")
                valid.append(r)
            except Refused as error:
                result["reasons"].append(f"{label} sample {i}: {error}")
    result["reasons"].extend(_match(valid))
    if valid and len({r["declaration"] for r in valid}) != 1:
        result["reasons"].append("admitted full declaration mismatch")
    for role in ("FPROBE", "D"):
        commits = {r["identity"]["build_commit"] for r in valid if r["role"] == role}
        if len(commits) > 1:
            result["reasons"].append(f"{role}: mixed build identities")
    fs = f_samples if isinstance(f_samples, list) else []
    ds = d_samples if isinstance(d_samples, list) else []
    fc = [r for r in fs if isinstance(r, Mapping) and r.get("status") == "time cap"]
    dc = [r for r in ds if isinstance(r, Mapping) and r.get("status") == "time cap"]
    result["f_lower_bounds"] = [{"sample": r["sample"], "wall_seconds_lower_bound": r["wall_seconds"]} for r in fc]
    if fc and len(fc) != len(fs):
        result["reasons"].append("mixed F completion/censoring")
    if fc and dc:
        result["reasons"].append("both arms cap")
    if result["reasons"]:
        return result
    result["matched"] = True
    if dc:
        result.update(status="regression", regression=True)
        result["reasons"].append("D caps where F completes")
        return result
    if fc:
        result["status"] = "F-lower-bound"
        result["reasons"].append("F capped, D completes: F values remain lower bounds; no numeric speedup")
        return result
    fw = [_number(r["wall_seconds"], "F wall") for r in fs]
    dw = [_number(r["wall_seconds"], "D wall") for r in ds]
    fm, dm = _median(fw), _median(dw)
    regression = dm > Fraction(11, 10) * fm and min(dw) > max(fw)
    result.update(status="regression" if regression else "not-demonstrated", regression=regression,
                  f_median=fm, d_median=dm, f_range=[min(fw), max(fw)], d_range=[min(dw), max(dw)],
                  d_over_f=dm / fm if fm else None)
    result["reasons"].append("strict >1.1 median and disjoint ranges" if regression else
                             "strict regression predicate false; no gain established")
    return result


def _identities(values):
    _mapping(values, "source identities")
    for role in ("BASE", "C", "D", "TOOLS", "READER", "FCASE"):
        _hash(values.get(role), f"{role} commit", commit=True)
    _require(values["BASE"] == BASE, "BASE commit differs from frozen F")
    if "FPROBE" in values:
        _require(values["FPROBE"] == FPROBE, "FPROBE commit differs from retained F-order probe")


def _bound_identity(r, identities):
    role = {"plain_F": "BASE", "plain_C": "C", "observed_D": "D"}.get(r["role"], r["role"])
    expected = FPROBE if role == "FPROBE" else identities.get(role)
    _require(expected is not None and r["identity"]["build_commit"] == expected, f"{role}: conflicting build commit")
    for field, source in (("tools_commit", "TOOLS"), ("reader_commit", "READER")):
        _require(r["identity"][field] == identities[source], f"conflicting {source} tooling identity")


def decide(runs, *, controls=None, pipe2=None, gates=None, identities=None, domain=None,
           reservation_exhausted=False, p1_score=None, final_measurements=None):
    """Return every Q1--Q15 row, including inactive rows, and G1-only actions."""
    rows = [{"row": f"Q{i}", "applies": False, "reasons": [], "results": []} for i in range(1, 16)]
    by_tag = {r["row"]: r for r in rows}

    def record(tag, reason, detail=None):
        entry = by_tag[tag]
        entry["applies"] = True
        entry["reasons"].append(reason)
        if detail is not None:
            entry["results"].append(detail)

    objects = []
    inv = None
    pref = preflight([] if controls is None else controls)
    try:
        _domain(DOMAIN if domain is None else domain)
        _identities(identities)
    except Refused as error:
        record(error.row, str(error))
    if not isinstance(gates, Mapping):
        record("Q2", "native/proof/axiom/default/fallback/extraction evidence absent")
        gates = {}
    for name in GATES:
        if gates.get(name) is False:
            record("Q1", f"{name} correctness gate failed")
        elif gates.get(name) is not True:
            record("Q2", f"{name} eligible gate missing or invalid")
    if gates.get("false_acceptance") is True:
        record("Q1", "false acceptance established by correctness evidence")
    elif gates.get("false_acceptance", False) is not False:
        record("Q2", "invalid false-acceptance evidence")
    if not pref["passed"]:
        record("Q2", "preflight holds long probes", pref)
    supplied = runs if isinstance(runs, (list, tuple)) else []
    if not supplied:
        record("Q2", "missing/empty object observations")
    for i, r in enumerate(supplied):
        try:
            _run(r)
            if isinstance(identities, Mapping) and all(k in identities for k in ("TOOLS", "READER")):
                _bound_identity(r, identities)
            name, status = r["object"], r["status"]
            result = {"object": name, "ending": status, "active_phase": r.get("active_phase"),
                      "absolute_target_met": None, "wall_within_limit": None, "peak_within_limit": None,
                      "wall_seconds": r.get("wall_seconds"), "memory_peak_bytes": r.get("memory_peak_bytes"),
                      "endings": r.get("endings", [status]), "identity": r["identity"]}
            objects.append(result)
            if status in NO_OBSERVATION:
                record("Q4", f"{name}: {status}; no observation", result)
            elif status in FAILURE_ENDINGS:
                record("Q5", f"{name}: {status}; preserve actual ending and active phase", result)
            elif status == "accepted":
                _require(_diagnostic_output(r["plain_output"]) == r["expected_output"], "accepted output disagreement")
                wall = _number(r["wall_seconds"], "wall") <= WALL_LIMIT
                peak = r["memory_peak_bytes"] <= PEAK_LIMIT
                result.update(wall_within_limit=wall, peak_within_limit=peak, absolute_target_met=wall and peak)
                if wall and peak:
                    record("Q6", f"{name}: absolute diagnostic bounds met, not an issue/speedup pass", result)
                else:
                    missed = [key for key, passed in (("wall", wall), ("memory peak", peak)) if not passed]
                    record("Q7", f"{name}: target missed: {', '.join(missed)}", result)
        except Refused as error:
            record(error.row, f"object {i}: {error}", {"source": r})
    # Cross-bind controls and pipe2 too: a new D invalidates its old preflight.
    linked = list(controls) if isinstance(controls, (list, tuple)) else []
    if isinstance(pipe2, Mapping):
        for key in ("f_samples", "d_samples"):
            if isinstance(pipe2.get(key), list):
                linked.extend(pipe2[key])
    for i, r in enumerate(linked):
        try:
            _run(r)
            _bound_identity(r, identities or {})
        except (Refused, KeyError) as error:
            record(getattr(error, "row", "Q2"), f"control/comparison {i}: {error}")
    try:
        inv = inventory(supplied)
        for obj in inv["objects"]:
            if obj["unknown"]:
                record("Q8", f"{obj['object']}: required population unknown", obj)
            for s in obj["sites"]:
                if s["unknown"]:
                    record("Q8", f"{obj['object']} {s['suffix']}: {'; '.join(map(str, s['unknown']))}", s)
                if s["status"] == "completed-without-bounded-stage":
                    record("Q9", f"{obj['object']} {s['suffix']}: earlier successful stage bypasses bounded oracle", s)
    except Refused as error:
        record(error.row, str(error))
    if not isinstance(pipe2, Mapping):
        pipe2 = pipe2_compare([], [])
    else:
        # Do not trust a caller-supplied derived regression flag.
        pipe2 = pipe2_compare(pipe2.get("f_samples"), pipe2.get("d_samples"))
    if pipe2["regression"] is True:
        record("Q10", "; ".join(pipe2["reasons"]), pipe2)
    elif pipe2["status"] == "F-lower-bound":
        record("Q12", "; ".join(pipe2["reasons"]), pipe2)
    elif pipe2["status"] == "inconclusive":
        record("Q13", "; ".join(pipe2["reasons"]), pipe2)
    else:
        record("Q11", "strict regression predicate applied; non-regression is not a gain", pipe2)
    failures = [tag for tag in ("Q1", "Q2", "Q3", "Q4", "Q5", "Q7", "Q8", "Q10", "Q12", "Q13")
                if by_tag[tag]["applies"]]
    if p1_score is not None:
        record("Q15", "P1 score cannot establish R2/A(c) exclusion")
    if reservation_exhausted is not False:
        record("Q15", "reservation exhausted or unknown; no automatic new measurement")
    if failures:
        record("Q15", "failed candidate, invalid input or unknown tail is not an R2/A(c) exclusion")
    ready = not failures and not reservation_exhausted and inv is not None and inv["coverage_complete"]
    if ready and not final_measurements:
        record("Q14", "publish candidate and return G1 for reviewed final T7/T8 measurement planning; not shipping")
    return {"milestone": "G1", "candidate_ready": ready, "rows": rows, "objects": objects, "inventory": inv,
            "preflight": pref, "pipe2": pipe2, "gates": gates, "identities": identities, "domain": dict(DOMAIN),
            "final_measurements": final_measurements, "r2_exclusion": False, "ac_established": False,
            "shipping_authorized": False, "p3_authorized": False, "t8_authorized": False,
            "owner_four_condition_rule_retained": True,
            "next_action": "return G1 for final-measurement planning" if ready else "return evidence and every gap to G1"}


def _json(data, what):
    def pairs(items):
        result = {}
        for k, v in items:
            _require(k not in result, f"{what}: duplicate JSON key {k}")
            result[k] = v
        return result

    def constant(value):
        raise Refused(f"{what}: nonfinite JSON number {value}", "Q3")

    try:
        return json.loads(data, parse_float=Decimal, parse_constant=constant, object_pairs_hook=pairs)
    except (ValueError, TypeError, UnicodeError) as error:
        if isinstance(error, Refused):
            raise
        raise Refused(f"{what}: malformed JSON: {error}") from None


def _keys(doc, keys, what):
    _require(isinstance(doc, dict) and set(doc) == set(keys), f"{what}: keys must be {sorted(keys)}")
    return doc


class _Inputs:
    """Size before reading; hash every pinned file, with no mutable remote inputs."""

    def __init__(self, path):
        self.path = Path(path)
        self.base = self.path.parent.resolve()
        self.total = 0
        self.sources = []

    def read(self, path, what, limit=_MAX_INPUT):
        try:
            size = path.stat().st_size
            _require(0 < size <= limit, f"{what}: empty or oversized input")
            self.total += size
            _require(self.total <= _MAX_INPUT, "source process input exceeds 100 MiB; use reserved workbench")
            data = path.read_bytes()
            _require(len(data) == size, f"{what}: size changed while reading")
            return data
        except OSError as error:
            raise Refused(f"{what}: unreadable: {error}") from None

    def pinned(self, ref, what, *, small=False):
        _keys(ref, ("path", "sha256"), what)
        name = _text(ref["path"], f"{what} path")
        _hash(ref["sha256"], what)
        relative = Path(name)
        _require(not relative.is_absolute() and ".." not in relative.parts, f"{what}: path must be relative within index")
        path = (self.base / relative).resolve()
        _require(path.is_relative_to(self.base), f"{what}: path escapes index directory")
        data = self.read(path, what, _MAX_NORMALIZED if small else _MAX_INPUT)
        actual = hashlib.sha256(data).hexdigest()
        _require(actual == ref["sha256"], f"{what}: SHA-256 mismatch: {actual}, expected {ref['sha256']}")
        self.sources.append({"purpose": what, **ref})
        return data

    def index(self, kind, keys):
        data = self.read(self.path, "index", _MAX_NORMALIZED)
        index = _keys(_json(data, "index"), ("format", "kind", *keys), "index")
        _require(type(index["format"]) is int and index["format"] == 1 and index["kind"] == kind,
                 "unsupported index format/kind")
        return index, {"path": str(self.path), "sha256": hashlib.sha256(data).hexdigest()}


def _decode_text(data, what):
    try:
        return data.decode("utf-8")
    except UnicodeError:
        raise Refused(f"{what}: not UTF-8") from None


def _ending(record, plain):
    """Keep actual endings distinct; printed fuel errors do not preserve conversion nesting."""
    outcome = bet1402.load("outcome")
    verdict = outcome.run_verdict(record["exit_status"], plain, record["time_cap"],
                                  record["oom_killed"] is True, check_run.rocq_ran(record))
    accepted = verdict.verdict == outcome.ACCEPTED
    # A success-looking line cannot override T1, even after a cap or alongside another verdict.
    has_success = any(line.startswith(outcome.SUCCESS) for line in plain.splitlines())
    errors = bool(re.search(r"(?mi)^(?:Error:|Refused:)|Stack overflow|Out.of.memory|ran out of fuel|NotEnoughFuel", plain))
    _require(not has_success or accepted and not errors and record["input_refused"] is None and
             record["setup_failed"] is None, "contradictory acceptance versus exit/termination/error")
    if record["input_refused"] is not None:
        return "input failure"
    if record["setup_failed"] is not None:
        return "setup failure"
    if record["oom_killed"]:
        return "memory kill"
    if record["time_cap"]:
        return "time cap"
    if accepted:
        return "accepted"
    _require(record["exit_status"] != 0, "contradictory zero exit without acceptance output")
    if "ran out of fuel" in plain or "NotEnoughFuel" in plain:
        return "fuel-refusal"
    if re.search(r"Out of memory|out of memory|Out_of_memory", plain):
        return "checker-oom"
    if "Stack overflow" in plain or "Anomaly" in plain:
        return "checker-anomaly"
    if verdict.verdict == outcome.REFUSED:
        return "refused"
    return "load failure" if verdict.row == 8 else "input failure"


def _probe_ending(status, read):
    """Only a strict completed final conversion can establish direct/nested full-oracle fuel."""
    calls = [c for d in read["declarations"] for c in d["conversions"]] + read["outside_conversions"]
    final = max(calls, key=lambda c: c["line"], default=None)
    if final is None or final["result"] != "refused":
        return status
    # A later open conversion/declaration makes this printed call insufficient final evidence.
    for d in read["declarations"]:
        g = d["last_gc"]
        if d["start_line"] > final["line"] or (
                g is not None and g["line"] > final["line"] and g["conv_stage"] is not None):
            return status
    g = read["outside_gc"]
    if g is not None and g["line"] > final["line"] and g["conv_stage"] is not None:
        return status
    # A process cap/kill or checker exception is an actual ending, not a completed checker verdict.
    if status in ("time cap", "memory kill", "checker-oom", "checker-anomaly"):
        return status
    attempt = final["attempts"][-1]
    fuel = attempt["answer"] == "fuel"
    _require(attempt["stage"] == "full-oracle" and status == ("fuel-refusal" if fuel else "refused"),
             "completed final conversion contradicts actual ending")
    if fuel:
        return "fuel-refusal-nested" if attempt["nested_fuel"] else "fuel-refusal-direct"
    return status


def _probe_payload(read):
    """Translate the strict format-6 fold into declaration sites without inventing unfinished results."""
    _mapping(read, "probe read")
    _require(type(read.get("format")) is int and read["format"] == 6, "probe reader requires format 6")
    if "sites" in read:
        # Explicit normalized-format-6 inputs and the documented decoder test hook.
        return read
    header = _mapping(read.get("probe"), "format-6 probe header")
    _require(header.get("capture") is False, "capture mode is not benchmark evidence")
    _require(header.get("observer_fault") is False, "observer fault invalidates diagnostic evidence")
    _require(type(read.get("lost_lines")) is int and read["lost_lines"] == 0, "lost probe lines")
    _require(read.get("bounded_entries") == [], "bounded-entry is not benchmark evidence")
    for field, expected in (("full_steps", FULL_BUDGET), ("full_conv_fuel", FULL_FUEL), ("full_red_fuel", FULL_FUEL)):
        _require(type(header.get(field)) is int and header[field] == expected, f"{field}: wrong bounds", "Q3")
    domain = {"short_budget": header.get("short_steps"), "conversion_fuel": header.get("bounded_conv_fuel"),
              "reduction_fuel": header.get("bounded_red_fuel")}
    _domain(domain)

    def attempt(a):
        result = {k: a[k] for k in ("stage", "answer", "why", "budget", "steps", "seconds", "cpu_s")}
        result["fuel"] = None
        if a["stage"] in ("bounded-oracle", "full-oracle"):
            result["fuel"] = {
                "conversion": a["conv_fuel_bound"], "reduction": a["red_fuel_bound"],
                "conversion_depth": a["conversion_depth"], "reduction_depth": a["reduction_depth"],
                "conversion_units": a["conversion_units"], "reduction_units": a["reduction_units"],
                "conversion_fuel_o": a["conv_fuel_o_hits"], "reduction_fuel_o": a["red_fuel_o_hits"],
                "reducer_entries": a["red_entry_resets"], "nested_fuel": a["nested_fuel"],
                "caught_exhaustion": a["caught_exhaustion"]}
        return result

    def call(c, *, opened=False):
        attempts = [attempt(a) for a in c["attempts"]]
        if opened and c["active_attempt"] is not None:
            attempts.append(attempt(c["active_attempt"]))
        result = {"idx": c["idx"], "key": c["key"], "line": c["line"], "attempts": attempts,
                  "seconds": c["conv_s"] if opened else c["s"],
                  "cpu_s": sum((_number(a["cpu_s"], "attempt CPU") for a in attempts
                                if a["cpu_s"] is not None), Fraction()),
                  "cpu_basis": "sum of measured non-syntactic attempts; syntactic CPU unmeasured",
                  "result": None if opened else c["result"], "fuel": None if opened else c["fuel"]}
        if opened:
            result.update(active_stage=c["conv_stage"], active_attempt_closed=c["active_attempt"] is None)
        return result

    sites = []
    active_phase = None
    for d in read["declarations"]:
        calls = [call(c) for c in d["conversions"]]
        opened = []
        g = d["last_gc"]
        if d["end_line"] is None and g is not None and g["conv_stage"] is not None:
            if g["idx"] not in {c["idx"] for c in calls}:
                opened.append(call(g, opened=True))
                active_phase = g["conv_stage"]
        count = d["conv"]["n"] if d["conv"] is not None else None
        bypassed = count is not None and count == len(calls) and all(
            c["attempts"][-1]["stage"] in STAGES[:2] and c["result"] == "ok" for c in calls)
        status = ("reached-open" if d["end_line"] is None else
                  "completed-without-bounded-stage" if bypassed else "completed")
        sites.append({"name": d["name"], "status": status, "conversion_count": count,
                      "calls": calls, "open_calls": opened})
    outside = read["outside_conversions"]
    outside_gc = read["outside_gc"]
    outside_open = None
    if outside_gc is not None and outside_gc["conv_stage"] is not None:
        identity = (outside_gc["outside_epoch"], outside_gc["idx"])
        if identity not in {(c["outside_epoch"], c["idx"]) for c in outside}:
            outside_open = call(outside_gc, opened=True)
            outside_open["outside_epoch"] = outside_gc["outside_epoch"]
            active_phase = outside_gc["conv_stage"]
    return {"format": 6, "capture": False, "shadow": False, "domain": domain, "sites": sites,
            "kernames": [d["name"] for d in read["declarations"]],
            "outside_conversions": [{**call(c), "outside_epoch": c["outside_epoch"]} for c in outside],
            "outside_open_call": outside_open,
            "active_phase": active_phase or next(iter(read["open_phases"]), None)}


def read_one(path, *, raw_decoder: Callable | None = None):
    """Hash-bound one-source read. A supplied raw decoder is an explicit test hook."""
    inputs = _Inputs(path)
    index, index_ref = inputs.index("p2-source", ("role", "record", "output", "context", "probe"))
    # Hash all pins before interpreting any record/output/probe semantics.
    raw = inputs.pinned(index["record"], "record")
    output_data = inputs.pinned(index["output"], "output")
    context_data = inputs.pinned(index["context"], "context", small=True)
    probe = index["probe"]
    probe_data = None
    if probe is not None:
        _keys(probe, ("kind", "file"), "probe reference")
        _require(probe["kind"] in ("raw-output", "normalized-format-6"), "unsupported typed probe input")
        if probe["file"] == index["output"]:
            probe_data = output_data
            inputs.sources.append({"purpose": "probe", **probe["file"]})
        else:
            probe_data = inputs.pinned(probe["file"], "probe", small=probe["kind"] != "raw-output")
    context = _json(context_data, "context")
    _keys(context, ("identity", "expected_output", "captured_m1", "captured_open", "kernames",
                    *(("node_facts",) if isinstance(context, dict) and "node_facts" in context else ())), "context")
    snapshots = {}
    for i, ref in enumerate(_list(context.get("node_facts", []), "node_facts")):
        data = inputs.pinned(ref, f"node_facts {i}")
        _require(ref["path"] not in snapshots, "repeated node snapshot path")
        snapshots[ref["path"]] = data
    try:
        check_run.read_record(raw)
    except ValueError as error:
        raise Refused(f"record: {error}") from None
    record = _json(raw, "record")
    _require(record.get("planted") is None and record.get("perf") is None, "capture/planted/profile record")
    _require(isinstance(record.get("facts"), dict), "missing record facts")
    _require(record["facts"].get("output_sha256") == index["output"]["sha256"], "record output hash mismatch")
    output = _decode_text(output_data, "output")
    role = index["role"]
    _require(role in (*PREFLIGHT_ROLES, "D", "FPROBE"), "wrong source role")
    legacy = role == "FPROBE"
    plain = _diagnostic_output(output, probe_format=2 if legacy else 6)
    status = _ending(record, plain)
    observed = role in ("D", "FPROBE", "observed_D")
    _require(type(record.get("probe")) is bool and record["probe"] == observed,
             "source role/probe record disagreement")
    _require(observed == (probe is not None), "observed source needs explicitly typed probe input")
    if probe is None:
        _require(plain == output, "plain source contains diagnostic events")
        payload = {"format": 6, "capture": False, "shadow": False, "domain": dict(DOMAIN), "sites": [], "kernames": []}
    elif probe["kind"] == "normalized-format-6":
        _require(not legacy, "FPROBE requires raw format-2 output, not normalized-format-6")
        payload = _probe_payload(_json(probe_data, "normalized-format-6"))
    else:
        _require(probe_data == output_data, "raw probe output differs from pinned Rocq output")
        try:
            if legacy:
                _require(raw_decoder is None, "FPROBE requires the canonical raw probe reader")
                read = pr.read_probe(output, None, raw)
                _require(read["lost_lines"] == 0, "lost FPROBE lines")
                payload = {"format": 2, "capture": False, "shadow": False, "domain": None, "sites": [],
                           "kernames": [d["name"] for d in read["declarations"]], "legacy_probe": read,
                           "active_phase": next(iter(read["open_phases"]), None)}
            else:
                read = (raw_decoder or pr.read_probe)(output, None, raw)
                payload = _probe_payload(read)
                if raw_decoder is None:
                    status = _probe_ending(status, read)
        except ValueError as error:
            raise Refused(f"raw probe reader: {error}") from None
    identity = dict(_mapping(context["identity"], "context identity"))
    for key in ("build_commit", "build_sha256", "tree_sha256", "image_digest", "check_file_sha256", "driver", "caps",
                "instance_type", "started_at", "ended_at"):
        _require(identity.get(key) == record.get(key), f"context/record conflicting {key}")
    node = record.get("node_cpu")
    _require(isinstance(node, dict) and all(identity.get("node_cpu", {}).get(k) == node.get(k) for k in ("model", "cpus")),
             "context/record hardware conflict")
    _require(record.get("argv") == [record.get("executable"), *identity.get("flags", [])],
             "context/record load flags conflict")
    resolution = None
    if snapshots:
        try:
            resolved = node_types.lookup(_text(record.get("node"), "record node"), snapshots)
        except node_types.Refused as error:
            raise Refused(f"node snapshots: {error}") from None
        raw_type = record.get("instance_type")
        _require(raw_type is None or isinstance(raw_type, str), "invalid raw instance type")
        known = isinstance(raw_type, str) and raw_type.strip().lower() not in _UNKNOWN
        _require(not known or raw_type == resolved, "raw instance type conflicts with node snapshots")
        identity["instance_type"] = resolved
        resolution = {"node": record["node"], "raw_instance_type": raw_type, "instance_type": resolved}
    sample = record.get("sample", 1)
    rid = check_run.check_identity(record["run_id"], sample)
    declaration12 = (hashlib.sha256(record["declaration"].encode()).hexdigest()[:12]
                     if record["kind"] == "declaration" and isinstance(record["declaration"], str) else "none")
    _require((rid.commit12, rid.object, rid.kind, rid.declaration12, rid.profile, rid.cap) ==
             (identity["build_commit"][:12], record["object"], record["kind"], declaration12,
              record["profile"], identity["caps"]["time_seconds"]),
             "record run ID contradicts build/object/declaration/controls")
    r = {"format": payload["format"], "object": record["object"], "role": role, "sample": sample,
         "kind": record["kind"], "declaration": record["declaration"], "profile": record["profile"],
         "status": status, "verdict": status, "exit_status": record["exit_status"],
         "capture": payload.get("capture"), "shadow": payload.get("shadow"), "domain": payload.get("domain"),
         "identity": identity, "wall_seconds": record["wall_seconds"], "cpu_seconds": record["cpu_seconds"],
         "memory_peak_bytes": record["memory_peak_bytes"], "plain_output": plain,
         "expected_output": context["expected_output"], "sites": payload.get("sites"),
         "kernames": list(dict.fromkeys(context["kernames"] + payload.get("kernames", []))),
         "captured_m1": context["captured_m1"], "captured_open": context["captured_open"],
         "unknown": payload.get("unknown", []), "active_phase": payload.get("active_phase"),
         "endings": (["time cap"] if record["time_cap"] else []) + (["memory kill"] if record["oom_killed"] else [])
                    or [status],
         "source": {"index": index_ref, "pins": inputs.sources, "run_id": record["run_id"], "pod": record["pod"],
                    "probe_input_kind": probe["kind"] if probe else None,
                    "probe_format": 2 if legacy else 6 if probe else None,
                    "node_type_resolution": resolution,
                    "native_wire_parity_established": False}}
    for field in ("outside_conversions", "outside_open_call", "legacy_probe"):
        if field in payload:
            r[field] = payload[field]
    _run(r)
    return r


def jsonable(value):
    if isinstance(value, Fraction):
        if value.denominator == 1:
            return value.numerator
        # A rational string round-trips through Fraction, including nonterminating ratios.
        return str(value)
    if isinstance(value, Decimal):
        return str(value)
    if isinstance(value, Mapping):
        return {k: jsonable(v) for k, v in value.items()}
    if isinstance(value, (list, tuple)):
        return [jsonable(v) for v in value]
    return value


def _dump(value):
    return json.dumps(jsonable(value), indent=2, sort_keys=True, allow_nan=False) + "\n"


def report(path):
    inputs = _Inputs(path)
    index, index_ref = inputs.index("p2-report", ("objects", "controls", "f_samples", "d_samples", "evidence"))
    sources = {}
    for key in ("objects", "controls", "f_samples", "d_samples"):
        sources[key] = [_json(inputs.pinned(ref, f"{key} {i}", small=True), f"{key} {i}")
                        for i, ref in enumerate(_list(index[key], key))]
    evidence = _mapping(_json(inputs.pinned(index["evidence"], "evidence", small=True), "evidence"), "evidence")
    # A normalized receipt is still validated; hash binding alone does not confer trust.
    for key, values in sources.items():
        for i, value in enumerate(values):
            _run(value)
            _require(isinstance(value.get("source"), dict), f"{key} {i}: not a read-one normalized source")
    pref = preflight(sources["controls"])
    inv = inventory(sources["objects"])
    comparison = pipe2_compare(sources["f_samples"], sources["d_samples"])
    decision = decide(sources["objects"], controls=sources["controls"], pipe2=comparison,
                      gates=evidence.get("gates"), identities=evidence.get("identities"),
                      reservation_exhausted=evidence.get("reservation_exhausted"),
                      final_measurements=evidence.get("final_measurements"))
    return {"format": 1, "kind": "p2-G1-receipt", "domain": dict(DOMAIN), "preflight": pref,
            "inventory": inv, "pipe2": comparison, "decision": decision, "evidence": evidence,
            "provenance": {"index": index_ref, "pins": inputs.sources}, "sources": sources,
            "control_basis": "same-day controls only; historical F/P1 is not a production speedup"}


def _markdown(receipt):
    d = receipt["decision"]
    lines = ["# P2 direct diagnostic: G1", "", f"Singleton domain: b={SHORT_BUDGET}, D_c={CONV_FUEL}, D_r={RED_FUEL}.",
             "", f"Preflight: {receipt['preflight']['status']}. Long probes held: {receipt['preflight']['hold_long_probes']}.",
             f"Site coverage complete: {receipt['inventory']['coverage_complete']}.",
             f"Pipe2: {receipt['pipe2']['status']}; primary measure: raw Rocq-process wall time.",
             f"Candidate record ready for final-measurement planning: {d['candidate_ready']}.", "",
             "No R2 exclusion, A(c) conclusion, P3/T8 authorization or shipping authorization.",
             "Historical controls are not same-day production speedups. Unknown work is not zero.", "",
             "## Source identities", ""]
    for role, value in (d["identities"] or {}).items():
        lines.append(f"- {role}: `{value}`")
    lines.extend(["", "## Object and site results", ""])
    for obj in receipt["inventory"]["objects"]:
        lines.append(f"- `{obj['object']}`: {obj['ending']}; coverage complete: {obj['coverage_complete']}")
        for site in obj["sites"]:
            lines.append(f"  - `{site['name'] or site['suffix']}`: {site['status']}")
            lines.extend(f"    - Unknown: {reason}" for reason in site["unknown"])
        lines.extend(f"  - Unknown: {reason}" for reason in obj["unknown"])
    lines.extend(["", "## Outcome rows", ""])
    for r in d["rows"]:
        lines.append(f"- {r['row']}: {'applies' if r['applies'] else 'not triggered'}")
        lines.extend(f"  - {reason}" for reason in r["reasons"])
    lines.extend(["", "The receipt retains every pinned source, all six A/B records, exact fractions,",
                  "per-attempt observations, gate evidence and every uncertainty reason.",
                  "Explicit normalized input is not native capture or wire-decoder parity evidence.", ""])
    return "\n".join(lines)


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0], allow_abbrev=False)
    sub = parser.add_subparsers(dest="command", required=True)
    for name in ("read-one", "report"):
        command = sub.add_parser(name, allow_abbrev=False)
        command.add_argument("--index", type=Path, required=True)
        command.add_argument("--out", type=Path, required=True)
    args = parser.parse_args(argv)
    try:
        _require(not args.out.exists() and not args.out.is_symlink(), "output already exists; refusing overwrite")
        if args.command == "read-one":
            result = read_one(args.index)
            encoded = _dump(result)
            _require(len(encoded.encode()) <= _MAX_NORMALIZED, "normalized source is not small; use reserved workbench")
            with args.out.open("x", encoding="utf-8") as handle:
                handle.write(encoded)
        else:
            result = report(args.index)
            receipt, summary = _dump(result), _markdown(result)
            args.out.mkdir()
            with (args.out / "receipt.json").open("x", encoding="utf-8") as handle:
                handle.write(receipt)
            with (args.out / "p2-direct.md").open("x", encoding="utf-8") as handle:
                handle.write(summary)
    except (Refused, OSError, ValueError, KeyError, TypeError, OverflowError) as error:
        print(f"p2_measure.py: refused: {error}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
