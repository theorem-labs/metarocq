"""H1-only, per-command native evidence; no Job creation and no synthetic probe events."""
from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import re
import resource
import subprocess
import time

import probe_read as pr
import timeout_path as tp

GUARDED_ROWS = ("P2-R5", "P2-R5-bounded", "P2-R8", "P2-R9", "B09", "B10")
ROW_LIMIT = 600
CAP_BYTES = 24 * 2**30
MAX_CURRENT = 32 * 2**30
SAMPLES = ("search", "K-1", "K", "K+1", "default", "full")


def command_window(clock, *, now, margin):
    """Unknown bounds/margins are unrun, not permission to spend the Job's remainder."""
    try:
        tp._require(type(margin) is int and margin == tp.UPLOAD_MARGIN, "missing or invalid upload margin")
        return tp.row_window(clock, now=now, limit=ROW_LIMIT, margin=margin)
    except (tp.Refused, KeyError, TypeError) as error:
        return {"clock": clock, "checked_epoch_ceil": now, "upload_margin_seconds": margin,
                "whole_process_limit_seconds": ROW_LIMIT, "remaining_seconds": None, "allowed": False,
                "elapsed_since_creation_upper_bound_seconds": None, "reason": "unrun: " + str(error)}


def memory_gate(path=Path("/sys/fs/cgroup/memory.current")):
    current, error = None, None
    try:
        text = Path(path).read_text().strip()
        if re.fullmatch(r"[0-9]+", text) is None:
            raise ValueError("memory.current is not a nonnegative decimal integer")
        current = int(text)
    except (OSError, ValueError) as cause:
        error = str(cause)
    allowed = current is not None and current <= MAX_CURRENT
    return {"source": str(path), "memory_current_bytes": current, "read_error": error,
            "cap_bytes": CAP_BYTES, "max_current_bytes": MAX_CURRENT, "allowed": allowed,
            "reason": None if allowed else "memory start refused: " + (error or "memory.current exceeds 32 GiB")}


def _classify_saved(capture, spec, stem, *, code, state, reason, limits):
    """Shared writer/reader classification over retained raw files and effective limits."""
    stdout, stderr = (capture / (stem + ".stdout")).read_text(), (capture / (stem + ".stderr")).read_text()
    if spec["off"] and state == "completed" and code == 0:
        observed = stem.removesuffix(".off")
        obs_exit = (capture / (observed + ".exit")).read_text()
        obs_stdout = (capture / (observed + ".stdout")).read_text()
        if stderr or stdout != obs_stdout or obs_exit != "0\n":
            result = pr.classify_portfolio_row(spec["row"], spec["pb"], stdout, "", 1,
                sample=spec["sample"], k=spec["k"])
            result.update(classification="wrong answer", reason="observation-off parity differs",
                          report_triggers=[stem + ": observation-off parity differs"])
        else:
            result = pr.classify_portfolio_row(spec["row"], spec["pb"], stdout,
                (capture / (observed + ".stderr")).read_text(), code, sample=spec["sample"], k=spec["k"])
            # Observation-off has no probe wall measurement; keep the >1 s report trigger on the observed run once.
            result["bounded_wall_seconds"] = None
            result["report_triggers"] = [t for t in result["report_triggers"] if "exceeded 1 s wall" not in t]
    else:
        result = pr.classify_portfolio_row(spec["row"], spec["pb"], stdout, stderr, code,
            sample=spec["sample"], k=spec["k"], unrun_reason=reason if state == "unrun" else None)
    if state == "completed" and result["classification"] != "cut" and limits != f"core_blocks=0\nas_bytes={CAP_BYTES}\n":
        result.update(classification="wrong answer", reason="effective process limits not established")
        result["report_triggers"].append(stem + ": effective process limits not established")
    return result


def stem_for(spec):
    suffix = "" if spec["sample"] == "main" else "-" + spec["sample"]
    return f"{spec['row']}-{spec['pb']}{suffix}" + (".off" if spec["off"] else "")


def row_command(capture, spec):
    limits = str(capture / (stem_for(spec) + ".limits.txt"))
    # The shell and checker inherit the same cap. Record the effective limits, not just the request.
    wrapper = ('ulimit -c 0 && printf \'core_blocks=%s\\nas_bytes=%s\\n\' "$(ulimit -c)" '
               '"$(prlimit --pid $$ --as --noheadings --raw --output SOFT)" > "$1" && shift && exec "$@"')
    args = ["./schedule_probe.exe", spec["row"], spec["pb"], spec["sample"]]
    if spec["k"] is not None:
        args.append(str(spec["k"]))
    return ["timeout", "--foreground", "--kill-after=5", str(ROW_LIMIT), "prlimit", f"--as={CAP_BYTES}",
            "bash", "-c", wrapper, "native-capture", limits, *args]


def upload_file(path, prefix):
    limit = "900" if path.name == "metarocq.tar.gz" else "25"
    done = subprocess.run(["timeout", "--foreground", "--kill-after=5", limit, "python3", "/scratch/gcs.py",
                           "put", str(path), prefix.rstrip("/") + "/" + path.name])
    tp._require(done.returncode == 0, f"native evidence upload failed: {path.name} (exit {done.returncode})")


def checkpoint(capture, archive, prefix):
    """Publish the built archive and every earlier capture, with hashes, before R5 can start."""
    tp._require(archive.is_file(), "missing D build archive before native rows")
    files = [archive] + sorted(p for p in capture.iterdir() if p.is_file() and p.suffix in
                              (".stdout", ".stderr", ".exit", ".txt", ".v"))
    receipt = {"files": {p.name: tp._sha(p) for p in files}, "upload_prefix": prefix.rstrip("/") + "/earlier"}
    tp._write_json(capture / "before-native.json", receipt)
    for path in files:
        upload_file(path, receipt["upload_prefix"])
    upload_file(capture / "before-native.json", prefix)
    return receipt


def execute(root, capture, stem, env, command):
    try:
        with (capture / (stem + ".stdout")).open("wb") as out, (capture / (stem + ".stderr")).open("wb") as err:
            return subprocess.run(command, cwd=root / "bench/schedule_probe", env=env, stdout=out, stderr=err).returncode
    except OSError as error:
        (capture / (stem + ".stderr")).write_text(str(error) + "\n")
        return 127


def capture_command(root, capture, spec, environ, clock, prefix, *, block_reason=None):
    """Evaluate both start guards afresh for every invocation, including parity/mutant invocations."""
    stem = stem_for(spec)
    command = row_command(capture, spec)
    env = dict(environ)
    env.update(BET2428_CAPTURE="1", BET2428_CAPTURE_SHORT_STEPS="1000000")
    if spec["off"]:
        env.pop("BET2428_PROBE", None)
        env.pop("BET2428_PROBE_ALL", None)
    now = (time.time_ns() + 999_999_999) // 1_000_000_000
    window = command_window(clock, now=now, margin=tp.UPLOAD_MARGIN)
    memory = memory_gate()
    reason = block_reason or window["reason"] or memory["reason"]
    state = "unrun" if reason else "completed"
    cpu = resource.getrusage(resource.RUSAGE_CHILDREN)
    start = time.monotonic()
    if state == "completed":
        code = execute(root, capture, stem, env, command)
        code = 128 - code if code < 0 else code
    else:
        code = 125
        (capture / (stem + ".stdout")).write_text("")
        (capture / (stem + ".stderr")).write_text(reason + "\n")
    wall = time.monotonic() - start
    end_cpu = resource.getrusage(resource.RUSAGE_CHILDREN)
    (capture / (stem + ".exit")).write_text(str(code) + "\n")
    limits_file = capture / (stem + ".limits.txt")
    limits = limits_file.read_text() if limits_file.is_file() else None
    classification = _classify_saved(capture, spec, stem, code=code, state=state, reason=reason, limits=limits)
    record = {"spec": spec, "state": state, "reason": reason, "command": command,
              "controls": {name: env.get(name) for name in tp.CONTROLS}, "window": window, "memory": memory,
              "exit": code, "wall_seconds": wall,
              "cpu_seconds": end_cpu.ru_utime + end_cpu.ru_stime - cpu.ru_utime - cpu.ru_stime,
              "effective_limits": limits, "classification": classification}
    tp._write_json(capture / (stem + ".record.json"), record)
    names = {stem + suffix for suffix in (".stdout", ".stderr", ".exit", ".record.json")}
    if limits_file.is_file():
        names.add(limits_file.name)
    receipt = stem + ".sha256.txt"
    tp._write_hashes(capture, names, receipt)
    # An upload failure prevents the next start; keep recording subsequent commands as unrun.
    try:
        for name in sorted(names) + [receipt]:
            upload_file(capture / name, prefix)
    except tp.Refused as error:
        record["upload_error"] = str(error)
    return record


def capture_guarded(root, capture, environ):
    root, capture = Path(root), Path(capture)
    tp._require(environ.get("HOST") == "H1" and environ.get("P2_CAPTURE") == "1", "native rows require D's H1 Job")
    tp._require(environ.get("BET2428_PROBE") == environ.get("BET2428_PROBE_ALL") == "1", "native rows require observation")
    prefix = environ.get("BET2428_NATIVE_UPLOAD_PREFIX", "")
    tp._require(prefix.startswith("gs://"), "missing immutable native upload prefix")
    clock = tp.job_clock(capture / "job-created.json", job_name=environ.get("BET2428_JOB_NAME"),
                         intent=environ.get("BET2428_INTENT"), expected_deadline=tp.P2_DEADLINE_SECONDS)
    context = {"clock": clock, "upload_margin_seconds": tp.UPLOAD_MARGIN, "upload_prefix": prefix,
               "readback_uri": environ.get("BET2428_NATIVE_READBACK_URI"), "rows": list(GUARDED_ROWS)}
    tp._write_json(capture / "native-context.json", context)
    blocked = environ.get("BET2428_NATIVE_BLOCK_REASON") or None
    try:
        checkpoint(capture, Path(environ.get("BET2428_NATIVE_ARCHIVE", "/scratch/metarocq.tar.gz")), prefix)
        for name in ("native-context.json", "job-created.json"):
            upload_file(capture / name, prefix)
    except (OSError, tp.Refused) as error:
        blocked = "archive/earlier evidence not uploaded: " + str(error)
        if not (capture / "before-native.json").is_file():
            tp._write_json(capture / "before-native.json", {"error": blocked})
    records = []
    for row in GUARDED_ROWS:
        k = None
        for pb in ("Conv", "Cumul"):
            samples = (SAMPLES if pb == "Conv" else SAMPLES[1:]) if row in ("B09", "B10") else ("main",)
            for sample in samples:
                for off in (False, True):
                    spec = {"row": row, "pb": pb, "sample": sample, "k": None if sample == "search" else k, "off": off}
                    missing_k = row in ("B09", "B10") and sample != "search" and k is None
                    record = capture_command(root, capture, spec, environ, clock, prefix,
                                             block_reason=blocked or ("native search did not establish K" if missing_k else None))
                    records.append(record)
                    if record.get("upload_error"):
                        blocked = "earlier command upload failed: " + record["upload_error"]
                    if sample == "search" and not off and record["classification"]["classification"] == "witness":
                        k = record["classification"]["k"]
    tp._write_json(capture / "native-report.json", {"commands": records, "report_triggers": [
        reason for r in records for reason in r["classification"]["report_triggers"]]})
    names = {p.name for p in capture.iterdir() if p.name.startswith(("P2-R5", "P2-R8", "P2-R9", "B09", "B10"))}
    names |= {"before-native.json", "native-context.json", "job-created.json", "native-report.json"}
    tp._write_hashes(capture, {n for n in names if (capture / n).is_file()}, "native-raw-sha256.txt")
    for name in ("native-report.json", "native-raw-sha256.txt"):
        upload_file(capture / name, prefix)
    return int(any(r.get("upload_error") or r["classification"]["classification"] != "witness" for r in records))


def read_capture(capture):
    """Recompute classifications from retained, hash-bound raw output; never trust the saved verdict."""
    capture = Path(capture)
    raw = tp._manifest(capture / "native-raw-sha256.txt")
    for name, digest in raw.items():
        tp._require(tp._sha(capture / name) == digest, f"{name}: native raw SHA-256 mismatch")
    context = tp._read_json(capture / "native-context.json")
    clock = context["clock"]
    checked = tp.job_clock(capture / "job-created.json", job_name=clock.get("job"), intent=clock.get("intent"),
                           expected_deadline=tp.P2_DEADLINE_SECONDS)
    tp._require(tp._same(clock, checked), "native clock differs from manager Job creation readback")
    tp._require(context.get("upload_margin_seconds") == tp.UPLOAD_MARGIN, "missing or wrong upload margin")
    tp._require(context.get("rows") == list(GUARDED_ROWS), "native row inventory mismatch")
    required = {"before-native.json", "native-context.json", "job-created.json", "native-report.json"}
    expected_stems = set()
    for row in GUARDED_ROWS:
        for pb in ("Conv", "Cumul"):
            samples = (SAMPLES if pb == "Conv" else SAMPLES[1:]) if row in ("B09", "B10") else ("main",)
            for sample in samples:
                for off in (False, True):
                    expected_stems.add(stem_for({"row": row, "pb": pb, "sample": sample, "off": off}))
    for stem in expected_stems:
        required.update(stem + suffix for suffix in (".stdout", ".stderr", ".exit", ".record.json", ".sha256.txt"))
    tp._require(required <= set(raw), "missing native command inventory")
    tp._require({n.removesuffix(".record.json") for n in raw if n.endswith(".record.json")} == expected_stems,
                "extra native command inventory")
    reports = []
    for name in sorted(n for n in raw if n.endswith(".record.json")):
        record = tp._read_json(capture / name)
        spec, stem = record["spec"], name.removesuffix(".record.json")
        tp._require(stem == stem_for(spec), "native command identity mismatch")
        # The absolute limits path is from H1; all other command arguments are exact.
        expected = row_command(capture, spec)
        actual = list(record["command"])
        actual[10] = expected[10]
        tp._require(actual == expected, "native command differs from guarded command")
        receipt = tp._manifest(capture / (stem + ".sha256.txt"))
        files = {stem + suffix for suffix in (".stdout", ".stderr", ".exit", ".record.json")}
        if stem + ".limits.txt" in raw:
            files.add(stem + ".limits.txt")
        tp._require(set(receipt) == files and all(raw.get(n) == d for n, d in receipt.items()),
                    "native command hash receipt differs from raw inventory")
        window = record["window"]
        tp._require(tp._same(window, command_window(clock, now=window["checked_epoch_ceil"],
                                                   margin=context.get("upload_margin_seconds"))),
                    "native time-left receipt mismatch")
        gate = record["memory"]
        current = gate["memory_current_bytes"]
        tp._require(current is None or type(current) is int and current >= 0, "invalid memory reading")
        tp._require(gate["cap_bytes"] == CAP_BYTES and gate["max_current_bytes"] == MAX_CURRENT and
                    gate["allowed"] is (current is not None and current <= MAX_CURRENT), "memory receipt mismatch")
        tp._require((current is None and isinstance(gate["read_error"], str) and bool(gate["read_error"])) or
                    (current is not None and gate["read_error"] is None), "inconsistent memory read error")
        tp._require(record["state"] in ("completed", "unrun"), "invalid native command state")
        if record["state"] == "unrun":
            tp._require(isinstance(record["reason"], str) and bool(record["reason"]) and record["exit"] == 125,
                        "unrun command lacks reason or exit 125")
        if record["state"] == "completed":
            tp._require(window["allowed"] and gate["allowed"], "native command started without proved guards")
        code = int((capture / (stem + ".exit")).read_text())
        tp._require(code == record["exit"], "native exit receipt mismatch")
        limits_file = capture / (stem + ".limits.txt")
        limits = limits_file.read_text() if limits_file.is_file() else None
        if record["state"] == "completed":
            tp._require(record["effective_limits"] == limits, "native limits receipt mismatch")
        result = _classify_saved(capture, spec, stem, code=code, state=record["state"],
                                 reason=record["reason"], limits=limits)
        tp._require(tp._same(result, record["classification"]), "saved native classification differs from raw evidence")
        reports.append((spec, result))
    for row in ("B09", "B10"):
        search_spec, search = next((s, r) for s, r in reports
                                   if r["row"] == row and r["sample"] == "search" and r["pb"] == "Conv" and not s["off"])
        tp._require(search_spec["k"] is None, "native Conv search must not take a pre-supplied K")
        for s, r in reports:
            if r["row"] == row and r["sample"] == "search" and s["off"]:
                tp._require(s["k"] is None, "native search.off must not take a pre-supplied K")
            if r["row"] == row and r["sample"] != "search" and r["classification"] == "witness":
                tp._require(search["classification"] == "witness" and s["k"] == search["k"],
                            "boundary K differs from native Conv search")
    reports = [r for _, r in reports]
    tp._require(reports, "missing native command records")
    return {"commands": reports, "report_triggers": [t for r in reports for t in r["report_triggers"]]}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("capture", type=Path)
    args = parser.parse_args()
    print(json.dumps(read_capture(args.capture), indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
