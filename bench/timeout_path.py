"""Read hash-bound format-6 Timeout captures; never create or authorize a Job."""
from __future__ import annotations

import argparse
import hashlib
from datetime import datetime, timezone
import json
from fractions import Fraction
from pathlib import Path
import re
import subprocess
import sys
import time

import ledger
import p2_measure as p2
import probe_read as pr

SHORT = 1_000_000
FULL = 4_000_000_000
# Every row's header carries the production bounds; only capture, ALL and short_steps differ by row.
BOUNDS = {"bounded_conv_fuel": p2.CONV_FUEL, "bounded_red_fuel": p2.RED_FUEL, "full_steps": p2.FULL_BUDGET,
          "full_conv_fuel": p2.FULL_FUEL, "full_red_fuel": p2.FULL_FUEL}
C_HASHES = {24: "ee02c94abd23a5d2ea0f6ee31d94a27066a7ce027aa46d5cd3bc48cd0383647d",
            40: "cca91952a3ab991f6987b1555f6b04efb888796d8f7bb679435596a6a471a16e"}
C_SOURCES = {24: "test-suite/eta_cbn_portfolio_timeout.v",
             40: "test-suite/eta_cbn_portfolio_exhaustion_timeout.v"}
MAKEFILE = "bench/schedule_probe/Makefile"
C_ROWS = ("timeout_c_24", "timeout_c_40")
LAW_ROWS = tuple(f"timeout_law_{n}" for n in range(4, 21))
F_ROW = "timeout_fbudget_24"
ROWS = (*C_ROWS, F_ROW, *LAW_ROWS)
ROW_LIMITS = {r: 90 if r in C_ROWS else 1860 if r == F_ROW else 660 for r in ROWS}
UPLOAD_MARGIN = 900
P2_DEADLINE_SECONDS = 14400
MEMORY_FILE = F_ROW + ".memory.json"
SHARED_RAW = ("commands.txt", "source-sha256.txt", MEMORY_FILE)
AUTHORITY_FILES = ("capture-context.json", "job-created.json")
CONTROLS = ("BET2428_PROBE", "BET2428_PROBE_ALL", "BET2428_CAPTURE", "BET2428_CAPTURE_SHORT_STEPS")
CAP_BYTES = 32 * 2**30
LIMIT_BYTES = 64 * 2**30
MAX_CURRENT = 28 * 2**30
REQUIRED_MARGIN_BYTES = 4 * 2**30
ROOT = Path(__file__).resolve().parents[1]
EQUIVALENCE = {
    "diff": "git diff 66799c56d6f73adcaef876c1328b96e2180c5837 140fd799a6ed1ed194a6ce773451bdb1ef4d2e07 -- safechecker/theories/PCUICCallByNeedEta.v",
    "preserved": ["cbn_init", "cbn_run", "cbn_conv", "cbn_steps"],
    "added": ["cbn_set_steps", "cbn_run_budget", "cbn_conv_budget"],
    "lemma": "safechecker/theories/PCUICCallByNeedEtaSoundHookProof.v:124 cbn_run_budget_full_eq",
    "basis": "The lemma rewrites to the same start state at cbn_steps=4000000000; the budgeted entry runs "
             "F's same machine step for step, not merely a machine with an equal answer.",
}
ASSUMPTION = "Empirical extrapolation assumes the measured per-size growth continues through size 40. " \
             "Finite samples at sizes 4..20 do not prove that continuation or a size-40 lower bound."


class Refused(ValueError):
    """Malformed or contradictory capture evidence, not a negative path verdict."""


def _require(condition, reason):
    if not condition:
        raise Refused(reason)


def _read_json(path):
    def unique(pairs):
        doc = {}
        for key, value in pairs:
            _require(key not in doc, f"{path.name}: duplicate JSON key {key}")
            doc[key] = value
        return doc

    def invalid_constant(value):
        raise Refused(f"{path.name}: nonfinite JSON constant {value}")

    return json.loads(path.read_text(), object_pairs_hook=unique, parse_constant=invalid_constant)


def _same(actual, expected):
    """JSON equality that does not identify booleans, integers and decimal numbers."""
    return json.dumps(actual, sort_keys=True, allow_nan=False) == json.dumps(expected, sort_keys=True, allow_nan=False)


def _row_files(row, core_limit):
    names = {row + suffix for suffix in (".v", ".stdout", ".stderr", ".exit", ".record.json")}
    if row == F_ROW:
        names.add(MEMORY_FILE)
    if core_limit:
        names.add(row + ".core-limit.txt")
    return names


def _sha(path):
    with path.open("rb") as source:
        return hashlib.file_digest(source, "sha256").hexdigest()


def _manifest(path):
    result = {}
    for number, line in enumerate(path.read_text().splitlines(), 1):
        match = re.fullmatch(r"([0-9a-f]{64})  ([^\r\n]+)", line)
        _require(match is not None, f"{path.name}:{number}: malformed SHA-256 entry")
        digest, name = match.groups()
        _require(not Path(name).is_absolute() and ".." not in Path(name).parts,
                 f"{path.name}:{number}: unsafe path {name}")
        _require(name not in result, f"{path.name}:{number}: duplicate path {name}")
        result[name] = digest
    _require(result, f"{path.name}: empty inventory")
    return result


def generated_source(source, row):
    """Return the exact one- or two-line transformation; retain all other bytes."""
    lines = source.splitlines(keepends=True)
    _require(lines and lines[-1] == b"Timeout 30 Time MetaRocq SafeCheck schedule_timeout_pair.\n",
             "source's last line is not the pinned Timeout command")
    result = list(lines)
    if row in LAW_ROWS:
        indices = [i for i, line in enumerate(lines) if b"schedule_big 24 " in line]
        _require(len(indices) == 1, "source must have exactly one schedule_big 24 occurrence")
        i = indices[0]
        result[i] = lines[i].replace(b"schedule_big 24 ", f"schedule_big {row.rsplit('_', 1)[1]} ".encode())
        result[-1] = b"Timeout 600 Time MetaRocq SafeCheck schedule_timeout_pair.\n"
        expected = {i, len(lines) - 1}
    else:
        _require(row == F_ROW, f"unknown generated row {row}")
        result[-1] = b"Time MetaRocq SafeCheck schedule_timeout_pair.\n"
        expected = {len(lines) - 1}
    _require({i for i, (a, b) in enumerate(zip(lines, result)) if a != b} == expected,
             f"{row}: generated source does not change exactly the prescribed lines")
    return b"".join(result)


def prepare_sources(root, capture):
    """Prepare every source before any compiler starts, checking both pinned copies."""
    root, capture = Path(root), Path(capture)
    sources = {}
    for size, name in C_SOURCES.items():
        data = (root / name).read_bytes()
        _require(hashlib.sha256(data).hexdigest() == C_HASHES[size], f"{name}: wrong pinned C SHA-256")
        sources[size] = data
    receipt = []
    for size, data in sources.items():
        path = capture / f"timeout_c_{size}.v"
        path.write_bytes(data)
        _require(_sha(path) == C_HASHES[size], f"{path.name}: copied C SHA-256 mismatch")
        receipt.append(f"{C_HASHES[size]}  {C_SOURCES[size]}\n")
    for row in (*LAW_ROWS, F_ROW):
        data = generated_source(sources[24], row)
        path = capture / f"{row}.v"
        path.write_bytes(data)
        _require(path.read_bytes() == data, f"{row}: generated source mismatch")
    receipt.append(f"{_sha(root / MAKEFILE)}  {MAKEFILE}\n")
    (capture / "source-sha256.txt").write_text("".join(receipt))


def _memory_fields(current):
    """The fields a cgroup reading (None when unknown) determines, shared by the gate and its receipt reader."""
    total = None if current is None else current + CAP_BYTES
    return {"cap_bytes": CAP_BYTES, "max_current_bytes": MAX_CURRENT, "limit_bytes": LIMIT_BYTES,
            "sum_bytes": total, "margin_bytes": None if total is None else LIMIT_BYTES - total,
            "required_margin_bytes": REQUIRED_MARGIN_BYTES, "allowed": current is not None and current <= MAX_CURRENT}


def memory_gate(path=Path("/sys/fs/cgroup/memory.current")):
    """Record the pre-launch cgroup reading; an unknown reading never proves fit."""
    path = Path(path)
    current, error = None, None
    try:
        text = path.read_text().strip()
        if re.fullmatch(r"[0-9]+", text) is None:
            raise ValueError("memory.current is not a nonnegative decimal integer")
        current = int(text)
    except (OSError, ValueError) as cause:
        error = str(cause)
    derived = _memory_fields(current)
    return {"source": str(path), "memory_current_bytes": current, "read_error": error, **derived,
            "reason": "fits with at least 4 GiB margin" if derived["allowed"] else "memory gate refused: " +
                      (error or "memory.current exceeds 28 GiB")}


def _memory_receipt(path):
    doc = _read_json(path)
    expected_keys = {"source", "memory_current_bytes", "read_error", "cap_bytes", "max_current_bytes",
                     "limit_bytes", "sum_bytes", "margin_bytes", "required_margin_bytes", "allowed", "reason"}
    _require(isinstance(doc, dict) and set(doc) == expected_keys, "memory receipt: wrong fields")
    current = doc["memory_current_bytes"]
    _require(current is None or type(current) is int and current >= 0, "memory receipt: invalid reading")
    _require(isinstance(doc["source"], str) and bool(doc["source"]), "memory receipt: missing source")
    _require(isinstance(doc["reason"], str) and bool(doc["reason"]), "memory receipt: missing reason")
    _require((current is None and isinstance(doc["read_error"], str) and bool(doc["read_error"])) or
             (current is not None and doc["read_error"] is None), "memory receipt: inconsistent read_error")
    for key, value in _memory_fields(current).items():
        _require(type(doc[key]) is type(value) and doc[key] == value, f"memory receipt: inconsistent {key}")
    return doc


def _inventory(capture):
    raw = _manifest(capture / "raw-sha256.txt")
    required = set(SHARED_RAW)
    actual = _raw_names(capture)
    _require(set(raw) == actual, "raw-sha256.txt: missing or extra raw inventory entries")
    for name, digest in raw.items():
        _require(Path(name).name == name, f"raw-sha256.txt: nonlocal path {name}")
        path = capture / name
        _require(path.is_file() and not path.is_symlink(), f"{name}: missing file or symlink")
        _require(_sha(path) == digest, f"{name}: raw SHA-256 mismatch")
    source = _manifest(capture / "source-sha256.txt")
    _require(set(source) == {*C_SOURCES.values(), MAKEFILE}, "source-sha256.txt: wrong source inventory")
    for size, name in C_SOURCES.items():
        _require(source[name] == C_HASHES[size], f"{name}: wrong pinned C SHA-256")
    _require(source[MAKEFILE] == _sha(ROOT / MAKEFILE), "Makefile: source SHA-256 differs from reader checkout")
    base = (ROOT / C_SOURCES[24]).read_bytes()
    _require(hashlib.sha256(base).hexdigest() == C_HASHES[24], "reader checkout: wrong pinned size-24 source")
    for name in actual - required:
        path = Path(name)
        if name in AUTHORITY_FILES:
            continue
        for suffix in (".record.json", ".sha256.txt", ".core-limit.txt"):
            if name.endswith(suffix):
                _require(name.removesuffix(suffix) in ROWS, f"extra row {name}")
                if suffix == ".sha256.txt":
                    receipt = _manifest(capture / name)
                    row = name.removesuffix(suffix)
                    _require(set(receipt) == _row_files(row, row + ".core-limit.txt" in raw),
                             f"{name}: row receipt has wrong inventory")
                    _require(all(raw.get(ref) == digest for ref, digest in receipt.items()),
                             f"{name}: row receipt differs from raw hashes")
                break
        else:
            _require(path.stem in ROWS, f"extra row {path.stem}")
        if path.suffix != ".v":
            continue
        data = (capture / name).read_bytes()
        if path.stem in C_ROWS:
            size = int(path.stem.rsplit("_", 1)[1])
            _require(hashlib.sha256(data).hexdigest() == C_HASHES[size], f"{name}: wrong pinned C SHA-256")
        else:
            _require(data == generated_source(base, path.stem), f"{name}: extra or incorrect changed source line")
    return raw, source


def job_clock(path, *, job_name, intent, expected_deadline):
    """The immutable create readback gives an earlier, conservative deadline, not Job start."""
    try:
        job = ledger.read_created(Path(path).read_bytes(), intent)
        _require(job["metadata"]["name"] == job_name, "created Job name mismatch")
        duration = job["spec"]["activeDeadlineSeconds"]
        _require(type(expected_deadline) is int and expected_deadline == P2_DEADLINE_SECONDS,
                 f"expected P2 deadline is not {P2_DEADLINE_SECONDS}")
        _require(type(duration) is int and duration == expected_deadline, "created Job deadline mismatch")
        created = job["metadata"]["creationTimestamp"]
        _require(isinstance(created, str) and created.endswith("Z"), "missing UTC creationTimestamp")
        dt = datetime.fromisoformat(created.replace("Z", "+00:00"))
        elapsed = dt - datetime(1970, 1, 1, tzinfo=timezone.utc)
        epoch = elapsed.days * 86400 + elapsed.seconds
        return {"error": None, "job": job_name, "intent": intent, "creation_timestamp": created,
                "creation_epoch_floor": epoch, "deadline_seconds": duration,
                "deadline_epoch_lower_bound": epoch + duration,
                "basis": "creationTimestamp (fractional second floored) is a conservative lower bound on "
                         "Job.status.startTime, not the actual Job-start time"}
    except (OSError, ValueError, KeyError, TypeError, ledger.Refused) as error:
        return {"error": str(error), "job": job_name, "intent": intent}


def _read_context(capture, raw):
    """Only a retained, hash-bound create readback can establish the shared row clock."""
    if "capture-context.json" not in raw:
        return None, "missing hash-bound capture context"
    context = _read_json(capture / "capture-context.json")
    fields = {"clock", "readback_uri", "core_reference", "upload_prefix", "upload_margin_seconds", "row_order"}
    _require(isinstance(context, dict) and set(context) == fields, "capture context: wrong fields")
    _require(_same(context["upload_margin_seconds"], UPLOAD_MARGIN), "capture context: wrong upload margin")
    _require(_same(context["row_order"], list(ROWS)), "capture context: wrong row order")
    clock = context["clock"]
    _require(isinstance(clock, dict) and "error" in clock, "capture context: missing clock status")
    if clock["error"] is not None:
        _require(isinstance(clock["error"], str) and bool(clock["error"]), "capture context: invalid clock error")
        return context, "unknown Job clock: " + clock["error"]
    _require(isinstance(clock.get("job"), str) and bool(clock["job"]), "capture context: missing Job identity")
    _require(isinstance(clock.get("intent"), str) and re.fullmatch(r"[0-9a-f]{12}", clock["intent"]) is not None,
             "capture context: invalid intent")
    readback_uris = {f"gs://{ledger.BUCKET}/{ledger.created_object(folder, clock['intent'])}" for folder in ledger.FOLDERS}
    _require(context["readback_uri"] in readback_uris, "capture context: readback URI differs from intent")
    core = context["core_reference"]
    _require(isinstance(core, str) and core.startswith("gs://") and core.endswith("/complete.json"),
             "capture context: invalid core reference")
    prefix = core.removesuffix("/complete.json") + "/timeout-captures/"
    _require(isinstance(context["upload_prefix"], str) and context["upload_prefix"].startswith(prefix) and
             bool(context["upload_prefix"][len(prefix):]), "capture context: invalid optional upload prefix")
    if "job-created.json" not in raw:
        return context, "missing hash-bound Job readback"
    checked = job_clock(capture / "job-created.json", job_name=clock["job"], intent=clock["intent"],
                        expected_deadline=P2_DEADLINE_SECONDS)
    _require(_same(clock, checked), "capture context differs from authoritative Job readback")
    return context, None


def row_window(clock, *, now, limit, margin=UPLOAD_MARGIN):
    _require(all(type(v) is int and v >= 0 for v in (now, limit, margin)), "invalid row time budget")
    _require(isinstance(clock, dict) and (clock.get("error") is None or
             isinstance(clock.get("error"), str) and bool(clock["error"])), "invalid clock error")
    if clock["error"] is None:
        _require(all(type(clock.get(k)) is int and clock[k] >= 0
                     for k in ("creation_epoch_floor", "deadline_epoch_lower_bound")), "noninteger clock bound")
    elapsed = None if clock["error"] else now - clock["creation_epoch_floor"]
    remaining = None if elapsed is None else clock["deadline_epoch_lower_bound"] - now - margin
    allowed = remaining is not None and elapsed >= 0 and limit <= remaining
    reason = clock["error"] or ("creation timestamp is in the future" if elapsed < 0 else
                               "whole-process limit does not fit before conservative deadline minus upload margin")
    return {"clock": clock, "checked_epoch_ceil": now, "elapsed_since_creation_upper_bound_seconds": elapsed,
            "whole_process_limit_seconds": limit, "upload_margin_seconds": margin,
            "remaining_seconds": remaining, "allowed": allowed,
            "reason": None if allowed else "unrun: " + reason}


def _write_json(path, doc):
    Path(path).write_text(json.dumps(doc, indent=2, sort_keys=True, allow_nan=False) + "\n")


def _upload_file(path, prefix):
    """Reuse build.sh's create-only GCS client; bound each small evidence upload."""
    done = subprocess.run(["timeout", "--foreground", "--kill-after=5", "25", "python3",
                           "/scratch/gcs.py", "put", str(path), prefix.rstrip("/") + "/" + path.name])
    _require(done.returncode == 0, f"row evidence upload failed: {path.name} (exit {done.returncode})")


def _execute_row(capture, row, env, command):
    try:
        with (capture / (row + ".stdout")).open("wb") as stdout, (capture / (row + ".stderr")).open("wb") as stderr:
            return subprocess.run(command, cwd=capture, env=env, stdout=stdout, stderr=stderr).returncode
    except OSError as error:
        (capture / (row + ".stderr")).write_text(str(error) + "\n")
        return 127


def _raw_names(capture):
    return set(SHARED_RAW) | {p.name for p in capture.iterdir() if
                              p.name in AUTHORITY_FILES or
                              (p.suffix in (".v", ".stdout", ".stderr", ".exit") and
                               p.name not in ("capture.exit", "python-checks.exit")) or
                              p.name.endswith((".record.json", ".sha256.txt", ".core-limit.txt"))}


def _row_command(capture, row):
    """The row's whole-process command. Foreground timeout never stops a child's children, so every wrapper kills
    its child 5 s after TERM; F's inner 1800 s compiler limit ends, grace included, before the outer TERM at 1855 s."""
    compiler = ["rocq", "compile", "-native-compiler", "no", row + ".v"]
    if row == F_ROW:
        compiler = ["bash", "-c", 'ulimit -v 33554432 && exec "$@"', "capture",
                    "timeout", "--foreground", "--kill-after=5", "1800", *compiler]
    compiler = ["bash", "-c",
                'ulimit -c 0 && ulimit -c > "$1" && test "$(ulimit -c)" = 0 && shift && exec "$@"',
                "capture", str(capture / (row + ".core-limit.txt")), *compiler]
    return ["timeout", "--foreground", "--kill-after=5", str(ROW_LIMITS[row] - 5), *compiler]


def _write_hashes(capture, names, output):
    (capture / output).write_text("".join(f"{_sha(capture / n)}  {n}\n" for n in sorted(names)))


def capture_timeout(root, capture, environ):
    """H1-only runner. Publish each row before considering the next; never alter core publication."""
    capture = Path(capture)
    _require(environ.get("BET2428_PROBE") == "1" and environ.get("BET2428_PROBE_ALL") == "1",
             "capture-timeout requires BET2428_PROBE=1 BET2428_PROBE_ALL=1")
    prefix = environ.get("BET2428_TIMEOUT_UPLOAD_PREFIX", "")
    _require(prefix.startswith("gs://"), "missing optional immutable upload prefix")
    capture.mkdir(parents=True, exist_ok=True)
    prepare_sources(root, capture)
    try:
        expected_deadline = int(environ.get("BET2428_TIMEOUT_DEADLINE_SECONDS", ""))
    except ValueError:
        expected_deadline = None
    clock = job_clock(capture / "job-created.json", job_name=environ.get("BET2428_JOB_NAME"),
                      intent=environ.get("BET2428_INTENT"), expected_deadline=expected_deadline)
    context = {"clock": clock, "readback_uri": environ.get("BET2428_TIMEOUT_READBACK_URI"),
               "core_reference": environ.get("BET2428_TIMEOUT_CORE_REFERENCE"), "upload_prefix": prefix,
               "upload_margin_seconds": UPLOAD_MARGIN, "row_order": list(ROWS)}
    _write_json(capture / "capture-context.json", context)
    failed, upload_failure = False, None
    for name in ("source-sha256.txt", *AUTHORITY_FILES):
        if (capture / name).is_file():
            try:
                _upload_file(capture / name, prefix)
            except Refused as error:
                upload_failure, failed = str(error), True
    (capture / "commands.txt").write_text("")
    for row in ROWS:
        now = (time.time_ns() + 999_999_999) // 1_000_000_000
        window = row_window(clock, now=now, limit=ROW_LIMITS[row])
        state, reason = "completed", None
        if not window["allowed"]:
            state, reason = "unrun", window["reason"]
        if upload_failure is not None:
            state, reason = "unrun", "earlier row upload failed: " + upload_failure
        gate = None
        if row == F_ROW:
            gate = memory_gate()
            _write_json(capture / MEMORY_FILE, gate)
            if not gate["allowed"] and state != "unrun":
                state, reason = "unrun", gate["reason"]
        env = dict(environ)
        env.pop("BET2428_CAPTURE", None)
        env.pop("BET2428_CAPTURE_SHORT_STEPS", None)
        if row not in C_ROWS:
            env.update(BET2428_CAPTURE="1", BET2428_CAPTURE_SHORT_STEPS=str(FULL))
        controls = {name: env.get(name) for name in CONTROLS}
        core_file = capture / (row + ".core-limit.txt")
        command = _row_command(capture, row)
        with (capture / "commands.txt").open("a") as commands:
            commands.write(json.dumps({"row": row, "cwd": str(capture), "command": command,
                                       "controls": controls, "state": state, "reason": reason}) + "\n")
        if state == "completed":
            code = _execute_row(capture, row, env, command)
            code = 128 - code if code < 0 else code
            if row != F_ROW and code != 0:
                failed = True
        else:
            code = 125
            (capture / (row + ".stdout")).write_text("")
            (capture / (row + ".stderr")).write_text(reason + "\n")
        (capture / (row + ".exit")).write_text(str(code) + "\n")
        record = {"row": row, "state": state, "reason": reason, "window": window, "command": command,
                  "controls": controls, "exit": code,
                  "ended_epoch_ceil": (time.time_ns() + 999_999_999) // 1_000_000_000}
        record["core_limit_blocks"] = 0 if state == "completed" and core_file.is_file() and core_file.read_text().strip() == "0" else None
        _write_json(capture / (row + ".record.json"), record)
        names = _row_files(row, core_file.is_file())
        receipt = row + ".sha256.txt"
        _write_hashes(capture, names, receipt)
        try:
            for name in sorted(names) + [receipt]:
                _upload_file(capture / name, prefix)
        except Refused as error:
            upload_failure = str(error)
            failed = True
    _write_hashes(capture, _raw_names(capture), "raw-sha256.txt")
    for name in ("commands.txt", "raw-sha256.txt"):
        _upload_file(capture / name, prefix)
    return int(failed)


def _ending(exit_code, text, declaration, *, missing=False, gate=None):
    if gate is not None and not gate["allowed"]:
        return gate["reason"]
    if exit_code == 124:
        return "timeout (exit 124)"
    if exit_code not in (None, 0):
        if any(s in text.lower() for s in ("out_of_memory", "out of memory", "cannot allocate memory")):
            return f"memory failure (exit {exit_code})"
        return f"other exit {exit_code} (cause not established)"
    if missing:
        return "missing stream"
    if declaration is None:
        return "missing declaration"
    if declaration["end_line"] is None:
        return "declaration has no end"
    return "declaration accepted" if declaration["result"] == "ok" else "declaration error"


def _path_difference(header, calls, declaration, exit_code, *, machine):
    wanted = FULL if machine else SHORT
    for key, value in (("capture", machine), ("short_steps", wanted), ("all", True), *BOUNDS.items()):
        if header.get(key) != value:
            return f"header {key}={header.get(key)!r}, expected {value!r}"
    if not calls:
        return "no selected conversions with syntactic different"
    for call in calls:
        attempts = call["attempts"]
        if len(attempts) < 2:
            return f"conversion {call['idx']}: missing short-machine attempt"
        short = attempts[1]
        if short["answer"] != ("CbnYes" if machine else "CbnFail"):
            return f"conversion {call['idx']}: short-machine answer {short['answer']}"
        if short["budget"] != wanted:
            return f"conversion {call['idx']}: short-machine budget {short['budget']}, expected {wanted}"
        if not machine:
            if short["why"] != "CbnWSteps":
                return f"conversion {call['idx']}: short-machine why {short['why']}, expected CbnWSteps"
            if short["steps"] != SHORT:
                return f"conversion {call['idx']}: short-machine steps {short['steps']}, expected {SHORT}"
            if len(attempts) < 3 or attempts[2]["answer"] != "accepted":
                return f"conversion {call['idx']}: bounded-oracle did not answer accepted"
        if len(attempts) != (2 if machine else 3):
            return f"conversion {call['idx']}: later stage after expected decision"
    if declaration is None or declaration["end_line"] is None or declaration["result"] != "ok":
        return "declaration not accepted with a recorded end"
    if exit_code != 0:
        return f"exit {exit_code}, expected 0"
    return None


def _read_journal(capture, row, raw, code, read, stdout, context):
    if row + ".record.json" not in raw:
        return None, False
    journal = _read_json(capture / (row + ".record.json"))
    fields = {"row", "state", "reason", "window", "command", "controls", "exit", "ended_epoch_ceil", "core_limit_blocks"}
    _require(isinstance(journal, dict) and set(journal) == fields, f"{row}: row record has wrong fields")
    _require(journal["row"] == row, f"{row}: row record identity mismatch")
    _require(journal["state"] in ("completed", "unrun"), f"{row}: invalid row state")
    _require(type(journal["exit"]) is int and 0 <= journal["exit"] <= 255, f"{row}: invalid recorded exit")
    _require(code is None or journal["exit"] == code, f"{row}: recorded exit contradicts retained exit")
    command = journal["command"]
    _require(isinstance(command, list) and bool(command) and all(isinstance(v, str) and bool(v) for v in command),
             f"{row}: invalid recorded command")
    _require(command[-1] == row + ".v", f"{row}: command row identity mismatch")
    window = journal["window"]
    expected = row_window(window["clock"], now=window["checked_epoch_ceil"], limit=ROW_LIMITS[row], margin=UPLOAD_MARGIN)
    _require(_same(window, expected), f"{row}: inconsistent deadline window")
    if context is not None:
        _require(_same(window["clock"], context["clock"]), f"{row}: row clock differs from authoritative capture clock")
    _require(type(journal["ended_epoch_ceil"]) is int and journal["ended_epoch_ceil"] >= window["checked_epoch_ceil"],
             f"{row}: recorded ending precedes its deadline check")
    controls = journal["controls"]
    control_keys = set(CONTROLS)
    _require(isinstance(controls, dict) and set(controls) == control_keys and
             all(v is None or isinstance(v, str) for v in controls.values()), f"{row}: invalid recorded controls")
    if read is not None:
        header = read["probe"]
        _require(controls["BET2428_PROBE"] == "1" and
                 (controls["BET2428_PROBE_ALL"] == "1") == header["all"] and
                 (controls["BET2428_CAPTURE"] == "1") == header["capture"],
                 f"{row}: recorded controls contradict probe header")
        override = controls["BET2428_CAPTURE_SHORT_STEPS"]
        if override is not None:
            _require(controls["BET2428_CAPTURE"] == "1" and re.fullmatch(r"[0-9]+", override) is not None,
                     f"{row}: invalid recorded short-budget controls")
        _require(header["short_steps"] == (SHORT if override is None else int(override)),
                 f"{row}: recorded short-budget controls contradict probe header")
    core_file = capture / (row + ".core-limit.txt")
    core_observed = core_file.name in raw and core_file.read_text().strip() == "0"
    _require(journal["core_limit_blocks"] is None or type(journal["core_limit_blocks"]) is int and
             journal["core_limit_blocks"] == 0, f"{row}: invalid recorded core limit")
    if journal["state"] == "completed":
        _require(journal["reason"] is None, f"{row}: completed row has an unrun reason")
        _require(window["allowed"], f"{row}: completed row did not fit its deadline window")
        _require(_same(journal["core_limit_blocks"], 0 if core_observed else None),
                 f"{row}: recorded core limit contradicts retained observation")
    else:
        _require(isinstance(journal["reason"], str) and bool(journal["reason"]), f"{row}: unrun row needs a reason")
        _require(read is None and code in (None, 125) and not stdout.strip(),
                 f"{row}: unrun row contains execution evidence")
        _require(journal["core_limit_blocks"] is None, f"{row}: unrun row claims an observed core limit")
    return journal, core_observed


def _read_row(capture, row, raw, gate, context, provenance_unknown):
    missing = [row + suffix for suffix in (".v", ".stdout", ".stderr", ".exit") if row + suffix not in raw]
    code = None
    if row + ".exit" in raw:
        text = (capture / (row + ".exit")).read_text()
        _require(re.fullmatch(r"(?:0|[1-9][0-9]*)\n?", text) is not None, f"{row}: malformed exit")
        code = int(text)
        _require(code <= 255, f"{row}: exit above 255")
    stderr = (capture / (row + ".stderr")).read_text() if row + ".stderr" in raw else ""
    stdout = (capture / (row + ".stdout")).read_text() if row + ".stdout" in raw else ""
    read, declaration, selected = None, None, []
    if pr.PREFIX.rstrip() in stderr:
        try:
            read = pr.read_native_capture(stderr)
        except pr.Refused as error:
            raise Refused(f"{row}: {error}") from None
        _require(read["format"] == 6, f"{row}: requires format 6, not {read['format']}")
        matches = [d for d in read["declarations"] if d["name"] == "schedule_timeout_pair" or
                   d["name"].endswith(".schedule_timeout_pair")]
        _require(len(matches) <= 1, f"{row}: ambiguous schedule_timeout_pair declaration")
        declaration = matches[0] if matches else None
        if declaration is not None:
            selected = [c for c in declaration["conversions"] if c["attempts"][0]["answer"] == "different"]
    ending = _ending(code, stdout + stderr, declaration, missing=read is None, gate=gate if row == F_ROW else None)
    report = {"exit": code, "ending": ending, "declaration": None if declaration is None else {
        k: declaration[k] for k in ("name", "pos", "result", "failed_at", "end_line")},
        "header": None if read is None else read["probe"], "conversions": [
            {"idx": c["idx"], "line": c["line"], "attempts": [
                {k: a[k] for k in ("stage", "answer", "why", "steps", "budget", "seconds")}
                for a in c["attempts"]]} for c in selected], "steps": None, "all_steps": []}
    journal, core_observed = _read_journal(capture, row, raw, code, read, stdout, context)
    if journal is not None:
        report["record"] = journal
    reason = ("missing row files: " + ", ".join(missing)) if missing else None
    if reason is None and read is None:
        reason = "missing stream"
    if reason is None:
        reason = _path_difference(read["probe"], selected, declaration, code, machine=row not in C_ROWS)
    if row == F_ROW and not missing:
        if not gate["allowed"] or code != 0 or read is None:
            reason = ending
        elif any(a["answer"] == "CbnFail" and a["why"] == "CbnWSteps"
                 for c in selected for a in c["attempts"] if a["stage"] == "short-machine"):
            reason = "budget exhausted; " + ending
    unknown = bool(missing) or journal is None or journal["state"] == "unrun"
    if not missing:
        if journal is None or journal["state"] == "unrun":
            reason = "missing row record" if journal is None else journal["reason"]
        elif provenance_unknown is not None:
            reason, unknown = provenance_unknown, True
        elif row + ".sha256.txt" not in raw:
            reason, unknown = "missing completed row receipt", True
        elif reason is None and not core_observed:
            reason, unknown = "effective core limit zero was not recorded", True
        if unknown:
            report["ending"] = reason
    steps = [c["attempts"][1]["steps"] for c in selected
             if len(c["attempts"]) >= 2 and c["attempts"][1]["answer"] == "CbnYes"]
    if row == F_ROW and reason is None and any(s <= SHORT for s in steps):
        reason = "not expensive: selected machine steps must be greater than 1000000"
    if reason is None or row == F_ROW and steps:
        report.update(steps=max(steps, default=None), all_steps=steps)
    if reason is None:
        report["verdict"] = "c_path" if row in C_ROWS else "f_success_observed" if row == F_ROW else "machine_success"
    else:
        report["verdict"] = "unobserved" if row == F_ROW or unknown else "other_path"
    report["reason"] = reason
    if row == F_ROW:
        report["memory_gate"] = gate
    return report


def _growth(rows):
    measured = {n: rows[f"timeout_law_{n}"]["steps"] for n in range(4, 21)
                if rows[f"timeout_law_{n}"]["verdict"] == "machine_success"}
    missing = [n for n in range(4, 21) if n not in measured]
    pairs = [(n, measured[n], measured[n + 1]) for n in range(4, 20) if n in measured and n + 1 in measured]
    return {"steps": {str(n): s for n, s in measured.items()}, "missing_or_failed": missing,
            "complete": not missing, "ratios": [
                {"n": n, "next_n": n + 1, "ratio": str(Fraction(b, a)) if a else None,
                 "reason": None if a else "zero denominator"} for n, a, b in pairs],
            "doubling_holds": not missing and all(b >= 2 * a for _, a, b in pairs),
            "exceeds_2_pow_n": not missing and all(s >= 2**n for n, s in measured.items())}


def _inference_refusal(growth, extrapolated):
    """Why the size-40 extrapolation is not inferred, or None; the first failed condition in this order wins."""
    if not growth["complete"]:
        return "missing or failed measured sizes"
    if not growth["doubling_holds"]:
        return "measured doubling does not hold"
    if not growth["exceeds_2_pow_n"]:
        return "measured steps are below 2**n"
    if extrapolated <= FULL:
        return "extrapolated size-40 count does not exceed full budget"
    return None


def read_capture(path):
    """Check receipts and every present row, preserving missing/failed work as unknown."""
    capture = Path(path)
    try:
        raw, source = _inventory(capture)
        context, provenance_unknown = _read_context(capture, raw)
        gate = _memory_receipt(capture / MEMORY_FILE)
        rows = {row: _read_row(capture, row, raw, gate, context, provenance_unknown) for row in ROWS}
    except (OSError, UnicodeError, ValueError, KeyError, TypeError) as error:
        if isinstance(error, Refused):
            raise
        raise Refused(str(error)) from None
    growth = _growth(rows)
    steps20 = growth["steps"].get("20")
    extrapolated = None if steps20 is None else 2**20 * steps20
    reason = _inference_refusal(growth, extrapolated)
    inference = {"verdict": "inferred" if reason is None else "not_inferred", "reason": reason,
                 "kind": "empirical extrapolation, not a proved lower bound", "native_observed": False,
                 "assumption": ASSUMPTION, "approval": "dispatch://BET-2428/comment/331a11d6-b41b-4b23-bbde-74309d827b0b",
                 "basis": {"measured_sizes": [int(n) for n in growth["steps"]], "steps20": steps20,
                           "extrapolated_2_pow_20_times_steps20": extrapolated, "full_budget": FULL,
                           "size24_f_verdict": rows[F_ROW]["verdict"],
                           "size24_f_steps": rows[F_ROW]["steps"],
                           "size24_f_all_steps": rows[F_ROW]["all_steps"]}}
    ready = all(rows[r]["verdict"] == "c_path" for r in C_ROWS) and \
            rows[F_ROW]["verdict"] == "f_success_observed" and reason is None
    return {"format": 1, "kind": "timeout-path", "raw_sha256": raw, "source_sha256": source,
            "capture_context": context, "clock_bound": provenance_unknown is None, "provenance_unknown": provenance_unknown,
            "machine_equivalence": EQUIVALENCE, "rows": rows, "growth": growth, "size40_f_path": inference,
            "size40_observed": False, "fcase_create_ready": ready,
            "readiness_meaning": "Accepted capture procedure met, conditional on the empirical extrapolation assumption; "
                                 "not verified size-40/F full-budget observation or Job authorization. Parent decides create."}


def _markdown(report):
    lines = ["# Timeout machine paths", "", f"Accepted procedure ready: {report['fcase_create_ready']}.",
             report["readiness_meaning"], "", "Size 40 at F: " + report["size40_f_path"]["verdict"] +
             " (empirical extrapolation; not a proved lower bound; no native observation).",
             ASSUMPTION, "", "## Machine equivalence", "", "`" + EQUIVALENCE["diff"] + "`.",
             "`" + EQUIVALENCE["lemma"] + "`. " + EQUIVALENCE["basis"],
             "Preserved: " + ", ".join(EQUIVALENCE["preserved"]) + "; added: " + ", ".join(EQUIVALENCE["added"]) + ".",
             "", "## Rows", "", "| Row | Exit | Declaration / ending | Verdict | First difference |",
             "| --- | --- | --- | --- | --- |"]
    for name, row in report["rows"].items():
        declaration = row["declaration"]
        lines.append(f"| {name} | {row['exit']} | " +
                     (f"{declaration['name']}: " if declaration else "") +
                     f"{row['ending']} | {row['verdict']} | {row['reason'] or '-'} |")
    for name, row in report["rows"].items():
        lines.extend(["", f"### {name}", ""])
        if "memory_gate" in row:
            lines.append("Pre-launch memory receipt: `" + json.dumps(row["memory_gate"], sort_keys=True) + "`.")
        if "record" in row:
            lines.append("Row execution/deadline receipt: `" + json.dumps(row["record"], sort_keys=True) + "`.")
        for call in row["conversions"]:
            lines.append(f"Conversion idx={call['idx']}, stderr line={call['line']}:")
            for a in call["attempts"]:
                lines.append(f"- {a['stage']}: {a['answer']}, why={a['why']}, steps={a['steps']}, "
                             f"budget={a['budget']}, seconds={a['seconds']}")
    lines.extend(["", "## Measured growth and conditional extrapolation", "",
                  "```json", json.dumps({"growth": report["growth"], "size40_f_path": report["size40_f_path"]},
                                         indent=2, sort_keys=True), "```", ""])
    return "\n".join(lines)


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    sub = parser.add_subparsers(dest="command", required=True)
    read = sub.add_parser("read", allow_abbrev=False)
    read.add_argument("capture_dir", type=Path)
    read.add_argument("--out", required=True, type=Path)
    args = parser.parse_args(argv)
    try:
        _require(not args.out.exists(), f"output exists: {args.out}")
        report = read_capture(args.capture_dir)
        args.out.mkdir(parents=True, exist_ok=False)
        (args.out / "timeout-path.json").write_text(json.dumps(report, indent=2, sort_keys=True, allow_nan=False) + "\n")
        (args.out / "timeout-path.md").write_text(_markdown(report))
    except (OSError, Refused) as error:
        print(f"refused: {error}", file=sys.stderr)
        return 1
    print(f"wrote {args.out}/timeout-path.json and timeout-path.md")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
