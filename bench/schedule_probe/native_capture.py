"""H1-only, per-command native evidence; no Job creation and no synthetic probe events."""
from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import resource
import subprocess
import tarfile
import tempfile
import time

import probe_read as pr
import publication
import timeout_path as tp

GUARDED_ROWS = ("P2-R5", "P2-R5-bounded", "P2-R8", "P2-R9", "B09", "B10")
ROW_LIMIT = 600
CAP_BYTES = 24 * 2**30
# The stack the grade's measurement runner gives the checker, soft = hard = 16 GiB (BET-59's condition 2,
# dispatch://BET-2428/comment/70407e2f-bc24-47d6-9af6-26a09ebd5087): grading-tools
# 2f64b738c225a5de23eb9dcc71f1da3bd6ec326e, scripts/metarocq_measurement/setup_gate.py:42
# `STACK_LIMIT_KB = 16 * 1024 * 1024` and runner.py:763,1128 `STACK_BYTES = setup_gate.STACK_LIMIT_KB * 1024`,
# `resource.setrlimit(resource.RLIMIT_STACK, (STACK_BYTES, STACK_BYTES))`. Every guarded command runs at it;
# build.sh's compile steps keep harness_env's unlimited stack.
STACK_BYTES = 16 * 1024 * 1024 * 1024
# What row_command's wrapper must have recorded, one name=value line each, for every completed command, a cut included.
EFFECTIVE_LIMITS = (f"core_blocks=0\nas_bytes={CAP_BYTES}\n"
                    f"stack_soft_bytes={STACK_BYTES}\nstack_hard_bytes={STACK_BYTES}\n")
MAX_CURRENT = 32 * 2**30
SAMPLES = ("search", "K-1", "K", "K+1", "default", "full")
CORE_COMPLETE = "core-complete.json"
CORE_HASHES = "core-sha256.txt"
# Each core artifact the native rows stand on, at the pod path whose `sha256sum PATH` line build.sh's publication
# writes to core-sha256.txt (OUT is /scratch/out). The core's stack-cut record (probe_read.write_stack_cuts) is one:
# the checkpoint reads it where build.sh left it, BET2428_NATIVE_STACK_CUTS, and holds it to that line.
CORE_ARTIFACTS = {"metarocq.tar.gz": "/scratch/metarocq.tar.gz",
                  "schedule-probe/raw-sha256.txt": "/scratch/out/schedule-probe/raw-sha256.txt",
                  pr.CORE_STACK_CUTS: "/scratch/out/" + pr.CORE_STACK_CUTS}
# timeout sends KILL KILL_AFTER seconds after its TERM: a guarded command (TERM at ROW_LIMIT) and each GCS transfer
# (TERM at 25 s) end at most KILL_AFTER later. Every get and put of this runner, of build.sh's p2_native_rows and
# optional_timeout_capture, and of timeout_path's row receipts runs under UPLOAD_TIMEOUT, so each ends within
# UPLOAD_SECONDS.
KILL_AFTER = 5
UPLOAD_TIMEOUT = ["timeout", "--foreground", f"--kill-after={KILL_AFTER}", "25"]
UPLOAD_SECONDS = int(UPLOAD_TIMEOUT[-1]) + KILL_AFTER
# Every command writes these four files, a started one also LIMITS (row_command's effective limits), then RECEIPT.
COMMAND_FILES = (".stdout", ".stderr", ".exit", ".record.json")
LIMITS, RECEIPT = ".limits.txt", ".sha256.txt"
# From the first command the time gate refuses on, every command is written here only; their files go up once, in
# UNRUN_BUNDLE, before FINAL_FILES.
UNRUN_BUNDLE = "native-unrun.tar"
FINAL_FILES = ("native-report.json", "native-raw-sha256.txt")
# build.sh's p2_native_rows uploads capture.log, capture.exit, readback.log and post-sha256.txt once this runner ends.
BUILD_UPLOADS = 4
# Named fixed overheads (no transfer): this runner's local record writes, classification, hashing and bundle, and the
# Python and make exits; and optional_timeout_capture's `opam env` (build.sh's harness_env, before its make), then
# capture-timeout's make start, Python start, source copies and checks and its local row writes before the last C
# row's start check.
NATIVE_LOCAL_SECONDS = 30
TIMEOUT_START_SECONDS = 60
# TIMEOUT_NEED: what optional_timeout_capture needs, from its start, so that timeout_path.capture_timeout's row_window
# admits each row up to the last C row (tp.ROWS runs C_ROWS first) and that row runs:
#     its readback download                                     UPLOAD_SECONDS                30
#   + TIMEOUT_START_SECONDS                                                                   60
#   + source-sha256.txt and AUTHORITY_FILES, before any row     3 x UPLOAD_SECONDS            90
#   + timeout_c_24's whole process                              ROW_LIMITS                    90
#   + its receipt: _row_files (core limit included) + .sha256   7 x UPLOAD_SECONDS           210
#   + timeout_c_40's whole process, row_window's limit          ROW_LIMITS                    90
#   + row_window's margin, which holds timeout_c_40's uploads   UPLOAD_MARGIN                900
#   + 1: row_window reads now rounded up to the second                                         1
#   = 1471 s
_TIMEOUT_ROWS = tp.ROWS[:max(tp.ROWS.index(row) for row in tp.C_ROWS) + 1]
TIMEOUT_NEED = (UPLOAD_SECONDS + TIMEOUT_START_SECONDS
                + len(("source-sha256.txt", *tp.AUTHORITY_FILES)) * UPLOAD_SECONDS
                + sum(tp.ROW_LIMITS[row] for row in _TIMEOUT_ROWS)
                + sum(len(tp._row_files(row, True)) + 1 for row in _TIMEOUT_ROWS[:-1]) * UPLOAD_SECONDS
                + tp.UPLOAD_MARGIN + 1)
# NATIVE_TAIL: from the end of the last guarded command that starts (at most ROW_LIMIT after its start check) to the
# end of p2_native_rows:
#     its KILL after the TERM at ROW_LIMIT                      KILL_AFTER                     5
#   + its own files and receipt                                 6 x UPLOAD_SECONDS           180
#   + every later command, unrun, in the one UNRUN_BUNDLE       1 x UPLOAD_SECONDS            30
#   + FINAL_FILES                                               2 x UPLOAD_SECONDS            60
#   + build.sh's BUILD_UPLOADS                                  4 x UPLOAD_SECONDS           120
#   + NATIVE_LOCAL_SECONDS                                                                    30
#   = 425 s
# A command the memory gate or an earlier upload failure leaves unrun passes the same start rule and then spends at
# most its own uploads, less than a started command, so the same tail bounds what follows it.
NATIVE_TAIL = (KILL_AFTER + (len(COMMAND_FILES) + 2 + 1 + len(FINAL_FILES) + BUILD_UPLOADS) * UPLOAD_SECONDS
               + NATIVE_LOCAL_SECONDS)
# Even with no command started: build.sh's readback, the checkpoint's two downloads and three uploads, both context
# uploads, the unrun bundle, FINAL_FILES and build.sh's final uploads still run (15 transfers, at most 450 s).
# The latest phase start is relative to the floored Job creation timestamp and also allows the local work:
# 14400 - TIMEOUT_NEED (1471) - 15 * UPLOAD_SECONDS (30) - NATIVE_LOCAL_SECONDS (30) = 12449 s.
NATIVE_FIXED_TRANSFERS = 1 + 2 + 3 + 2 + 1 + len(FINAL_FILES) + BUILD_UPLOADS
NATIVE_LATEST_START = (tp.P2_DEADLINE_SECONDS - TIMEOUT_NEED
                       - NATIVE_FIXED_TRANSFERS * UPLOAD_SECONDS - NATIVE_LOCAL_SECONDS)


def command_window(clock, *, now, limit, tail, need):
    """A guarded command starts only when now + limit + tail + need is within the conservative Job end; any term other
    than ROW_LIMIT, NATIVE_TAIL and TIMEOUT_NEED, or an unknown bound, leaves it unrun."""
    try:
        for value, expected, name in ((limit, ROW_LIMIT, "row limit"), (tail, NATIVE_TAIL, "native tail"),
                                      (need, TIMEOUT_NEED, "Timeout need")):
            tp._require(type(value) is int and value == expected, f"missing or invalid {name}")
        return tp.row_window(clock, now=now, limit=limit, margin=tail + need)
    except (tp.Refused, KeyError, TypeError) as error:
        return {"clock": clock, "checked_epoch_ceil": now, "upload_margin_seconds": None,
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
    # Stack and memory cuts establish the guarded command's ending only at EFFECTIVE_LIMITS. Time cuts (124/137)
    # need the same proof: the wrapper records limits before exec, so a timeout during wrapper setup, before the
    # file exists, establishes no checker run at these limits.
    if state == "completed" and limits != EFFECTIVE_LIMITS:
        result.update(classification="wrong answer", cut_kind=None, reason="effective process limits not established")
        result["report_triggers"].append(stem + ": effective process limits not established")
    return result


def stem_for(spec):
    suffix = "" if spec["sample"] == "main" else "-" + spec["sample"]
    return f"{spec['row']}-{spec['pb']}{suffix}" + (".off" if spec["off"] else "")


def row_command(capture, spec):
    limits = str(capture / (stem_for(spec) + LIMITS))
    # The shell and checker inherit the same cap and stack. Record the effective limits, not just the request.
    wrapper = ('ulimit -c 0 && printf \'core_blocks=%s\\nas_bytes=%s\\nstack_soft_bytes=%s\\nstack_hard_bytes=%s\\n\' '
               '"$(ulimit -c)" "$(prlimit --pid $$ --as --noheadings --raw --output SOFT)" '
               '"$(prlimit --pid $$ --stack --noheadings --raw --output SOFT)" '
               '"$(prlimit --pid $$ --stack --noheadings --raw --output HARD)" > "$1" && shift && exec "$@"')
    args = ["./schedule_probe.exe", spec["row"], spec["pb"], spec["sample"]]
    if spec["k"] is not None:
        args.append(str(spec["k"]))
    return ["timeout", "--foreground", f"--kill-after={KILL_AFTER}", str(ROW_LIMIT), "prlimit", f"--as={CAP_BYTES}",
            f"--stack={STACK_BYTES}:{STACK_BYTES}", "bash", "-c", wrapper, "native-capture", limits, *args]


def upload_file(path, prefix):
    done = subprocess.run([*UPLOAD_TIMEOUT, "python3", "/scratch/gcs.py",
                           "put", str(path), prefix.rstrip("/") + "/" + path.name])
    tp._require(done.returncode == 0, f"native evidence upload failed: {path.name} (exit {done.returncode})")


def download(uri, path):
    done = subprocess.run([*UPLOAD_TIMEOUT, "python3", "/scratch/gcs.py", "get", uri, str(path)])
    tp._require(done.returncode == 0, f"download of {uri} failed (exit {done.returncode})")


def _core_base(reference):
    tp._require(isinstance(reference, str) and reference.startswith("gs://")
                and reference.endswith("/" + publication.COMPLETE), "missing or invalid core reference")
    return reference.removesuffix(publication.COMPLETE)


def _core_reference(capture, reference, commit):
    """The retained copy of complete.json, in publication.check_reference's one form for D's build.json marker and
    the build's own commit, listing core-sha256.txt and every CORE_ARTIFACTS entry."""
    _core_base(reference)
    tp._require(commit is not None, "missing expected build commit")
    ref = tp._read_json(capture / CORE_COMPLETE)
    try:
        publication.check_reference(ref, reference, "build.json", commit=commit)
    except publication.Refused as error:
        raise tp.Refused(str(error)) from None
    missing = sorted({CORE_HASHES, *CORE_ARTIFACTS} - set(ref["files"]))
    tp._require(not missing, f"{reference}: attempt {ref['attempt']} lists no {', '.join(missing)}")
    return ref


def core_hashes(text):
    """Each CORE_ARTIFACTS digest in core-sha256.txt's text; a malformed, duplicate or absent line refuses."""
    values = {}
    for number, line in enumerate(text.splitlines(), 1):
        match = re.fullmatch(r"([0-9a-f]{64})  (/[^\r\n]+)", line)
        tp._require(match is not None, f"{CORE_HASHES}:{number}: malformed SHA-256 entry")
        digest, path = match.groups()
        tp._require(path not in values, f"{CORE_HASHES}:{number}: duplicate path {path}")
        values[path] = digest
    missing = [name for name, path in CORE_ARTIFACTS.items() if path not in values]
    tp._require(not missing, f"{CORE_HASHES} lacks {', '.join(missing)}")
    return {name: values[path] for name, path in CORE_ARTIFACTS.items()}


def core_receipt(capture, reference, commit, stack_cuts):
    """checkpoint's and read_capture's one reading of the retained complete.json and core-sha256.txt copies and of
    the core's stack-cut record, ``stack_cuts`` as bytes, which must have core-sha256.txt's digest and
    probe_read.read_core_stack_cuts's form: a stack cut of the core is no witness, and the receipt lists each."""
    ref = _core_reference(capture, reference, commit)
    sha256 = core_hashes((capture / CORE_HASHES).read_text())
    tp._require(hashlib.sha256(stack_cuts).hexdigest() == sha256[pr.CORE_STACK_CUTS],
                f"{pr.CORE_STACK_CUTS} differs from {CORE_HASHES}")
    try:
        record = pr.read_core_stack_cuts(stack_cuts)
    except pr.Refused as error:
        raise tp.Refused(str(error)) from None
    return {"core_reference": reference, "attempt": ref["attempt"], "commit": ref["commit"], "error": None,
            "sha256": sha256, "stack_cuts": record}


def core_stack_cut_triggers(core):
    """The report triggers of a before-native.json receipt ``core``: one ``stack cut: <folder> <stem>`` for each stack
    cut of an established core; none when the core is not established, which leaves every command unrun."""
    return pr.stack_cut_triggers(core["stack_cuts"]) if core.get("error") is None else []


def _stack_cut_file(path):
    """The bytes of the core's stack-cut record that build.sh left at ``path`` (BET2428_NATIVE_STACK_CUTS)."""
    tp._require(isinstance(path, str) and bool(path), "missing core stack-cut record")
    try:
        return Path(path).read_bytes()
    except OSError as error:
        raise tp.Refused(f"core stack-cut record unreadable ({error.strerror})") from None


def checkpoint(capture, reference, commit, prefix, stack_cuts):
    """Before R5 can start, record D's published core attempt, which already holds the build archive, every earlier
    capture with their hashes and the core's stack-cut record. That record is read in place, at ``stack_cuts`` (no
    transfer), and must be the published one by core-sha256.txt's digest. An unread core reference or record is the
    receipt's error, and no command starts."""
    try:
        base = _core_base(reference)
        download(reference, capture / CORE_COMPLETE)
        attempt = _core_reference(capture, reference, commit)["attempt"]
        download(f"{base}attempts/{attempt}/{CORE_HASHES}", capture / CORE_HASHES)
        receipt = core_receipt(capture, reference, commit, _stack_cut_file(stack_cuts))
    except (OSError, ValueError) as error:
        receipt = {"core_reference": reference, "error": "core reference not established: " + str(error)}
    tp._write_json(capture / "before-native.json", receipt)
    for name in (CORE_COMPLETE, CORE_HASHES, "before-native.json"):
        if (capture / name).is_file():
            upload_file(capture / name, prefix)
    return receipt


def execute(root, capture, stem, env, command):
    try:
        with (capture / (stem + ".stdout")).open("wb") as out, (capture / (stem + ".stderr")).open("wb") as err:
            return subprocess.run(command, cwd=root / "bench/schedule_probe", env=env, stdout=out, stderr=err).returncode
    except OSError as error:
        (capture / (stem + ".stderr")).write_text(str(error) + "\n")
        return 127


def _command_files(capture, stem):
    """A command's files that exist, and the name of its receipt."""
    names = {stem + suffix for suffix in (*COMMAND_FILES, LIMITS) if (capture / (stem + suffix)).is_file()}
    return names, stem + RECEIPT


def capture_command(root, capture, spec, environ, clock, prefix, *, block_reason=None, defer=False):
    """Evaluate both start guards afresh for every invocation, including parity/mutant invocations. A command the
    time gate refuses, or any command once ``defer`` is set, is written and hashed here but not uploaded:
    capture_guarded uploads its files once, in UNRUN_BUNDLE."""
    stem = stem_for(spec)
    command = row_command(capture, spec)
    env = dict(environ)
    env.update(BET2428_CAPTURE="1", BET2428_CAPTURE_SHORT_STEPS="1000000")
    if spec["off"]:
        env.pop("BET2428_PROBE", None)
        env.pop("BET2428_PROBE_ALL", None)
    now = (time.time_ns() + 999_999_999) // 1_000_000_000
    window = command_window(clock, now=now, limit=ROW_LIMIT, tail=NATIVE_TAIL, need=TIMEOUT_NEED)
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
    limits_file = capture / (stem + LIMITS)
    limits = limits_file.read_text() if limits_file.is_file() else None
    classification = _classify_saved(capture, spec, stem, code=code, state=state, reason=reason, limits=limits)
    record = {"spec": spec, "state": state, "reason": reason, "command": command,
              "controls": {name: env.get(name) for name in tp.CONTROLS}, "window": window, "memory": memory,
              "exit": code, "wall_seconds": wall,
              "cpu_seconds": end_cpu.ru_utime + end_cpu.ru_stime - cpu.ru_utime - cpu.ru_stime,
              "effective_limits": limits, "classification": classification}
    tp._write_json(capture / (stem + ".record.json"), record)
    names, receipt = _command_files(capture, stem)
    tp._write_hashes(capture, names, receipt)
    if defer or not window["allowed"]:
        return record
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
    reference = environ.get("BET2428_NATIVE_CORE_REFERENCE")
    commit = environ.get("BET2428_NATIVE_EXPECTED_COMMIT")
    context = {"clock": clock, "row_limit_seconds": ROW_LIMIT, "native_tail_seconds": NATIVE_TAIL,
               "timeout_need_seconds": TIMEOUT_NEED, "upload_prefix": prefix,
               "readback_uri": environ.get("BET2428_NATIVE_READBACK_URI"), "core_reference": reference,
               "expected_commit": commit, "rows": list(GUARDED_ROWS)}
    tp._write_json(capture / "native-context.json", context)
    blocked = None
    try:
        blocked = checkpoint(capture, reference, commit, prefix, environ.get("BET2428_NATIVE_STACK_CUTS"))["error"]
        for name in ("native-context.json", "job-created.json"):
            upload_file(capture / name, prefix)
    except (OSError, tp.Refused) as error:
        blocked = blocked or "native checkpoint not uploaded: " + str(error)
        if not (capture / "before-native.json").is_file():
            tp._write_json(capture / "before-native.json", {"core_reference": reference, "error": blocked})
    # The core's stack cuts as the reader finds them, in the receipt: report triggers before any command's own, and no
    # full pass of the core.
    core_triggers = core_stack_cut_triggers(tp._read_json(capture / "before-native.json"))
    # The reason a command is unrun, first that applies: the core reference or an earlier upload failure (blocked),
    # the first time refusal (deferred), a missing native K, then capture_command's own window and memory reasons.
    records, deferred, bundled = [], None, set()
    for row in GUARDED_ROWS:
        k = None
        for pb in ("Conv", "Cumul"):
            samples = (SAMPLES if pb == "Conv" else SAMPLES[1:]) if row in ("B09", "B10") else ("main",)
            for sample in samples:
                for off in (False, True):
                    spec = {"row": row, "pb": pb, "sample": sample, "k": None if sample == "search" else k, "off": off}
                    missing_k = row in ("B09", "B10") and sample != "search" and k is None
                    record = capture_command(root, capture, spec, environ, clock, prefix,
                                             block_reason=blocked or deferred or (
                                                 "native search did not establish K" if missing_k else None),
                                             defer=deferred is not None)
                    records.append(record)
                    if deferred is None and not record["window"]["allowed"]:
                        deferred = record["window"]["reason"]
                    if deferred is not None:
                        names, receipt = _command_files(capture, stem_for(spec))
                        bundled |= names | {receipt}
                    if record.get("upload_error"):
                        blocked = "earlier command upload failed: " + record["upload_error"]
                    if sample == "search" and not off and record["classification"]["classification"] == "witness":
                        k = record["classification"]["k"]
    tp._write_json(capture / "native-report.json", {"commands": records, "report_triggers": [
        *core_triggers, *(reason for r in records for reason in r["classification"]["report_triggers"])]})
    uploads = list(FINAL_FILES)
    if bundled:
        with tarfile.open(capture / UNRUN_BUNDLE, "w") as bundle:
            for name in sorted(bundled):
                bundle.add(capture / name, arcname=name, recursive=False)
        uploads.insert(0, UNRUN_BUNDLE)
    names = {p.name for p in capture.iterdir() if p.name.startswith(("P2-R5", "P2-R8", "P2-R9", "B09", "B10"))}
    names |= {"before-native.json", "native-context.json", "job-created.json", "native-report.json",
              CORE_COMPLETE, CORE_HASHES, UNRUN_BUNDLE}
    tp._write_hashes(capture, {n for n in names if (capture / n).is_file()}, "native-raw-sha256.txt")
    for name in uploads:
        upload_file(capture / name, prefix)
    return int(bool(core_triggers) or any(r.get("upload_error") or r["classification"]["classification"] != "witness"
                                          for r in records))


def read_capture(capture):
    """Recompute classifications from retained, hash-bound raw output; never trust the saved verdict. A deferred
    command's files may be only in UNRUN_BUNDLE: each member reads as the file of its name, under the same
    native-raw-sha256.txt digest and the same command inventory."""
    capture = Path(capture)
    if not (capture / UNRUN_BUNDLE).is_file():
        return _read_folder(capture)
    with tempfile.TemporaryDirectory(prefix="native-capture-") as folder:
        return _read_folder(_unbundled(capture, Path(folder)))


def _unbundled(capture, view):
    """``view``: a link to each file of ``capture``, then each UNRUN_BUNDLE member that ``capture`` lacks. The bundle
    must be hash-bound, and each member one plain top-level file whose bytes have its native-raw-sha256.txt digest."""
    raw = tp._manifest(capture / "native-raw-sha256.txt")
    tp._require(raw.get(UNRUN_BUNDLE) == tp._sha(capture / UNRUN_BUNDLE), "native unrun bundle is not hash-bound")
    for path in capture.iterdir():
        if path.is_file():
            (view / path.name).symlink_to(path.resolve())
    seen = set()
    try:
        with tarfile.open(capture / UNRUN_BUNDLE, "r:") as bundle:
            for member in bundle.getmembers():
                name = member.name
                tp._require(member.isfile() and "/" not in name and name not in ("", ".", "..") and name not in seen,
                            f"native unrun bundle member {name!r} is not one plain file")
                seen.add(name)
                data = bundle.extractfile(member).read()
                tp._require(raw.get(name) == hashlib.sha256(data).hexdigest(),
                            f"{name}: native unrun bundle differs from raw inventory")
                if not (view / name).exists():
                    (view / name).write_bytes(data)
    except tarfile.TarError as error:
        raise tp.Refused(f"native unrun bundle is unreadable: {error}") from None
    return view


def _read_folder(capture):
    raw = tp._manifest(capture / "native-raw-sha256.txt")
    for name, digest in raw.items():
        tp._require((capture / name).is_file(), f"{name}: listed native raw file is absent")
        tp._require(tp._sha(capture / name) == digest, f"{name}: native raw SHA-256 mismatch")
    context = tp._read_json(capture / "native-context.json")
    clock = context["clock"]
    checked = tp.job_clock(capture / "job-created.json", job_name=clock.get("job"), intent=clock.get("intent"),
                           expected_deadline=tp.P2_DEADLINE_SECONDS)
    tp._require(tp._same(clock, checked), "native clock differs from manager Job creation readback")
    terms = {"row_limit_seconds": (ROW_LIMIT, "row limit"), "native_tail_seconds": (NATIVE_TAIL, "native tail"),
             "timeout_need_seconds": (TIMEOUT_NEED, "Timeout need")}
    for field, (value, name) in terms.items():
        tp._require(tp._same(context.get(field), value), f"missing or wrong {name}")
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
        required.update(stem + suffix for suffix in (*COMMAND_FILES, RECEIPT))
    tp._require(required <= set(raw), "missing native command inventory")
    tp._require({n.removesuffix(".record.json") for n in raw if n.endswith(".record.json")} == expected_stems,
                "extra native command inventory")
    core = tp._read_json(capture / "before-native.json")
    tp._require(isinstance(core, dict) and tp._same(core.get("core_reference"), context.get("core_reference")),
                "native core reference differs from capture context")
    if core.get("error") is None:
        tp._require({CORE_COMPLETE, CORE_HASHES} <= set(raw), "missing hash-bound core reference")
        # The receipt's stack-cut list in its one form must have the published record's digest.
        tp._require(tp._same(core, core_receipt(capture, context["core_reference"], context.get("expected_commit"),
                                                pr.stack_cut_bytes(core.get("stack_cuts")))),
                    "core reference receipt differs from retained core reference")
    else:
        tp._require(set(core) == {"core_reference", "error"} and isinstance(core["error"], str) and bool(core["error"]),
                    "invalid core reference error")
    reports = []
    for name in sorted(n for n in raw if n.endswith(".record.json")):
        record = tp._read_json(capture / name)
        spec, stem = record["spec"], name.removesuffix(".record.json")
        tp._require(stem == stem_for(spec), "native command identity mismatch")
        # The absolute limits path, the argument after "native-capture", is from H1; all other arguments are exact.
        expected = row_command(capture, spec)
        actual = list(record["command"])
        slot = expected.index("native-capture") + 1
        actual[slot] = expected[slot]
        tp._require(actual == expected, "native command differs from guarded command")
        receipt = tp._manifest(capture / (stem + RECEIPT))
        files = {stem + suffix for suffix in COMMAND_FILES} | ({stem + LIMITS} & set(raw))
        tp._require(set(receipt) == files and all(raw.get(n) == d for n, d in receipt.items()),
                    "native command hash receipt differs from raw inventory")
        window = record["window"]
        tp._require(tp._same(window, command_window(clock, now=window["checked_epoch_ceil"],
                                                   limit=context["row_limit_seconds"],
                                                   tail=context["native_tail_seconds"],
                                                   need=context["timeout_need_seconds"])),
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
            tp._require(core["error"] is None, "native command started without core reference")
        code = int((capture / (stem + ".exit")).read_text())
        tp._require(code == record["exit"], "native exit receipt mismatch")
        limits_file = capture / (stem + LIMITS)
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
    return {"core_commit": core.get("commit"), "core_attempt": core.get("attempt"), "core_error": core["error"],
            "core_stack_cuts": core.get("stack_cuts"), "commands": reports,
            "report_triggers": [*core_stack_cut_triggers(core), *(t for r in reports for t in r["report_triggers"])]}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("capture", type=Path)
    args = parser.parse_args()
    print(json.dumps(read_capture(args.capture), indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
