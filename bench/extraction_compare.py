#!/usr/bin/env python3
"""Recover the pinned first-trial extraction and compare P1's clean modules, without normalization."""

from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import sys
import tarfile
import tempfile
import types

BASE_COMMIT = "925fb26e8372e84045fdc78f6b4c0547503b3595"
BASE_ATTEMPT = "253d5274576d4f4a84f5edb7f64a357f"
PATCH_BLOB = "6e6a6ef37052bf56a5ac4054dc3474288c0a44ce"
ARCHIVE_SHA256 = "33ac84565ebfe116ba86bde4e98601604fcf094a457830db5d839986aa5e48d1"
PATCH_SHA256 = "a95df9171499d3d97ab3ea1e7593c513de6f0afd6f5b7eca17dc4d6edb127eed"
ARCHIVE_URI = ("gs://theorem-build-io/results/BET-2428/bench/build-outputs/"
               f"{BASE_COMMIT}-schedule-capture/attempts/{BASE_ATTEMPT}/extracted-src.tar.gz")
ARCHIVE_NAME = f"baseline-{BASE_COMMIT}-extracted-src.tar.gz"
PATCH_NAME = f"historical-probe-patch-{PATCH_BLOB}.py"
PINS = {"commit": BASE_COMMIT, "attempt": BASE_ATTEMPT, "archive_uri": ARCHIVE_URI,
        "archive_sha256": ARCHIVE_SHA256, "patch_blob": PATCH_BLOB, "patch_sha256": PATCH_SHA256}
STEMS = ("pCUICCallByNeedEta", "pCUICSafeCheckerEta", "pCUICSafeReduceEta", "pCUICTypeCheckerEta",
         "safeTemplateCheckerEta", "pCUICSafeConversionEta", "pCUICFuelEta")
FILES = tuple(sorted(stem + suffix for stem in STEMS for suffix in (".ml", ".mli")))
# These five immutable pins are the original CANDIDATE_SHA256 .ml pins in test_probe_patch.py.
CANDIDATE_SHA256 = {
    "pCUICCallByNeedEta.ml": "9002600fd5040560a6aec2a48f8ceaf175b395a7a7e5758fcf55b6a1f07e5bd8",
    "pCUICSafeCheckerEta.ml": "c15d33cb3e2607872356c8a7d0e1581d8c85f652cc72d6767a67710a1c096cb0",
    "pCUICSafeReduceEta.ml": "adebe535681b07e00410c96ab80ba7739c4056c59babe00d8a5786148b477394",
    "pCUICTypeCheckerEta.ml": "752ce9f75de565ae87567bc1c50f73396ee9a1f902599e80f9b1b0477bc27964",
    "safeTemplateCheckerEta.ml": "c49e57ac4c0fd982554ce292748bc86d802639d6046f5e26a6e79c89c40549ba",
}


class Refused(Exception):
    """The input cannot establish clean extraction equality."""


def sha256(data):
    return hashlib.sha256(data).hexdigest()


def file_sha256(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def hashes(files):
    return {name: sha256(data) for name, data in sorted(files.items())}


def encode(record):
    return (json.dumps(record, indent=2, sort_keys=True) + "\n").encode()


def check_pins(files):
    for name, expected in CANDIDATE_SHA256.items():
        actual = sha256(files[name])
        if actual != expected:
            raise Refused(f"{name}: recovered sha256 {actual}, expected {expected}")


def recover(archive, patch_table, out, report):
    if out.exists():
        raise Refused(f"{out}: output already exists, preserving its evidence")
    patch_bytes = patch_table.read_bytes()
    for path, actual, expected in ((archive, file_sha256(archive), ARCHIVE_SHA256),
                                   (patch_table, sha256(patch_bytes), PATCH_SHA256)):
        if actual != expected:
            raise Refused(f"{path}: sha256 {actual}, expected {expected}")
    # Execute only the separately supplied, fully pinned historical blob. No current patch table is imported.
    historical = types.ModuleType("bet2428_pinned_historical_patch")
    historical.__file__ = str(patch_table)
    exec(compile(patch_bytes, str(patch_table), "exec"), historical.__dict__)
    original = {}
    selected = {f"src/{name}": name for name in FILES}
    with tarfile.open(archive, "r|gz") as source:
        for member in source:
            name = selected.get(member.name)
            if name is None:
                continue
            if name in original or not member.isfile():
                raise Refused(f"{member.name}: duplicate or nonregular selected archive member")
            with source.extractfile(member) as stream:
                original[name] = stream.read()
    if sorted(original) != list(FILES):
        raise Refused(f"historical archive: missing selected members: {sorted(set(FILES) - original.keys())}")
    report["inventory"] = list(FILES)
    report["original_sha256"] = hashes(original)
    clean = dict(original)
    try:
        for rw in reversed(historical.REWRITES):
            text = clean[rw.file]
            before, after = rw.before.encode(), rw.after.encode()
            if text.count(after) != 1 or text.count(before) != after.count(before):
                raise Refused(f"{rw.file}: historical rewrite {rw.name!r}: missing, ambiguous or partly patched region")
            # Scope-check the restored anchor: an end-of-function hook can sit outside an opened match.
            restored = text.replace(after, before, 1)
            historical._in_function(restored, before, rw)
            clean[rw.file] = restored
        by_file = {}
        for rw in historical.REWRITES:
            by_file.setdefault(rw.file, []).append(rw)
        round_trip = dict(clean)
        for name, rewrites in by_file.items():
            round_trip[name], states = historical._plan(clean[name], rewrites)
            if states != ["made"] * len(rewrites):
                raise Refused(f"{name}: historical reapply did not make every rewrite")
        for name in FILES:
            if round_trip[name] != original[name]:
                raise Refused(f"{name}: historical reapply does not reproduce the archived bytes")
    except historical.Refused as error:
        raise Refused(f"historical table: {error}") from error
    check_pins(clean)
    report.update(status="ok", round_trip=True, recovered_sha256=hashes(clean), reapplied_sha256=hashes(round_trip))
    out.parent.mkdir(parents=True, exist_ok=True)
    temporary = Path(tempfile.mkdtemp(prefix=f".{out.name}-", dir=out.parent))
    try:
        for name, data in clean.items():
            (temporary / name).write_bytes(data)
        (temporary / "inventory.json").write_bytes(encode({"format": 1, "files": hashes(clean)}))
        (temporary / "recovery.json").write_bytes(encode(report))
        os.replace(temporary, out)
    finally:
        if temporary.exists():
            shutil.rmtree(temporary)


def read_json(path):
    try:
        return json.loads(path.read_bytes())
    except (ValueError, UnicodeError) as error:
        raise Refused(f"{path}: invalid JSON: {error}") from error


def read_clean(folder, *, recovered):
    allowed = {*FILES, "inventory.json", *(["recovery.json"] if recovered else [])}
    actual = {path.name for path in folder.iterdir()}
    if actual != allowed:
        raise Refused(f"{folder}: inventory mismatch: missing {sorted(allowed - actual)}, extra {sorted(actual - allowed)}")
    for name in allowed:
        path = folder / name
        if path.is_symlink() or not path.is_file():
            raise Refused(f"{path}: expected a regular evidence file")
    files = {name: (folder / name).read_bytes() for name in FILES}
    record = read_json(folder / "inventory.json")
    if record != {"format": 1, "files": hashes(files)}:
        raise Refused(f"{folder}: inventory hashes do not match the clean files")
    return files


# A small literal parser, not OCaml evaluation. Only the extracted binary positive grammar is accepted.
_TOKEN = re.compile(rb"\s*(Npos|Coq_xO|Coq_xI|Coq_xH|[()])")
_DEFINITION = re.compile(rb"^let cbn_short_steps =\n", re.M)


def budget_literal(text):
    starts = list(_DEFINITION.finditer(text))
    if len(starts) != 1:
        raise Refused(f"cbn_short_steps: found {len(starts)} literal definitions, expected one")
    start = starts[0].end()
    end = text.find(b"\n\n", start)
    if end < 0:
        raise Refused("cbn_short_steps: missing literal definition boundary")
    literal = text[start:end]
    tokens = []
    pos = 0
    while pos < len(literal) and literal[pos:].strip():
        match = _TOKEN.match(literal, pos)
        if match is None:
            raise Refused("cbn_short_steps: malformed binary coq_N literal")
        tokens.append(match[1])
        pos = match.end()
    index = 0

    def take(expected=None):
        nonlocal index
        if index == len(tokens) or (expected is not None and tokens[index] != expected):
            raise Refused("cbn_short_steps: malformed binary coq_N literal")
        token = tokens[index]
        index += 1
        return token

    def positive():
        token = take()
        if token == b"(":
            value = positive()
            take(b")")
            return value
        if token == b"Coq_xH":
            return 1
        if token in (b"Coq_xO", b"Coq_xI"):
            return 2 * positive() + (token == b"Coq_xI")
        raise Refused("cbn_short_steps: expected Coq_xO, Coq_xI or Coq_xH")

    take(b"Npos")
    value = positive()
    if index != len(tokens):
        raise Refused("cbn_short_steps: trailing tokens in binary coq_N literal")
    # Keep every byte outside the literal. Whitespace inside its definition is the sole ignored spelling.
    return value, text[:start], text[end:]


def compare(baseline, candidate, report):
    base = read_clean(baseline, recovered=True)
    recovery = read_json(baseline / "recovery.json")
    report["recovery"] = recovery
    if (not isinstance(recovery, dict) or recovery.get("format") != 1 or recovery.get("status") != "ok"
            or recovery.get("round_trip") is not True or recovery.get("pins") != PINS
            or recovery.get("candidate_pins") != CANDIDATE_SHA256 or recovery.get("inventory") != list(FILES)
            or recovery.get("recovered_sha256") != hashes(base)
            or recovery.get("reapplied_sha256") != recovery.get("original_sha256")
            or not isinstance(recovery.get("original_sha256"), dict)
            or sorted(recovery["original_sha256"]) != list(FILES)
            or any(not isinstance(value, str) or re.fullmatch(r"[0-9a-f]{64}", value) is None
                   for value in recovery["original_sha256"].values())):
        raise Refused("baseline: missing, failed or conflicting recovery provenance")
    check_pins(base)
    cand = read_clean(candidate, recovered=False)
    report.update(baseline_sha256=hashes(base), candidate_sha256=hashes(cand), inventory=list(FILES))
    bv, bp, bs = budget_literal(base["pCUICTypeCheckerEta.ml"])
    cv, cp, cs = budget_literal(cand["pCUICTypeCheckerEta.ml"])
    report["budget"] = {"baseline": bv, "candidate": cv}
    if (bv, cv) != (1_000_000, 2_000_000_000):
        raise Refused(f"cbn_short_steps: budgets {bv} -> {cv}, expected 1000000 -> 2000000000")
    for name in FILES:
        equal = (bp == cp and bs == cs) if name == "pCUICTypeCheckerEta.ml" else base[name] == cand[name]
        if not equal:
            raise Refused(f"{name}: unexpected clean extraction difference")
    report.update(status="ok", equal_except_budget=True)


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    commands = parser.add_subparsers(dest="command", required=True)
    recovery = commands.add_parser("recover", allow_abbrev=False)
    recovery.add_argument("--archive", required=True, type=Path)
    recovery.add_argument("--patch-table", required=True, type=Path)
    recovery.add_argument("--out", required=True, type=Path)
    comparison = commands.add_parser("compare", allow_abbrev=False)
    comparison.add_argument("--baseline", required=True, type=Path)
    comparison.add_argument("--candidate", required=True, type=Path)
    comparison.add_argument("--out", required=True, type=Path)
    args = parser.parse_args(argv)
    report = {"format": 1, "status": "refused", "pins": PINS, "candidate_pins": CANDIDATE_SHA256}
    fresh_recovery = args.command == "recover" and not args.out.exists()
    try:
        if args.command == "recover":
            report.update(archive=str(args.archive), patch_table=str(args.patch_table), round_trip=False)
            recover(args.archive, args.patch_table, args.out, report)
        else:
            if args.out.exists():
                raise Refused(f"{args.out}: report already exists, preserving its evidence")
            report.update(baseline=str(args.baseline), candidate=str(args.candidate))
            compare(args.baseline, args.candidate, report)
            with args.out.open("xb") as stream:
                stream.write(encode(report))
    except (Refused, OSError, tarfile.TarError, RecursionError) as error:
        report.update(status="refused", reason=str(error))
        report.pop("equal_except_budget", None)
        if args.command == "recover":
            report["round_trip"] = False
        destination = args.out / "recovery.json" if fresh_recovery else args.out
        try:
            if fresh_recovery:
                args.out.mkdir(parents=True, exist_ok=True)
            if args.command == "compare" or fresh_recovery:
                with destination.open("xb") as stream:
                    stream.write(encode(report))
        except OSError as reporting:
            print(f"extraction_compare: cannot save refusal report: {reporting}", file=sys.stderr)
        print(f"extraction_compare: refused: {error}", file=sys.stderr)
        return 1
    print(f"extraction_compare: {args.command}: ok: {args.out}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
