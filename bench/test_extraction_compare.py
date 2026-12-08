"""Command-level checks over retained real extraction inputs. Recovery runs on H1 only."""

import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tarfile
import types

import pytest

import extraction_compare as ec

BENCH = Path(__file__).resolve().parent
COMMAND = BENCH / "extraction_compare.py"


def required(name):
    value = os.environ.get(name)
    assert value, f"{name} must name the exact retained input (bench/PROBE.md, Clean extraction comparison)"
    path = Path(value)
    assert path.exists(), f"{name}={path} is absent"
    return path


def run(*args):
    return subprocess.run([sys.executable, str(COMMAND), *map(str, args)],
                          capture_output=True, text=True, check=False, timeout=180)


def digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def inventory(folder):
    rows = {name: digest(folder / name) for name in ec.FILES}
    (folder / "inventory.json").write_text(json.dumps({"format": 1, "files": rows}) + "\n")


def test_recovery_round_trip(tmp_path):
    archive = required("BET2428_BASE_ARCHIVE")
    patch = required("BET2428_BASE_PATCH")
    candidate = required("BET2428_CANDIDATE_EXTRACTED_SRC")
    before = digest(archive)
    out = tmp_path / "baseline"
    result = run("recover", "--archive", archive, "--patch-table", patch, "--out", out)
    assert result.returncode == 0, result.stdout + result.stderr
    report = json.loads((out / "recovery.json").read_bytes())
    assert report["status"] == "ok" and report["round_trip"] is True
    assert report["pins"] == ec.PINS
    assert sorted(report["original_sha256"]) == list(ec.FILES)
    assert report["recovered_sha256"] == {name: digest(out / name) for name in ec.FILES}
    assert {name: digest(out / name) for name in ec.CANDIDATE_SHA256} == ec.CANDIDATE_SHA256
    assert {name: (out / name).read_bytes() for name in ec.FILES} == {
        name: (candidate / name).read_bytes() for name in ec.FILES}

    # Independently reapply the historical CLI to a copy, then stream the selected archive members.
    reapplied = tmp_path / "reapplied"
    shutil.copytree(out, reapplied)
    done = subprocess.run([sys.executable, str(patch), str(reapplied)],
                          capture_output=True, text=True, check=False, timeout=120)
    assert done.returncode == 0, done.stderr
    originals = {}
    with tarfile.open(archive, "r|gz") as source:
        for member in source:
            if member.name in {f"src/{name}" for name in ec.FILES}:
                originals[Path(member.name).name] = source.extractfile(member).read()
    assert sorted(originals) == list(ec.FILES)
    assert originals == {name: (reapplied / name).read_bytes() for name in ec.FILES}
    assert digest(archive) == before == ec.ARCHIVE_SHA256

    bad_patch = tmp_path / "wrong-patch.py"
    bad_patch.write_bytes(patch.read_bytes() + b"\n# not the pinned blob\n")
    refused = tmp_path / "refused"
    result = run("recover", "--archive", archive, "--patch-table", bad_patch, "--out", refused)
    assert result.returncode != 0 and "sha256" in result.stderr
    assert json.loads((refused / "recovery.json").read_bytes())["status"] == "refused"
    assert not list(refused.glob("*.ml*"))

    # A partly patched archive is never accepted as the pinned historical extraction.
    module = types.ModuleType("historical_test_table")
    exec(compile(patch.read_bytes(), str(patch), "exec"), module.__dict__)
    rw = module.REWRITES[0]
    partial = tmp_path / "partial.tar.gz"
    originals[rw.file] = originals[rw.file].replace(rw.after.encode(), rw.before.encode(), 1)
    with tarfile.open(partial, "w:gz") as target:
        import io
        for name, data in originals.items():
            member = tarfile.TarInfo(f"src/{name}")
            member.size = len(data)
            target.addfile(member, io.BytesIO(data))
    result = run("recover", "--archive", partial, "--patch-table", patch, "--out", tmp_path / "partial")
    assert result.returncode != 0 and "sha256" in result.stderr
    assert not list((tmp_path / "partial").glob("*.ml*"))


def positive(value):
    if value == 1:
        return "Coq_xH"
    return f"({'Coq_xI' if value % 2 else 'Coq_xO'} {positive(value // 2)})"


def budget(folder, value):
    path = folder / "pCUICTypeCheckerEta.ml"
    text = path.read_text()
    # Test-side encoding, independent of the production literal parser.
    text, count = re.subn(r"(?m)^(let cbn_short_steps =\n)[\s\S]*?(?=\n\n)",
                          lambda m: m[1] + f"  Npos {positive(value)}", text)
    assert count == 1
    path.write_text(text)


@pytest.mark.parametrize("case", ["allowed", "checker-change", "wrong-budget", "missing-module",
                                  "partly-patched-baseline", "interface-change", "extra-module",
                                  "malformed-budget", "absent-budget", "baseline-budget"])
def test_clean_comparison_rows(tmp_path, case):
    baseline = tmp_path / "baseline"
    shutil.copytree(required("BET2428_BASE_CLEAN"), baseline)
    candidate = tmp_path / "candidate"
    candidate.mkdir()
    for name in ec.FILES:
        shutil.copy2(baseline / name, candidate / name)
    budget(candidate, 2_000_000_000)
    if case == "checker-change":
        path = candidate / "pCUICSafeCheckerEta.ml"
        path.write_bytes(path.read_bytes() + b"\n(* unexpected checker drift *)\n")
    elif case == "wrong-budget":
        budget(candidate, 2_000_000_001)
    elif case == "missing-module":
        (candidate / "pCUICFuelEta.mli").unlink()
    elif case == "partly-patched-baseline":
        # Mutate a real baseline copy with one actual historical rewrite, not a fabricated module.
        patch = required("BET2428_BASE_PATCH")
        module = types.ModuleType("historical_test_table")
        exec(compile(patch.read_bytes(), str(patch), "exec"), module.__dict__)
        rw = module.REWRITES[0]
        path = baseline / rw.file
        path.write_bytes(path.read_bytes().replace(rw.before.encode(), rw.after.encode(), 1))
        inventory(baseline)  # A refreshed inventory must not conceal a failed recovery binding.
    elif case == "interface-change":
        path = candidate / "pCUICSafeConversionEta.mli"
        path.write_bytes(path.read_bytes() + b"\n(* unexpected interface drift *)\n")
    elif case == "extra-module":
        shutil.copy2(candidate / "pCUICFuelEta.ml", candidate / "unexpected.ml")
    elif case == "malformed-budget":
        path = candidate / "pCUICTypeCheckerEta.ml"
        path.write_text(path.read_text().replace("let cbn_short_steps =", "let cbn_short_steps = unknown +", 1))
    elif case == "absent-budget":
        path = candidate / "pCUICTypeCheckerEta.ml"
        path.write_text(path.read_text().replace("let cbn_short_steps =", "let other_steps =", 1))
    elif case == "baseline-budget":
        budget(baseline, 2_000_000_000)
        inventory(baseline)
    if case != "missing-module":
        inventory(candidate)
    else:
        (candidate / "inventory.json").write_bytes((baseline / "inventory.json").read_bytes())
    report = tmp_path / "comparison.json"
    result = run("compare", "--baseline", baseline, "--candidate", candidate, "--out", report)
    record = json.loads(report.read_bytes())
    assert record["pins"] == ec.PINS
    assert record["status"] == ("ok" if case == "allowed" else "refused")
    if case == "allowed":
        assert result.returncode == 0, result.stderr
        assert record["budget"] == {"baseline": 1_000_000, "candidate": 2_000_000_000}
        assert record["recovery"]["round_trip"] is True
        assert record["equal_except_budget"] is True
    else:
        assert result.returncode != 0 and record["reason"]
        assert record.get("equal_except_budget") is not True


