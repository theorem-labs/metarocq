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


@pytest.mark.parametrize("case", [
    "equal", "proof-only", "blank-changes", "outside-roots", "uppercase-sha",
    "checker-byte-diff", "budget-byte-diff",
    *[f"byte-diff:{name}" for name in (
        "pCUICSafeReduceEtaBridge.ml", "pCUICSafeReduceEtaBridge.mli",
        "safeTemplateCheckerEtaConv.ml", "safeTemplateCheckerEtaConv.mli",
    )],
    *[f"changed-{mode}:{root}" for root in (
        "safechecker", "safechecker-plugin", "pcuic", "template-pcuic",
        "common", "utils", "template-rocq",
    ) for mode in ("equal", "missing-d", "byte-diff")],
    "changed-missing-c-ml", "changed-missing-c-mli", "changed-missing-d-mli",
    "bad-sha", "short-sha", "nonhex-sha", "missing-c", "missing-d",
    "duplicate-c", "duplicate-unselected-c", "symlink-c", "hardlink-c",
    "traversal-c", "absolute-c", "noncanonical-c", "directory-c", "malformed-c",
    *[f"observer:{name}" for name in (
        "bet2428_probe.ml", "bet2428_probe.mli", "bet2428_observer.ml",
    )],
    "observer-unlisted", "observer-declared", "observer-c",
    "file-symlink-d", "inventory-symlink-d", "folder-symlink-d", "directory-d",
    "hash-mismatch", "malformed-inventory", "wrong-format", "boolean-format",
    "wrong-files-type", "wrong-inventory-type", "invalid-hash",
    "inventory-unlisted", "inventory-missing",
    "extra-stem", "extra-stem-repeat", "extra-stem-missing-c",
    "extra-stem-missing-d", "extra-stem-byte-diff", "extra-stem-invalid",
    "extra-stem-observer", "missing-changed-files", "changed-files-directory",
    "nonutf8-changed-files", "absolute-changed-path", "traversal-changed-path",
    "windows-changed-path", "existing-out", "dangling-out", "stdout", "stdout-refusal",
])
def test_compare_exact_rows(tmp_path, case):
    """Synthetic byte fixtures check P2's comparison, not extraction correctness."""
    import io

    stems = (
        "pCUICCallByNeedEta", "pCUICSafeCheckerEta", "pCUICSafeReduceEta",
        "pCUICSafeReduceEtaBridge", "pCUICTypeCheckerEta", "safeTemplateCheckerEta",
        "safeTemplateCheckerEtaConv", "pCUICSafeConversionEta", "pCUICFuelEta",
    )
    base_files = tuple(sorted(stem + suffix for stem in stems for suffix in (".ml", ".mli")))
    assert len(base_files) == 18
    assert ec.P2_BASE_STEMS == stems
    assert ec.derive_p2_files([], []) == base_files
    c_files = {name: f"(* generated {name} *)\nlet value = 0\n".encode() for name in base_files}
    c_files["pCUICTypeCheckerEta.ml"] = (
        b"let cbn_short_steps =\n  Npos " + positive(1_000_000).encode() + b"\n\nlet value = 0\n"
    )
    d_files = dict(c_files)
    # C archives contain other modules too; only the required inventory is compared.
    c_files.update({"unused.ml": b"let unused = 0\n", "unused.mli": b"val unused : int\n"})
    changed = ["safechecker/theories/PCUICTypeCheckerEta.v"]
    extras = []
    expected_extras = []
    differing = None
    expected_reason = None
    succeeds = case in {
        "equal", "proof-only", "blank-changes", "outside-roots", "uppercase-sha",
        "extra-stem", "extra-stem-repeat", "stdout",
    } or case.startswith("changed-equal:")

    if case.startswith(("changed-equal:", "changed-missing-", "changed-byte-diff:")):
        root = case.split(":", 1)[1] if ":" in case else "pcuic"
        changed.append(f"{root}/theories/subdir/PCUICPortfolioCompute.v")
        expected_extras = ["pCUICPortfolioCompute"]
        for suffix in (".ml", ".mli"):
            name = "pCUICPortfolioCompute" + suffix
            c_files[name] = b"let value = 0\n"
            d_files[name] = c_files[name]
        if case.startswith("changed-missing-d:"):
            for suffix in (".ml", ".mli"):
                del d_files["pCUICPortfolioCompute" + suffix]
            expected_reason = "pCUICPortfolioCompute"
        elif case.startswith("changed-byte-diff:"):
            differing = "pCUICPortfolioCompute.ml"
        elif case in {"changed-missing-c-ml", "changed-missing-c-mli"}:
            del c_files["pCUICPortfolioCompute." + case.rsplit("-", 1)[1]]
            expected_reason = "missing required archive modules"
        elif case == "changed-missing-d-mli":
            del d_files["pCUICPortfolioCompute.mli"]
            expected_reason = "pCUICPortfolioCompute.mli"
    if case.startswith("extra-stem"):
        extras = ["extraModule"]
        expected_extras = ["extraModule"]
        for suffix in (".ml", ".mli"):
            name = "extraModule" + suffix
            if case != "extra-stem-missing-c":
                c_files[name] = b"let value = 0\n"
            if case != "extra-stem-missing-d":
                d_files[name] = b"let value = 0\n"
        if case == "extra-stem-repeat":
            extras *= 2
        elif case == "extra-stem-byte-diff":
            differing = "extraModule.mli"
        elif case == "extra-stem-invalid":
            extras = ["../extraModule"]
            expected_reason = "basename"
        elif case == "extra-stem-observer":
            extras = ["bet2428_probe"]
            expected_reason = "observer"
        elif case == "extra-stem-missing-c":
            expected_reason = "missing required archive modules"
        elif case == "extra-stem-missing-d":
            expected_reason = "missing required clean modules"
    if case == "proof-only":
        changed.append("pcuic/theories/PCUICCallByNeedEtaSoundLevel.v")
    elif case == "blank-changes":
        changed = []
    elif case == "outside-roots":
        changed.append("test-suite/Outside.v")
        c_files.update({"outside.ml": b"let outside = 0\n", "outside.mli": b"val outside : int\n"})
    elif case == "checker-byte-diff":
        differing = "pCUICTypeCheckerEta.ml"
    elif case.startswith("byte-diff:"):
        differing = case.split(":", 1)[1]
    elif case == "budget-byte-diff":
        differing = "pCUICTypeCheckerEta.ml"
    elif case == "missing-c":
        del c_files["pCUICSafeReduceEtaBridge.mli"]
        expected_reason = "pCUICSafeReduceEtaBridge.mli"
    elif case == "missing-d":
        del d_files["safeTemplateCheckerEtaConv.mli"]
        expected_reason = "safeTemplateCheckerEtaConv.mli"
    elif case.startswith("observer:"):
        d_files[case.split(":", 1)[1]] = b"let observed = true\n"
        expected_reason = "observer"
    elif case == "observer-c":
        c_files["bet2428_probe.ml"] = b"let observed = true\n"
        expected_reason = "observer"
    elif case == "absolute-changed-path":
        changed.append("/pcuic/theories/PCUICPortfolioCompute.v")
    elif case == "traversal-changed-path":
        changed.append("pcuic/theories/../PCUICPortfolioCompute.v")
    elif case == "windows-changed-path":
        changed.append(r"pcuic\theories\PCUICPortfolioCompute.v")
    if differing:
        before = d_files[differing]
        d_files[differing] = before.replace(b"Coq_xO", b"Coq_xI", 1) if case == "budget-byte-diff" else (
            before.replace(b"value", b"valuf", 1)
        )
        assert len(before) == len(d_files[differing])
        assert sum(a != b for a, b in zip(before, d_files[differing])) == 1
        expected_reason = differing

    archive = tmp_path / "c.tar.gz"
    with tarfile.open(archive, "w:gz") as target:
        directory = tarfile.TarInfo("src/")
        directory.type = tarfile.DIRTYPE
        target.addfile(directory)
        for name, data in c_files.items():
            member = tarfile.TarInfo(f"src/{name}")
            member.size = len(data)
            target.addfile(member, io.BytesIO(data))
        if case in {"duplicate-c", "duplicate-unselected-c"}:
            name = "pCUICFuelEta.ml" if case == "duplicate-c" else "unused.ml"
            member = tarfile.TarInfo(f"src/{name}")
            member.size = len(c_files[name])
            target.addfile(member, io.BytesIO(c_files[name]))
            expected_reason = "duplicate"
        elif case in {"symlink-c", "hardlink-c", "traversal-c", "absolute-c", "noncanonical-c", "directory-c"}:
            name = {"traversal-c": "src/../escape.ml", "absolute-c": "/src/escape.ml",
                    "noncanonical-c": "./src/escape.ml"}.get(case, "src/linked.ml")
            member = tarfile.TarInfo(name)
            if case in {"symlink-c", "hardlink-c"}:
                member.type = tarfile.SYMTYPE if case == "symlink-c" else tarfile.LNKTYPE
                member.linkname = "pCUICFuelEta.ml"
                expected_reason = "regular archive"
            elif case == "directory-c":
                member.type = tarfile.DIRTYPE
                expected_reason = "regular extracted archive"
            else:
                expected_reason = "unsafe archive"
            target.addfile(member)
    if case == "malformed-c":
        archive.write_bytes(b"not a tar archive\n")
    archive_sha = digest(archive)
    supplied_sha = archive_sha
    if case in {"bad-sha", "stdout-refusal"}:
        supplied_sha = ("0" if archive_sha[0] != "0" else "1") + archive_sha[1:]
        expected_reason = "sha256"
    elif case == "short-sha":
        supplied_sha = archive_sha[:-1]
        expected_reason = "64 hex"
    elif case == "nonhex-sha":
        supplied_sha = "g" * 64
        expected_reason = "64 hex"
    elif case == "uppercase-sha":
        supplied_sha = archive_sha.upper()

    clean = tmp_path / "d-clean"
    clean.mkdir()
    for name, data in d_files.items():
        (clean / name).write_bytes(data)
    record = {"format": 1, "files": {name: hashlib.sha256(data).hexdigest() for name, data in d_files.items()}}
    if case == "hash-mismatch":
        record["files"]["pCUICFuelEta.ml"] = "0" * 64
        expected_reason = "hashes"
    elif case == "wrong-format":
        record["format"] = 2
    elif case == "boolean-format":
        record["format"] = True
    elif case == "wrong-files-type":
        record["files"] = list(d_files)
    elif case == "wrong-inventory-type":
        record = []
    elif case == "invalid-hash":
        record["files"]["pCUICFuelEta.ml"] = "not-a-sha256"
    elif case == "inventory-unlisted":
        del record["files"]["pCUICFuelEta.ml"]
        expected_reason = "inventory mismatch"
    elif case == "inventory-missing":
        record["files"]["absent.ml"] = "0" * 64
        expected_reason = "inventory mismatch"
    elif case == "observer-declared":
        record["files"]["bet2428_probe.ml"] = "0" * 64
        expected_reason = "observer"
    (clean / "inventory.json").write_text(json.dumps(record) + "\n")
    if case == "malformed-inventory":
        (clean / "inventory.json").write_bytes(b"{")
    elif case == "observer-unlisted":
        (clean / "bet2428_probe.ml").write_bytes(b"let observed = true\n")
        expected_reason = "observer"
    elif case in {"file-symlink-d", "inventory-symlink-d"}:
        name = "pCUICFuelEta.ml" if case == "file-symlink-d" else "inventory.json"
        retained = tmp_path / "retained-file"
        (clean / name).rename(retained)
        (clean / name).symlink_to(retained)
        expected_reason = "regular evidence"
    elif case == "folder-symlink-d":
        retained = tmp_path / "retained-clean"
        clean.rename(retained)
        clean.symlink_to(retained, target_is_directory=True)
        expected_reason = "nonsymlink"
    elif case == "directory-d":
        (clean / "pCUICFuelEta.ml").unlink()
        (clean / "pCUICFuelEta.ml").mkdir()
        expected_reason = "regular evidence"
    changed_file = tmp_path / "changed.txt"
    changed_file.write_text("\n" + "\n\n".join(changed) + "\n\n")
    if case == "missing-changed-files":
        changed_file.unlink()
    elif case == "changed-files-directory":
        changed_file.unlink()
        changed_file.mkdir()
    elif case == "nonutf8-changed-files":
        changed_file.write_bytes(b"\xff")
    out = tmp_path / "comparison.json"
    if case == "existing-out":
        out.write_bytes(b"retained evidence\n")
    elif case == "dangling-out":
        out.symlink_to(tmp_path / "absent-output")
    args = ["compare-exact", "--c-archive", archive, "--c-archive-sha256", supplied_sha,
            "--d-clean", clean, "--changed-files", changed_file]
    for stem in extras:
        args.extend(["--extra-stem", stem])
    if case not in {"stdout", "stdout-refusal"}:
        args.extend(["--out", out])
    result = run(*args)
    if case == "existing-out":
        assert result.returncode != 0 and "already exists" in result.stderr
        assert out.read_bytes() == b"retained evidence\n"
        return
    if case == "dangling-out":
        assert result.returncode != 0 and "already exists" in result.stderr
        assert out.is_symlink() and not (tmp_path / "absent-output").exists()
        return
    report = json.loads(result.stdout if case in {"stdout", "stdout-refusal"} else out.read_bytes())
    assert report["format"] == 1
    assert report["status"] == ("ok" if succeeds else "refused"), result.stdout + result.stderr
    if succeeds:
        assert result.returncode == 0, result.stderr
        expected = sorted([*base_files, *(stem + suffix for stem in expected_extras for suffix in (".ml", ".mli"))])
        assert report["exact_equal"] is True
        assert report["inventory"] == expected
        assert report["derived_extra_stems"] == expected_extras
        assert report["c_archive_sha256"] == archive_sha
        assert report["c_sha256"] == {name: hashlib.sha256(c_files[name]).hexdigest() for name in expected}
        assert report["d_sha256"] == report["c_sha256"]
        assert report["changed_paths"] == changed
        assert "equal_except_budget" not in report
    else:
        assert result.returncode != 0 and report["reason"], result.stdout + result.stderr
        assert report.get("exact_equal") is not True
        if expected_reason:
            assert expected_reason in report["reason"], report
