"""``safechecker-plugin/probe_patch.py`` over F's real extracted OCaml (plan.md v20, T2; ``bench/PROBE.md``).

The inputs are the extracted files that F's plugin is built from: ``extracted-src.tar.gz`` of F's build Job
``builds-bet/bet2428-bench-build-66799c56d6f7-d55f4`` (``gs://theorem-build-io/results/BET-2428/bench/build-outputs/
66799c56d6f73adcaef876c1328b96e2180c5837/extracted-src.tar.gz``), its ``src/`` directory named by
``BET2428_EXTRACTED_SRC``. Each file's sha256 is pinned in ``F_SHA256``, so the tests read F's extraction and no other.
A run without the variable, or with other files, fails this module: it is never skipped.

The patch runs as the build runs it: ``python3 probe_patch.py <src>`` in a subprocess, and ``clean_extraction.sh``
over a copy of the plugin directory with the files as the extraction writes them (capitalized).
"""

from __future__ import annotations

import hashlib
import os
import re
import shutil
import subprocess
import sys
import types
from pathlib import Path

import pytest

REPO = Path(__file__).resolve().parent.parent
PLUGIN = REPO / "safechecker-plugin"
PATCH = PLUGIN / "probe_patch.py"
ENV = "BET2428_EXTRACTED_SRC"


def _load_patch_module():
    """``probe_patch`` run from its file into a module of its own: no entry in ``sys.modules`` and no bytecode file
    (the tests change no global state and write nothing into ``safechecker-plugin/``)."""
    module = types.ModuleType("probe_patch_under_test")
    module.__file__ = str(PATCH)
    exec(compile(PATCH.read_text(), str(PATCH), "exec"), module.__dict__)
    return module


pp = _load_patch_module()
REWRITES = pp.REWRITES
FILES = sorted({rw.file for rw in REWRITES})

#: sha256 of each extracted file of F that the patch reads (from F's extracted-src.tar.gz).
F_SHA256: dict[str, str] = {
    "pCUICCallByNeedEta.ml": "ad82f710599bceee04fbc822d15bcbf4ab78f3be9f2ed8fe76d157786bdfd6b9",
    "pCUICSafeCheckerEta.ml": "c15d33cb3e2607872356c8a7d0e1581d8c85f652cc72d6767a67710a1c096cb0",
    "pCUICSafeReduceEta.ml": "adebe535681b07e00410c96ab80ba7739c4056c59babe00d8a5786148b477394",
    "pCUICTypeCheckerEta.ml": "ee2bbdc498c750d8e61a2e8feb4eb22928efcaeb4c473fa4921a665351712eef",
    "safeTemplateCheckerEta.ml": "c49e57ac4c0fd982554ce292748bc86d802639d6046f5e26a6e79c89c40549ba",
}


def _extracted_dir() -> Path:
    value = os.environ.get(ENV)
    if not value:
        raise RuntimeError(
            f"{ENV} is not set: it names the src/ directory of F's extracted-src.tar.gz (see this module's docstring)"
        )
    path = Path(value)
    if not path.is_dir():
        raise RuntimeError(f"{ENV}={value} is no directory")
    return path


SRC = _extracted_dir()


def _sha256(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def _copy_inputs(dst: Path) -> dict[str, bytes]:
    dst.mkdir(parents=True, exist_ok=True)
    out = {}
    for name in FILES:
        data = (SRC / name).read_bytes()
        (dst / name).write_bytes(data)
        out[name] = data
    return out


def _snapshot(directory: Path) -> dict[str, bytes]:
    return {p.name: p.read_bytes() for p in sorted(directory.iterdir()) if p.is_file()}


def _run_patch(directory: Path) -> subprocess.CompletedProcess:
    return subprocess.run(
        [sys.executable, str(PATCH), str(directory)], capture_output=True, text=True, timeout=120, check=False
    )


def _top_level_definition(text: str, function: str) -> str:
    """The text of the top-level definition of ``function``: from its ``let``/``let rec``/``and`` line in column 0 to
    the next line in column 0 that starts another definition."""
    start = re.search(rf"^(?:let|let rec|and) {re.escape(function)}\b", text, re.M)
    assert start, f"no top-level definition of {function}"
    end = re.compile(r"^(?:let|and|type|module|exception|open|include)\b", re.M).search(text, start.end())
    return text[start.start() : end.start() if end else len(text)]


def test_the_inputs_are_fs_extraction():
    assert sorted(F_SHA256) == FILES
    assert {name: _sha256((SRC / name).read_bytes()) for name in FILES} == F_SHA256


def test_the_rewrites_are_named_once_and_change_their_text():
    assert REWRITES
    assert len({(rw.file, rw.name) for rw in REWRITES}) == len(REWRITES)
    for rw in REWRITES:
        assert rw.before != rw.after
        assert "Bet2428_probe." in rw.after and "Bet2428_probe." not in rw.before


def test_the_patch_makes_each_rewrite_in_its_function(tmp_path):
    originals = _copy_inputs(tmp_path)
    result = _run_patch(tmp_path)
    assert result.returncode == 0, result.stderr
    assert result.stderr == ""
    assert result.stdout.splitlines() == [f"probe_patch: {rw.file}: {rw.name}: made" for rw in REWRITES]
    patched = _snapshot(tmp_path)
    assert sorted(patched) == FILES
    for name in FILES:
        text = patched[name].decode()
        expected = originals[name].decode()
        for rw in [rw for rw in REWRITES if rw.file == name]:
            # Each text is found once in F's file; the patch replaces it, and only it.
            assert expected.count(rw.before) == 1, (name, rw.name)
            expected = expected.replace(rw.before, rw.after)
            assert text.count(rw.after) == 1, (name, rw.name)
            assert text.count(rw.before) == rw.after.count(rw.before), (name, rw.name)
            assert rw.after in _top_level_definition(text, rw.function), (name, rw.name, rw.function)
        assert text == expected, name
        # Every call of the probe in the file comes from a rewrite.
        assert originals[name].decode().count("Bet2428_probe.") == 0
        assert text.count("Bet2428_probe.") == sum(rw.after.count("Bet2428_probe.") for rw in REWRITES if rw.file == name)


def test_every_function_of_the_probe_is_called():
    """Each ``val`` of ``bet2428_probe.mli`` is called by a rewrite or by the glue: no hook is left unused."""
    mli = (PLUGIN / "src" / "bet2428_probe.mli").read_text()
    vals = re.findall(r"^val (\w+)", mli, re.M)
    callers = "".join(rw.after for rw in REWRITES) + (PLUGIN / "src" / "g_metarocq_safechecker.mlg").read_text()
    assert vals
    assert [v for v in vals if not re.search(rf"\bBet2428_probe\.{v}\b", callers)] == []


def test_the_tick_counts_each_allowed_step_in_one_branch(tmp_path):
    """dispatch://BET-2428/comment/02a16ab6-841d-457b-875c-81a1841eb2f0: when the probe is on, each step that
    ``cbn_tick`` allows (its ``Npos`` branch) adds 1 to ``Bet2428_probe.machine_ticks``; the rewrite adds that one
    line, one test and one increment, and nothing else, and F's ``N0`` branch is left as it is."""
    rw = next(rw for rw in REWRITES if rw.function == "cbn_tick")
    before, after = rw.before.splitlines(), rw.after.splitlines()
    hook = "    if Bet2428_probe.on then incr Bet2428_probe.machine_ticks;"
    i = after.index(hook)
    assert after[:i] + after[i + 1 :] == before
    assert after[i - 1] == "  | Npos p ->" and after[i - 2] == "  | N0 -> None"
    _copy_inputs(tmp_path)
    assert _run_patch(tmp_path).returncode == 0
    tick = _top_level_definition((tmp_path / rw.file).read_text(), "cbn_tick")
    assert tick.count("Bet2428_probe.") == 2 and tick.count(hook) == 1


def test_conv_begin_keeps_the_two_terms_of_convert():
    """The heads of a ``gc`` line's running conversion come from the terms ``convert`` was called with."""
    rw = next(rw for rw in REWRITES if rw.function == "convert")
    lines = rw.after.splitlines()
    assert lines[0] == "let convert cf x_type x cO le _UU0393_ t0 u ="
    assert lines[1] == "  Bet2428_probe.conv_begin t0 u;"


def test_a_second_run_reports_already_made_and_writes_nothing(tmp_path):
    _copy_inputs(tmp_path)
    assert _run_patch(tmp_path).returncode == 0
    patched = _snapshot(tmp_path)
    mtimes = {p.name: p.stat().st_mtime_ns for p in tmp_path.iterdir()}
    result = _run_patch(tmp_path)
    assert result.returncode == 0, result.stderr
    assert result.stdout.splitlines() == [f"probe_patch: {rw.file}: {rw.name}: already made" for rw in REWRITES]
    assert _snapshot(tmp_path) == patched
    assert {p.name: p.stat().st_mtime_ns for p in tmp_path.iterdir()} == mtimes


@pytest.mark.parametrize("rw", REWRITES, ids=lambda rw: f"{rw.file}:{rw.name}")
def test_each_missing_text_refuses_and_writes_nothing(tmp_path, rw):
    originals = _copy_inputs(tmp_path)
    broken = originals[rw.file].decode().replace(rw.before, "").encode()
    (tmp_path / rw.file).write_bytes(broken)
    before = _snapshot(tmp_path)
    result = _run_patch(tmp_path)
    assert result.returncode == 1
    assert result.stdout == ""
    assert result.stderr.startswith(f"probe_patch: refused: {rw.file}: rewrite {rw.name!r} in {rw.function}: ")
    assert "found 0 times and its result 0 times" in result.stderr
    assert _snapshot(tmp_path) == before


@pytest.mark.parametrize("rw", REWRITES, ids=lambda rw: f"{rw.file}:{rw.name}")
def test_each_doubled_text_refuses_and_writes_nothing(tmp_path, rw):
    originals = _copy_inputs(tmp_path)
    doubled = originals[rw.file] + b"\n(* " + rw.before.encode() + b" *)\n"
    (tmp_path / rw.file).write_bytes(doubled)
    before = _snapshot(tmp_path)
    result = _run_patch(tmp_path)
    assert result.returncode == 1
    assert result.stderr.startswith(f"probe_patch: refused: {rw.file}: rewrite {rw.name!r} in {rw.function}: ")
    assert "found 2 times" in result.stderr
    assert _snapshot(tmp_path) == before


@pytest.mark.parametrize("name", FILES)
def test_a_missing_file_refuses_and_writes_nothing(tmp_path, name):
    _copy_inputs(tmp_path)
    (tmp_path / name).unlink()
    before = _snapshot(tmp_path)
    result = _run_patch(tmp_path)
    assert result.returncode == 1
    assert result.stderr.startswith(f"probe_patch: refused: {tmp_path / name}: does not read: ")
    assert _snapshot(tmp_path) == before


@pytest.mark.parametrize("rw", [rw for rw in REWRITES if rw.requires], ids=lambda rw: f"{rw.file}:{rw.name}")
def test_a_missing_required_text_refuses_and_writes_nothing(tmp_path, rw):
    """The ``cbn_why`` constructors that the machine rewrite lists: an extraction with another list refuses."""
    originals = _copy_inputs(tmp_path)
    assert originals[rw.file].decode().count(rw.requires) == 1
    changed = originals[rw.file].decode().replace(rw.requires, rw.requires.replace("| CbnWRoots\n", "| CbnWRoots\n| CbnWOther\n"))
    (tmp_path / rw.file).write_text(changed)
    before = _snapshot(tmp_path)
    result = _run_patch(tmp_path)
    assert result.returncode == 1
    assert result.stderr == (
        f"probe_patch: refused: {rw.file}: rewrite {rw.name!r} in {rw.function}: the text it relies on is found 0 "
        f"times (expected 1): 'type cbn_why ='\n"
    )
    assert _snapshot(tmp_path) == before


def test_a_partly_patched_file_refuses(tmp_path):
    name = next(name for name in FILES if sum(rw.file == name for rw in REWRITES) >= 2)
    first = next(rw for rw in REWRITES if rw.file == name)
    originals = _copy_inputs(tmp_path)
    (tmp_path / name).write_bytes(originals[name].decode().replace(first.before, first.after).encode())
    before = _snapshot(tmp_path)
    result = _run_patch(tmp_path)
    assert result.returncode == 1
    assert result.stderr.startswith(f"probe_patch: refused: {name}: partly patched: only [{first.name!r}] are already made")
    assert _snapshot(tmp_path) == before


def _plugin_tree(tmp_path: Path) -> Path:
    """A copy of the plugin directory as the extraction leaves it: ``clean_extraction.sh``, ``probe_patch.py`` and
    ``src/`` with the extracted files under their capitalized names, beside ``template-rocq/_PluginProject.in``."""
    plugin = tmp_path / "safechecker-plugin"
    (plugin / "src").mkdir(parents=True)
    (tmp_path / "template-rocq").mkdir()
    shutil.copy2(REPO / "template-rocq" / "_PluginProject.in", tmp_path / "template-rocq" / "_PluginProject.in")
    shutil.copy2(PLUGIN / "clean_extraction.sh", plugin / "clean_extraction.sh")
    shutil.copy2(PATCH, plugin / "probe_patch.py")
    for name in FILES:
        extracted = name[0].upper() + name[1:]
        shutil.copy2(SRC / name, plugin / "src" / extracted)
    return plugin


def _clean_extraction(plugin: Path) -> subprocess.CompletedProcess:
    """``clean_extraction.sh`` as the plugin's Makefile runs it, with ``python3`` from ``PATH``."""
    return subprocess.run(
        ["bash", "clean_extraction.sh"], cwd=plugin, capture_output=True, text=True, timeout=120, check=False
    )


def test_clean_extraction_writes_the_hooks(tmp_path):
    plugin = _plugin_tree(tmp_path)
    result = _clean_extraction(plugin)
    assert result.returncode == 0, result.stdout + result.stderr
    for rw in REWRITES:
        assert (plugin / "src" / rw.file).read_text().count(rw.after) == 1, (rw.file, rw.name)
    assert [line for line in result.stdout.splitlines() if line.startswith("probe_patch: ")] == [
        f"probe_patch: {rw.file}: {rw.name}: made" for rw in REWRITES
    ]


def test_clean_extraction_fails_when_a_text_is_missing(tmp_path):
    plugin = _plugin_tree(tmp_path)
    rw = REWRITES[0]
    extracted = plugin / "src" / (rw.file[0].upper() + rw.file[1:])
    extracted.write_bytes(extracted.read_bytes().replace(rw.before.encode(), b""))
    result = _clean_extraction(plugin)
    assert result.returncode == 1
    assert f"probe_patch: refused: {rw.file}: rewrite {rw.name!r}" in result.stderr
    assert "Bet2428_probe." not in "".join(p.read_text() for p in (plugin / "src").iterdir())
