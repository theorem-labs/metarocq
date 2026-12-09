"""Probe patch checks over real extracted OCaml; no generated candidate or successful trace fixtures.

Both real extractions are required. With either variable unset, or naming no directory, the module fails; it never
skips.

- BET2428_EXTRACTED_SRC names F's frozen src/ (build bet2428-bench-build-66799c56d6f7-d55f4,
  gs://theorem-build-io/results/BET-2428/bench/build-outputs/66799c56d6f73adcaef876c1328b96e2180c5837/
  extracted-src.tar.gz), each file pinned in F_SHA256. The patch refuses F's old schedule and writes nothing.
- BET2428_CANDIDATE_EXTRACTED_SRC names the real, unpatched candidate src/, each file pinned in CANDIDATE_SHA256
  (two differ from F's). It must be the implementer's actual extraction artifact, not a synthesized scheduler. The
  patch and cleanup checks run the production command lines, probe_patch.py and clean_extraction.sh, over it.

OCaml syntax/type/link checks and raw captures run on H1, never in this pod.
"""

from __future__ import annotations

import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import types
from pathlib import Path
from typing import NamedTuple

import pytest

import extraction_compare

REPO = Path(__file__).resolve().parent.parent
PLUGIN = REPO / "safechecker-plugin"
PATCH = PLUGIN / "probe_patch.py"
ENV = "BET2428_EXTRACTED_SRC"
CANDIDATE_ENV = "BET2428_CANDIDATE_EXTRACTED_SRC"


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
    "pCUICSafeConversionEta.ml": "b00965aee6b5fd0bf494676ecf3af557c58eee1dcd2db42bc470261d66fdd879",
    "pCUICSafeConversionEta.mli": "fdb0a9be0a17c02ca74c00cf2dd84417033e5b128dc5de010c973619aa77eb4e",
    "pCUICSafeReduceEta.mli": "da50402b91a988b56e88582c6a805916e671c625d6d656ad85c5c4abbdd34a08",
}

#: sha256 of the two candidate files whose extraction changed (the remaining files equal F's), from Main's unpatched
#: candidate src/: workbench 45880eb9ea16 request 2, F plus the request source tarball sha256 2f15817d81e2...,
#: outputs gs://theorem-build-io/results/BET-2428/bench/workbench/45880eb9ea16/2/outputs.tar.gz (sha256 053ee6c2...).
CANDIDATE_SHA256: dict[str, str] = {
    **F_SHA256,
    **extraction_compare.CANDIDATE_SHA256,
}


def _extracted_dir(name: str) -> Path:
    value = os.environ.get(name)
    if not value:
        raise RuntimeError(f"{name} is unset or empty: it must name a real extracted src/ directory")
    path = Path(value)
    if not path.is_dir():
        raise RuntimeError(f"{name}={value} is no directory")
    return path


F_SRC = _extracted_dir(ENV)
CANDIDATE_SRC = _extracted_dir(CANDIDATE_ENV)


def _sha256(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def _copy_inputs(dst: Path) -> dict[str, bytes]:
    dst.mkdir(parents=True, exist_ok=True)
    out = {}
    for name in FILES:
        data = (CANDIDATE_SRC / name).read_bytes()
        (dst / name).write_bytes(data)
        out[name] = data
    return out


def _snapshot(directory: Path) -> dict[str, bytes]:
    return {p.name: p.read_bytes() for p in sorted(directory.iterdir()) if p.is_file()}


def _run_patch(directory: Path) -> subprocess.CompletedProcess:
    """``probe_patch.py <directory>``: the production command line."""
    command = [sys.executable, str(PATCH), str(directory)]
    return subprocess.run(command, capture_output=True, text=True, timeout=120, check=False)


def _top_level_definition(text: str, function: str) -> str:
    """The text of the top-level definition of ``function``: from its ``let``/``let rec``/``and`` line in column 0 to
    the next line in column 0 that starts another definition."""
    start = re.search(rf"^(?:let|let rec|and|val) {re.escape(function)}\b", text, re.M)
    assert start, f"no top-level definition of {function}"
    end = re.compile(r"^(?:let|and|val|type|module|exception|open|include)\b", re.M).search(text, start.end())
    return text[start.start() : end.start() if end else len(text)]


# ---------------------------------------------------------------------------------- OCaml brackets, outside literals
#
# The build of cd5d0867 failed on one missing ")" in a rewrite (builds-bet/bet2428-bench-build-cd5d0867a126-lcw62,
# "Syntax error: ')' expected"). These helpers count the brackets of OCaml code as OCaml's lexer sees it: comments
# "(* *)" nested, with string literals, quoted strings and char literals inside them lexed, so that a "*)" in a
# string does not end a comment; string literals with their escapes; quoted strings "{id|...|id}"; char literals
# ('(', '\'', '\123', '\xFF', '\o123'), told apart from a type variable ('a) and from the prime of an identifier (t').

_KINDS = ("()", "[]", "{}")
_OPENS = {kind[0]: kind for kind in _KINDS}
_CLOSES = {kind[1]: kind for kind in _KINDS}
_CHAR_LITERAL = re.compile(r"'(?:[^\\'\n]|\n|\\(?:[\\\"'ntbr ]|[0-9]{3}|x[0-9A-Fa-f]{2}|o[0-3][0-7]{2}))'")
_QUOTED_OPEN = re.compile(r"\{([a-z_]*)\|")
#: A line in column 0 that starts a top-level phrase of the extracted code; each one must be at depth 0.
_TOP_LEVEL = re.compile(r"(?:let|and|val|type|module|exception|open|include)\b|\(\*\*")


class Scan(NamedTuple):
    balance: dict[str, int]  # opened minus closed, for each kind of bracket
    lowest: dict[str, int]  # the lowest running balance of each kind
    starts: dict[int, int]  # offset of each line that starts in code -> the total depth there
    unterminated: str | None  # "comment" or "string" when the text ends inside one


def _scan(text: str) -> Scan:
    n = len(text)
    balance = {kind: 0 for kind in _KINDS}
    lowest = dict(balance)
    starts: dict[int, int] = {}

    def string_end(i: int) -> int | None:  # text[i] is the opening '"'
        i += 1
        while i < n:
            if text[i] == "\\":
                i += 2
            elif text[i] == '"':
                return i + 1
            else:
                i += 1
        return None

    def literal_end(i: int) -> int | None | bool:  # the end of a string, quoted string or char literal at i; False: none
        if text[i] == '"':
            return string_end(i)
        quoted = _QUOTED_OPEN.match(text, i)
        if quoted:
            close = text.find("|" + quoted.group(1) + "}", quoted.end())
            return None if close < 0 else close + len(quoted.group(1)) + 2
        if text[i] == "'" and not (i > 0 and (text[i - 1].isalnum() or text[i - 1] in "_'")):
            char = _CHAR_LITERAL.match(text, i)
            if char:
                return char.end()
        return False

    def comment_end(i: int) -> int | None:  # text[i:i+2] is "(*"
        depth = 0
        while i < n:
            if text.startswith("(*", i):
                depth, i = depth + 1, i + 2
            elif text.startswith("*)", i):
                depth, i = depth - 1, i + 2
                if depth == 0:
                    return i
            else:
                end = literal_end(i)
                if end is None:
                    return None
                i = i + 1 if end is False else end
        return None

    i = 0
    while i < n:
        if i == 0 or text[i - 1] == "\n":
            starts[i] = sum(balance.values())
        if text.startswith("(*", i):
            end = comment_end(i)
            if end is None:
                return Scan(balance, lowest, starts, "comment")
            i = end
            continue
        end = literal_end(i)
        if end is None:
            return Scan(balance, lowest, starts, "string")
        if end is not False:
            i = end
            continue
        c = text[i]
        if c in _OPENS:
            balance[_OPENS[c]] += 1
        elif c in _CLOSES:
            kind = _CLOSES[c]
            balance[kind] -= 1
            lowest[kind] = min(lowest[kind], balance[kind])
        i += 1
    return Scan(balance, lowest, starts, None)


def _rewrite_bracket_errors(before: str, after: str) -> list[str]:
    """A rewrite's result must open and close the same brackets as its text, and reach no further out."""
    old, new = _scan(before), _scan(after)
    errors = [f"{name} ends inside a {scan.unterminated}" for name, scan in (("text", old), ("result", new))
              if scan.unterminated]
    if new.balance != old.balance:
        errors.append(f"bracket balance {new.balance} in the result, {old.balance} in the text")
    if new.lowest != old.lowest:
        errors.append(f"lowest bracket depth {new.lowest} in the result, {old.lowest} in the text")
    return errors


def _file_bracket_errors(text: str) -> list[str]:
    """A whole extracted file: every bracket closed, none closed before it opens, and every top-level phrase (a line
    in column 0 that starts with ``let``, ``and``, ``type``, ``(**``, ...) at depth 0."""
    scan = _scan(text)
    errors = [f"ends inside a {scan.unterminated}"] if scan.unterminated else []
    if any(scan.balance.values()) or any(scan.lowest.values()):
        errors.append(f"bracket balance {scan.balance}, lowest {scan.lowest}")
    for offset, depth in scan.starts.items():
        if depth and _TOP_LEVEL.match(text, offset):
            line = text.count("\n", 0, offset) + 1
            errors.append(f"line {line} starts a top-level phrase at bracket depth {depth}: "
                          f"{text[offset:text.find(chr(10), offset)]!r}")
    return errors





def test_the_inputs_are_fs_extraction():
    assert sorted(F_SHA256) == FILES
    assert {name: _sha256((F_SRC / name).read_bytes()) for name in F_SHA256} == F_SHA256


def test_the_schedule_rewrites_need_the_pinned_candidate_extraction(tmp_path):
    """The candidate's files are the pinned real extraction; F's frozen files, without the new entry points, refuse
    the whole patch before anything is written."""
    assert {name: _sha256((CANDIDATE_SRC / name).read_bytes()) for name in CANDIDATE_SHA256} == CANDIDATE_SHA256
    with pytest.raises(pp.Refused) as refusal:
        pp.plan(F_SRC)
    assert str(refusal.value) == (
        "pCUICCallByNeedEta.ml: rewrite 'budgeted machine answer, reason and steps' in cbn_run_budget: the text to "
        "rewrite is found 0 times and its result 0 times (an extraction has 1 and 0; a patched file has the result "
        "once and the text only inside it)"
    )


def test_the_patch_applies_to_the_real_candidate(tmp_path):
    _copy_inputs(tmp_path)
    result = _run_patch(tmp_path)
    assert (result.returncode, result.stderr) == (0, "")
    assert result.stdout.splitlines() == [f"probe_patch: {rw.file}: {rw.name}: made" for rw in REWRITES]
    assert sorted(_snapshot(tmp_path)) == FILES


@pytest.mark.parametrize(
    ("text", "balance", "lowest", "unterminated"),
    [
        (r"( [ { } ] ) [| x |]", (0, 0, 0), (0, 0, 0), None),
        (r"let c = '(' in c", (0, 0, 0), (0, 0, 0), None),
        (r"let q = '\'' and o = '\040' and h = '\x28' and p = '\o050' in ()", (0, 0, 0), (0, 0, 0), None),
        (r'let s = "((\"" in ()', (0, 0, 0), (0, 0, 0), None),
        (r"(* (* *) ) *) ()", (0, 0, 0), (0, 0, 0), None),
        (r'(* "*)" *) ()', (0, 0, 0), (0, 0, 0), None),
        (r"(* '\"' ( *) ()", (0, 0, 0), (0, 0, 0), None),
        (r"let x' = (x') in f (t', u')", (0, 0, 0), (0, 0, 0), None),
        (r"type ('a, 'b) t = ('a * 'b)", (0, 0, 0), (0, 0, 0), None),
        (r"let s = {|(|} and t = {id|)|id} in ()", (0, 0, 0), (0, 0, 0), None),
        (r"( [ {", (1, 1, 1), (0, 0, 0), None),
        (r") (", (0, 0, 0), (-1, 0, 0), None),
        (r"(* (", (0, 0, 0), (0, 0, 0), "comment"),
        (r'"(', (0, 0, 0), (0, 0, 0), "string"),
    ],
)
def test_the_scanner_counts_brackets_of_code_only(text, balance, lowest, unterminated):
    scan = _scan(text)
    assert (scan.balance, scan.lowest, scan.unterminated) == (
        dict(zip(_KINDS, balance)),
        dict(zip(_KINDS, lowest)),
        unterminated,
    )


@pytest.mark.parametrize("rw", REWRITES, ids=lambda rw: f"{rw.file}:{rw.name}")
def test_each_rewrite_keeps_the_bracket_balance(rw):
    """Each result opens and closes the brackets its text opens and closes, per kind, and closes none further out."""
    assert _rewrite_bracket_errors(rw.before, rw.after) == []


def test_the_patched_files_keep_every_top_level_phrase_at_depth_zero(tmp_path):
    """Over the candidate's real files, as the build patches them: every bracket closed, and each top-level phrase
    (``let``, ``and``, ``val``, ``type``, ``(** val``, ...) at depth 0."""
    originals = _copy_inputs(tmp_path)
    assert _run_patch(tmp_path).returncode == 0
    for name in FILES:
        original, patched = originals[name].decode(), (tmp_path / name).read_text()
        assert _file_bracket_errors(original) == [], name
        assert _file_bracket_errors(patched) == [], name


def _without_last_close_paren(text: str) -> str:
    i = text.rindex(")")
    return text[:i] + text[i + 1 :]


@pytest.mark.parametrize("rw", [rw for rw in REWRITES if ")" in rw.after], ids=lambda rw: f"{rw.file}:{rw.name}")
def test_a_rewrite_that_drops_a_paren_is_found(tmp_path, rw):
    """The mutant of each rewrite with its last ")" dropped: the rewrite check and the whole-file check both refuse it."""
    mutant = rw._replace(after=_without_last_close_paren(rw.after))
    errors = _rewrite_bracket_errors(mutant.before, mutant.after)
    assert errors and errors[0].startswith("bracket balance ")
    _copy_inputs(tmp_path)
    pp.apply(tmp_path, (mutant,))
    assert _file_bracket_errors((tmp_path / rw.file).read_text()) != []


def test_the_rewrite_of_cd5d0867_is_refused(tmp_path):
    """The declarations rewrite as cd5d0867 had it, one ")" short before its ``in`` (the build's syntax error)."""
    rw = next(rw for rw in REWRITES if rw.function == "check_wf_decls")
    broken = rw._replace(after=rw.after.replace("(snd d0)))))) in", "(snd d0))))) in"))
    zero = dict(zip(_KINDS, (0, 0, 0)))
    assert _rewrite_bracket_errors(broken.before, broken.after) == [
        f"bracket balance {dict(zip(_KINDS, (1, 0, 0)))} in the result, {zero} in the text"
    ]
    _copy_inputs(tmp_path)
    pp.apply(tmp_path, (broken,))
    text = (tmp_path / rw.file).read_text()
    line = text[: text.index("(** val check_wf_env :")].count("\n") + 1
    errors = _file_bracket_errors(text)
    assert errors[0] == f"bracket balance {dict(zip(_KINDS, (1, 0, 0)))}, lowest {zero}"
    assert errors[1] == f"line {line} starts a top-level phrase at bracket depth 1: '(** val check_wf_env :'"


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
    text = originals[rw.file].decode()
    function = _top_level_definition(text, rw.function)
    assert function.count(rw.before) == 1
    broken = text.replace(function, function.replace(rw.before, "")).encode()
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
    """The ``cbn_why`` constructors that each machine rewrite lists: an extraction with another list refuses, in the
    rewrite alone and in the whole patch (whose first requiring rewrite of that file names it)."""
    originals = _copy_inputs(tmp_path)
    assert originals[rw.file].decode().count(rw.requires) == 1
    changed = originals[rw.file].decode().replace(rw.requires, rw.requires.replace("| CbnWRoots\n", "| CbnWRoots\n| CbnWOther\n"))
    (tmp_path / rw.file).write_text(changed)
    before = _snapshot(tmp_path)
    reason = "the text it relies on is found 0 times (expected 1): 'type cbn_why ='"
    with pytest.raises(pp.Refused) as refusal:
        pp.plan(tmp_path, (rw,))
    assert str(refusal.value) == f"{rw.file}: rewrite {rw.name!r} in {rw.function}: {reason}"
    first = next(r for r in REWRITES if r.file == rw.file and r.requires)
    result = _run_patch(tmp_path)
    assert result.returncode == 1
    assert result.stderr == f"probe_patch: refused: {rw.file}: rewrite {first.name!r} in {first.function}: {reason}\n"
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


def _plugin_tree(tmp_path: Path, src: Path) -> Path:
    """A copy of the plugin directory as the extraction ``src`` leaves it: ``clean_extraction.sh``, ``probe_patch.py``
    and ``src/`` with the extracted files under their capitalized names, beside ``template-rocq/_PluginProject.in``."""
    plugin = tmp_path / "safechecker-plugin"
    (plugin / "src").mkdir(parents=True)
    (tmp_path / "template-rocq").mkdir()
    shutil.copy2(REPO / "template-rocq" / "_PluginProject.in", tmp_path / "template-rocq" / "_PluginProject.in")
    shutil.copy2(PLUGIN / "clean_extraction.sh", plugin / "clean_extraction.sh")
    shutil.copy2(PATCH, plugin / "probe_patch.py")
    for name in FILES:
        extracted = name[0].upper() + name[1:]
        shutil.copy2(src / name, plugin / "src" / extracted)
    return plugin


def _clean_extraction(plugin: Path) -> subprocess.CompletedProcess:
    """``clean_extraction.sh`` as the plugin's Makefile runs it, with ``python3`` from ``PATH``."""
    return subprocess.run(
        ["bash", "clean_extraction.sh"], cwd=plugin, capture_output=True, text=True, timeout=120, check=False
    )


def test_clean_extraction_refuses_the_old_schedule_and_writes_nothing(tmp_path):
    plugin = _plugin_tree(tmp_path, F_SRC)
    result = _clean_extraction(plugin)
    assert result.returncode == 1
    assert result.stderr == (
        "probe_patch: refused: pCUICCallByNeedEta.ml: rewrite 'budgeted machine answer, reason and steps' in cbn_run_budget: "
        "the text to rewrite is found 0 times and its result 0 times (an extraction has 1 and 0; "
        "a patched file has the result once and the text only inside it)\n"
    )
    assert {name: (plugin / "src" / name).read_bytes() for name in F_SHA256} == {
        name: (F_SRC / name).read_bytes() for name in F_SHA256
    }


def test_clean_extraction_patches_the_real_candidate(tmp_path):
    plugin = _plugin_tree(tmp_path, CANDIDATE_SRC)
    result = _clean_extraction(plugin)
    assert result.returncode == 0, result.stdout + result.stderr
    assert all(state == "already made" for _, _, _, states in pp.plan(plugin / "src") for state in states)
    assert [line for line in result.stdout.splitlines() if line.startswith("probe_patch: ")] == [
        f"probe_patch: {rw.file}: {rw.name}: made" for rw in REWRITES
    ]


def test_clean_extraction_fails_when_a_text_is_missing(tmp_path):
    plugin = _plugin_tree(tmp_path, CANDIDATE_SRC)
    rw = REWRITES[0]
    extracted = plugin / "src" / (rw.file[0].upper() + rw.file[1:])
    extracted.write_bytes(extracted.read_bytes().replace(rw.before.encode(), b""))
    before = {
        name: (plugin / "src" / (name[0].upper() + name[1:])).read_bytes()
        for name in FILES
    }
    result = _clean_extraction(plugin)
    assert result.returncode == 1
    assert f"probe_patch: refused: {rw.file}: rewrite {rw.name!r}" in result.stderr
    assert _snapshot(plugin / "src") == before


@pytest.mark.parametrize("case", ["missing-function", "outside-function"])
def test_a_unique_anchor_in_the_wrong_function_is_refused(tmp_path, case):
    rw = next(rw for rw in REWRITES if rw.name == "stuck machine: an axiom in the memo")
    originals = _copy_inputs(tmp_path)
    text = originals[rw.file].decode()
    if case == "missing-function":
        assert text.count("let cbn_delta ") == 1
        text = text.replace("let cbn_delta ", "let bet2428_other_delta ")
        reason = "pCUICCallByNeedEta.ml: cbn_delta: found 0 top-level definitions (expected 1)"
    else:
        assert text.count(rw.before) == 1
        text = text.replace(rw.before, "") + "\n(*\n" + rw.before + "*)\n"
        reason = f"pCUICCallByNeedEta.ml: rewrite {rw.name!r}: anchor is outside cbn_delta"
    (tmp_path / rw.file).write_text(text)
    before = _snapshot(tmp_path)
    result = _run_patch(tmp_path)
    assert (result.returncode, result.stdout, result.stderr) == (1, "", f"probe_patch: refused: {reason}\n")
    assert _snapshot(tmp_path) == before


# P1A: real native format-5 captures, written BEFORE the format-5 hooks.
# These tests intentionally fail without the exact H1 build's retained capture directory.
# They scan actual writer output; probe_read's format-5 implementation belongs to P1B.
def _format5_capture() -> Path:
    value = os.environ.get("BET2428_FORMAT5_CAPTURE")
    if not value or not Path(value).is_dir():
        pytest.fail(
            "Missing real format-5 native captures. In the P1 H1 build Job after installation run: "
            "BET2428_PROBE=1 BET2428_PROBE_ALL=1 make -C bench/schedule_probe capture "
            "CAPTURE_DIR=/scratch/out/schedule-probe ; retain that exact build's stdout, stderr, exits, "
            "commands.txt, source-sha256.txt and raw-sha256.txt, then set "
            "BET2428_FORMAT5_CAPTURE to its downloaded schedule-probe directory. Do not synthesize captures."
        )
    return Path(value)


def _native_events(folder: Path, stem: str) -> list[dict]:
    text = (folder / f"{stem}.stderr").read_text()
    assert text.endswith("\n"), stem
    events = [json.loads(line.removeprefix("BET2428-PROBE "))
              for line in text.splitlines() if line.startswith("BET2428-PROBE ")]
    assert events and events[0]["ev"] == "probe" and events[0]["format"] == 5, stem
    assert [e["seq"] for e in events] == list(range(len(events))), stem
    assert not any(e["observer_fault"] for e in events), stem
    return events


def _attempt_measurements(attempt: dict):
    """Solver attempts carry wall, CPU and GC deltas; the syntactic attempt carries wall only."""
    assert isinstance(attempt["seconds"], (int, float)) and attempt["seconds"] >= 0, attempt
    sampled = ("cpu_s", "minor_words", "major_words")
    if attempt["stage"] == "syntactic":
        assert [attempt[field] for field in sampled] == [None, None, None], attempt
    else:
        for field in sampled:
            assert isinstance(attempt[field], (int, float)) and attempt[field] >= 0, (field, attempt)


@pytest.mark.parametrize("side", ("Conv", "Cumul"))
def test_format5_native_f1_f4(side):
    folder = _format5_capture()
    for row, answer in (("F1", "accepted"), ("F2", "error"), ("F3", "cut"), ("F4", "cut")):
        stem = f"{row}-{side}"
        assert (folder / f"{stem}.exit").read_text() == "0\n"
        assert (folder / f"{stem}.stdout").read_text() == f"{row} {side} Checked\n"
        events = _native_events(folder, stem)
        header = events[0]
        assert header["capture"] is True
        assert "production_short_steps" not in header
        assert header["shadow_threshold_s"] == 0
        (conversion,) = [e for e in events if e["ev"] == "convert"]
        assert conversion["idx"] == 0 and type(conversion["key"]) is int
        assert conversion["result"] == "ok" and conversion["fuel"] is False
        assert conversion["attempts"][1]["answer"] == ("CbnFail" if row == "F4" else "CbnYes")
        for attempt in conversion["attempts"]:
            _attempt_measurements(attempt)
        if row == "F4":
            assert header["short_steps"] == 0 and header["oracle_cut_s"] == 0
            assert conversion["stage"] == "full-machine" and conversion["shadow"] is None
            assert conversion["attempts"][1]["why"] == "CbnWSteps"
            oracle = conversion["attempts"][2]
            assert conversion["attempts"][3]["answer"] == "CbnYes"
        else:
            # No override: the evaluated budget is the extracted production cbn_short_steps.
            assert header["short_steps"] is None
            assert conversion["attempts"][1]["budget"] == 2_000_000_000
            assert conversion["stage"] == "short-machine" and len(conversion["attempts"]) == 2
            oracle = conversion["shadow"]
            _attempt_measurements(oracle)
        assert oracle["answer"] == answer
        assert oracle["cut"] is (row in ("F3", "F4"))
        assert oracle["timer_checks"] >= 1
        for field in ("conversion_depth", "reduction_depth", "conversion_units", "reduction_units"):
            assert type(oracle[field]) is int and oracle[field] >= 0
        if oracle["cut"]:
            assert oracle["conversion_units"] == oracle["reduction_units"] == 0
            assert oracle["conversion_depth"] == oracle["reduction_depth"] == 0
        if row == "F1":
            assert oracle["conversion_depth"] > 0 and oracle["conversion_units"] > 0
        (decl,) = [e for e in events if e["ev"] == "decl-end"]
        assert decl["conv"]["machine"]["runs"] == (2 if row == "F4" else 1)
        assert decl["conv"]["decided"][conversion["stage"]]["n"] == 1
        # A shadow does not become a deciding oracle or change the normal stage totals.
        if row != "F4":
            assert decl["conv"]["decided"]["oracle"]["n"] == 0
            assert decl["conv"]["stage_s"]["oracle"] == 0


@pytest.mark.parametrize("side", ("Conv", "Cumul"))
def test_format5_native_f5(side):
    folder = _format5_capture()
    stem = f"F5-{side}"
    assert (folder / f"{stem}.exit").read_text() == "0\n"
    assert (folder / f"{stem}.stdout").read_text() == f"F5 {side} Checked\n"
    events = _native_events(folder, stem)
    samples = {e["sample"]: e["oracle"] for e in events if e["ev"] == "fuel"}
    for dimension in ("conversion", "reduction"):
        other = "reduction" if dimension == "conversion" else "conversion"
        for n in (7, 8, 9, 4095, 4096, 4097):
            sample = samples[f"{dimension}-{n}"]
            assert sample["answer"] == "accepted" and sample["cut"] is False
            assert sample[f"{dimension}_depth"] == sample[f"{dimension}_units"] == n
            assert sample[f"{other}_depth"] == sample[f"{other}_units"] == 0
            assert sample["timer_checks"] == 1 + n // 4096
            _attempt_measurements(sample)
    # Sibling requests share remaining depth, not a global decrementing work budget.
    assert samples["siblings"]["conversion_depth"] == 2
    assert samples["siblings"]["conversion_units"] == 3
    assert samples["nested-reducer"]["conversion_depth"] == 8
    assert samples["nested-reducer"]["reduction_depth"] == 9
    assert samples["after-exception"]["conversion_units"] == 7
    assert samples["after-critical"]["conversion_units"] == 7
    cut = samples["caught-cut"]
    assert cut["answer"] == "cut" and cut["cut"] is True
    assert cut["conversion_units"] == 4096 and cut["timer_checks"] == 2
    assert cut["conversion_depth"] == 4095


@pytest.mark.parametrize("side", ("Conv", "Cumul"))
def test_format5_native_f6(side):
    folder = _format5_capture()
    for row in ("F1", "F2", "F3", "F4"):
        stem = f"{row}-{side}"
        assert (folder / f"{stem}.off.exit").read_bytes() == (folder / f"{stem}.exit").read_bytes() == b"0\n"
        assert (folder / f"{stem}.off.stdout").read_bytes() == (folder / f"{stem}.stdout").read_bytes()
        assert (folder / f"{stem}.off.stderr").read_bytes() == b""


@pytest.mark.parametrize("side", ("Conv", "Cumul"))
def test_format5_native_f7(side):
    folder = _format5_capture()
    for setting in ("unset", "empty", "zero", "positive", "negative", "nan", "infinite", "malformed"):
        stem = f"F7-{setting}-{side}"
        valid = setting in ("unset", "zero", "positive")
        status = int((folder / f"{stem}.exit").read_text())
        stdout = (folder / f"{stem}.stdout").read_text()
        if valid:
            assert status == 0 and stdout == f"F7 {side} Checked\n"
            events = _native_events(folder, stem)
            assert events[0]["oracle_cut_s"] == {"unset": 1800, "zero": 0, "positive": 2.5}[setting]
            assert any(e["ev"] == "convert" for e in events)
        else:
            assert status != 0 and stdout == ""
            stderr = (folder / f"{stem}.stderr").read_text()
            assert "BET2428_ORACLE_CUT" in stderr
            assert not any(line.startswith("BET2428-PROBE ") for line in stderr.splitlines())


@pytest.mark.parametrize("side", ("Conv", "Cumul"))
def test_format5_native_limit_precision(side):
    folder = _format5_capture()
    for setting, limit in (("small", 0.0000001), ("precise", 2.1234567890123457)):
        for mode in ("verdict", "shadow", "plain"):
            stem = f"precision-{setting}-{mode}-{side}"
            assert (folder / f"{stem}.exit").read_text() == "0\n"
            assert (folder / f"{stem}.stdout").read_text() == f"F7 {side} Checked\n"
            events = _native_events(folder, stem)
            header = events[0]
            assert header["capture"] is (mode != "plain")
            assert header["oracle_cut_s"] == limit
            assert header["shadow_threshold_s"] == (limit if mode == "verdict" else 0 if mode == "shadow" else 1)
            assert header["shadow_cut_s"] == (None if mode == "plain" else limit)
            call = next(e for e in events if e["ev"] == "convert")
            if mode != "plain":
                oracle = call["attempts"][2] if mode == "verdict" else call["shadow"]
                assert oracle["limit_s"] == limit
                assert oracle["stage"] == ("oracle" if mode == "verdict" else "shadow-oracle")
                machine = call["attempts"][1]
                if mode == "verdict":
                    assert machine["answer"] == "CbnFail" and machine["why"] == "CbnWSteps"
                    assert machine["budget"] == machine["steps"] == 0
                    assert call["shadow"] is None
                else:
                    assert machine["answer"] == "CbnYes" and machine["budget"] == 2_000_000_000
                    assert call["stage"] == "short-machine"
                if setting == "precise":
                    assert oracle["conversion_units"] > 0
    stem = f"precision-zero-plain-{side}"
    assert int((folder / f"{stem}.exit").read_text()) != 0
    assert (folder / f"{stem}.stdout").read_text() == ""
    stderr = (folder / f"{stem}.stderr").read_text()
    assert "BET2428_ORACLE_CUT" in stderr
    assert not any(line.startswith("BET2428-PROBE ") for line in stderr.splitlines())


def test_format5_native_artifact_inventory():
    folder = _format5_capture()
    listed = set()
    for line in (folder / "raw-sha256.txt").read_text().splitlines():
        digest, name = line.split("  ", 1)
        path = folder / Path(name).name
        assert _sha256(path.read_bytes()) == digest, path
        listed.add(path.name)
    required = {"commands.txt", "source-sha256.txt", "tiny.v", "tiny.stdout", "tiny.stderr", "tiny.exit"}
    for side in ("Conv", "Cumul"):
        for row in ("F1", "F2", "F3", "F4", "F5"):
            required.update(f"{row}-{side}.{part}" for part in ("stdout", "stderr", "exit"))
            if row != "F5":
                required.update(f"{row}-{side}.off.{part}" for part in ("stdout", "stderr", "exit"))
        for setting in ("unset", "empty", "zero", "positive", "negative", "nan", "infinite", "malformed"):
            required.update(f"F7-{setting}-{side}.{part}" for part in ("stdout", "stderr", "exit"))
        for setting in ("small", "precise"):
            for mode in ("verdict", "shadow", "plain"):
                required.update(f"precision-{setting}-{mode}-{side}.{part}" for part in ("stdout", "stderr", "exit"))
        required.update(f"precision-zero-plain-{side}.{part}" for part in ("stdout", "stderr", "exit"))
        required.update(f"identity-{side}.{part}" for part in ("stdout", "stderr", "exit"))
        for row in ("sampling-ok", "sampling-fail"):
            required.update(f"{row}-{side}.{part}" for part in ("stdout", "stderr", "exit"))
    assert required <= listed
    assert (folder / "tiny.exit").read_text() == "0\n"
    commands = (folder / "commands.txt").read_text()
    assert "BET2428_CAPTURE=1" in commands and "BET2428_CAPTURE_SHORT_STEPS=1000000" in commands


@pytest.mark.parametrize("failure", ("stage", "install"))
def test_patch_io_failure_restores_originals(tmp_path, monkeypatch, failure):
    _copy_inputs(tmp_path)
    before = _snapshot(tmp_path)
    calls = 0
    original = pp._stage if failure == "stage" else pp.os.replace

    def fail_second(*args):
        nonlocal calls
        calls += 1
        if calls == 2:
            raise OSError("injected patch I/O failure")
        return original(*args)

    monkeypatch.setattr(pp if failure == "stage" else pp.os,
                        "_stage" if failure == "stage" else "replace", fail_second)
    with pytest.raises(pp.Refused, match="originals restored"):
        pp.apply(tmp_path)
    assert _snapshot(tmp_path) == before


@pytest.mark.parametrize("side", ("Conv", "Cumul"))
def test_format5_native_identity_and_legacy_budget(side):
    folder = _format5_capture()
    stem = f"identity-{side}"
    assert (folder / f"{stem}.exit").read_text() == "0\n"
    expected = [tuple(map(int, line.split())) for line in (folder / f"{stem}.stdout").read_text().splitlines()]
    assert [idx for idx, _ in expected] == list(range(6))
    events = _native_events(folder, stem)
    assert events[0]["all"] is False
    conversions = [e for e in events if e["ev"] == "convert"]
    assert {1, 2, 3, 4} <= {e["idx"] for e in conversions}
    assert [(e["idx"], e["key"]) for e in conversions] == [expected[e["idx"]] for e in conversions]
    assert expected[1][1] == expected[2][1]  # repeated exact inputs
    # Each expected hash is evaluated by the native harness on all four actual inputs.
    for row in ("S1", "S2", "S3", "S4", "S5", "S6-direct", "S6-nested", "S7-direct", "S7-nested"):
        events = _native_events(folder, f"{row}-{side}")
        assert events[0]["short_steps"] == 1_000_000
        for e in events:
            if e["ev"] == "convert":
                for a in e["attempts"]:
                    if a["stage"] == "short-machine":
                        assert a["budget"] == 1_000_000


@pytest.mark.parametrize("side", ("Conv", "Cumul"))
def test_format5_native_open_shadow_gc(side):
    value = os.environ.get("BET2428_FORMAT5_GC_CAPTURE")
    if not value or not Path(value).is_dir():
        pytest.fail(
            "Missing real format-5 GC captures. In the same P1 H1 build Job run: "
            "BET2428_PROBE=1 BET2428_PROBE_ALL=1 make -C bench/schedule_probe capture-gc "
            "GC_CAPTURE_DIR=/scratch/out/schedule-probe-gc ; retain the raw files and set "
            "BET2428_FORMAT5_GC_CAPTURE to that exact build's downloaded schedule-probe-gc directory."
        )
    folder = Path(value)
    for variant, status in (("end", 0), ("cap", 124)):
        stem = f"gc-shadow-{side}.{variant}"
        assert int((folder / f"{stem}.exit").read_text()) == status
        events = _native_events(folder, stem)
        snapshots = [e for e in events if e["ev"] == "gc" and e["shadow"] is not None]
        assert snapshots
        gc = snapshots[-1]
        assert gc["shadow"]["answer"] is None and gc["active_attempt"] is None
        assert gc["idx"] == 0 and type(gc["key"]) is int
        assert gc["attempts"][1]["answer"] == "CbnYes"
        assert gc["decl_conv"]["machine"]["runs"] == 1
        assert any(e["ev"] == "convert" for e in events) is (variant == "end")


@pytest.mark.parametrize("side", ("Conv", "Cumul"))
def test_format5_native_zero_entry_and_cross_dimension_cut(side):
    events = _native_events(_format5_capture(), f"F5-{side}")
    samples = {e["sample"]: e["oracle"] for e in events if e["ev"] == "fuel"}
    entry = samples["entry-cut"]
    assert entry["answer"] == "cut" and entry["timer_checks"] == 1
    assert entry["conversion_units"] == entry["reduction_units"] == 0
    assert entry["conversion_depth"] == entry["reduction_depth"] == 0
    assert samples["nested-reducer"]["reduction_units"] == 16
    assert samples["caught-cut"]["reduction_units"] == 0


def _snapshot_inputs(directory):
    directory.mkdir()
    for name in pp.SNAPSHOT_FILES:
        shutil.copy2(CANDIDATE_SRC / name, directory / name)


def _snapshot_patch(src, snapshot):
    return subprocess.run([sys.executable, str(PATCH), str(src), "--snapshot-clean", str(snapshot)],
                          capture_output=True, text=True, timeout=120, check=False)


def test_snapshot_clean_first_and_repeat(tmp_path):
    src, snapshot = tmp_path / "src", tmp_path / "clean"
    _snapshot_inputs(src)
    clean = _snapshot(src)
    first = _snapshot_patch(src, snapshot)
    assert first.returncode == 0, first.stderr
    assert len(pp.SNAPSHOT_FILES) == 14
    assert {name: (snapshot / name).read_bytes() for name in pp.SNAPSHOT_FILES} == clean
    record = json.loads((snapshot / "inventory.json").read_bytes())
    assert record == {"format": 1, "files": {name: _sha256(clean[name]) for name in pp.SNAPSHOT_FILES}}
    before = _snapshot(snapshot), _snapshot(src)
    times = {str(p): p.stat().st_mtime_ns for folder in (src, snapshot) for p in (folder, *folder.iterdir())}
    second = _snapshot_patch(src, snapshot)
    assert second.returncode == 0, second.stderr
    assert (_snapshot(snapshot), _snapshot(src)) == before
    assert {str(p): p.stat().st_mtime_ns for folder in (src, snapshot) for p in (folder, *folder.iterdir())} == times


@pytest.mark.parametrize("case", ["absent", "conflicting", "partial", "mixed-modules", "missing-interface",
                                  "bad-anchor", "conflicting-clean", "overlap"])
def test_snapshot_clean_refusal_is_atomic(tmp_path, case):
    src, snapshot = tmp_path / "src", tmp_path / "clean"
    _snapshot_inputs(src)
    if case in ("absent", "conflicting", "partial", "mixed-modules"):
        assert _snapshot_patch(src, snapshot).returncode == 0
    if case == "absent":
        shutil.rmtree(snapshot)
    elif case == "conflicting":
        path = snapshot / "pCUICFuelEta.ml"
        path.write_bytes(path.read_bytes() + b"\n(* conflict *)\n")
    elif case == "partial":
        (snapshot / "pCUICFuelEta.mli").unlink()
    elif case == "mixed-modules":
        shutil.copy2(CANDIDATE_SRC / REWRITES[0].file, src / REWRITES[0].file)
    elif case == "missing-interface":
        (src / "pCUICFuelEta.mli").unlink()
    elif case == "bad-anchor":
        rw = REWRITES[0]
        path = src / rw.file
        path.write_bytes(path.read_bytes().replace(rw.before.encode(), b""))
    elif case == "conflicting-clean":
        snapshot.mkdir()
        (snapshot / "evidence").write_bytes(b"first evidence must survive")
    elif case == "overlap":
        snapshot = src
    folders = [src] + ([snapshot] if snapshot.exists() and snapshot != src else [])
    before = {str(folder): _snapshot(folder) for folder in folders}
    times = {str(p): p.stat().st_mtime_ns for folder in folders for p in (folder, *folder.iterdir())}
    result = _snapshot_patch(src, snapshot)
    assert result.returncode == 1 and "refused" in result.stderr
    assert {str(folder): _snapshot(folder) for folder in folders} == before
    assert {str(p): p.stat().st_mtime_ns for folder in folders for p in (folder, *folder.iterdir())} == times
    if case in ("absent", "missing-interface", "bad-anchor"):
        assert not snapshot.exists()


@pytest.mark.parametrize("failure", ["stage", "install", "snapshot-install"])
def test_snapshot_io_failure_restores_originals(tmp_path, monkeypatch, failure):
    src, snapshot = tmp_path / "src", tmp_path / "clean"
    _snapshot_inputs(src)
    before = _snapshot(src)
    original = pp._stage if failure == "stage" else pp.os.replace
    calls = 0

    def fail(*args):
        nonlocal calls
        calls += 1
        if (failure == "snapshot-install" and Path(args[1]) == snapshot) or (
                failure != "snapshot-install" and calls == 2):
            raise OSError("injected snapshot transaction failure")
        return original(*args)

    monkeypatch.setattr(pp if failure == "stage" else pp.os,
                        "_stage" if failure == "stage" else "replace", fail)
    with pytest.raises(pp.Refused, match="originals restored"):
        pp.apply(src, snapshot_clean=snapshot)
    assert _snapshot(src) == before
    assert not snapshot.exists()


def test_cleanup_snapshot_uses_renamed_complete_modules(tmp_path):
    plugin = _plugin_tree(tmp_path, CANDIDATE_SRC)
    for name in set(pp.SNAPSHOT_FILES) - set(FILES):
        shutil.copy2(CANDIDATE_SRC / name, plugin / "src" / (name[0].upper() + name[1:]))
    snapshot = tmp_path / "clean"
    result = subprocess.run(["bash", "clean_extraction.sh"], cwd=plugin,
                            env={**os.environ, "BET2428_CLEAN_SNAPSHOT": str(snapshot)},
                            capture_output=True, text=True, timeout=120, check=False)
    assert result.returncode == 0, result.stdout + result.stderr
    assert {name: (snapshot / name).read_bytes() for name in pp.SNAPSHOT_FILES} == {
        name: (CANDIDATE_SRC / name).read_bytes() for name in pp.SNAPSHOT_FILES}
    # Exercise the "Extraction up-to date" path without rebuilding a plugin.
    (plugin / "theories").mkdir()
    (plugin / "theories" / "Extraction.vo").touch()
    (plugin / "src" / "metarocq_safechecker_plugin.cmxs").touch()
    times = {p.name: p.stat().st_mtime_ns for p in snapshot.iterdir()}
    result = subprocess.run(["bash", "clean_extraction.sh"], cwd=plugin,
                            env={**os.environ, "BET2428_CLEAN_SNAPSHOT": str(snapshot)},
                            capture_output=True, text=True, timeout=120, check=False)
    assert result.returncode == 0 and "Extraction up-to date" in result.stdout, result.stderr
    assert {p.name: p.stat().st_mtime_ns for p in snapshot.iterdir()} == times


@pytest.mark.parametrize("side", ("Conv", "Cumul"))
@pytest.mark.parametrize("row", ("sampling-ok", "sampling-fail"))
def test_format5_native_sampling_failure_propagates_and_cleans(side, row):
    folder = _format5_capture()
    stem = f"{row}-{side}"
    assert (folder / f"{stem}.exit").read_text() == "0\n"
    assert (folder / f"{stem}.stdout").read_text().splitlines() == [
        "begin propagated cleaned", "machine propagated cleaned", "final propagated cleaned"]
    events = [json.loads(line.removeprefix("BET2428-PROBE "))
              for line in (folder / f"{stem}.stderr").read_text().splitlines()
              if line.startswith("BET2428-PROBE ")]
    assert events[0]["ev"] == "probe" and events[0]["format"] == 5
    assert [event["seq"] for event in events] == list(range(len(events)))
    conversions = [event for event in events if event["ev"] == "convert"]
    assert [event["idx"] for event in conversions] == [1, 3, 5]
    assert all(event["observer_fault"] is True for event in conversions)
    assert all(event["result"] == "ok" for event in conversions)
