"""Probe patches over F's and the same-suspension candidate's real extracted OCaml (plan v38, PTOOLS).

The inputs are the extracted files that F's plugin is built from: ``extracted-src.tar.gz`` of F's build Job
``builds-bet/bet2428-bench-build-66799c56d6f7-d55f4`` (``gs://theorem-build-io/results/BET-2428/bench/build-outputs/
66799c56d6f73adcaef876c1328b96e2180c5837/extracted-src.tar.gz``), its ``src/`` directory named by
``BET2428_EXTRACTED_SRC``. Each file's sha256 is pinned in ``F_SHA256``, so the tests read F's extraction and no other.
A run without either extraction variable, or with other files, fails this module: it is never skipped.

The candidate inputs are from build Job ``builds-bet/bet2428-bench-build-010abe00e20a-8vxwl`` (intent
``ef79a3cc86ed``), completed attempt ``14aad9e2f14948a1b3340f6ae1c29d2a``:
``gs://theorem-build-io/results/BET-2428/bench/build-outputs/010abe00e20ac01913321d9f2d02a14d1937e947-test-suite/attempts/14aad9e2f14948a1b3340f6ae1c29d2a/extracted-src.tar.gz``.
The tarball's sha256 is ``1eba9101ae461a1dabe8d404791981d9dc558e903fa58c955ef173b7387bd0d9``.
``BET2428_CANDIDATE_EXTRACTED_SRC`` names its ``src/``; ``CANDIDATE_SHA256`` pins the same six files as F.

PCAND's format-2 patch is read from commit ``5838cecf2cc01b4ba8d502b9669a1aadb79df9c8`` with ``git show``.
Its output over the candidate must match the files patched by ``clean_extraction.sh`` in PCAND's own build:
``gs://theorem-build-io/results/BET-2428/bench/build-outputs/5838cecf2cc01b4ba8d502b9669a1aadb79df9c8/attempts/4eb64ed1bc094c3b8f86356de74aad49/extracted-src.tar.gz``.
That tarball's sha256 is ``759a6b62e97f6fa2c31cdca762f9612fa72631482fb5f17096b61b80826cd157``;
``PCAND_PATCHED_SHA256`` pins its six output files, including the unchanged interface.

The patch runs as the build runs it: ``python3 probe_patch.py <src>`` in a subprocess, and ``clean_extraction.sh``
over a copy of the plugin directory with the files as the extraction writes them (capitalized). The pre-force census
rewrites (the observer next to ``cbn_slot_same``, its call in ``cbn_conv_slot`` and its signature in the ``.mli``) go
through the same checks as every other rewrite, and through the refusals of a tree patched in some files only and of
an observer anchor that is not in its place.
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
from typing import NamedTuple

import pytest

REPO = Path(__file__).resolve().parent.parent
PLUGIN = REPO / "safechecker-plugin"
PATCH = PLUGIN / "probe_patch.py"
ENV = "BET2428_EXTRACTED_SRC"
CANDIDATE_ENV = "BET2428_CANDIDATE_EXTRACTED_SRC"
PCAND = "5838cecf2cc01b4ba8d502b9669a1aadb79df9c8"


def _load_patch_module(path=PATCH, source=None):
    """Run a patch into its own module: no entry in ``sys.modules`` and no bytecode file
    (the tests change no global state and write nothing into ``safechecker-plugin/``)."""
    module = types.ModuleType("probe_patch_under_test")
    module.__file__ = str(path)
    exec(compile(path.read_text() if source is None else source, str(path), "exec"), module.__dict__)
    return module


pp = _load_patch_module()
REWRITES = pp.REWRITES
FILES = sorted({rw.file for rw in REWRITES})
FORMAT2_SOURCE = subprocess.run(
    ["git", "show", f"{PCAND}:safechecker-plugin/probe_patch.py"],
    cwd=REPO, capture_output=True, text=True, timeout=30, check=True,
).stdout
format2 = _load_patch_module(Path(f"{PCAND}:safechecker-plugin/probe_patch.py"), FORMAT2_SOURCE)
FORMAT2_REWRITES = format2.REWRITES

#: sha256 of each extracted file of F that the patch reads (from F's extracted-src.tar.gz).
F_SHA256: dict[str, str] = {
    "pCUICCallByNeedEta.ml": "ad82f710599bceee04fbc822d15bcbf4ab78f3be9f2ed8fe76d157786bdfd6b9",
    "pCUICCallByNeedEta.mli": "cdc9ffc218576b12050f8eb5917877a9d2483bcf777de7d50cfc8c523d83f408",
    "pCUICSafeCheckerEta.ml": "c15d33cb3e2607872356c8a7d0e1581d8c85f652cc72d6767a67710a1c096cb0",
    "pCUICSafeReduceEta.ml": "adebe535681b07e00410c96ab80ba7739c4056c59babe00d8a5786148b477394",
    "pCUICTypeCheckerEta.ml": "ee2bbdc498c750d8e61a2e8feb4eb22928efcaeb4c473fa4921a665351712eef",
    "safeTemplateCheckerEta.ml": "c49e57ac4c0fd982554ce292748bc86d802639d6046f5e26a6e79c89c40549ba",
}
#: The candidate build's unprobed files, from the object and attempt in the docstring.
CANDIDATE_SHA256: dict[str, str] = {
    "pCUICCallByNeedEta.ml": "294cad3552215347789a086ecdbd8422e6f4d45ef53080c37a7ae146f23b25fe",
    "pCUICCallByNeedEta.mli": "605533a72a348afe83c857967fe3984abb2e197af4c0f5e3add2db1d57537132",
    "pCUICSafeCheckerEta.ml": "c15d33cb3e2607872356c8a7d0e1581d8c85f652cc72d6767a67710a1c096cb0",
    "pCUICSafeReduceEta.ml": "adebe535681b07e00410c96ab80ba7739c4056c59babe00d8a5786148b477394",
    "pCUICTypeCheckerEta.ml": "ee2bbdc498c750d8e61a2e8feb4eb22928efcaeb4c473fa4921a665351712eef",
    "safeTemplateCheckerEta.ml": "c49e57ac4c0fd982554ce292748bc86d802639d6046f5e26a6e79c89c40549ba",
}
#: PCAND's real build output after its format-2 patch, not expectations made by the patch under test.
PCAND_PATCHED_SHA256: dict[str, str] = {
    "pCUICCallByNeedEta.ml": "1a3af9642c0e931ed9a2d122b5137fa3ceff18dba5c47af8f951ff88fb3af5fc",
    "pCUICCallByNeedEta.mli": "605533a72a348afe83c857967fe3984abb2e197af4c0f5e3add2db1d57537132",
    "pCUICSafeCheckerEta.ml": "a20ecadc3ecffc11f939c379429b6ab044ccc5fb6acc5e20e06332fa1c1b2b73",
    "pCUICSafeReduceEta.ml": "fad81eb02d5255b110aeec4746c670412f99926fcc77328d70da5b67e1eaaa84",
    "pCUICTypeCheckerEta.ml": "9215876deb04a4c854867955211e70a301564e80ff9239bc44b7cb4c42800c3b",
    "safeTemplateCheckerEta.ml": "a52682a6b8d544ecdf7f64ee4ac03a8da49b96a63989215229a7505ac69cc72c",
}
#: The rewrites of the pre-force census (plan v31, G1 census).
CENSUS = [rw for rw in REWRITES if rw.name.startswith("pre-force census ")]


def _extracted_dir(env: str) -> Path:
    value = os.environ.get(env)
    if not value:
        raise RuntimeError(
            f"{env} is not set: it names the src/ directory of the pinned extracted-src.tar.gz (see this module's docstring)"
        )
    path = Path(value)
    if not path.is_dir():
        raise RuntimeError(f"{env}={value} is no directory")
    return path


SRC = _extracted_dir(ENV)
CANDIDATE_SRC = _extracted_dir(CANDIDATE_ENV)


@pytest.fixture
def format2_patch(tmp_path):
    patch = tmp_path / "probe_patch.py"
    patch.write_text(FORMAT2_SOURCE)
    return patch


def _sha256(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def _copy_inputs(dst: Path, src: Path = SRC) -> dict[str, bytes]:
    dst.mkdir(parents=True, exist_ok=True)
    out = {}
    for name in FILES:
        data = (src / name).read_bytes()
        (dst / name).write_bytes(data)
        out[name] = data
    return out


def _snapshot(directory: Path) -> dict[str, bytes]:
    return {p.name: p.read_bytes() for p in sorted(directory.iterdir()) if p.is_file()}


def _run_patch(directory: Path, patch: Path = PATCH) -> subprocess.CompletedProcess:
    return subprocess.run(
        [sys.executable, str(patch), str(directory)], capture_output=True, text=True, timeout=120, check=False
    )


_DEFINITION_START = r"^(?:let|let rec|and|val) {}\b"
#: A line in column 0 that starts another top-level phrase, in an implementation or an interface.
_DEFINITION_END = re.compile(r"^(?:let|and|type|module|exception|open|include|val)\b", re.M)


def _defines(text: str, function: str) -> bool:
    return re.search(_DEFINITION_START.format(re.escape(function)), text, re.M) is not None


def _top_level_definition(text: str, function: str) -> str:
    """The text of the top-level definition of ``function``: from its ``let``/``let rec``/``and`` line (``val`` in an
    interface) in column 0 to the next line in column 0 that starts another definition."""
    start = re.search(_DEFINITION_START.format(re.escape(function)), text, re.M)
    assert start, f"no top-level definition of {function}"
    end = _DEFINITION_END.search(text, start.end())
    return text[start.start() : end.start() if end else len(text)]


def _added_lines(before: str, after: str) -> str:
    """The lines that a rewrite adds: ``after`` without the lines it shares with ``before`` at its start and at its
    end, and without the blank lines at either end of what remains."""
    old, new = before.splitlines(), after.splitlines()
    head = 0
    while head < min(len(old), len(new)) and old[head] == new[head]:
        head += 1
    tail = 0
    while tail < min(len(old), len(new)) - head and old[-1 - tail] == new[-1 - tail]:
        tail += 1
    added = new[head : len(new) - tail]
    while added and not added[0].strip():
        added.pop(0)
    while added and not added[-1].strip():
        added.pop()
    return "\n".join(added)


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
_TOP_LEVEL = re.compile(r"(?:let|and|type|module|exception|open|include|val)\b|\(\*\*")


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


def _top_level_count(text: str) -> int:
    scan = _scan(text)
    return sum(1 for offset in scan.starts if _TOP_LEVEL.match(text, offset))



def test_the_inputs_are_fs_extraction():
    assert sorted(F_SHA256) == FILES
    assert {name: _sha256((SRC / name).read_bytes()) for name in FILES} == F_SHA256


def test_the_rewrites_are_named_once_and_change_their_text():
    assert REWRITES
    assert len({(rw.file, rw.name) for rw in REWRITES}) == len(REWRITES)
    for rw in REWRITES:
        assert rw.before != rw.after
        assert "Bet2428_probe." in rw.after and "Bet2428_probe." not in rw.before


def _assert_rewrites_in_functions(originals, patched, rewrites):
    """Check each rewrite's placement and the complete bytes of every input file, including unmodified ones."""
    assert sorted(patched) == FILES
    for name in FILES:
        text = patched[name].decode()
        expected = originals[name].decode()
        for rw in [rw for rw in rewrites if rw.file == name]:
            # Each text is found once in the input file; the patch replaces it, and only it.
            assert expected.count(rw.before) == 1, (name, rw.name)
            expected = expected.replace(rw.before, rw.after)
            assert text.count(rw.after) == 1, (name, rw.name)
            assert text.count(rw.before) == rw.after.count(rw.before), (name, rw.name)
            if _defines(originals[name].decode(), rw.function):
                assert rw.after in _top_level_definition(text, rw.function), (name, rw.name, rw.function)
            else:
                # A new definition (the census observer): the input has none, and the added lines define it.
                added = _added_lines(rw.before, rw.after)
                assert added.startswith(("let ", "val ")), (name, rw.name, added[:40])
                assert added in _top_level_definition(text, rw.function), (name, rw.name, rw.function)
        assert text == expected, name
        # Every call of the probe in the file comes from a rewrite.
        assert originals[name].decode().count("Bet2428_probe.") == 0
        assert text.count("Bet2428_probe.") == sum(rw.after.count("Bet2428_probe.") for rw in rewrites if rw.file == name)


def test_the_patch_makes_each_rewrite_in_its_function(tmp_path):
    originals = _copy_inputs(tmp_path)
    result = _run_patch(tmp_path)
    assert result.returncode == 0, result.stderr
    assert result.stderr == ""
    assert result.stdout.splitlines() == [f"probe_patch: {rw.file}: {rw.name}: made" for rw in REWRITES]
    _assert_rewrites_in_functions(originals, _snapshot(tmp_path), REWRITES)


def test_every_function_of_the_probe_is_called():
    """Each ``val`` of ``bet2428_probe.mli`` is called by a rewrite, by the glue or by the native census harness's
    support module (``bench/preforce_probe/preforce_support.ml``, which presets census counts): none is left unused."""
    mli = (PLUGIN / "src" / "bet2428_probe.mli").read_text()
    vals = re.findall(r"^val (\w+)", mli, re.M)
    callers = (
        "".join(rw.after for rw in REWRITES)
        + (PLUGIN / "src" / "g_metarocq_safechecker.mlg").read_text()
        + (REPO / "bench" / "preforce_probe" / "preforce_support.ml").read_text()
    )
    assert vals
    assert [v for v in vals if not re.search(rf"\bBet2428_probe\.{v}\b", callers)] == []


def test_the_tick_counts_each_allowed_step_in_one_branch(tmp_path):
    """dispatch://BET-2428/comment/02a16ab6-841d-457b-875c-81a1841eb2f0: when the probe is on, each step that
    ``cbn_tick`` allows (its ``Npos`` branch) adds 1 to ``Bet2428_probe.machine_ticks``; the rewrite adds that one
    line, one test and one increment, and nothing else, and F's ``N0`` branch is left as it is."""
    rw = next(rw for rw in REWRITES if rw.function == "cbn_tick")
    before, after = rw.before.splitlines(), rw.after.splitlines()
    hook = "    if Bet2428_probe.on then Stdlib.incr Bet2428_probe.machine_ticks;"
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


def _assert_top_level_phrases(originals, patched, rewrites):
    """Every bracket closes, and every top-level phrase stays at depth zero without losing a phrase."""
    for name in FILES:
        original, text = originals[name].decode(), patched[name].decode()
        assert _file_bracket_errors(original) == [], name
        assert _file_bracket_errors(text) == [], name
        added = sum(_top_level_count(rw.after) - _top_level_count(rw.before) for rw in rewrites if rw.file == name)
        assert _top_level_count(original) > 0, name
        assert _top_level_count(text) == _top_level_count(original) + added, name


def test_the_patched_files_keep_every_top_level_phrase_at_depth_zero(tmp_path):
    originals = _copy_inputs(tmp_path)
    assert _run_patch(tmp_path).returncode == 0
    _assert_top_level_phrases(originals, _snapshot(tmp_path), REWRITES)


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
    assert rw.after.count("(snd d0)))))) in") == 1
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


def _patched_alone(name: str) -> bytes:
    """F's file ``name`` with every rewrite of that file made, as one file of a patched tree."""
    text = (SRC / name).read_text()
    for rw in [rw for rw in REWRITES if rw.file == name]:
        text = text.replace(rw.before, rw.after)
    return text.encode()


@pytest.mark.parametrize("patched", ["pCUICCallByNeedEta.mli", "pCUICCallByNeedEta.ml"])
def test_a_tree_patched_in_some_files_only_refuses(tmp_path, patched):
    """The census observer's definition and its signature are in two files: a patched one beside an unpatched one (an
    interface or an implementation copied from another tree) refuses, and nothing is written."""
    _copy_inputs(tmp_path)
    (tmp_path / patched).write_bytes(_patched_alone(patched))
    before = _snapshot(tmp_path)
    result = _run_patch(tmp_path)
    assert result.returncode == 1
    assert result.stdout == ""
    assert result.stderr == (
        f"probe_patch: refused: partly patched: the files {[patched]} are patched and the files "
        f"{sorted(set(FILES) - {patched})} are not; extract again\n"
    )
    assert _snapshot(tmp_path) == before


def test_a_census_observer_out_of_its_place_refuses(tmp_path):
    """An extraction whose ``cbn_slot_same`` is not just before ``cbn_conv_term`` (here: moved to the end of the file)
    has no place for the observer before its caller: the patch refuses it and writes nothing."""
    rw = next(rw for rw in CENSUS if rw.file == "pCUICCallByNeedEta.ml" and rw.function == "bet2428_preforce_observe")
    originals = _copy_inputs(tmp_path)
    text = originals[rw.file].decode()
    start = text.index("(** val cbn_slot_same :")
    end = text.index("(** val cbn_conv_term :")
    moved = text[:start] + text[end:] + "\n" + text[start:end]
    assert moved.count("let cbn_slot_same x1 x2 =") == 1 and len(moved) == len(text) + 1
    (tmp_path / rw.file).write_text(moved)
    before = _snapshot(tmp_path)
    result = _run_patch(tmp_path)
    assert result.returncode == 1
    assert result.stderr.startswith(f"probe_patch: refused: {rw.file}: rewrite {rw.name!r} in {rw.function}: ")
    assert "found 0 times and its result 0 times" in result.stderr
    assert _snapshot(tmp_path) == before


@pytest.mark.parametrize(
    "rw", [rw for rw in CENSUS if sum(other.file == rw.file for other in REWRITES) >= 2],
    ids=lambda rw: f"{rw.file}:{rw.name}",
)
def test_each_census_rewrite_alone_is_partly_patched(tmp_path, rw):
    """Each census rewrite of ``pCUICCallByNeedEta.ml`` made without the other rewrites of that file (a partly applied
    census) refuses, writing nothing. The interface's one rewrite is the case of a tree patched in some files only."""
    originals = _copy_inputs(tmp_path)
    (tmp_path / rw.file).write_bytes(originals[rw.file].decode().replace(rw.before, rw.after).encode())
    before = _snapshot(tmp_path)
    result = _run_patch(tmp_path)
    assert result.returncode == 1
    assert result.stderr.startswith(f"probe_patch: refused: {rw.file}: partly patched: only [{rw.name!r}] are already made")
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


def test_the_candidate_inputs_are_the_pinned_extraction():
    assert sorted(CANDIDATE_SHA256) == FILES
    assert sorted({rw.file for rw in FORMAT2_REWRITES}) == sorted(set(FILES) - {"pCUICCallByNeedEta.mli"})
    assert {name: _sha256((CANDIDATE_SRC / name).read_bytes()) for name in FILES} == CANDIDATE_SHA256


@pytest.mark.parametrize("src", [SRC, CANDIDATE_SRC], ids=["F", "candidate"])
def test_format2_makes_each_rewrite_in_its_function(tmp_path, format2_patch, src):
    directory = tmp_path / "src"
    originals = _copy_inputs(directory, src)
    result = _run_patch(directory, format2_patch)
    assert result.returncode == 0, result.stderr
    assert result.stderr == ""
    assert result.stdout.splitlines() == [f"probe_patch: {rw.file}: {rw.name}: made" for rw in FORMAT2_REWRITES]
    _assert_rewrites_in_functions(originals, _snapshot(directory), FORMAT2_REWRITES)


@pytest.mark.parametrize("src", [SRC, CANDIDATE_SRC], ids=["F", "candidate"])
def test_format2_keeps_every_top_level_phrase_at_depth_zero(tmp_path, format2_patch, src):
    directory = tmp_path / "src"
    originals = _copy_inputs(directory, src)
    result = _run_patch(directory, format2_patch)
    assert result.returncode == 0, result.stderr
    _assert_top_level_phrases(originals, _snapshot(directory), FORMAT2_REWRITES)


@pytest.mark.parametrize("src", [SRC, CANDIDATE_SRC], ids=["F", "candidate"])
def test_format2_second_run_reports_already_made_and_writes_nothing(tmp_path, format2_patch, src):
    directory = tmp_path / "src"
    _copy_inputs(directory, src)
    assert _run_patch(directory, format2_patch).returncode == 0
    patched = _snapshot(directory)
    mtimes = {p.name: p.stat().st_mtime_ns for p in directory.iterdir()}
    result = _run_patch(directory, format2_patch)
    assert result.returncode == 0, result.stderr
    assert result.stderr == ""
    assert result.stdout.splitlines() == [f"probe_patch: {rw.file}: {rw.name}: already made" for rw in FORMAT2_REWRITES]
    assert _snapshot(directory) == patched
    assert {p.name: p.stat().st_mtime_ns for p in directory.iterdir()} == mtimes


def test_format2_candidate_output_matches_pcands_build(tmp_path, format2_patch):
    directory = tmp_path / "src"
    _copy_inputs(directory, CANDIDATE_SRC)
    result = _run_patch(directory, format2_patch)
    assert result.returncode == 0, result.stderr
    assert sorted(PCAND_PATCHED_SHA256) == FILES
    assert {name: _sha256(data) for name, data in _snapshot(directory).items()} == PCAND_PATCHED_SHA256


def test_the_census_patch_refuses_the_candidate_and_writes_nothing(tmp_path):
    before = _copy_inputs(tmp_path, CANDIDATE_SRC)
    mtimes = {p.name: p.stat().st_mtime_ns for p in tmp_path.iterdir()}
    result = _run_patch(tmp_path)
    assert result.returncode == 1
    assert result.stdout == ""
    assert result.stderr == (
        "probe_patch: refused: pCUICCallByNeedEta.ml: rewrite 'pre-force census observer' in "
        "bet2428_preforce_observe: the text to rewrite is found 0 times and its result 0 times "
        "(an extraction has 1 and 0; a patched file has the result once and the text only inside it)\n"
    )
    assert _snapshot(tmp_path) == before
    assert {p.name: p.stat().st_mtime_ns for p in tmp_path.iterdir()} == mtimes


def test_candidate_changes_are_confined_to_the_guard_and_slot():
    original = {name: (SRC / name).read_text() for name in FILES}
    candidate = {name: (CANDIDATE_SRC / name).read_text() for name in FILES}
    assert [name for name in FILES if original[name] != candidate[name]] == [
        "pCUICCallByNeedEta.ml", "pCUICCallByNeedEta.mli",
    ]
    name = "pCUICCallByNeedEta.ml"
    for function in ("cbn_run", "cbn_tick", "cbn_delta"):
        assert _top_level_definition(candidate[name], function) == _top_level_definition(original[name], function), function
    guard = """\
(** val cbn_susp_same : cbn_haddr -> cbn_haddr -> cbn_state -> bool **)

let cbn_susp_same a1 a2 s =
  match cbn_heap_get a1 s with
  | Some c ->
    (match c with
     | CbnCSusp (vs1, n1, o1, c1) ->
       (match cbn_heap_get a2 s with
        | Some c0 ->
          (match c0 with
           | CbnCSusp (vs2, n2, o2, c2) ->
             (&&)
               ((&&) ((&&) (Nat.eqb n1 n2) (Nat.eqb o1 o2))
                 (cbn_same_id c1 c2))
               (forallb2 cbn_slot_same vs1 vs2)
           | _ -> false)
        | None -> false)
     | _ -> false)
  | None -> false

"""
    anchor = "(** val cbn_conv_term :"
    assert candidate[name].count(guard) == 1
    assert original[name].count(anchor) == 1
    expected = original[name].replace(anchor, guard + anchor)
    start, end = "  let rec cbn_conv_slot ", "  and cbn_conv_eval "
    old_slot = original[name].split(start)[1].split(end)[0]
    new_slot = candidate[name].split(start)[1].split(end)[0]
    old_arm = "            else cbn_conv_eval d0 lvl le x1 x2 rs s\n"
    new_arm = (
        "            else if cbn_susp_same a1 a2 s\n"
        "                 then CbnCOk ((true, rs), s)\n"
        "                 else cbn_conv_eval d0 lvl le x1 x2 rs s\n"
    )
    assert old_slot.count(old_arm) == 1
    expected_slot = old_slot.replace(old_arm, new_arm)
    # These two extraction differences are in cbn_conv_slot's inline/inline roots checks,
    # not in the address/address arm guarded above. No other part of the function differs.
    for indent in (19, 25):
        roots_arm = "\n" + " " * indent + "| CbnRA _ -> CbnCFail CbnWRoots\n"
        assert expected_slot.count(roots_arm) == 1
        expected_slot = expected_slot.replace(roots_arm, "\n")
    assert new_slot == expected_slot
    assert candidate[name] == expected.replace(old_slot, new_slot)
    signature = "val cbn_slot_same : cbn_slot -> cbn_slot -> bool\n"
    assert original["pCUICCallByNeedEta.mli"].count(signature) == 1
    assert candidate["pCUICCallByNeedEta.mli"] == original["pCUICCallByNeedEta.mli"].replace(
        signature, signature + "\nval cbn_susp_same : cbn_haddr -> cbn_haddr -> cbn_state -> bool\n"
    )
