"""Probe patch checks over real extracted OCaml; no generated candidate or successful trace fixtures.

Both real extractions are required. With either variable unset, or naming no directory, the module fails; it never
skips.

- BET2428_EXTRACTED_SRC names F's frozen src/ (build bet2428-bench-build-66799c56d6f7-d55f4,
  gs://theorem-build-io/results/BET-2428/bench/build-outputs/66799c56d6f73adcaef876c1328b96e2180c5837/
  extracted-src.tar.gz; F's extraction is recorded for P2 with sha256
  a90367936e6acba55145ac9fccdff24c31fa94626147bc289511250599caa65a), each file pinned in F_SHA256. The patch refuses
  F's old schedule and writes nothing.
- BET2428_CANDIDATE_EXTRACTED_SRC names C's real, unpatched src/: C 73e5410b24d25a94411017050b088176dd613a16, its
  kept H1 build attempt 8111199729cf49e2883949cd1536dae3, extracted-src archive sha256
  60f0a9e7f0e1daa73321a1e9b39a785ceb6bc1ee21578f3443e324bc605f8e58. C has no probe patch, so these are the clean
  modules D's clean snapshot must equal (extraction_compare.py compare-exact). Each file of the nine P2 module pairs
  is pinned in CANDIDATE_SHA256. The patch and cleanup checks run the production command lines, probe_patch.py and
  clean_extraction.sh, over it.

The format-6 hook tests read the patched text that the production plan computes from C's files. OCaml
syntax/type/link checks and raw captures run on H1, never in this pod.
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

#: sha256 of extracted files of F (from F's extracted-src.tar.gz): every file the patch reads, and the two
#: interfaces P1's patch read, kept as further identity of F's tree.
F_SHA256: dict[str, str] = {
    "pCUICCallByNeedEta.ml": "ad82f710599bceee04fbc822d15bcbf4ab78f3be9f2ed8fe76d157786bdfd6b9",
    "pCUICSafeCheckerEta.ml": "c15d33cb3e2607872356c8a7d0e1581d8c85f652cc72d6767a67710a1c096cb0",
    "pCUICSafeReduceEta.ml": "adebe535681b07e00410c96ab80ba7739c4056c59babe00d8a5786148b477394",
    "pCUICTypeCheckerEta.ml": "ee2bbdc498c750d8e61a2e8feb4eb22928efcaeb4c473fa4921a665351712eef",
    "safeTemplateCheckerEta.ml": "c49e57ac4c0fd982554ce292748bc86d802639d6046f5e26a6e79c89c40549ba",
    "pCUICSafeConversionEta.ml": "b00965aee6b5fd0bf494676ecf3af557c58eee1dcd2db42bc470261d66fdd879",
    "pCUICSafeConversionEta.mli": "fdb0a9be0a17c02ca74c00cf2dd84417033e5b128dc5de010c973619aa77eb4e",
    "pCUICSafeReduceEta.mli": "da50402b91a988b56e88582c6a805916e671c625d6d656ad85c5c4abbdd34a08",
    "pCUICFuelEta.ml": "dde339fb1091bc440b793a64b5625f9cd5067aaae731d4a3556912e6925c7281",
    "pCUICFuelEta.mli": "a43bcc67ffb3e653bc6165cde390deedcd80a7c2ad3f1966008b8acbc9f688e7",
}

#: sha256 of each file of C's nine P2 module pairs (pp.SNAPSHOT_FILES), from C's kept H1 build attempt
#: 8111199729cf49e2883949cd1536dae3: the files the patch reads, and those its clean snapshot saves.
CANDIDATE_SHA256: dict[str, str] = {
    "pCUICCallByNeedEta.ml": "9002600fd5040560a6aec2a48f8ceaf175b395a7a7e5758fcf55b6a1f07e5bd8",
    "pCUICCallByNeedEta.mli": "5da5e25c62fc3b2486dcbbdc8e5ca170eba32dcdb1813bb5ab014acef8c5447e",
    "pCUICSafeCheckerEta.ml": "c15d33cb3e2607872356c8a7d0e1581d8c85f652cc72d6767a67710a1c096cb0",
    "pCUICSafeCheckerEta.mli": "6df49e1e9a8df58cd399f6f148a7ca762c1e5351b2cc60291c1dac6fe73850ab",
    "pCUICSafeReduceEta.ml": "46f45140b79ad60f727981adf8bebcd9b30eab9723bc6dfafbe027a6ac8e81e2",
    "pCUICSafeReduceEta.mli": "c25e71670dc812aac048310d7e09bf787ef61613771aa5316b60490b4df3dc47",
    "pCUICSafeReduceEtaBridge.ml": "b917891251ba24487e958fdc6e969502709370a0326e80ef670334813ee62b46",
    "pCUICSafeReduceEtaBridge.mli": "00ee1646b12ff744912b15f904c243ff67034f683a4fcbedb58ea6e794446bcf",
    "pCUICTypeCheckerEta.ml": "e034356790a183b40cd698d197c985176fb905bae0466f1c8100dfe8a7494012",
    "pCUICTypeCheckerEta.mli": "de0cfd344343dea15a2e601bfe477e09a2ea2efc822da7bffc423d05135dfdbf",
    "safeTemplateCheckerEta.ml": "c49e57ac4c0fd982554ce292748bc86d802639d6046f5e26a6e79c89c40549ba",
    "safeTemplateCheckerEta.mli": "2d182b5d12fec80eeafff466e4b75fc32116580c9c2a707f3de6a35826ab3161",
    "safeTemplateCheckerEtaConv.ml": "c1f77cf352de22638b9f31ad95b35c4d875531d453c08e0b1b54e6dddd751685",
    "safeTemplateCheckerEtaConv.mli": "5e170a8b899964306a8e190d31571c203541293c5caac7e8c42b276afd01ef4e",
    "pCUICSafeConversionEta.ml": "e456f8374e58508baeba6d822c031004c7ff0f3b93694514f261082c94e6136d",
    "pCUICSafeConversionEta.mli": "da971fec8ebee0e7f774e07f3e00acc84ea6f0de67437498b1a166a9204895d1",
    "pCUICFuelEta.ml": "dde339fb1091bc440b793a64b5625f9cd5067aaae731d4a3556912e6925c7281",
    "pCUICFuelEta.mli": "a43bcc67ffb3e653bc6165cde390deedcd80a7c2ad3f1966008b8acbc9f688e7",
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


F_REFUSAL = (
    "pCUICCallByNeedEta.ml: rewrite 'budgeted machine answer, reason and steps' in cbn_run_budget: the text to "
    "rewrite is found 0 times and its result 0 times (an extraction has 1 and 0; a patched file has the result "
    "once and the text only inside it)"
)


def test_the_inputs_are_fs_extraction():
    assert set(FILES) <= set(F_SHA256)
    assert {name: _sha256((F_SRC / name).read_bytes()) for name in F_SHA256} == F_SHA256


def test_the_schedule_rewrites_need_the_pinned_candidate_extraction(tmp_path):
    """The candidate's files are C's pinned real extraction; F's frozen files, without C's entry points, refuse the
    whole patch before anything is written, through the production command line too."""
    assert sorted(CANDIDATE_SHA256) == list(pp.SNAPSHOT_FILES) and set(FILES) <= set(CANDIDATE_SHA256)
    assert {name: _sha256((CANDIDATE_SRC / name).read_bytes()) for name in CANDIDATE_SHA256} == CANDIDATE_SHA256
    with pytest.raises(pp.Refused) as refusal:
        pp.plan(F_SRC)
    assert str(refusal.value) == F_REFUSAL
    for name in FILES:
        shutil.copy2(F_SRC / name, tmp_path / name)
    before = _snapshot(tmp_path)
    result = _run_patch(tmp_path)
    assert (result.returncode, result.stdout, result.stderr) == (1, "", f"probe_patch: refused: {F_REFUSAL}\n")
    assert _snapshot(tmp_path) == before


def test_the_patch_applies_to_the_real_candidate(tmp_path):
    _copy_inputs(tmp_path)
    result = _run_patch(tmp_path)
    assert (result.returncode, result.stderr) == (0, "")
    assert result.stdout.splitlines() == [f"probe_patch: {rw.file}: {rw.name}: made" for rw in REWRITES]
    assert sorted(_snapshot(tmp_path)) == FILES


def test_every_anchor_is_found_once_in_cs_extraction_inside_its_function():
    """Criterion 6 on C's files as they are: each text to rewrite, and each text a rewrite relies on, exactly once,
    in the one top-level definition the rewrite names; no result is present yet."""
    for rw in REWRITES:
        text = (CANDIDATE_SRC / rw.file).read_text()
        assert text.count(rw.before) == 1 and text.count(rw.after) == 0, rw.name
        assert _top_level_definition(text, rw.function).count(rw.before) == 1, rw.name
        assert not rw.requires or text.count(rw.requires) == 1, rw.name
    assert len({(rw.file, rw.name) for rw in REWRITES}) == len(REWRITES)


# ------------------------------------------------------------------------------------------- format-6 hooks (P2)
#
# These tests read the text that the production plan computes from C's real files (nothing is written). They check
# where each hook is and what each branch evaluates. Parsing, typing and run-time behavior are H1's.

OBSERVER_ML = PLUGIN / "src" / "bet2428_probe.ml"
OBSERVER_MLI = PLUGIN / "src" / "bet2428_probe.mli"
_TOKEN = re.compile(r"[A-Za-z0-9_'.]+|->|\S")
_PATCHED: dict[str, str] = {}


def _patched(name: str) -> str:
    """A file of C's extraction as the production plan patches it."""
    if not _PATCHED:
        _PATCHED.update({path.name: after.decode() for path, _, after, _ in pp.plan(CANDIDATE_SRC)})
    return _PATCHED[name]


def _clean(name: str) -> str:
    return (CANDIDATE_SRC / name).read_text()


def _definition(text: str, function: str) -> str:
    """A top-level definition without the blank line and comments that follow it."""
    return _top_level_definition(text, function).split("\n\n")[0].rstrip("\n")


def _tokens(text: str) -> list[str]:
    return _TOKEN.findall(text)


def _find(tokens: list[str], sub: list[str]) -> list[int]:
    return [i for i in range(len(tokens) - len(sub) + 1) if tokens[i : i + len(sub)] == sub]


def _guarded(tokens: list[str], guard: list[str]) -> list[tuple[list[str], list[str]]]:
    """The two branches of each parenthesized ``(if <guard> then A else B)``, as tokens."""
    out = []
    for start in _find(tokens, ["(", "if", *guard, "then"]):
        depth, i, elses = 0, start, []
        while True:
            if tokens[i] in ("(", "[", "{"):
                depth += 1
            elif tokens[i] in (")", "]", "}"):
                depth -= 1
                if depth == 0:
                    break
            elif tokens[i] == "else" and depth == 1:
                elses.append(i)
            i += 1
        assert len(elses) == 1, tokens[start : i + 1]
        out.append((tokens[start + len(guard) + 3 : elses[0]], tokens[elses[0] + 1 : i]))
    return out


def _enclosing(text: str, offset: int) -> str:
    """The name of the top-level definition that contains ``offset``."""
    starts = [m for m in re.finditer(r"^(?:let rec|let|and) (\w+)", text, re.M) if m.start() <= offset]
    return starts[-1].group(1)


def _uses(pattern: str) -> list[tuple[str, str, str]]:
    """(file, enclosing definition, matched text) of each match of ``pattern`` in the patched files."""
    return [(name, _enclosing(_patched(name), m.start()), m.group(0))
            for name in FILES for m in re.finditer(pattern, _patched(name))]


_SHORT = "cbn_conv_budget cf x_type x cbn_short_steps le _UU0393_ t0 u"
_BOUNDED = "oracle_conv_bounded cf cO x_type x bounded_oracle_conv_fuel bounded_oracle_red_fuel _UU0393_ le t0 u"
_FULL_MACHINE = "cbn_conv cf x_type x le _UU0393_ t0 u"
_FULL_ORACLE = "oracle_conv cf cO x_type x _UU0393_ le t0 u"


def test_observation_off_evaluates_each_original_expression():
    """Criterion 1. Off, each solver site of [convert] takes the [else] branch: the original extracted expression with
    its original arguments. The short budget passes through [short_budget], which returns the extracted value itself
    unless a native capture sets its override. The key, the stage hooks and every fuel wrapper are only reached when
    observation is on, or while an oracle scope is open (which needs it on)."""
    clean = _tokens(_definition(_clean("pCUICTypeCheckerEta.ml"), "convert"))
    convert = _tokens(_definition(_patched("pCUICTypeCheckerEta.ml"), "convert"))
    for expression in (_SHORT, _BOUNDED, _FULL_MACHINE, _FULL_ORACLE):
        assert len(_find(clean, _tokens(expression))) == 1, expression
    short = _tokens(_SHORT)
    budgeted = short[:4] + _tokens("(Bet2428_probe.short_budget cbn_short_steps)") + short[5:]
    branches = _guarded(convert, ["Bet2428_probe.on"])
    assert [off for _, off in branches] == [budgeted, _tokens(_BOUNDED), _tokens(_FULL_MACHINE), _tokens(_FULL_ORACLE)]
    # The [then] branch runs the same solver call, with its stage's hooks.
    on = [hooked for hooked, _ in branches]
    assert _find(on[0], short[:4] + ["bet2428_budget"] + short[5:])
    for hooked, expression in zip(on[1:], (_BOUNDED, _FULL_MACHINE, _FULL_ORACLE)):
        assert len(_find(hooked, _tokens(expression))) == 1, expression
    observer = OBSERVER_ML.read_text()
    assert "let short_budget original = match short_override with None -> original | Some n -> n" in observer
    assert 'match capture_control "BET2428_CAPTURE_SHORT_STEPS" with' in observer
    assert "| Some _ when not capture -> invalid_arg" in observer
    assert "let oracle_active () = on && !oracle_active_ref" in observer
    # The key: computed once, only when on.
    patched = _patched("pCUICTypeCheckerEta.ml")
    assert patched.count("Bet2428_probe.oracle_key") == 1
    assert _find(convert, _tokens("let bet2428_key = if Bet2428_probe.on then "
                                  "Bet2428_probe.oracle_key le _UU0393_ t0 u else (-1) in"))
    # The conversion entry: off, its original body; no fuel wrapped.
    original = _tokens(_definition(_clean("pCUICSafeConversionEta.ml"), "isconv_term_fuel"))
    header, body = original[: original.index("=") + 1], original[original.index("=") + 1 :]
    hooked = _tokens("if Bet2428_probe.oracle_active () then begin PCUICFuelEta.bet2428_fuel_root true cfu; "
                     "isconv_fuel cf x_type x (PCUICFuelEta.bet2428_observe_fuel true cfu) "
                     "(PCUICFuelEta.bet2428_observe_fuel false rfu) _UU0393_ leq t1 [] t2 [] end else")
    assert _tokens(_definition(_patched("pCUICSafeConversionEta.ml"), "isconv_term_fuel")) == header + hooked + body
    # The reducer entry: off, its original match, after a test that is false.
    clean_entry = _definition(_clean("pCUICSafeReduceEta.ml"), "reduce_stack_with")
    cut = clean_entry.index("\n") + 1
    assert _definition(_patched("pCUICSafeReduceEta.ml"), "reduce_stack_with") == (
        clean_entry[:cut]
        + "  if Bet2428_probe.oracle_active () then begin\n    Bet2428_probe.red_entry ();\n"
          "    PCUICFuelEta.bet2428_fuel_root false f\n  end;\n"
        + clean_entry[cut:])


def test_convert_observes_the_five_stages_in_their_actual_order():
    """Criterion 2. C's [convert] tries syntactic, short machine, bounded oracle, full machine and full oracle, in
    that order; the hooks follow that order, each once: the key after the short machine closes and before the bounded
    oracle opens, stage 2 around the bounded entry, stage 4 around the full one, reusing the key."""
    clean = _definition(_clean("pCUICTypeCheckerEta.ml"), "convert")
    order = ["eqb_term_upto_univ_napp", "cbn_conv_budget cf", "oracle_conv_bounded cf", "cbn_conv cf", "oracle_conv cf"]
    assert all(clean.count(text) == 1 for text in order)
    assert [clean.index(text) for text in order] == sorted(clean.index(text) for text in order)
    patched = _patched("pCUICTypeCheckerEta.ml")
    convert = _definition(patched, "convert")
    hooks = ["Bet2428_probe.conv_begin t0 u;", "eqb_term_upto_univ_napp", "Bet2428_probe.conv_to_machine bet2428_budget;",
             "Bet2428_probe.oracle_key le _UU0393_ t0 u", "Bet2428_probe.run_oracle ~stage:2 ~key:bet2428_key",
             "Bet2428_probe.conv_to_full_machine PCUICCallByNeedEta.cbn_steps;",
             "Bet2428_probe.run_oracle ~stage:4 ~key:bet2428_key", "\n  end with\n"]
    assert [(patched.count(hook), convert.count(hook)) for hook in hooks] == [(1, 1)] * len(hooks)
    assert [convert.index(hook) for hook in hooks] == sorted(convert.index(hook) for hook in hooks)
    assert re.findall(r"~stage:(\d+)", patched) == ["2", "4"]
    assert patched.count("let bet2428_key =") == 1 and patched.count("~key:") == 2
    tokens = _tokens(convert)
    for stage, expression in (("2", _BOUNDED), ("4", _FULL_ORACLE)):
        (start,) = _find(tokens, ["~", "stage", ":", stage])
        thunk = start + tokens[start:].index("fun") - 1
        assert tokens[thunk : thunk + 5] == ["(", "fun", "(", ")", "->"]
        assert tokens[thunk + 5 : thunk + 5 + len(_tokens(expression)) + 2] == [*_tokens(expression), ")", "conv_error_fuel"]
    # The result arms follow the outer [None] arm only; the inner one stays the extracted line.
    end = next(rw for rw in REWRITES if rw.name == "conversion result and exception backtrace")
    assert convert.count("| None -> Checked_c __)") == 2
    assert convert.endswith(end.after.rstrip("\n"))
    assert "                     | None -> Checked_c __)\n             | None -> Checked_c __)\n  end with\n" in convert
    assert re.findall(r"Bet2428_probe\.(conv_\w+)", end.after) == [
        "conv_ok", "conv_refused_fuel", "conv_refused", "conv_abort", "conv_abort"]
    assert "Printexc.raise_with_backtrace bet2428_e bet2428_bt" in end.after


def _n_value(text: str, name: str) -> int:
    """The value of the extracted [coq_N] constant [name]: ``Npos`` of nested ``Coq_xO``/``Coq_xI`` around ``Coq_xH``."""
    body = re.search(rf"^let {name} =\n(.*?)(?:\n\n|\n?\Z)", text, re.M | re.S).group(1)
    bits = re.findall(r"Coq_x[OIH]", body)
    assert body.lstrip().startswith("Npos") and bits[-1] == "Coq_xH" and "Coq_xH" not in bits[:-1]
    value = 1
    for bit in reversed(bits[:-1]):
        value = 2 * value + (bit == "Coq_xI")
    return value


def test_oracle_bounds_and_machine_budgets_are_the_extracted_constants():
    """Criterion 3. The bounds given to [run_oracle] and the machine budgets are the extracted constants behind the
    fuels and states the solvers actually receive, never literals: 1278/1760 for the bounded oracle, [checker_fuel]
    (2^62, one above OCaml's max_int, so int64) for both full-oracle fuels, [cbn_steps] (4e9) for the full machine."""
    checker, fuel = _clean("pCUICTypeCheckerEta.ml"), _clean("pCUICFuelEta.ml")
    machine, conversion = _clean("pCUICCallByNeedEta.ml"), _clean("pCUICSafeConversionEta.ml")
    assert "let bounded_oracle_conv_fuel =\n  fuel_of_N bounded_oracle_conv_fuel_N\n" in checker
    assert "let bounded_oracle_red_fuel =\n  fuel_of_N bounded_oracle_red_fuel_N\n" in checker
    assert "let default_fuel =\n  fuel_of_N checker_fuel" in fuel
    assert "isconv_term_fuel cf x_type x default_fuel default_fuel _UU0393_ leq t1 t2" in _definition(conversion, "isconv_term")
    assert "match isconv_term cf x_type x _UU0393_ pb t u with" in _clean("safeTemplateCheckerEtaConv.ml")
    assert "cbn_st_steps = cbn_steps;" in _definition(machine, "cbn_init")
    assert "cbn_new_entry cf x_type x t0 [] cbn_init" in _definition(machine, "cbn_run")
    assert "cbn_run cf x_type x _UU0393_ (length _UU0393_) le t0 u" in _definition(machine, "cbn_conv_answer")
    assert "match cbn_conv_answer cf x_type x le _UU0393_ t0 u with" in _definition(machine, "cbn_conv")
    values = {name: _n_value(text, name) for text, name in (
        (checker, "cbn_short_steps"), (checker, "bounded_oracle_conv_fuel_N"), (checker, "bounded_oracle_red_fuel_N"),
        (fuel, "checker_fuel"), (machine, "cbn_steps"))}
    assert values == {"cbn_short_steps": 1_000_000, "bounded_oracle_conv_fuel_N": 1278,
                      "bounded_oracle_red_fuel_N": 1760, "checker_fuel": 1 << 62, "cbn_steps": 4_000_000_000}
    observer = OBSERVER_ML.read_text()
    for field, value in (("bounded_conv_fuel", 1278), ("bounded_red_fuel", 1760), ("full_steps", 4_000_000_000),
                         ("full_conv_fuel", 1 << 62), ("full_red_fuel", 1 << 62)):
        assert f'f_int64 w "{field}" {value}L' in observer
    assert 'f_int w "short_steps" 1000000' in observer
    convert = _tokens(_definition(_patched("pCUICTypeCheckerEta.ml"), "convert"))
    for bound, count in (("~conv_bound:(PCUICFuelEta.bet2428_fuel_bound bounded_oracle_conv_fuel_N)", 1),
                         ("~red_bound:(PCUICFuelEta.bet2428_fuel_bound bounded_oracle_red_fuel_N)", 1),
                         ("~conv_bound:(PCUICFuelEta.bet2428_fuel_bound PCUICFuelEta.checker_fuel)", 1),
                         ("~red_bound:(PCUICFuelEta.bet2428_fuel_bound PCUICFuelEta.checker_fuel)", 1),
                         ("Bet2428_probe.conv_to_full_machine PCUICCallByNeedEta.cbn_steps", 1),
                         ("Bet2428_probe.short_budget cbn_short_steps", 2)):
        assert len(_find(convert, _tokens(bound))) == count, bound
    # No number in a [convert] hook but the key's -1 and the two stage identifiers.
    for rw in REWRITES:
        if rw.function == "convert":
            assert set(re.findall(r"(?<![\w.])\d+L?\b", rw.after)) <= {"1", "2", "4"}, rw.name
    # [bet2428_fuel_bound] reads the binary [coq_N] digits exactly, refusing what does not fit an int64.
    bound = _definition(_patched("pCUICFuelEta.ml"), "bet2428_fuel_bound")
    for line in ("| Coq_xH -> 1L", "| Coq_xO q -> twice (of_positive q) 0L", "| Coq_xI q -> twice (of_positive q) 1L",
                 "if Stdlib.Int64.compare v 0x3FFFFFFFFFFFFFFFL > 0",
                 "else Stdlib.Int64.add (Stdlib.Int64.shift_left v 1) bit", "| N0 -> 0L", "| Npos p -> of_positive p"):
        assert line in bound, line
    assert "val bet2428_fuel_bound : coq_N -> int64" in _patched("pCUICFuelEta.mli")
    assert "val checker_fuel : coq_N" in _clean("pCUICFuelEta.mli")
    assert "val cbn_steps : coq_N" in _clean("pCUICCallByNeedEta.mli")


P1_ONLY = ("shadow", "cpu-cut", "cpu_cut", "counting_fuel", "fuel_request", "bet2428_counting_fuel",
           "counting_fuel_active", "bet2428-oracle-cpu-cut")


def test_no_p1_shadow_cpu_cut_or_counting_fuel_remains():
    """Criterion 4. No shadow execution, CPU cut, fabricated fuel error or counting-fuel factory is written, and every
    observer name a hook calls is in the format-6 interface."""
    for rw in REWRITES:
        assert not [symbol for symbol in P1_ONLY if symbol in rw.after], rw.name
        assert "ConvNotEnoughFuel (" not in rw.after and "Caml_bytestring" not in rw.after, rw.name
    for name in FILES:
        assert not [symbol for symbol in P1_ONLY if symbol in _patched(name)], name
    assert not [symbol for symbol in P1_ONLY if symbol in PATCH.read_text()]
    assert {rw.file for rw in REWRITES} == {
        "safeTemplateCheckerEta.ml", "pCUICSafeCheckerEta.ml", "pCUICCallByNeedEta.ml", "pCUICSafeReduceEta.ml",
        "pCUICTypeCheckerEta.ml", "pCUICFuelEta.ml", "pCUICFuelEta.mli", "pCUICSafeConversionEta.ml"}
    interface = OBSERVER_MLI.read_text()
    exported = set(re.findall(r"^val (\w+)", interface, re.M))
    exported |= {c.strip() for line in re.findall(r"^type \w+ = (.*)$", interface, re.M) for c in line.split("|")}
    called = {name for rw in REWRITES for name in re.findall(r"Bet2428_probe\.(\w+)", rw.after)}
    assert called <= exported, called - exported
    assert {"run_oracle", "oracle_key", "short_budget", "conv_to_machine", "conv_to_full_machine", "oracle_active",
            "fuel_step", "fuel_exhausted", "red_entry"} <= called
    fuel_api = set(re.findall(r"^val (\w+)", _patched("pCUICFuelEta.mli"), re.M))
    assert {name for rw in REWRITES for name in re.findall(r"PCUICFuelEta\.(\w+)", rw.after)} <= fuel_api
    machine_api = set(re.findall(r"^val (\w+)", _clean("pCUICCallByNeedEta.mli"), re.M))
    assert {name for rw in REWRITES for name in re.findall(r"PCUICCallByNeedEta\.(\w+)", rw.after)} <= machine_api


def test_the_fuel_observer_is_installed_once_at_isconv_term_fuel():
    """Criterion 5. The typed wrapper is defined in [PCUICFuelEta] and exported; it is installed only at
    [isconv_term_fuel]'s entry, on [cfu] (conversion) and [rfu] (reduction), the one entry of every oracle's
    conversion; [red_entry] is only at [reduce_stack_with]'s entry. The wrapper keeps the FuelO/FuelS structure and
    calls each original thunk once per call of its own."""
    assert _uses(r"(?<![\[\w])bet2428_observe_fuel (?:true|false) \w+") == [
        ("pCUICSafeConversionEta.ml", "isconv_term_fuel", "bet2428_observe_fuel true cfu"),
        ("pCUICSafeConversionEta.ml", "isconv_term_fuel", "bet2428_observe_fuel false rfu")]
    assert _uses(r"Bet2428_probe\.red_entry") == [("pCUICSafeReduceEta.ml", "reduce_stack_with", "Bet2428_probe.red_entry")]
    assert {(name, function) for name, function, _ in _uses(r"Bet2428_probe\.(?:fuel_step|fuel_exhausted)")} == {
        ("pCUICFuelEta.ml", "bet2428_fuel_at"), ("pCUICFuelEta.ml", "bet2428_fuel_root")}
    interface = _patched("pCUICFuelEta.mli")
    for val in ("val bet2428_observe_fuel : bool -> fuel -> fuel", "val bet2428_fuel_root : bool -> fuel -> unit"):
        assert interface.count(val) == 1
    fuel = _patched("pCUICFuelEta.ml")
    assert _definition(fuel, "bet2428_fuel_at") == (
        "let rec bet2428_fuel_at conversion depth f =\n  match f with\n"
        "  | FuelO -> Bet2428_probe.fuel_exhausted conversion depth; f\n  | FuelS k ->\n"
        "    Bet2428_probe.fuel_step conversion depth;\n"
        "    FuelS (fun bet2428_u -> bet2428_fuel_at conversion (depth + 1) (k bet2428_u))")
    assert _definition(fuel, "bet2428_observe_fuel") == (
        "let bet2428_observe_fuel conversion f =\n  match f with\n"
        "  | FuelS k when Bet2428_probe.oracle_active () ->\n"
        "    FuelS (fun bet2428_u -> bet2428_fuel_at conversion 2 (k bet2428_u))\n  | _ -> f")
    assert "type fuel =\n| FuelO\n| FuelS of (unit -> fuel)\n" in fuel
    # In C, every oracle conversion enters through [isconv_term_fuel]: the bounded oracle and the harness's bounded
    # entry through [eta_oracle_conv_bounded], the full oracle through [isconv_term] and [eta_oracle_conv].
    callers = {}
    for name in pp.SNAPSHOT_FILES:
        if name.endswith(".ml"):
            text = _clean(name)
            for callee in ("isconv_fuel", "isconv_full_fuel", "isconv_term_fuel", "isconv_term"):
                for m in re.finditer(rf"(?<![\w.]){callee}(?![\w'])", text):
                    line = text[text.rfind("\n", 0, m.start()) + 1 : m.start()]
                    if not line.startswith(("let ", "(** val", "val ")):
                        callers.setdefault(callee, set()).add((name, _enclosing(text, m.start())))
    assert callers == {
        "isconv_fuel": {("pCUICSafeConversionEta.ml", "isconv_term_fuel")},
        "isconv_full_fuel": {("pCUICSafeConversionEta.ml", "isconv_full_fuel"),
                             ("pCUICSafeConversionEta.ml", "isconv_fuel")},
        "isconv_term_fuel": {("pCUICSafeConversionEta.ml", "isconv_term"),
                             ("safeTemplateCheckerEtaConv.ml", "eta_oracle_conv_bounded")},
        "isconv_term": {("safeTemplateCheckerEtaConv.ml", "eta_oracle_conv")}}
    oracle = _definition(_clean("safeTemplateCheckerEtaConv.ml"), "eta_conv_oracle")
    assert "oracle_conv = (fun x x0 x1 x2 x3 _ x4 _ ->\n    eta_oracle_conv cf" in oracle
    assert "oracle_conv_bounded =\n    (fun x x0 x1 x2 x3 x4 x5 _ x6 _ ->\n    eta_oracle_conv_bounded cf" in oracle


def test_each_reducer_entry_records_the_root_of_the_one_observed_rfu_once():
    """The per-entry root rule. Each reducer entry records the root of the fuel it receives exactly once, at depth
    one ([fuel_step], or [fuel_exhausted] when the root is FuelO), with [red_entry]; the wrapper records only the
    successors of a root, from depth two, so no root is counted twice. The fuel every reducer entry of a conversion
    receives is the one [rfu] value wrapped at [isconv_term_fuel], threaded unchanged. The conversion root is taken
    at once by [isconv_full_fuel], so [isconv_term_fuel] records it on entry."""
    fuel = _patched("pCUICFuelEta.ml")
    assert _definition(fuel, "bet2428_fuel_root") == (
        "let bet2428_fuel_root conversion f =\n  if Bet2428_probe.oracle_active () then begin\n    match f with\n"
        "    | FuelO -> Bet2428_probe.fuel_exhausted conversion 1\n"
        "    | FuelS _ -> Bet2428_probe.fuel_step conversion 1\n  end")
    assert _uses(r"(?<!let rec )(?<![\[\w])bet2428_fuel_at [^\n]*") == [
        ("pCUICFuelEta.ml", "bet2428_fuel_at", "bet2428_fuel_at conversion (depth + 1) (k bet2428_u))"),
        ("pCUICFuelEta.ml", "bet2428_observe_fuel", "bet2428_fuel_at conversion 2 (k bet2428_u))")]
    assert _uses(r"(?<![\[\w])bet2428_fuel_root (?:true|false) \w+") == [
        ("pCUICSafeConversionEta.ml", "isconv_term_fuel", "bet2428_fuel_root true cfu"),
        ("pCUICSafeReduceEta.ml", "reduce_stack_with", "bet2428_fuel_root false f")]
    # One record per entry: [reduce_stack_with] records before it calls [reduce_stack_fuel], and neither it nor the
    # reducer's recursion re-enters [reduce_stack_with] (the recursion goes through the thunk [k ()]).
    reduce = _patched("pCUICSafeReduceEta.ml")
    entry = _definition(reduce, "reduce_stack_with")
    assert entry.index("Bet2428_probe.red_entry ();") < entry.index("bet2428_fuel_root false f") < entry.index(
        "match reduce_stack_fuel cf flags x_type x _UU0393_ f t0 _UU03c0_ with")
    assert entry.count("reduce_stack_with") == 1
    for function in ("reduce_stack_fuel", "_reduce_stack"):
        assert "reduce_stack_with" not in _definition(reduce, function)
    assert "reduce_stack_fuel cf flags x_type x _UU0393_ (k ()) t' _UU03c0_'" in _definition(reduce, "reduce_stack_fuel")
    assert "match reduce_stack_with cf flags x_type x _UU0393_ f t0 [] with" in _definition(reduce, "reduce_term_with")
    bridge = _clean("pCUICSafeReduceEtaBridge.ml")
    assert "reduce_stack_with cf flags x_type x _UU0393_ f t0 _UU03c0_" in _definition(bridge, "reduce_stack_E_with")
    assert "reduce_stack_E_with cf flags x_type x f _UU0393_ t0 (appstack args [])" in _definition(
        bridge, "reduce_args_E_with")
    # In the conversion, [rfu] is only threaded: every reducer call passes it, nothing rebinds or re-wraps it.
    conversion = _clean("pCUICSafeConversionEta.ml")
    before_rfu = {re.findall(r"\S+", conversion[: m.start()][-40:])[-1] for m in re.finditer(r"\brfu\b", conversion)}
    assert before_rfu == {"x", "cfu", "_UU0393_"}  # x_type x rfu (parameters and arguments), cfu rfu, _UU0393_ rfu
    assert conversion.count("reduce_args_E_with") == len(
        re.findall(r"reduce_args_E_with cf RedFlags\.\w+ x_type x rfu\b", conversion)) == 10
    assert len(re.findall(r"(?<!val )\breduce_termE\b", conversion)) == conversion.count(
        "reduce_termE cf x_type x rfu") == 5
    assert re.findall(r"reduce_\w+_with[^\n]*", _definition(conversion, "reduce_termE")) == [
        "reduce_term_with cf flags x_type x _UU0393_ rfu t0"]
    assert not re.search(r"\b(?:reduce_stack_fuel|reduce_stack_with|reduce_stack_E_with)\b", conversion)
    assert conversion.count("reduce_term_with") == 1
    for m in re.finditer(r"isconv_full_fuel cf x_type x (\w+)", conversion):
        assert m.group(1) == "rfu"
    patched = _patched("pCUICSafeConversionEta.ml")
    assert patched.count("bet2428_observe_fuel false rfu") == 1 and patched.count("bet2428_observe_fuel") == 2
    assert "match fu with\n  | FuelO ->" in _definition(conversion, "isconv_full_fuel")
    assert "match Obj.magic isconv_full_fuel cf x_type x rfu cfu Reduction" in _definition(conversion, "isconv_fuel")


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
    assert result.stderr == f"probe_patch: refused: {F_REFUSAL}\n"
    assert {name: (plugin / "src" / name).read_bytes() for name in FILES} == {
        name: (F_SRC / name).read_bytes() for name in FILES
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
    """The clean snapshot is extraction_compare.py's P2 inventory of 18 files, saved from the unpatched modules
    (stems no rewrite changes included) before any patched module is installed; a repeat changes nothing."""
    assert pp.SNAPSHOT_STEMS == extraction_compare.P2_BASE_STEMS
    assert len(pp.SNAPSHOT_FILES) == 18
    assert pp.SNAPSHOT_FILES == extraction_compare.derive_p2_files([], [f"src/{n}" for n in pp.SNAPSHOT_FILES])
    assert {"pCUICSafeReduceEtaBridge.ml", "pCUICSafeReduceEtaBridge.mli", "safeTemplateCheckerEtaConv.ml",
            "safeTemplateCheckerEtaConv.mli"} <= set(pp.SNAPSHOT_FILES) - set(FILES)
    src, snapshot = tmp_path / "src", tmp_path / "clean"
    _snapshot_inputs(src)
    clean = _snapshot(src)
    assert clean == {name: (CANDIDATE_SRC / name).read_bytes() for name in pp.SNAPSHOT_FILES}
    first = _snapshot_patch(src, snapshot)
    assert first.returncode == 0, first.stderr
    assert {name: (snapshot / name).read_bytes() for name in pp.SNAPSHOT_FILES} == clean
    assert all(_snapshot(src)[name] != clean[name] for name in FILES)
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
