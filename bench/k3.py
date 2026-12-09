#!/usr/bin/env python3
"""Check k3 of BET-2428's Verification document v4 (plan.md v25, T6 and 5.8; k8 reuses its build comparison), host
side: one owner function per rule, each with its rule table in ``test_k3.py``.

- :func:`compare_builds`: the BASE and head inventories of k3's build Jobs (``k3-inventory.json`` beside each build's
  ``build.json``, written by ``build/build.sh``'s inventory helper). In this order, each a refusal of no comparison
  (:class:`Refused`): an inventory absent, empty, unreadable or of another form (the helper's own
  ``inventory_problem``); one of another commit than claimed; the eight required targets not exiting 0; a tool,
  configuration or missing-package error at either tree; a check inventory that is not BASE's own. Then the
  comparison, whose refusals each name their item: a file compiled at BASE that is missing, failed or blocked at the
  head; a check passing at BASE that fails at the head; a check of the head's ``test-suite/Makefile`` that was not
  run; an added test (``--added``, which must be the head build's ``ADDED_TESTS``) or a test-suite file new at the head
  that is not compiled. BASE's own failures are listed, never refused.
- :func:`negative_control`: k3's negative control over the real inventories: two altered copies (a file compiled at
  BASE and at the head made missing at the head; a check passing at both made failed at the head), each compared, each
  refused naming its item; the originals are never written.
- :func:`audit_source`: k3's source audit of ``git diff BASE..HEAD`` (``jj diff --git``) and the head's files: the
  added holes and ``quoter.ml`` lines of :func:`x4_record.diff_rules`, then each touched proof (a declaration whose
  span at the head holds a changed line) and each obligation of a touched Program or Equations declaration, read whole
  in the head's file, its name and its closing recorded; anything but a closed proof term is refused, also when the
  closing line is unchanged.
- ``assumptions``: ``Print Assumptions`` of the roots, :func:`x4_record.compare_assumptions` over two ``guard.sh``
  output folders.
- :func:`compare_assumption_lines` (``test-assumptions``): the ``Print Assumptions`` results of two Rocq compile logs
  (BASE's and the head's test-suite logs, a single-target log being the authoritative input): every axiom line the
  head prints, its continuation lines joined, its blanks collapsed and each whole ``PrimInt63.``, ``PrimString.`` or
  ``PrimFloat.`` qualifier dropped (name and type alike), is one BASE prints; each other line is printed and refuses.

Command line (exit 0: passed; 1: refused or failed; 2: a usage error)::

  python3 bench/k3.py compare --base INV --base-commit C --head INV --head-commit C [--added T.vo ...]
  python3 bench/k3.py negative-control --base INV --base-commit C --head INV --head-commit C
  python3 bench/k3.py audit --base C --head C --repo PATH
  python3 bench/k3.py assumptions --base GUARD_DIR --head GUARD_DIR
  python3 bench/k3.py test-assumptions --base LOG --head LOG

``audit`` reads ``jj --ignore-working-copy diff --git --from BASE --to HEAD`` and each changed ``.v`` file at HEAD
(``jj file list`` then ``jj file show``) in the jj repository at ``--repo``; each jj call has a timeout.
"""

from __future__ import annotations

import argparse
import copy
import json
import re
import subprocess
import sys
from collections.abc import Callable, Mapping, Sequence
from pathlib import Path
from typing import NamedTuple

BENCH = Path(__file__).resolve().parent
if __name__ == "__main__":  # run as a script: its siblings are in bench/
    sys.path.insert(1, str(BENCH))

import x4_record as xr  # noqa: E402
import k3_inventory

INVENTORY = "k3-inventory.json"
JJ_SECONDS = 120
#: Tool error lines shown in a refusal (the inventory holds at most the helper's TOOL_LINES of them).
SHOWN_TOOL_LINES = 5
_COMMIT = re.compile(r"[0-9a-f]{40}")


class Refused(Exception):
    """No verdict: an input of a rule is absent or of another form, or the comparison cannot be made; the message names
    it."""



class BuildComparison(NamedTuple):
    """``refusals`` (empty: passed), each naming its file, check or test; ``base_failures``: BASE's own failed or
    blocked files and failing checks, each with its state at the head, kept visible and refusing nothing."""

    passed: bool
    refusals: tuple[str, ...]
    base_failures: tuple[str, ...]


def read_inventory(data: bytes | None, which: str) -> dict:
    """The inventory ``data`` (``k3-inventory.json``'s bytes; None when absent) of ``which`` tree, checked by the
    writer's ``inventory_problem``. :class:`Refused` (no comparison) for an absent, empty, unreadable or other one."""
    if data is None:
        raise Refused(f"no comparison: the {which} inventory is absent")
    if not isinstance(data, bytes):
        raise Refused(f"no comparison: the {which} inventory is not bytes")
    if not data:
        raise Refused(f"no comparison: the {which} inventory is empty")
    try:
        doc = json.loads(data.decode("utf-8"))
    except (UnicodeDecodeError, ValueError) as error:
        raise Refused(f"no comparison: the {which} inventory is unreadable: {error}") from None
    problem = k3_inventory.inventory_problem(doc)
    if problem is not None:
        raise Refused(f"no comparison: the {which} inventory is of another form: {problem}")
    return doc


def _shown(entry: Mapping | None) -> str:
    if entry is None:
        return "missing"
    return f"failed: {entry['error']}" if entry["state"] == "failed" else entry["state"]


def _projects() -> tuple[str, ...]:
    return tuple(project for project, _sources in k3_inventory.PROJECTS)


def compare_builds(
    base: bytes | None, head: bytes | None, added: Sequence[str], *, base_commit: str, head_commit: str
) -> BuildComparison:
    """k3's build comparison of the BASE and head inventories (module docstring), the head's added tests being
    ``added``. :class:`Refused` when no comparison can be made, in this order: a claimed commit not 40 hex or ``added``
    of another form; either inventory unreadable (:func:`read_inventory`) or of another commit than claimed; the eight
    required targets not exiting 0; a tool, configuration or missing-package error; checks that are not BASE's."""
    why = k3_inventory.targets_refusal(list(added))
    if why is not None:
        raise Refused(f"--added: {why}")
    docs = {}
    for which, data, claimed in (("BASE", base, base_commit), ("HEAD", head, head_commit)):
        if not isinstance(claimed, str) or not _COMMIT.fullmatch(claimed):
            raise Refused(f"the claimed {which} commit {claimed!r} is not 40 lower-case hex")
        doc = read_inventory(data, which)
        if doc["commit"] != claimed:
            raise Refused(f"no comparison: the {which} inventory is of commit {doc['commit']}, not the claimed {claimed}")
        docs[which] = doc
    for which, doc in docs.items():
        if doc["commands"]["required"]["exit"] != 0:
            raise Refused(f"no comparison: the eight required targets exited {doc['commands']['required']['exit']} "
                          f"at {which}")
    for which, doc in docs.items():
        if doc["tool_errors_total"]:
            shown = "; ".join(f"{e['command']}: {e['line']}" for e in doc["tool_errors"][:SHOWN_TOOL_LINES])
            raise Refused(f"no comparison: {doc['tool_errors_total']} tool, configuration or missing-package error "
                          f"line(s) at {which}: {shown}")
    base_doc, head_doc = docs["BASE"], docs["HEAD"]
    ran = [check["command"] for check in base_doc["checks"]]
    if base_doc["makefile_checks"] != ran:
        raise Refused(f"no comparison: BASE's test-suite/Makefile checks are {base_doc['makefile_checks']!r} and its "
                      f"build ran {ran!r}: the existing-check inventory is not BASE's")
    if [check["command"] for check in head_doc["checks"]] != ran:
        raise Refused(f"no comparison: the head ran the checks {[c['command'] for c in head_doc['checks']]!r}, not "
                      f"BASE's {ran!r}")
    refusals: list[str] = []
    for project in _projects():
        base_files, head_files = base_doc["projects"][project], head_doc["projects"][project]
        for path in sorted(base_files):
            if base_files[path]["state"] == "compiled" and (head_files.get(path) or {}).get("state") != "compiled":
                refusals.append(f"{path} compiles at BASE and is {_shown(head_files.get(path))} at HEAD")
    pairs = list(zip(base_doc["checks"], head_doc["checks"]))  # the same commands in the same order (above)
    refusals += [f"check `{check['command']}` passes at BASE and exits {at_head['exit']} at HEAD"
                 for check, at_head in pairs if check["exit"] == 0 and at_head["exit"] != 0]
    listed = head_doc["makefile_checks"]
    if isinstance(listed, dict):
        refusals.append(f"HEAD's test-suite/Makefile is not read: {listed['refused']}")
    else:
        refusals += [f"HEAD's test-suite/Makefile check `{command}` was not run: an unattempted check is never a pass"
                     for command in listed if command not in ran]
    attempted = {entry["target"]: entry for entry in head_doc["added"]}
    for target in added:
        if target not in attempted:
            refusals.append(f"added test {target} was not attempted at HEAD (its build's ADDED_TESTS: "
                            f"{' '.join(head_doc['added_tests']) or 'none'})")
    for target, entry in attempted.items():
        if target not in added:
            refusals.append(f"the HEAD build attempted {target}, which --added does not name")
        elif entry["state"] != "compiled":
            refusals.append(f"added test {target} is {_shown(entry)} at HEAD")
    base_suite, head_suite = base_doc["projects"]["test-suite"], head_doc["projects"]["test-suite"]
    for path in sorted(set(head_suite) - set(base_suite)):
        if head_suite[path]["state"] != "compiled":
            refusals.append(f"{path} is new at HEAD and is {_shown(head_suite[path])}")
    base_failures: list[str] = []
    for project in _projects():
        base_files, head_files = base_doc["projects"][project], head_doc["projects"][project]
        base_failures += [f"{path}: {_shown(base_files[path])} at BASE, {_shown(head_files.get(path))} at HEAD"
                          for path in sorted(base_files) if base_files[path]["state"] != "compiled"]
    base_failures += [f"check `{check['command']}`: exits {check['exit']} at BASE, {at_head['exit']} at HEAD"
                      for check, at_head in pairs if check["exit"]]
    return BuildComparison(not refusals, tuple(refusals), tuple(base_failures))


# --- negative_control -------------------------------------------------------------------------------------------------


class NegativeControl(NamedTuple):
    """``passed`` when both altered copies are refused naming their item and nothing else, and BASE's and the head's
    keep-going exits (``keep_going_exits``) are nonzero in each copy; ``file_refusals`` and ``check_refusals`` are the
    refusals each copy adds to the real comparison's; ``reasons`` say why the control fails, when it does."""

    passed: bool
    file: str
    file_refusals: tuple[str, ...]
    check: str
    check_refusals: tuple[str, ...]
    keep_going_exits: dict
    reasons: tuple[str, ...]


def negative_control(base: bytes | None, head: bytes | None, *, base_commit: str, head_commit: str) -> NegativeControl:
    """k3's negative control over the real inventories (module docstring): the first file (projects in order, paths
    sorted) compiled at BASE and at the head is removed from the head's copy, and the first check passing at both
    exits 1 in another copy; each copy, written by the helper's serializer, goes through :func:`compare_builds` with
    the head build's own ADDED_TESTS. :class:`Refused` when the real comparison cannot be made, or when no such file
    or check exists."""
    base_doc, head_doc = read_inventory(base, "BASE"), read_inventory(head, "HEAD")
    added = head_doc["added_tests"]
    real = compare_builds(base, head, added, base_commit=base_commit, head_commit=head_commit)
    lost = next(((project, path) for project in _projects() for path in sorted(base_doc["projects"][project])
                 if base_doc["projects"][project][path]["state"] == "compiled"
                 and (head_doc["projects"][project].get(path) or {}).get("state") == "compiled"), None)
    if lost is None:
        raise Refused("no file compiles at BASE and at HEAD: the negative control has none to make missing")
    failed = next((index for index, (check, at_head) in enumerate(zip(base_doc["checks"], head_doc["checks"]))
                   if check["exit"] == 0 and at_head["exit"] == 0), None)
    if failed is None:
        raise Refused("no check passes at BASE and at HEAD: the negative control has none to make failed")
    file_copy = copy.deepcopy(head_doc)
    del file_copy["projects"][lost[0]][lost[1]]
    check_copy = copy.deepcopy(head_doc)
    check_copy["checks"][failed]["exit"] = 1
    check = check_copy["checks"][failed]["command"]
    expected = {"file": (f"{lost[1]} compiles at BASE and is missing at HEAD",),
                "check": (f"check `{check}` passes at BASE and exits 1 at HEAD",)}
    got, exits, reasons = {}, {}, []
    for item, altered in (("file", file_copy), ("check", check_copy)):
        result = compare_builds(base, k3_inventory.dumps(altered), added, base_commit=base_commit, head_commit=head_commit)
        got[item] = tuple(refusal for refusal in result.refusals if refusal not in real.refusals)
        if result.passed or got[item] != expected[item]:
            reasons.append(f"the copy with the {item} lost adds the refusals {list(got[item])!r}, not "
                           f"{list(expected[item])!r}")
        exits[item] = {which: {name: doc["commands"][name]["exit"] for name in k3_inventory.KEEP_GOING}
                       for which, doc in (("BASE", base_doc), ("HEAD", altered))}
        for which, values in exits[item].items():
            if not any(values.values()):
                reasons.append(f"in the copy with the {item} lost, {which}'s keep-going exits are all 0: k3's negative "
                               "control keeps them nonzero")
    return NegativeControl(not reasons, lost[1], got["file"], check, got["check"], exits, tuple(reasons))


# --- the touched-proof audit ------------------------------------------------------------------------------------------


class Unread(ValueError):
    """A Rocq file whose sentences this audit does not read: the message names the line."""


class Sentence(NamedTuple):
    """One Rocq sentence: its first and last line, and its text with comments and strings blanked (newlines kept)."""

    start: int
    end: int
    text: str


#: The tokens the sentence reader stops at: comment marks, a string's quote, a run of dots, a newline.
_TOKEN = re.compile(r'\(\*|\*\)|"|\.+|\n')


def sentences(source: str) -> list[Sentence]:
    """The sentences of a Rocq file as Rocq's lexer ends them: a ``.`` (or ``...``) followed by a blank or the end, out
    of comments (nested; a string inside one is read as a string) and strings (``""`` is a quote). :class:`Unread` for
    a comment or string that does not end, or text after the last sentence."""
    out: list[Sentence] = []
    parts: list[str] = []
    start: int | None = None
    line, depth, pos, length = 1, 0, 0, len(source)
    string = quote_pair = False
    for match in _TOKEN.finditer(source):
        chunk = source[pos : match.start()]
        if chunk:
            if depth == 0 and not string:
                parts.append(chunk)
                if start is None and chunk.strip():
                    start = line
            else:
                parts.append(" " * len(chunk))
        token, pos = match.group(), match.end()
        if token == "\n":
            line += 1
            parts.append("\n")
            continue
        if quote_pair:
            quote_pair = False
            parts.append(" ")
            continue
        if string:
            if token == '"':
                if source.startswith('"', pos):
                    quote_pair = True
                else:
                    string = False
            parts.append(" " * len(token))
            continue
        if depth > 0:
            depth += 1 if token == "(*" else -1 if token == "*)" else 0
            string = token == '"'
            parts.append(" " * len(token))
            continue
        if token == "(*":
            depth = 1
            parts.append("  ")
            continue
        if token == '"':
            string = True
            start = line if start is None else start
            parts.append(" ")
            continue
        if token.startswith(".") and len(token) != 2 and (pos == length or source[pos].isspace()):
            parts.append(token)
            out.append(Sentence(line if start is None else start, line, "".join(parts)))
            parts, start = [], None
            continue
        parts.append(token)
        start = line if start is None else start
    rest = source[pos:]
    if depth > 0 or string:
        raise Unread(f"a {'string' if string else 'comment'} that does not end by the end of the file")
    if start is not None or rest.strip():
        raise Unread(f"line {start or line}: text after the last sentence")
    return out


#: Declarations that open a proof unless their sentence gives a body (a ``:=`` out of brackets).
THEOREMS = frozenset(("Theorem", "Lemma", "Corollary", "Proposition", "Fact", "Remark", "Property", "Example", "Goal"))
DEFINITIONS = frozenset(("Definition", "Fixpoint", "CoFixpoint", "Let", "Instance", "Function"))
#: The commands that end a proof; ``Proof <term>.`` ends one too.
CLOSERS = frozenset(("Qed", "Defined", "Admitted", "Abort", "Save"))
#: The closings of a closed proof term: ``:=`` is a declaration's body (a Program or Equations declaration's
#: obligations are read on their own).
CLOSED = frozenset(("Qed", "Defined", "Proof term", ":="))
#: Words before a declaration that change nothing this audit reads (``Program`` makes a definition's obligations).
MODIFIERS = frozenset(("Local", "Global", "Polymorphic", "Monomorphic", "Cumulative", "NonCumulative", "Private",
                       "Program"))
#: Commands that end an open proof by beginning outside it.
BOUNDARIES = frozenset(("Section", "Module", "End"))
_LEAD = re.compile(r"(?:\s+|[-+*]+|[{}])*")
_WORD = re.compile(r"[A-Za-z_][A-Za-z0-9_']*\??")
_NAME = re.compile(r"\s*(?:\([^)]*\)\s*)?([^\s:({\[|]+)")
_OF = re.compile(r"\bof\s+([^\s:.]+)")


class Head(NamedTuple):
    """What a sentence is: ``kind`` one of ``proof`` (opens a proof), ``body`` (a declaration closed by its body),
    ``obligations`` (a Program or Equations declaration whose obligations follow it), ``obligation`` (opens an
    obligation's proof; ``name`` the declaration it names, if any), ``admit`` (``Admit Obligations``), ``closer``,
    ``mark`` (``Proof.``, ``Proof using ...``, ``Proof with ...``), ``boundary`` or ``other``; ``word`` its command."""

    kind: str
    word: str
    name: str | None


_ASSIGN_TOKEN = re.compile(r"[^\W\d][\w']*|:=|[()\[\]{}]")


def _assigns(text: str) -> bool:
    """Whether ``text`` holds ``:=`` out of brackets that no ``let`` of the statement takes (``let x := v in``,
    ``let fix``, ``let '(p) := v in``): a declaration's body."""
    depth = lets = 0
    for token in _ASSIGN_TOKEN.findall(text):
        if token in ("(", "[", "{"):
            depth += 1
        elif token in (")", "]", "}"):
            depth -= 1
        elif depth == 0 and token == "let":
            lets += 1
        elif depth == 0 and token == ":=":
            if not lets:
                return True
            lets -= 1
    return False


def _name(text: str) -> str | None:
    match = _NAME.match(text)
    return match[1] if match else None


def classify(text: str) -> Head:
    """The :class:`Head` of a sentence's blanked text. Attributes (``#[...]``), control prefixes (``Time``,
    ``Instructions``, ``Redirect "..."``, ``Timeout <n>``) and :data:`MODIFIERS` are read past; ``Fail`` and
    ``Succeed`` run nothing that stays, so their sentences are ``other``."""
    rest = text[_LEAD.match(text).end() :]
    program = False
    while rest.startswith("#["):
        depth, close = 0, None
        for index, char in enumerate(rest[1:], 1):
            depth += 1 if char == "[" else -1 if char == "]" else 0
            if depth == 0:
                close = index
                break
        if close is None:
            raise Unread(f"an attribute that does not close: {rest[:80]!r}")
        program = program or bool(re.search(r"\bprogram\b", rest[2:close]))
        rest = rest[close + 1 :].lstrip()
    while True:
        match = _WORD.match(rest)
        word = match.group() if match else ""
        after = rest[match.end() :] if match else rest
        if word in ("Time", "Instructions", "Redirect") or word in MODIFIERS:
            program = program or word == "Program"
            rest = after.lstrip()
        elif word == "Timeout":
            rest = re.sub(r"^\s*\d+", "", after).lstrip()
        elif word in ("Fail", "Succeed"):
            return Head("other", word, None)
        else:
            break
    after = re.sub(r"\.+$", "", after.rstrip())
    words = after.split()
    if word in CLOSERS:
        return Head("closer", word, None)
    if word == "Proof":
        if not words or words[0] in ("using", "with"):
            return Head("mark", word, None)
        return Head("closer", "Proof term", None)
    if word == "Coercion" and ">->" in after:
        return Head("other", word, None)  # an existing function made a coercion: no proof
    if word in THEOREMS or word in DEFINITIONS or word == "Coercion":
        name = None if word == "Goal" else _name(after)
        if program and word in DEFINITIONS:
            return Head("obligations", f"Program {word}", name)
        if _assigns(after) and not (word == "Function" and re.search(r"\{\s*(?:measure|wf)\b", after)):
            return Head("body", word, name)
        return Head("proof", f"Program {word}" if program else word, name)
    if word == "Equations?":
        return Head("proof", word, _name(after))
    if word == "Equations":
        return Head("obligations", word, _name(after))
    if word == "Derive":
        # Derive ... SuchThat ... As name: a proof; Derive Signature, NoConfusion ... for ...: obligations may follow.
        return Head("proof" if "SuchThat" in words else "obligations", word, None)
    if word == "Add" and (words[:1] == ["Morphism"] or words[:2] == ["Parametric", "Morphism"]):
        return Head("proof", f"Add {' '.join(words[:words.index('Morphism') + 1])}", None)
    if word == "MetaRocq" and words[:1] == ["Run"]:
        # A template program's tmLemma leaves an obligation that a Next Obligation after it proves.
        return Head("obligations", "MetaRocq Run", None)
    if (word in ("Next", "Final") and words[:1] == ["Obligation"]) or (
            word == "Obligation" and words[:1] and words[0].isdigit()):
        match = _OF.search(after)
        return Head("obligation", f"Obligation {words[0]}" if word == "Obligation" else f"{word} Obligation",
                    match[1] if match else None)
    if word == "Admit" and words[:1] == ["Obligations"]:
        match = _OF.search(after)
        return Head("admit", "Admit Obligations", match[1] if match else None)
    if word in BOUNDARIES:
        return Head("boundary", word, None)
    return Head("other", word, None)


class Proof(NamedTuple):
    """One declaration or obligation of a Rocq file: ``kind`` (its command), ``name`` (an obligation's: its
    declaration's), ``index`` (an obligation's number in its declaration, else 0), its first and last line,
    ``closing`` (a closer, ``Proof term``, ``:=``, or ``open: <why>``) and, for an obligation or an ``Admit
    Obligations``, ``owner``: the position of its declaration in the list."""

    kind: str
    name: str | None
    index: int
    start: int
    end: int
    closing: str
    owner: int | None


def read_proofs(source: str) -> list[Proof]:
    """Every declaration, proof and obligation of a Rocq file, in order (:class:`Proof`). A proof is open from its
    declaration to its closer; a declaration, obligation or boundary that begins first leaves it ``open``, and so does
    the end of the file. An obligation belongs to the declaration it names (``of``), else to the last Program or
    Equations declaration. :class:`Unread` for a closer or ``Proof`` with no proof open, or an obligation of no
    declaration read: a form of proof this reader does not know."""
    out: list[Proof] = []
    owners: list[int] = []
    counts: dict[int, int] = {}
    current: dict | None = None
    last = 0

    def owner_of(head: Head, line: int) -> int:
        found = [i for i in owners if head.name is None or out[i].name == head.name]
        if not found:
            raise Unread(f"line {line}: {head.word} of no Program or Equations declaration read before it")
        return found[-1]

    for sentence in sentences(source):
        head = classify(sentence.text)
        if current is not None:
            if head.kind == "closer":
                out.append(Proof(**current, end=sentence.end, closing=head.word))
                current, last = None, sentence.end
                continue
            if head.kind in ("other", "mark"):
                last = sentence.end
                continue
            out.append(Proof(**current, end=last,
                             closing=f"open: {head.word} at line {sentence.start} begins before it closes"))
            current = None
        if head.kind in ("closer", "mark"):
            raise Unread(f"line {sentence.start}: {head.word} with no proof open that this audit read")
        if head.kind == "proof":
            current = dict(kind=head.word, name=head.name, index=0, start=sentence.start, owner=None)
        elif head.kind in ("body", "obligations"):
            out.append(Proof(head.word, head.name, 0, sentence.start, sentence.end, ":=", None))
            if head.kind == "obligations":
                owners.append(len(out) - 1)
        elif head.kind == "obligation":
            owner = owner_of(head, sentence.start)
            counts[owner] = counts.get(owner, 0) + 1
            current = dict(kind=head.word, name=out[owner].name, index=counts[owner], start=sentence.start, owner=owner)
        elif head.kind == "admit":
            owner = owner_of(head, sentence.start)
            out.append(Proof(head.word, out[owner].name, 0, sentence.start, sentence.end, "Admitted", owner))
        last = sentence.end
    if current is not None:
        out.append(Proof(**current, end=last, closing="open: the file ends before it closes"))
    return out


class TouchedProof(NamedTuple):
    """A touched proof or obligation: its file, first line, what it is (``Lemma foo``, ``obligation 2 of bar``) and
    its closing."""

    path: str
    line: int
    what: str
    closing: str


class SourceAudit(NamedTuple):
    """``refusals`` (empty: passed), each naming its file and line; ``proofs``: each touched proof and obligation with
    its closing; ``extractions``: the added extraction directives, each trusted code that the record must list with its
    ``trans_memo`` test (5.7 rows 18 and 19), for the reviewer."""

    passed: bool
    refusals: tuple[str, ...]
    proofs: tuple[TouchedProof, ...]
    extractions: tuple


def _what(proof: Proof) -> str:
    name = proof.name or "(no name)"
    if proof.kind == "Admit Obligations":
        return f"Admit Obligations of {name}"
    if proof.owner is not None:
        return f"obligation {proof.index} of {name} ({proof.kind})"
    return f"{proof.kind} {name}"


def touched(proofs: Sequence[Proof], change: xr.HeadChanges) -> list[int]:
    """The positions of the proofs whose span holds a changed line of ``change`` (an added line, or a removal after one
    of its lines: a removed closer leaves the span ending on the line before it), and of every obligation and ``Admit
    Obligations`` of a touched declaration, in order."""
    hit = {i for i, proof in enumerate(proofs)
           if any(proof.start <= n <= proof.end for n in change.added | change.removed_after)}
    hit |= {i for i, proof in enumerate(proofs) if proof.owner in hit}
    return sorted(hit)


def audit_source(diff_text: str, head_tree: Callable[[str], str | None]) -> SourceAudit:
    """k3's source audit (module docstring) of ``diff_text`` (``git diff BASE..HEAD``'s form) and the head's files
    (``head_tree(path)``: a file's text, None when the head has no such file). :class:`x4_record.Refused` for a diff
    of another form."""
    rules = xr.diff_rules(diff_text)
    changes = xr.head_changes(diff_text)
    refusals = [f"{line.path}:{line.number}: an added line holds Admitted, admit, Axiom, Parameter or Conjecture: "
                f"{line.text.strip()}" for line in rules.holes]
    refusals += [f"{xr.QUOTER}: " + (f"line {line.number} changes ({line.sign}): " if line.sign != "h" else
                                     "its change's header: ") + line.text.strip() for line in rules.quoter]
    proofs: list[TouchedProof] = []
    for path in sorted(path for path in changes if path.endswith(".v")):
        source = head_tree(path)
        if source is None:
            refusals.append(f"{path}: the diff changes it and the head has no such file")
            continue
        try:
            read = read_proofs(source)
        except Unread as why:
            refusals.append(f"{path}: not read: {why}")
            continue
        for index in touched(read, changes[path]):
            proof = read[index]
            proofs.append(TouchedProof(path, proof.start, _what(proof), proof.closing))
            if proof.closing not in CLOSED:
                refusals.append(f"{path}:{proof.start}: {_what(proof)} closes with {proof.closing}")
    return SourceAudit(not refusals, tuple(refusals), tuple(proofs), rules.extractions)


# --- jj, for audit ----------------------------------------------------------------------------------------------------


def _jj(run: Callable, repo: Path, *args: str) -> str:
    """One read of the jj repository at ``repo``, never of its working copy (``--ignore-working-copy``)."""
    argv = ["jj", "--ignore-working-copy", "--no-pager", "--color=never", "-R", str(repo), *args]
    what = f"jj {' '.join(args)} in {repo}"
    try:
        done = run(argv, capture_output=True, timeout=JJ_SECONDS, stdin=subprocess.DEVNULL, cwd=repo)
    except subprocess.TimeoutExpired:
        raise Refused(f"{what}: no answer in {JJ_SECONDS} s") from None
    except OSError as error:
        raise Refused(f"{what}: jj did not run: {error}") from None
    if done.returncode != 0:
        lines = [line for line in done.stderr.decode("utf-8", "replace").splitlines() if line.strip()]
        raise Refused(f"{what} exited {done.returncode}: {lines[-1] if lines else 'no message'}")
    try:
        return done.stdout.decode("utf-8")
    except UnicodeDecodeError:
        raise Refused(f"{what} printed other than UTF-8") from None


def _fileset(path: str) -> str:
    return 'root-file:"' + path.replace("\\", "\\\\").replace('"', '\\"') + '"'


def jj_tree(run: Callable, repo: Path, head: str) -> Callable[[str], str | None]:
    """``head_tree`` of :func:`audit_source` over commit ``head``: ``jj file list`` names the file or nothing (no such
    file: None), then ``jj file show`` gives its text."""

    def read(path: str) -> str | None:
        listed = _jj(run, repo, "file", "list", "-r", head, _fileset(path))
        if listed == "":
            return None
        if listed != f"{path}\n":
            raise Refused(f"jj file list -r {head} of {path} printed {listed[:200]!r}")
        return _jj(run, repo, "file", "show", "-r", head, _fileset(path))

    return read


# --- the test-suite Print Assumptions lines ---------------------------------------------------------------------------

#: The qualifiers :func:`compare_assumption_lines` drops, in an axiom's name and type alike, and no other: Rocq prints
#: ``PrimInt63.int`` or ``int`` by what the printing file imports. A qualifier is whole when no identifier character,
#: ``'`` or ``.`` comes before it: ``PrimStringAxioms.``, ``Uint63Axioms.`` and the ``PrimInt63.`` of
#: ``Corelib.Numbers.Cyclic.Int63.PrimInt63.sub`` are kept.
PRIMITIVE_QUALIFIER = re.compile(r"(?<![\w'.])(?:PrimInt63|PrimString|PrimFloat)\.")
_AXIOMS = "Axioms:"
_CLOSED = "Closed under the global context"
#: An axiom entry's first line (Rocq's printer): its name, `` :``, then its type or the end of the line.
_AXIOM_ENTRY = re.compile(r"[^\s:()]+ :(?: .*)?")
#: A flagged entry, its lines joined: the flags of BET-1402's ``axioms.FLAGS`` (Rocq's printer).
_FLAGGED_ENTRY = re.compile(r"[^\s:()]+ (?:is assumed to be guarded|is assumed to be positive|relies on an unsafe "
                            r"hierarchy|relies on definitional UIP|has an opaque proof not checked by the kernel)\.")


class LogAssumptions(NamedTuple):
    """What :func:`compare_assumption_lines` reads of one log: its ``Axioms:`` blocks and its ``Closed under the
    global context`` blocks (counts), and each axiom line it prints with the log's line number of its first print."""

    blocks: int
    closed: int
    lines: dict[str, int]


class AssumptionLines(NamedTuple):
    """``passed`` when every axiom line of the head log is one the BASE log prints; ``extra``: each head line BASE
    does not print, ``(the head log's line number of its first print, the line)``, in the head log's order; what each
    log holds."""

    passed: bool
    extra: tuple[tuple[int, str], ...]
    base: LogAssumptions
    head: LogAssumptions


def _log_assumptions(data: bytes | None, which: str) -> LogAssumptions:
    """The :class:`LogAssumptions` of ``which`` log (its bytes; None when absent). :class:`Refused` for a log absent,
    empty or not UTF-8, one that prints no ``Print Assumptions`` result, or an ``Axioms:`` followed by no entry."""
    if data is None:
        raise Refused(f"no comparison: the {which} log is absent")
    if not isinstance(data, bytes):
        raise Refused(f"no comparison: the {which} log is not bytes")
    if not data:
        raise Refused(f"no comparison: the {which} log is empty")
    try:
        lines = data.decode("utf-8").split("\n")
    except UnicodeDecodeError as error:
        raise Refused(f"no comparison: the {which} log is not UTF-8: {error}") from None
    found: dict[str, int] = {}
    blocks = closed = 0
    index = 0
    while index < len(lines):
        line = lines[index]
        index += 1
        if line == _CLOSED:
            closed += 1
        if line != _AXIOMS:
            continue
        blocks += 1
        header, entries = index, 0
        while index < len(lines) and lines[index][:1].strip():  # an entry starts at a line's first column
            end = index + 1
            while end < len(lines) and lines[end].startswith(" ") and lines[end].strip():
                end += 1
            joined = " ".join(" ".join(lines[index:end]).split())
            if not (_AXIOM_ENTRY.fullmatch(lines[index]) or _FLAGGED_ENTRY.fullmatch(joined)):
                break
            found.setdefault(PRIMITIVE_QUALIFIER.sub("", joined), index + 1)
            entries += 1
            index = end
        if not entries:
            raise Refused(f"no comparison: the {which} log's `Axioms:` at line {header} is followed by no axiom line: "
                          "the log is cut or interleaved there")
    if not blocks and not closed:
        raise Refused(f"no comparison: the {which} log prints no Print Assumptions result (no `Axioms:` block and no "
                      f"`{_CLOSED}` line)")
    return LogAssumptions(blocks, closed, found)


def compare_assumption_lines(base: bytes | None, head: bytes | None) -> AssumptionLines:
    """k3's reader gate of the ``Print Assumptions`` results in two Rocq compile logs (``base`` and ``head``: their
    bytes, None when absent): passes only when every axiom line the head log prints is one the BASE log prints,
    anywhere in it (no line is tied to a file or a root, and how often a line is printed counts for nothing).

    Each block is ``Axioms:`` then its entries: an axiom ``<name> : <type>``, or a flagged entry (``<name> is assumed
    to be guarded.`` and the other flags of :data:`_FLAGGED_ENTRY`), each with the indented lines that continue it. The
    block ends at the first line that starts no entry; ``Section Variables:`` and ``Theory:`` sections are not read.
    An entry is one axiom line: its lines joined, each run of blanks one space, and each whole ``PrimInt63.``,
    ``PrimString.`` or ``PrimFloat.`` qualifier dropped, in its name and its type (:data:`PRIMITIVE_QUALIFIER`), no
    other prefix: ``PrimInt63.int : Set`` and ``int : Set`` are the same line, and so are ``PrimFloat.of_uint63 :
    PrimInt63.int -> PrimFloat.float`` and ``PrimFloat.of_uint63 : int -> PrimFloat.float``; ``Uint63Axioms.eqb_refl``
    and ``eqb_refl``, or ``Corelib.Numbers.Cyclic.Int63.PrimInt63.sub`` and ``PrimInt63.sub``, are not. Because the
    three qualifiers are dropped inside types too, ``PrimInt63.compare`` and ``PrimString.compare`` (and any name the
    three libraries share) read the same there, so a head line that differs from a BASE line only by which of those
    libraries a type names passes.

    A log with no ``Axioms:`` block but ``Closed under the global context`` lines prints no axiom line, so it passes
    against any BASE log that is read. :class:`Refused` (never a pass), BASE's log first: a log absent, empty or not
    UTF-8; one that prints neither an ``Axioms:`` block nor a ``Closed under the global context`` line; an ``Axioms:``
    followed by no entry (the log is cut or interleaved there).

    A ``make -j`` log interleaves the output of several Rocq processes: another process's line can end a block early,
    so that the entries after it are not read, or continue an entry, so that its line is one BASE does not print. A
    single-target log (``make -C test-suite -f Makefile.rocq TIMED=1 <target>.vo``, one Rocq process at a time) is the
    authoritative input."""
    base_read = _log_assumptions(base, "BASE")
    head_read = _log_assumptions(head, "HEAD")
    extra = tuple((number, line) for line, number in head_read.lines.items() if line not in base_read.lines)
    return AssumptionLines(not extra, extra, base_read, head_read)


def _counts(read: LogAssumptions) -> str:
    return f"{read.blocks} `Axioms:` blocks, {read.closed} closed blocks, {len(read.lines)} distinct axiom lines"


# --- the command line -------------------------------------------------------------------------------------------------


def _read_file(path: Path) -> bytes | None:
    try:
        return path.read_bytes()
    except FileNotFoundError:
        return None
    except OSError as error:
        raise Refused(f"{path} cannot be read: {error}") from None


def _parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(prog="k3.py", description=__doc__.split("\n\n")[0], allow_abbrev=False)
    commands = parser.add_subparsers(dest="command", required=True)
    for name in ("compare", "negative-control"):
        command = commands.add_parser(name, allow_abbrev=False)
        for side in ("base", "head"):
            command.add_argument(f"--{side}", type=Path, required=True, help=f"the {side} build's {INVENTORY}")
            command.add_argument(f"--{side}-commit", required=True, help=f"the {side} commit (40 hex) it must be of")
        if name == "compare":
            command.add_argument("--added", nargs="*", default=[], metavar="TARGET",
                                 help="the head build's ADDED_TESTS: the .vo targets of test-suite/ the change adds")
    audit = commands.add_parser("audit", allow_abbrev=False)
    audit.add_argument("--base", required=True, help="BASE (40 hex)")
    audit.add_argument("--head", required=True, help="HEAD (40 hex)")
    audit.add_argument("--repo", type=Path, required=True, help="the jj repository that holds both")
    assumptions = commands.add_parser("assumptions", allow_abbrev=False)
    assumptions.add_argument("--base", type=Path, required=True, help="BASE's guard.sh output folder")
    assumptions.add_argument("--head", type=Path, required=True, help="the head's guard.sh output folder")
    suite = commands.add_parser("test-assumptions", allow_abbrev=False)
    suite.add_argument("--base", type=Path, required=True,
                       help="BASE's Rocq compile log (single-target: a make -j log interleaves processes)")
    suite.add_argument("--head", type=Path, required=True, help="the head's Rocq compile log (single-target)")
    return parser


def main(argv: list[str] | None = None, *, run: Callable = subprocess.run, out=None) -> int:
    args = _parser().parse_args(argv)
    out = out or sys.stdout

    def say(line: str) -> None:
        print(line, file=out, flush=True)

    try:
        if args.command == "compare":
            result = compare_builds(_read_file(args.base), _read_file(args.head), args.added,
                                    base_commit=args.base_commit, head_commit=args.head_commit)
            say(f"k3 build comparison of BASE {args.base_commit} and HEAD {args.head_commit}: "
                + ("passed" if result.passed else "refused"))
            for line in result.refusals:
                say(f"  refused: {line}")
            for line in result.base_failures:
                say(f"  BASE failure (kept, refuses nothing): {line}")
            return 0 if result.passed else 1
        if args.command == "negative-control":
            control = negative_control(_read_file(args.base), _read_file(args.head), base_commit=args.base_commit,
                                       head_commit=args.head_commit)
            say("k3 negative control: " + ("passed: both altered copies are refused" if control.passed else "failed"))
            say(f"  copy 1, {control.file} missing at HEAD: refused {list(control.file_refusals)!r}")
            say(f"  copy 2, check `{control.check}` exits 1 at HEAD: refused {list(control.check_refusals)!r}")
            say(f"  keep-going exits of each copy: {json.dumps(control.keep_going_exits, sort_keys=True)}")
            for line in control.reasons:
                say(f"  failed: {line}")
            say("  the inventories given are read, never written")
            return 0 if control.passed else 1
        if args.command == "audit":
            for side in ("base", "head"):
                if not _COMMIT.fullmatch(getattr(args, side)):
                    raise Refused(f"--{side} {getattr(args, side)!r} is not 40 lower-case hex")
            repo = args.repo.resolve()
            diff = _jj(run, repo, "diff", "--git", "--from", args.base, "--to", args.head)
            audit = audit_source(diff, jj_tree(run, repo, args.head))
            say(f"k3 source audit of {args.base}..{args.head}: " + ("passed" if audit.passed else "refused"))
            for proof in audit.proofs:
                say(f"  touched: {proof.path}:{proof.line}: {proof.what} closes with {proof.closing}")
            for line in audit.extractions:
                say(f"  extraction directive, trusted code (the record lists it with its trans_memo test, 5.7 rows 18 "
                    f"and 19): {line.path}:{line.number}: {line.text.strip()}")
            for line in audit.refusals:
                say(f"  refused: {line}")
            return 0 if audit.passed else 1
        if args.command == "test-assumptions":
            lines = compare_assumption_lines(_read_file(args.base), _read_file(args.head))
            say(f"k3 test-suite Print Assumptions lines of HEAD {args.head} against BASE {args.base}: "
                + ("passed: every axiom line HEAD prints, BASE prints" if lines.passed else "refused"))
            say(f"  HEAD: {_counts(lines.head)}; BASE: {_counts(lines.base)}")
            for number, line in lines.extra:
                say(f"  only at HEAD, line {number}: {line}")
            return 0 if lines.passed else 1
        result = xr.compare_assumptions(args.base, args.head)
        say(f"k3 Print Assumptions of the roots, {args.base} against {args.head}: "
            + ("passed: the same roots and names" if result.passed else "refused"))
        for name in result.only_head:
            say(f"  only at HEAD: {name}")
        for name in result.only_base:
            say(f"  only at BASE: {name}")
        if result.roots is not None:
            say(f"  the roots differ: BASE {', '.join(result.roots[0])}; HEAD {', '.join(result.roots[1])}")
        return 0 if result.passed else 1
    except (Refused, xr.Refused) as refusal:
        say(f"refused: {refusal}")
        return 1


if __name__ == "__main__":
    sys.exit(main())
