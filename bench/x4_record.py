"""The rules of BET-2428's record (plan.md v20, 5.5 to 5.9; T9): pure functions over plain data, each with its rule
table as its test in ``test_x4_record.py``.

- :func:`l2_margin` and :func:`packed_seconds`, :func:`machine_note` (5.6): the facts for the price.
- :func:`diff_rules` and :func:`added_extractions` (5.7, last paragraph; 5.8): k3's line checks over ``git diff
  BASE..HEAD``; :func:`head_changes`: the changed lines of each file at the head, for k3's touched-proof audit
  (``bench/k3.py``).
- :func:`compare_assumptions` (5.8): ``Print Assumptions`` of the checker's roots, two ``guard.sh`` outputs, read by
  BET-1402's own reader (``axioms.py`` through ``bench/bet1402.py``).
- :func:`check_forged` (5.9): the 111 forged cases that F checked on H1, F's reads against the head's.
- :func:`check_record` (5.7): the record's own check, before it is uploaded.
- :func:`row17_evidence` (5.5): row 17's evidence, in the shape BET-2432's ``goal.object_outcome`` takes.

BET-2432 has not merged, so the two functions of its drivers that :func:`check_record` needs are injected callables.
The pending ``goal.object_outcome`` takes a local ``run_dir`` plus ``pins``, ``answers``, ``cases``, ``jobs_dir``,
``baseline``, goal limits, optional ``special_evidence`` and ``bet2433``. Its result has ``row``, ``outcomes``,
``reason`` and ``evidence`` (``run``, ``subject``, and, when the reader reached it, ``identity`` with checker/commit).
The drivers' pod-hours over ``results/BET-2428/jobs/`` are passed as a bound callable of no argument.
The pre-drivers figure is
``ledger.budget_snapshot``'s spent hours, also passed bound. No function here reads the bucket or reaches a cluster,
and none runs a command but ``bench/bet1402.py``'s ``git rev-parse`` check of the checkout that BET-1402's modules
(``axioms``, ``runner``, ``submit``) come from: every other input is data its caller read.

The record (``x4-result.md``'s data) is one JSON document: :data:`RECORD_KEYS`; ``objects`` maps each object of
``answers/r188/objects.json`` to :data:`OBJECT_KEYS`, whose ``f_row`` and ``head_row`` each hold :data:`ROW_FIELDS`.
"""

from __future__ import annotations

import hashlib
import json
import math
import posixpath
import re
from collections.abc import Callable, Mapping, Sequence
from fractions import Fraction
from pathlib import Path
from typing import NamedTuple

import bet1402
import capture_diagnostics
import check_run
import publication

# --- 5.6: the facts for the price -------------------------------------------------------------------------------------

#: L2, the kernel-check allowance of the honesty grade (BET-1402's record v12, section 6, line 1275; spec v4, R5).
L2_SECONDS = 6_603


class Refused(ValueError):
    """An input of a rule is absent or of another form: the message names it."""


class Margin(NamedTuple):
    """``seconds`` (exact) is the margin against L2; ``bound`` is ``"at most"`` when the CPU seconds are a lower bound
    (the run met its cap), else None."""

    seconds: Fraction
    bound: str | None


def _exact(value: object, what: str) -> Fraction:
    """A finite, non-negative number (:func:`_number`) as an exact fraction of its decimal text; :class:`Refused`
    otherwise."""
    if not _number(value):
        raise Refused(f"{what} is {value!r}: not a number of seconds")
    return Fraction(str(value))


def l2_margin(cpu_seconds: object, censored: object) -> Margin:
    """5.6: 6,603 s less the object's CPU seconds; for a run that met its cap (``censored``) the CPU seconds are a
    lower bound, so the margin is at most that. :class:`Refused` (``the row is not complete``) for CPU seconds absent
    or not a number, or ``censored`` not a bool."""
    if not isinstance(censored, bool):
        raise Refused(f"the row is not complete: censored is {censored!r}, not a bool")
    try:
        cpu = _exact(cpu_seconds, "the CPU seconds")
    except Refused as refusal:
        raise Refused(f"the row is not complete: {refusal}") from None
    return Margin(L2_SECONDS - cpu, "at most" if censored else None)


class Packed(NamedTuple):
    """The largest load of the packing, exact; ``lower_bound`` when a wall packed is a lower bound."""

    seconds: Fraction
    lower_bound: bool


def _count(value: object, what: str) -> int:
    if isinstance(value, bool) or not isinstance(value, int) or value <= 0:
        raise Refused(f"{what} is {value!r}: not a positive whole number")
    return value


def packed_seconds(walls: Mapping[str, Mapping], expected_count: object, processes: object = 16) -> Packed:
    """5.6: the walls (``{object: {"wall_seconds", "censored"}}``) sorted longest first (ties by object name), each
    placed on the process with the least load so far (ties: the lowest process), the result the largest load
    (longest-processing-time first, BET-1402's record v12, section 6). A censored wall makes the result a lower
    bound. :class:`Refused` for ``processes`` or ``expected_count`` not positive, a count of walls other than
    ``expected_count`` (naming both), and a wall absent or not a number (naming its object)."""
    processes = _count(processes, "processes")
    expected_count = _count(expected_count, "expected_count")
    if not isinstance(walls, Mapping):
        raise Refused("the walls are not a mapping of object to wall")
    if len(walls) != expected_count:
        raise Refused(f"{len(walls)} walls, expected_count {expected_count}")
    timed = []
    bound = False
    for name in sorted(walls):
        entry = walls[name]
        if not isinstance(entry, Mapping) or set(entry) != {"wall_seconds", "censored"} or not isinstance(entry["censored"], bool):
            raise Refused(f"{name}: its wall is not {{wall_seconds, censored}}")
        try:
            timed.append((_exact(entry["wall_seconds"], f"{name}'s wall"), name))
        except Refused as refusal:
            raise Refused(str(refusal)) from None
        bound = bound or entry["censored"]
    loads = [Fraction(0)] * processes
    for wall, _name in sorted(timed, key=lambda item: (-item[0], item[1])):
        least = min(range(processes), key=lambda index: (loads[index], index))
        loads[least] += wall
    return Packed(max(loads), bound)


#: Instance types that name no machine: F's rows write ``unknown`` where BET-1402's Job record holds null, and
#: ``check_run`` writes :data:`check_run.NOT_SERVED` where the metadata server does not answer.
_NO_TYPE = (None, "", "unknown", check_run.NOT_SERVED)


def machine_note(f_row: Mapping, head_row: Mapping) -> str:
    """C3, 5.6: ``same`` when both instance types are present and equal, ``differs: <F's>, <head's>`` when both are
    present and differ, ``unknown`` when either is absent (an unknown type is never an equal one). :class:`Refused`
    for a type that is neither text nor absent."""
    types = []
    for which, row in (("F's", f_row), ("the head's", head_row)):
        value = row.get("instance_type") if isinstance(row, Mapping) else None
        if value not in _NO_TYPE and not isinstance(value, str):
            raise Refused(f"{which} instance type {value!r} is not text")
        types.append(None if value in _NO_TYPE else value)
    if None in types:
        return "unknown"
    return "same" if types[0] == types[1] else f"differs: {types[0]}, {types[1]}"


# --- 5.7, 5.8: the diff's lines ---------------------------------------------------------------------------------------

QUOTER = "template-rocq/src/quoter.ml"
#: A Rocq extraction directive that gives a constant or an inductive OCaml code (``Extract Constant``, ``Extract
#: Inlined Constant``, ``Extract Inductive``, ``Extract Foreign Constant``, ...): the word ``Extract`` (never
#: ``Extraction ...``, whose commands change no value). A directive split over lines starts on its ``Extract`` line.
_EXTRACT = re.compile(r"\bExtract\b")
#: A library of such directives that a ``Require`` brings in (``ExtrOcamlBasic``, ``ExtrOCamlInt63``,
#: ``MR_ExtrOCamlZPosInt``): a word holding ``ExtrOcaml`` or ``ExtrOCaml``.
_EXTRACT_LIBRARY = re.compile(r"\b\w*Extr(?:Ocaml|OCaml)\w*\b")
#: k3's holes, each a whole word: ``Admitted``, ``admit``, and the assumption commands ``Axiom``, ``Parameter`` with
#: their other spellings (``Axioms``, ``Parameters``, ``Conjecture``, ``Conjectures``).
_HOLE = re.compile(r"\b(?:Admitted|admit|Axioms?|Parameters?|Conjectures?)\b")
_HUNK = re.compile(r"@@ -(\d+)(?:,(\d+))? \+(\d+)(?:,(\d+))? @@.*")
#: The header lines git prints between ``diff --git`` and the first hunk (``git diff``'s "extended header lines").
_HEADER_WORDS = (
    "index ", "old mode ", "new mode ", "deleted file mode ", "new file mode ", "similarity index ",
    "dissimilarity index ", "rename from ", "rename to ", "copy from ", "copy to ", "Binary files ",
)


class DiffLine(NamedTuple):
    """One line a rule names: its file, ``+`` (added; ``number`` in the new file), ``-`` (removed; in the old file)
    or ``h`` (a header line of the file's change: a rename, a deletion, a mode or binary change; ``number`` 0)."""

    path: str
    sign: str
    number: int
    text: str


class DiffRules(NamedTuple):
    """k3's lists: the added extraction directives (:func:`added_extractions`), the added lines holding a hole, the
    changed lines of ``template-rocq/src/quoter.ml``, and the files the diff adds (``new file mode``)."""

    extractions: tuple[DiffLine, ...]
    holes: tuple[DiffLine, ...]
    quoter: tuple[DiffLine, ...]
    new_files: tuple[str, ...]


def _unquote(path: str) -> str:
    """A path as git prints it: plain, or C-quoted (``"..."`` with ``\\\\``, ``\\"``, ``\\t``, ``\\n`` and octal
    escapes) when it holds special bytes."""
    if not path.startswith('"'):
        return path
    if len(path) < 2 or not path.endswith('"'):
        raise Refused(f"a quoted path that does not end: {path}")
    out, body, index = bytearray(), path[1:-1], 0
    simple = {"\\": b"\\", '"': b'"', "t": b"\t", "n": b"\n", "a": b"\a", "b": b"\b", "f": b"\f", "r": b"\r", "v": b"\v"}
    while index < len(body):
        char = body[index]
        if char != "\\":
            out += char.encode("utf-8")
            index += 1
            continue
        nxt = body[index + 1 : index + 2]
        if nxt in simple:
            out += simple[nxt]
            index += 2
        elif re.fullmatch(r"[0-7]{3}", body[index + 1 : index + 4]):
            out.append(int(body[index + 1 : index + 4], 8))
            index += 4
        else:
            raise Refused(f"a quoted path with an escape git does not write: {path}")
    return out.decode("utf-8", "replace")


def _side(text: str, prefix: str) -> str | None:
    """The path of a ``---``/``+++`` line's rest (``a/<path>``, ``b/<path>``, or ``/dev/null``: None)."""
    text = text.split("\t", 1)[0] if not text.startswith('"') else text
    if text == "/dev/null":
        return None
    path = _unquote(text)
    if not path.startswith(prefix):
        raise Refused(f"a file name without its {prefix} prefix: {text}")
    return path[len(prefix) :]


def _git_line_path(rest: str) -> str | None:
    """The path of ``diff --git a/<p> b/<p>`` when both halves name one path; None when they differ (a rename, whose
    ``rename to`` or ``+++`` line names it)."""
    if rest.startswith('"'):
        return None
    length = (len(rest) - 5) // 2
    path = rest[2 : 2 + length]
    return path if length > 0 and rest == f"a/{path} b/{path}" else None


class _Event(NamedTuple):
    """One line of a file's change that :func:`_walk` reads: a hunk line (``sign`` ``+`` or ``-``) or an extended
    header line (``sign`` ``h``, ``word`` its header word). ``path`` is the file (its new name, its old one for a
    deletion); on a hunk line ``head`` is its name at the head, None when the diff deletes it (``+++ /dev/null``);
    ``names`` every name the change gives it. ``old_no``/``new_no`` count the old and new file's lines read so far (a
    ``-`` line sits after head line ``new_no``)."""

    path: str | None
    head: str | None
    names: frozenset
    sign: str
    word: str | None
    old_no: int
    new_no: int
    text: str


def _walk(diff_text: object):
    """The changed lines and header lines of a unified diff as ``git diff`` prints it (``jj diff --git`` prints the
    same form), in order; the one reader of that form that :func:`diff_rules` and :func:`head_changes` share.
    :class:`Refused`, naming the line, for any line that is not of git's diff form."""
    if not isinstance(diff_text, str):
        raise Refused("the diff is not text")
    lines = diff_text.split("\n")
    if lines and lines[-1] == "":
        lines.pop()
    path: str | None = None
    head: str | None = None
    old: str | None = None
    names: frozenset = frozenset()
    old_left = new_left = old_no = new_no = 0
    in_file = False
    for number, line in enumerate(lines, 1):
        if old_left > 0 or new_left > 0:
            sign, text = line[:1], line[1:]
            if sign == "\\":
                continue
            if sign not in (" ", "+", "-") or (sign != "+" and old_left == 0) or (sign != "-" and new_left == 0):
                raise Refused(f"diff line {number} is not a line of its hunk: {line[:200]}")
            if sign != "+":
                old_left, old_no = old_left - 1, old_no + 1
            if sign != "-":
                new_left, new_no = new_left - 1, new_no + 1
            if sign != " ":
                yield _Event(path, head, names, sign, None, old_no, new_no, text)
            continue
        if line.startswith("\\"):
            continue
        if line.startswith("diff --git "):
            path = head = _git_line_path(line[len("diff --git ") :])
            names, old, in_file = (frozenset({path}) if path is not None else frozenset()), None, True
            continue
        if not in_file:
            raise Refused(f"diff line {number} comes before any 'diff --git' line: {line[:200]}")
        if line.startswith("--- "):
            old = _side(line[4:], "a/")
            names |= {old} - {None}
            continue
        if line.startswith("+++ "):
            new = _side(line[4:], "b/")
            names |= {new} - {None}
            path = new if new is not None else old
            head = new
            continue
        match = _HUNK.fullmatch(line)
        if match:
            old_left = 1 if match[2] is None else int(match[2])
            new_left = 1 if match[4] is None else int(match[4])
            old_no = int(match[1]) - (1 if old_left else 0)
            new_no = int(match[3]) - (1 if new_left else 0)
            continue
        word = next((word for word in _HEADER_WORDS if line.startswith(word)), None)
        if word is None:
            raise Refused(f"diff line {number} is not of git's diff form: {line[:200]}")
        if word in ("rename from ", "copy from "):
            names |= {_unquote(line[len(word) :])}
        elif word in ("rename to ", "copy to "):
            path = head = _unquote(line[len(word) :])
            names |= {path}
        elif word == "new file mode " and path is None:
            raise Refused(f"diff line {number}: a new file whose name the 'diff --git' line does not give")
        yield _Event(path, head, names, "h", word, 0, 0, line)
    if old_left > 0 or new_left > 0:
        raise Refused("the diff ends inside a hunk")


def diff_rules(diff_text: object) -> DiffRules:
    """5.7's last paragraph, k3's line checks over a unified diff as ``git diff`` prints it: the added lines of each
    ``.v`` file that hold an extraction directive (:data:`_EXTRACT`, :data:`_EXTRACT_LIBRARY`; also inside a comment:
    the reviewer reads it), the added lines of each ``.v`` file that hold a hole (:data:`_HOLE`), each changed line of
    ``template-rocq/src/quoter.ml`` (and each header line of a change of that file: a rename, a copy, a deletion, a
    mode or a binary change), and the files the diff adds. An empty text (the diff of a commit against itself) gives
    four empty lists. :class:`Refused`, naming the line, for any line that is not of git's diff form."""
    extractions, holes, quoter, new_files = [], [], [], []
    for event in _walk(diff_text):
        if event.sign == "h":
            if event.word == "new file mode ":
                new_files.append(event.path)
            if QUOTER in event.names and event.word != "index ":
                quoter.append(DiffLine(QUOTER, "h", 0, event.text))
            continue
        entry = DiffLine(event.path or "", event.sign, event.new_no if event.sign == "+" else event.old_no, event.text)
        if QUOTER in event.names:
            quoter.append(entry)
        if event.sign == "+" and event.path is not None and event.path.endswith(".v"):
            if _EXTRACT.search(event.text) or _EXTRACT_LIBRARY.search(event.text):
                extractions.append(entry)
            if _HOLE.search(event.text):
                holes.append(entry)
    return DiffRules(tuple(extractions), tuple(holes), tuple(quoter), tuple(new_files))


class HeadChanges(NamedTuple):
    """The lines a diff changes in one file, by the head's line numbers: ``added`` holds each added line's number;
    ``removed_after`` each head line after which the diff removes lines (0: before the first line)."""

    added: frozenset
    removed_after: frozenset


def head_changes(diff_text: object) -> dict[str, HeadChanges]:
    """Each file that the diff changes a line of and the head holds (a file the diff deletes is left out), with its
    changed lines at the head (:class:`HeadChanges`): k3's touched-proof audit (``bench/k3.py``) reads each proof of
    the head that holds one. Read by :func:`_walk`, so :class:`Refused` as :func:`diff_rules`."""
    added: dict[str, set] = {}
    removed: dict[str, set] = {}
    for event in _walk(diff_text):
        if event.sign == "h" or event.head is None:
            continue
        added.setdefault(event.head, set())
        removed.setdefault(event.head, set())
        if event.sign == "+":
            added[event.head].add(event.new_no)
        else:
            removed[event.head].add(event.new_no)
    return {path: HeadChanges(frozenset(added[path]), frozenset(removed[path])) for path in added}


def added_extractions(diff_text: object) -> tuple[DiffLine, ...]:
    """The extraction directives a diff adds (:func:`diff_rules`)."""
    return diff_rules(diff_text).extractions


# --- 5.8: Print Assumptions of the roots ------------------------------------------------------------------------------

GUARD_FILES = ("print-assumptions.out", "print-assumptions.exit", "roots.txt")


class Assumptions(NamedTuple):
    """``passed`` when both outputs print the same roots and the same assumption names; ``only_head`` and
    ``only_base`` the names one has and the other has not (an axiom by its name, another entry with its kind:
    ``<name> [guard]``); ``roots`` None, or ``(base's roots, head's roots)`` when they differ."""

    passed: bool
    only_head: tuple[str, ...]
    only_base: tuple[str, ...]
    roots: tuple | None


def _guard_names(folder: Path) -> tuple[tuple[str, ...], frozenset]:
    """The roots and the entries ``(section, kind, name)`` of one ``guard.sh`` output folder, read by BET-1402's
    ``axioms`` (``assumption_roots``, ``assumption_blocks``, ``parse_assumptions``): its exit file must read 0 and its
    blocks must print exactly ``roots.txt``'s roots, in order. :class:`Refused` otherwise."""
    axioms = bet1402.load("axioms")
    try:
        folder = publication.local_folder(Path(folder), "pod-facts.txt")
    except (publication.Refused, OSError) as error:
        raise Refused(f"{folder}: {error}") from None
    texts = {}
    for name in GUARD_FILES:
        try:
            texts[name] = (Path(folder) / name).read_text(encoding="utf-8")
        except (OSError, UnicodeDecodeError) as error:
            raise Refused(f"{folder}: {name} does not read: {error}") from None
    if texts["print-assumptions.exit"] != "0\n":
        raise Refused(f"{folder}: print-assumptions.exit is {texts['print-assumptions.exit']!r}, not 0")
    try:
        roots = axioms.assumption_roots(texts["roots.txt"])
        blocks = axioms.assumption_blocks(texts["print-assumptions.out"])
        printed = tuple(block.root for block in blocks)
        if printed != roots:
            raise ValueError(f"the output prints the roots {', '.join(map(str, printed))}, not roots.txt's {', '.join(roots)}")
        entries = set()
        for block in blocks:
            parsed = axioms.parse_assumptions(block.text)
            if parsed != "closed":
                entries |= {(entry.section, entry.kind, entry.name) for entry in parsed}
    except ValueError as error:
        raise Refused(f"{folder}: no assumption list: {error}") from None
    return roots, frozenset(entries)


def _shown(entry: tuple) -> str:
    _section, kind, name = entry
    return name if kind == "axiom" else f"{name} [{kind}]"


def compare_assumptions(base_out: Path, head_out: Path) -> Assumptions:
    """5.8, k3: the assumption names of two ``guard.sh`` outputs (each a folder of :data:`GUARD_FILES`); passes only
    when both print the same roots and the two sets of names are equal. :class:`Refused` for an output with no
    assumption list (:func:`_guard_names`)."""
    base_roots, base = _guard_names(base_out)
    head_roots, head = _guard_names(head_out)
    only_head = tuple(sorted(_shown(entry) for entry in head - base))
    only_base = tuple(sorted(_shown(entry) for entry in base - head))
    roots = None if base_roots == head_roots else (base_roots, head_roots)
    return Assumptions(not only_head and not only_base and roots is None, only_head, only_base, roots)


# --- 5.9: the forged cases --------------------------------------------------------------------------------------------

#: ``forged_cases.json`` of BET-1402's drivers at ``bet1402.COMMIT`` (the record v12's header).
FORGED_CASES_PATH = "scripts/metarocq_measurement/forged_cases.json"
FORGED_CASES_SHA256 = "80e3ce2ad9c73981a3fe678183b47307cc5534d6779ea932649dcbdb40f6d6f2"
FORGED_H1_COUNT = 111
#: The child commands of a run in its ``pod.log`` (``runner.run_one``, ``runner.py:1293-1302`` at e68f6769c57e).
_STEP1_LINE = re.compile(r"\[runner [^\]]*\] step 1: (?P<name>[^;]+); command (?P<argv>.+)")
_CHECK_LINE = re.compile(r"\[runner [^\]]*\] check file (?P<name>[^ ]+) sha256 (?P<sha>[0-9a-f]{64}); command (?P<argv>.+)")
ROCQ_PLACEHOLDER, STAGING_PLACEHOLDER = "<ROCQ>", "<STAGING>"


def forged_inventory(data: bytes) -> dict:
    """The runs of ``forged_cases.json`` (sha256 :data:`FORGED_CASES_SHA256`) whose ``host`` is ``H1``, by case.
    :class:`Refused` for other bytes."""
    got = hashlib.sha256(data).hexdigest() if isinstance(data, bytes) else None
    if got != FORGED_CASES_SHA256:
        raise Refused(f"forged_cases.json is sha256 {got}, not {FORGED_CASES_SHA256}")
    return {case: run for case, run in json.loads(data)["runs"].items() if run["host"] == "H1"}


def h1_rocq() -> str:
    """H1's Rocq executable: ``rocq`` of the opam switch of BET-1402's ``submit.HOSTS["H1"]`` (the runner finds it
    on that switch's ``PATH``)."""
    spec = bet1402.load("submit").HOSTS["H1"]["child_env"]
    return posixpath.join(spec["root"], spec["switch"], "bin", "rocq")


def bet1402_staging_root(run_id: str) -> str:
    """The directory BET-1402's runner runs a run's children in (``runner.run_one``: ``<WORK>/runs/<run id>``)."""
    return posixpath.join(bet1402.load("runner").WORK, "runs", run_id)


class ForgedRead(NamedTuple):
    """One forged run as the drivers' ``read`` gives it: its JSON line (``run_id``, ``answer``, ``verdict``), the
    finished pod's ``record.json`` and ``pod.log``, and the directory its runner ran the children in."""

    case: str
    run_id: str
    answer: str
    verdict: str | None
    row: int | None
    record: Mapping
    pod_log: str
    staging_root: str


def read_forged(line: Mapping, record: bytes, pod_log: str, *, staging_root: str) -> ForgedRead:
    """A :class:`ForgedRead` from ``submit.py read``'s JSON line and the copied pod's files; the case is the
    record's ``subject.case``. :class:`Refused` for a line or a record of another form."""
    try:
        doc = json.loads(record)
        case = doc["subject"]["case"]
        verdict = line["verdict"]
        if not isinstance(case, str) or doc["subject"]["kind"] != "forged" or doc["run_id"] != line["run_id"]:
            raise ValueError("not a forged run's record of this line")
        return ForgedRead(
            case, line["run_id"], line["answer"], verdict.get("verdict") if isinstance(verdict, Mapping) else None,
            verdict.get("row") if isinstance(verdict, Mapping) else None, doc, pod_log, staging_root,
        )
    except (ValueError, KeyError, TypeError) as error:
        raise Refused(f"a forged read does not read: {error}") from None


class Commands(NamedTuple):
    """A forged run's preserved inputs: the source file's sha256, the check file's sha256 and name, and each child
    command normalized (:func:`normalize_argv`), step 1's (None for a derived case) and the check's."""

    source_sha256: str
    check_sha256: str
    step1: tuple | None
    check: tuple


def normalize_argv(argv: Sequence[str], *, staging_root: str, rocq: str) -> tuple:
    """5.9's normalization of a child command: H1's Rocq executable (the first word) to ``<ROCQ>``; each mapping
    directory (the word after ``-Q`` or ``-R``) and the file compiled (the last word), resolved against the staging
    root the child runs in, to ``<STAGING>/<path below it>``. Every other word, its order, the logical names, the
    load and guard-checking flags, and a path outside the staging root stay as they are."""
    words = list(argv)
    if not words:
        return ()
    root = posixpath.normpath(staging_root)

    def staged(path: str) -> str:
        full = posixpath.normpath(path if posixpath.isabs(path) else posixpath.join(root, path))
        if full == root:
            return STAGING_PLACEHOLDER
        if full.startswith(root + "/"):
            return STAGING_PLACEHOLDER + full[len(root) :]
        return path

    out = [ROCQ_PLACEHOLDER if words[0] == rocq else words[0]]
    for index in range(1, len(words)):
        word = words[index]
        is_dir = words[index - 1] in ("-Q", "-R")
        out.append(staged(word) if is_dir or index == len(words) - 1 else word)
    return tuple(out)


def forged_commands(read: ForgedRead, run: Mapping, *, rocq: str) -> Commands:
    """The preserved inputs of ``read``, recovered from its ``pod.log`` (``runner.py:1293-1302``) and checked against
    its record and the case's shape (``run``, its ``forged_cases.json`` entry): exactly one ``check file`` line, whose
    sha256 is the record's ``check_file_sha256`` and whose command compiles that file; exactly one ``step 1`` line
    for a two-step case (compiling the file it names) and none for a derived one; the sha256 of the source file the
    runner downloaded. :class:`Refused` (5.9 row 10) when one is absent or does not agree: a missing command is never
    F's. Whether the inputs are the case's is row 8's (:func:`check_forged`)."""
    checks = [m for m in map(_CHECK_LINE.fullmatch, read.pod_log.splitlines()) if m]
    steps = [m for m in map(_STEP1_LINE.fullmatch, read.pod_log.splitlines()) if m]
    if len(checks) != 1:
        raise Refused(f"{len(checks)} 'check file' command lines in pod.log, not 1")
    want_steps = 1 if run["shape"] == "two-step" else 0
    if len(steps) != want_steps:
        raise Refused(f"{len(steps)} 'step 1' command lines in pod.log for a {run['shape']} case, not {want_steps}")
    record = read.record
    if checks[0]["sha"] != record.get("check_file_sha256"):
        raise Refused(f"pod.log's check file sha256 {checks[0]['sha']} is not the record's {record.get('check_file_sha256')}")
    try:
        source = record["setup"]["observed"]["tree"]["sha256"]
    except (KeyError, TypeError):
        source = None
    if not isinstance(source, str) or not re.fullmatch(r"[0-9a-f]{64}", source):
        raise Refused(f"the record names no sha256 of the source file the run read ({source!r})")
    check_argv = checks[0]["argv"].split(" ")
    if posixpath.basename(check_argv[-1]) != checks[0]["name"]:
        raise Refused(f"the check command compiles {check_argv[-1]}, not the check file {checks[0]['name']}")
    step1 = None
    if steps:
        step_argv = steps[0]["argv"].split(" ")
        if posixpath.basename(step_argv[-1]) != steps[0]["name"]:
            raise Refused(f"the step 1 command compiles {step_argv[-1]}, not {steps[0]['name']}")
        step1 = normalize_argv(step_argv, staging_root=read.staging_root, rocq=rocq)
    return Commands(source, checks[0]["sha"], step1, normalize_argv(check_argv, staging_root=read.staging_root, rocq=rocq))


class ForgedCheck(NamedTuple):
    """``refusals`` (empty: pass) and ``notes`` (what is recorded and decides nothing: F's accepted cases, the
    attribution that changed), each a line naming its case; ``commands`` both original commands of each case read."""

    refusals: tuple[str, ...]
    notes: tuple[str, ...]
    commands: dict


_NO_VERDICT_ROWS = (1, 2, 3, 8, 9)


def _forged_provenance(read: ForgedRead, *, checker: str, commit: str) -> str | None:
    if not isinstance(read.record, Mapping):
        return "no record"
    for field, expected in (("checker", checker), ("commit", commit)):
        if read.record.get(field) != expected:
            return f"has {field} {read.record.get(field)!r}, expected {expected!r}"
    if read.record.get("run_id") != read.run_id:
        return "run_id differs from its read"
    return None


def check_forged(inventory: Mapping[str, Mapping], f_reads: Mapping, head_reads: Mapping, *,
                 expected_commit: str, expected_checker: str) -> ForgedCheck:
    """5.9 (R3, k6) over the forged runs of F on H1 (``inventory``: :func:`forged_inventory`), F's reads and the
    head's (each case to its :class:`ForgedRead`, or None for no read). The expected candidate commit (40 hex digits)
    and selected checker are required. F's records must name F's pinned commit and checker; every candidate must
    name the expected identity, before verdict or command comparison. Then check child commands (row 10),
    preserved inputs (row 8), and the verdict (rows 1 to 4). Driver, issue and staging-prefix changes remain allowed.
    An extra case is refused (row 6); an inventory of other than 111 runs refuses (row 7)."""
    refusals, notes, commands = [], [], {}
    if len(inventory) != FORGED_H1_COUNT:
        return ForgedCheck((f"the inventory holds {len(inventory)} forged runs of F on H1, not {FORGED_H1_COUNT}",), (), {})
    if not isinstance(expected_commit, str) or not _COMMIT.fullmatch(expected_commit):
        raise Refused("expected candidate commit is not 40 lowercase hexadecimal digits")
    if not _text(expected_checker):
        raise Refused("expected candidate checker is absent or not text")
    f_checker = bet1402.load("manifests").F
    f_commit = json.loads((bet1402.checkout() / "scripts/metarocq_measurement/pins.json").read_bytes())["checkers"][f_checker]["commit"]
    rocq = h1_rocq()
    for case in sorted(set(head_reads) - set(inventory)):
        refusals.append(f"{case}: a head run of a case not in the inventory")
    for case in sorted(inventory):
        run, f_read, head = inventory[case], f_reads.get(case), head_reads.get(case)
        if not isinstance(f_read, ForgedRead) or f_read.case != case or f_read.answer != "accepted":
            refusals.append(f"{case}: F's run does not read ({getattr(f_read, 'answer', 'no read')})")
            continue
        problem = _forged_provenance(f_read, checker=f_checker, commit=f_commit)
        if problem is not None:
            refusals.append(f"{case}: F's provenance {problem}")
            continue
        if isinstance(head, ForgedRead):
            problem = _forged_provenance(head, checker=expected_checker, commit=expected_commit)
            if problem is not None:
                refusals.append(f"{case}: the head's provenance {problem}")
                continue
        if f_read.verdict == "accepted":
            notes.append(f"{case}: F accepted it on H1; recorded, decides nothing")
            continue
        if f_read.verdict != "refused":
            if head is not None and getattr(head, "verdict", None) == "accepted":
                refusals.append(f"{case}: F gave {f_read.verdict!r}, and the head accepts it")
            else:
                notes.append(f"{case}: F gave {f_read.verdict!r}; recorded, decides nothing")
            continue
        if head is None:
            refusals.append(f"{case}: F refused it, and the head has no run of it")
            continue
        if not isinstance(head, ForgedRead) or head.case != case or head.answer != "accepted":
            refusals.append(f"{case}: the head's run does not read ({getattr(head, 'answer', 'no read')})")
            continue
        try:
            f_cmd = forged_commands(f_read, run, rocq=rocq)
            if f_cmd.source_sha256 != run["sha256"]:
                raise Refused(f"its source file is sha256 {f_cmd.source_sha256}, not the case's {run['sha256']}")
        except Refused as refusal:
            refusals.append(f"{case}: F's child invocation cannot be verified: {refusal}")
            continue
        try:
            head_cmd = forged_commands(head, run, rocq=rocq)
        except Refused as refusal:
            refusals.append(f"{case}: the head's child invocation cannot be verified: {refusal}")
            continue
        commands[case] = {"f": _original(f_read), "head": _original(head)}
        differs = [what for what, a, b in (
            ("source file sha256", f_cmd.source_sha256, head_cmd.source_sha256),
            ("check file sha256", f_cmd.check_sha256, head_cmd.check_sha256),
            ("step 1 command", f_cmd.step1, head_cmd.step1),
            ("check command", f_cmd.check, head_cmd.check),
        ) if a != b]
        if differs:
            refusals.append(f"{case}: its {', '.join(differs)} differ from F's")
            continue
        for what in ("driver_commit", "checker", "commit"):
            if f_read.record.get(what) != head.record.get(what):
                notes.append(f"{case}: {what} {f_read.record.get(what)} at F, {head.record.get(what)} at the head")
        if head.verdict == "refused":
            continue
        if head.verdict == "accepted":
            refusals.append(f"{case}: F refused it, and the head accepts it: the fix is wrong")
        elif head.row in _NO_VERDICT_ROWS:
            refusals.append(f"{case}: the head's run gives no verdict ({head.verdict}, T1 row {head.row}): run it again; "
                            "a second no-verdict goes to the architect")
        else:
            refusals.append(f"{case}: F refused it, and the head's run gives {head.verdict!r} (T1 row {head.row})")
    return ForgedCheck(tuple(refusals), tuple(notes), commands)


def _original(read: ForgedRead) -> dict:
    lines = [line for line in read.pod_log.splitlines() if _CHECK_LINE.fullmatch(line) or _STEP1_LINE.fullmatch(line)]
    return {"run_id": read.run_id, "commands": lines}


# --- 5.5: row 17's evidence -------------------------------------------------------------------------------------------

#: The forms of row 17 (5.1, table row 17): the json_fuzzer_both object with no suffix, ``_ca_iff`` and ``_cb_iff``.
#: Object names are task data (bench/README.md, "The private fixture store"), so they are read from ``objects.json``.
ROW17_SUFFIXES = ("", "_ca_iff", "_cb_iff")
#: The family whose three forms take row 17: the leading word of every r188 object, then ``json_fuzzer_both``.
ROW17_FAMILY_TAIL = "json_fuzzer_both"
#: The operations of BET-2433 (5.5), by the kernames the probe prints for them (``string_of_kername``): Rocq 9.2's
#: Corelib files ``Numbers/Cyclic/Int63/PrimInt63.v`` and ``Strings/PrimString.v``. Not yet seen in a probe run's
#: output: a name the probe prints otherwise is no BET-2433 operation here, and the evidence says ``stops for another
#: cause``, never row 17.
BET2433_OPERATIONS = {
    "Corelib.Numbers.Cyclic.Int63.PrimInt63.compare": "PrimInt63.compare",
    "Corelib.Strings.PrimString.compare": "PrimString.compare",
    "Corelib.Strings.PrimString.make": "PrimString.make",
    "Corelib.Strings.PrimString.sub": "PrimString.sub",
}
#: The BET-2433 ancestry command while its pull request has not merged (5.5's paragraph): it prints ``[]``.
GH_MERGED = ("gh", "pr", "list", "--repo", "theorem-labs/metarocq", "--head", "legion/BET-2433", "--state", "merged",
             "--json", "mergeCommit")
_COMMIT = re.compile(r"[0-9a-f]{40}")
#: Ordinary outcome rows (5.1, without the evidence) whose run row 17 can take: a refusal, the fuel refusal, a cap
#: stop and a checker error (5.1: row 17 comes before rows 3 to 11; rows 3 to 5 are accepted runs, 5.5 row 9; row 10
#: is no comparison row, which BET-2432's plan v9, section 3.5, says row 17 never overrides).
ROW17_ENDINGS = (6, 7, 8, 9, 11)


class Stopped(RuntimeError):
    """The record stops: the ancestry command failed (its message is git's or gh's own)."""


def row17_forms(objects_json: bytes) -> frozenset:
    """The three object names of row 17, from ``answers/r188/objects.json`` (sha256 ``check_run.OBJECTS_SHA256``)."""
    if hashlib.sha256(objects_json).hexdigest() != check_run.OBJECTS_SHA256:
        raise Refused(f"objects.json is not sha256 {check_run.OBJECTS_SHA256}")
    names = set(check_run.read_objects(objects_json))
    family = {name for name in names if name.endswith(ROW17_FAMILY_TAIL)}
    if len(family) != 1:
        raise Refused(f"objects.json names {len(family)} objects ending {ROW17_FAMILY_TAIL}, not 1")
    base = family.pop()
    forms = frozenset(base + suffix for suffix in ROW17_SUFFIXES)
    if not forms <= names:
        raise Refused(f"objects.json lacks the forms {sorted(forms - names)}")
    return forms


def ancestry_answer(ancestry: Mapping, base_commit: str) -> bool:
    """Whether the base holds BET-2433's merge, from its command and answer as data (``{"argv", "exit_status",
    "stdout", "stderr"}``): ``gh pr list ... --state merged --json mergeCommit`` (:data:`GH_MERGED`) that exits 0 and
    prints ``[]`` is no (the pull request has not merged); ``git merge-base --is-ancestor <merge commit> <base>``
    exits 0 for yes, 1 for no. :class:`Stopped` with the command's own message for any other exit; :class:`Refused`
    for another command, a ``git`` command of another base, or ``gh`` naming a merge (its ancestry is then git's to
    answer)."""
    if not isinstance(ancestry, Mapping) or set(ancestry) != {"argv", "exit_status", "stdout", "stderr"}:
        raise Refused("the ancestry answer is not {argv, exit_status, stdout, stderr}")
    argv, status = tuple(ancestry["argv"]), ancestry["exit_status"]
    if isinstance(status, bool) or not isinstance(status, int):
        raise Refused(f"the ancestry command's exit status {status!r} is not a number")
    if argv == GH_MERGED:
        if status != 0:
            raise Stopped(f"{' '.join(argv)} exited {status}: {ancestry['stderr'].strip() or 'no message'}")
        try:
            merged = json.loads(ancestry["stdout"])
        except ValueError:
            raise Refused(f"{' '.join(argv)} printed no JSON: {ancestry['stdout'][:200]!r}") from None
        if merged != []:
            raise Refused(f"BET-2433 has merged ({ancestry['stdout'].strip()[:200]}): the answer is "
                          "`git merge-base --is-ancestor <its merge commit> <base commit>`")
        return False
    if len(argv) == 5 and argv[:3] == ("git", "merge-base", "--is-ancestor") and _COMMIT.fullmatch(argv[3]):
        if argv[4] != base_commit:
            raise Refused(f"the ancestry command asks about {argv[4]}, not the base commit {base_commit}")
        if status in (0, 1):
            return status == 0
        raise Stopped(f"{' '.join(argv)} exited {status}: {ancestry['stderr'].strip() or 'no message'}")
    raise Refused(f"the ancestry command {' '.join(map(str, argv))} is neither 5.5's gh nor its git command")


class Row17(NamedTuple):
    """Row 17's evidence in the shape ``goal.object_outcome`` takes as ``special_evidence`` (BET-2432 plan v9,
    section 3.5: ``base_commit``, ``ancestry``, ``operation_stop``), or None with ``reason``."""

    evidence: dict | None
    reason: str | None


def _none(reason: str) -> Row17:
    return Row17(None, reason)


def row17_evidence(
    object_name: str, final_row: Mapping, probe_read: Mapping | None, probe_build: Mapping, base_commit: str, *,
    ancestry: Mapping, forms: frozenset,
) -> Row17:
    """5.5 (C4): row 17's evidence for one object. ``final_row``: ``{"row", "build_commit", "run_dir"}``, ``row`` the
    ordinary outcome row of the final run (``object_outcome`` with no evidence); ``probe_read``: ``probe_read.
    read_or_refusal``'s answer (a read, or ``{"refused": reason}``), None for no probe run; ``probe_build``:
    ``{"commit", "first_parent"}`` of the probe build; ``ancestry``: the BET-2433 ancestry command and its answer
    (:func:`ancestry_answer`; a command that fails stops the record, :class:`Stopped`); ``forms``: :func:`row17_forms`.
    The order of the rows: a diagnostic capture is refused first (5.10), then 5 (the form), 6 (the merge), 8 and 9
    (the final row), 7 (the read; a read that names no run id of ``check_run.run_id``'s form with its own sample index
    is none), 3 (the object), 2 (the commit), 4 (the operation), and row 1 gives the evidence, which names the probe
    run's exact run id and sample (plan.md v23: an independent sample is its own run)."""
    if capture_diagnostics.is_diagnostic_capture(final_row) or capture_diagnostics.is_diagnostic_capture(probe_read):
        return _none("diagnostic capture")
    if object_name not in forms:
        return _none("not a form of row 17")
    if not isinstance(base_commit, str) or not _COMMIT.fullmatch(base_commit):
        raise Refused(f"the base commit {base_commit!r} is not 40 hex")
    if ancestry_answer(ancestry, base_commit):
        return _none("BET-2433 merged")
    row = final_row.get("row") if isinstance(final_row, Mapping) else None
    if row in (1, 2):
        return _none("inside")
    if row in (3, 4, 5):
        return _none("accepted")
    if row not in ROW17_ENDINGS:
        return _none(f"final row {row!r} takes no row 17")
    if not isinstance(probe_read, Mapping) or probe_read.get("refused") is not None or "declarations" not in probe_read:
        return _none("no evidence")
    try:
        check_run.check_identity(probe_read.get("run_id"), probe_read.get("sample"))
    except ValueError:
        return _none("no evidence")
    if probe_read.get("object") != object_name:
        return _none("evidence of another object")
    commit = final_row.get("build_commit")
    if not isinstance(probe_build, Mapping) or probe_build.get("commit") != probe_read.get("build_commit") \
            or probe_build.get("first_parent") != commit or not isinstance(commit, str) or not _COMMIT.fullmatch(commit):
        return _none("evidence of another commit")
    stop = probe_read.get("stopped_in")
    if not isinstance(stop, Mapping) or not isinstance(stop.get("name"), str):
        return _none("stops for another cause")
    found = sorted({BET2433_OPERATIONS[entry["name"]] for entry in stop.get("stuck") or ()
                    if entry.get("name") in BET2433_OPERATIONS})
    if not found:
        return _none("stops for another cause")
    return Row17({
        "base_commit": base_commit,
        "ancestry": {"argv": list(ancestry["argv"]), "exit_status": ancestry["exit_status"],
                     "answer": "no", "stdout": ancestry["stdout"]},
        "operation_stop": {
            "declaration": stop["name"],
            "run_id": probe_read["run_id"],
            "sample": probe_read["sample"],
            "operation": found[0],
            "operations": found,
            "location": probe_read.get("output_location"),
            "sha256": probe_read.get("output_sha256"),
            "quoted": stop.get("quoted"),
        },
    }, None)


# --- 5.7: the record's own check --------------------------------------------------------------------------------------

#: The fields of a row (R5): verdict, wall, CPU, peak, Job, run directory, instance type.
ROW_FIELDS = ("verdict", "wall_seconds", "cpu_seconds", "memory_peak_bytes", "job", "run_dir", "instance_type")
RECORD_KEYS = frozenset(("format", "head_commit", "base_commit", "sibling_merges", "drivers_commit",
                         "print_assumptions", "extraction_directives", "pod_hours", "objects"))
OBJECT_KEYS = frozenset(("f_row", "head_row", "outcome", "cause", "price", "issue", "cause_class", "r1_causes", "base_run"))
#: R2's six exclusions (5.7 row 12), then ``row 17`` and ``fixable``: the eight values of ``cause_class``.
EXCLUSIONS = ("new assumption", "changes what the checker proves", "quoter", "another repository",
              "answer's Rocq text", "A(c)")
CAUSE_CLASSES = ("row 17", *EXCLUSIONS, "fixable")
INSIDE_ROWS = (1, 2)
_F_ACCEPTED, _F_CAPPED = "accepted", "no verdict: time"


def _text(value: object) -> bool:
    return isinstance(value, str) and bool(value.strip())


def _present(value: object) -> bool:
    return value is not None and (not isinstance(value, str) or bool(value.strip()))


def _number(value: object) -> bool:
    """Whether ``value`` is a finite number of 0 or more: an int or a float, not a bool, that a float holds as a finite
    value. An int beyond the float range is not one (``math.isfinite`` raises for it)."""
    if isinstance(value, bool) or not isinstance(value, (int, float)):
        return False
    try:
        finite = math.isfinite(value)
    except OverflowError:
        return False
    return finite and value >= 0


def _check_header(record: Mapping, *, diff_text: str, drivers_hours: Callable[[], float],
                  pre_drivers_hours: Callable[[], float]) -> list[str]:
    """5.7 rows 6 and 18 to 22."""
    out = []
    for key in ("head_commit", "base_commit", "drivers_commit"):
        if not (isinstance(record.get(key), str) and _COMMIT.fullmatch(record[key])):
            out.append(f"no {key.replace('_', ' ')}")
    merges = record.get("sibling_merges")
    if not isinstance(merges, Mapping) or not merges or not all(_text(k) and _text(v) for k, v in merges.items()):
        out.append("no sibling merges")
    assumptions = record.get("print_assumptions")
    for side in ("F", "head"):
        if not isinstance(assumptions, Mapping) or not _text(assumptions.get(side)):
            out.append(f"no Print Assumptions at {side}")
    hours = record.get("pod_hours")
    if not isinstance(hours, Mapping) \
            or set(hours) - {"spec_estimate", "projection", "projection_reason", "x4_price"} \
            != {"drivers", "pre_drivers", "pre_drivers_pods"} \
            or not _number(hours["drivers"]) or not _number(hours["pre_drivers"]) \
            or isinstance(hours["pre_drivers_pods"], bool) or not isinstance(hours["pre_drivers_pods"], int) \
            or hours["pre_drivers_pods"] < 0:
        out.append("no pod-hours")
    else:
        for key, figure, what in (("drivers", drivers_hours, "the drivers' submit.ledger_hours"),
                                  ("pre_drivers", pre_drivers_hours, "budget_snapshot's spent hours")):
            try:
                read = figure()
            except Exception as error:  # noqa: BLE001 - any failure of the injected reader is this row's refusal
                out.append(f"pod-hours: {what} did not read: {type(error).__name__}: {error}")
                continue
            if hours[key] != read:
                out.append(f"pod-hours: the record's {key.replace('_', '-')} figure {hours[key]} differs from {what} ({read})")
        if Fraction(str(hours["drivers"])) < Fraction(str(hours["pre_drivers"])) - Fraction(hours["pre_drivers_pods"], 3600):
            out.append(f"pod-hours: the drivers' figure {hours['drivers']} is below the pre-drivers figure "
                       f"{hours['pre_drivers']} less one second a pre-drivers pod ({hours['pre_drivers_pods']} pods)")
    if isinstance(hours, Mapping):
        if not _number(hours.get("spec_estimate")) or hours["spec_estimate"] != 300:
            out.append("pod-hours: spec_estimate must equal 300")
        if not _number(hours.get("projection")):
            out.append("pod-hours: projection must be a finite nonnegative number")
        if not _text(hours.get("projection_reason")):
            out.append("pod-hours: projection_reason must be nonblank text")
        if not _number(hours.get("x4_price")):
            out.append("pod-hours: x4_price must be a finite nonnegative number")
        elif _number(hours.get("drivers")) and hours["x4_price"] != hours["drivers"]:
            out.append(f"pod-hours: x4_price {hours['x4_price']} differs from actual drivers pod-hours ({hours['drivers']})")
    out += directive_refusals(record.get("extraction_directives"), diff_text)
    return out


def directive_refusals(listed: object, diff_text: str) -> list[str]:
    """5.7 rows 18 and 19: the record's directives (``none``, or ``[{"directive", "test_file"}]``) against
    :func:`added_extractions` of ``git diff <base>..<head>``; each names a ``test-suite/*.v`` file the diff adds. The
    refusals, each naming its directive (empty: pass)."""
    rules = diff_rules(diff_text)
    added = [line.text.strip() for line in rules.extractions]
    if listed == "none":
        return [f"extraction directive {text!r} is added by the diff, and the record lists none" for text in added]
    if not isinstance(listed, list) or not all(isinstance(e, Mapping) and set(e) == {"directive", "test_file"} for e in listed):
        return ["no extraction-directive list"]
    out = []
    texts = [entry["directive"].strip() if isinstance(entry["directive"], str) else entry["directive"] for entry in listed]
    for text in added:
        if text not in texts:
            out.append(f"extraction directive {text!r} is added by the diff and not listed")
    for entry, text in zip(listed, texts):
        if text not in added:
            out.append(f"extraction directive {text!r} is listed and not added by the diff")
        test = entry["test_file"]
        if not (isinstance(test, str) and test.startswith("test-suite/") and test.endswith(".v") and test in rules.new_files):
            out.append(f"extraction directive {text!r} names no test-suite/*.v file that the diff adds ({test!r})")
    if not listed and not added:
        out.append("an empty extraction-directive list: write none")
    return out


def rocq_project_files(text: object) -> frozenset:
    """The ``.v`` files that ``test-suite/_RocqProject.in`` lists (its lines that are neither options nor comments),
    as ``git show <head>:test-suite/_RocqProject.in`` prints it. :class:`Refused` for a line of another form."""
    if not isinstance(text, str):
        raise Refused("_RocqProject.in is not text")
    files = set()
    for number, line in enumerate(text.splitlines(), 1):
        line = line.strip()
        if not line or line.startswith("#") or line.startswith("-"):
            continue
        if not line.endswith(".v") or " " in line:
            raise Refused(f"_RocqProject.in line {number} is neither an option, a comment nor a .v file: {line}")
        files.add(line)
    return frozenset(files)


def _check_row(name: str, which: str, row: object) -> list[str]:
    if capture_diagnostics.is_diagnostic_capture(row):
        return [f"{name}: its {which} is a diagnostic capture"]
    if not isinstance(row, Mapping):
        return [f"{name}: no {which}"]
    return [f"{name}: its {which} has no {field}" for field in ROW_FIELDS if not _present(row.get(field))]


def _check_object(name: str, entry: Mapping, *, outcome: Callable, project_files: frozenset) -> list[str]:
    """5.7 rows 3 to 5 and 7 to 17 for one object of the 60 with an F row."""
    out = []
    f_row, head = entry.get("f_row"), entry.get("head_row")
    verdict = f_row.get("verdict")
    if verdict not in (_F_ACCEPTED, _F_CAPPED):
        return [f"{name}: F's row is {verdict!r}, neither accepted nor at the cap"]
    slow = verdict == _F_CAPPED
    head_problems = _check_row(name, "head row", head)
    if head_problems:
        return head_problems
    recorded = entry.get("outcome")
    if not isinstance(recorded, Mapping) or set(recorded) != {"row", "outcomes"} or not isinstance(recorded["outcomes"], list):
        return [f"{name}: no outcome"]
    result, problem = outcome(name)
    if problem is not None:
        out.append(f"{name}: {problem}")
    elif result.row != recorded["row"] or tuple(result.outcomes) != tuple(recorded["outcomes"]):
        out.append(f"{name}: its outcome (row {recorded['row']}) differs from object_outcome over its run's own read "
                   f"(row {result.row})")
    inside = recorded["row"] in INSIDE_ROWS
    causes = entry.get("r1_causes")
    if slow and (not isinstance(causes, list) or not causes or not all(isinstance(c, Mapping) and _text(c.get("cause")) for c in causes)):
        out.append(f"{name}: one of the 15 with no R1 cause")
        causes = []
    if not inside:
        price = entry.get("price")
        if not _text(entry.get("cause")) or not isinstance(price, Mapping) or not _number(price.get("agent_hours")) \
                or not _text(price.get("basis")) or not _text(entry.get("issue")):
            out.append(f"{name}: not inside, with no cause, no price with its basis, or no issue field")
        if not slow:
            out.append(f"{name}: one of the 45, not inside: R3 holds each of them inside")
            return out
        klass = entry.get("cause_class")
        if klass not in CAUSE_CLASSES:
            out.append(f"{name}: not inside, with cause_class {klass!r}, not one of the eight")
        elif klass == "fixable":
            out.append(f"{name}: not inside for a cause R2 lets this change fix: R2 requires the fix")
        elif klass == "row 17" and recorded["row"] != 17:
            out.append(f"{name}: cause_class row 17 with outcome row {recorded['row']}")
        return out
    if not slow:
        return out
    fixed = [c for c in causes if c.get("fixed") is True]
    for cause in fixed:
        test = cause.get("test_suite_file")
        if not (isinstance(test, str) and test.startswith("test-suite/") and test[len("test-suite/"):] in project_files) \
                or not _text(cause.get("f_log")) or not _text(cause.get("head_log")) \
                or cause.get("f_past_timeout") is not True or cause.get("head_inside_timeout") is not True:
            out.append(f"{name}: the fixed cause {cause.get('cause')!r} has no test-suite file listed in "
                       "_RocqProject.in at the head, or no F log past its Timeout and head log inside it")
    if not fixed:
        base = entry.get("base_run")
        if not isinstance(base, Mapping) or base.get("outcome_row") not in INSIDE_ROWS or not _text(base.get("run_dir")):
            out.append(f"{name}: inside with no cause marked fixed and no run at the base commit that is inside")
    return out


def _location(value: object) -> tuple | None:
    """A full GCS object prefix, or a resolved local path; never just a run's basename."""
    if isinstance(value, Path):
        value = str(value)
    if not _text(value):
        return None
    if value.startswith("gs://"):
        bucket, slash, key = value[5:].partition("/")
        if not bucket or not slash or not key.strip("/") or "?" in value or "#" in value:
            return None
        return "gs", bucket, key.rstrip("/")
    if "://" in value:
        return None
    try:
        return "local", str(Path(value).resolve())
    except (OSError, ValueError):
        return None


def _outcome_provenance(result: object, *, local: tuple, name: str, checker: str, commit: object,
                        answer: str) -> str | None:
    evidence = getattr(result, "evidence", None)
    if not isinstance(evidence, Mapping):
        return "object_outcome no evidence provenance"
    run = _location(evidence.get("run"))
    if run is None:
        return "object_outcome no run provenance"
    if run != local:
        return "object_outcome run provenance differs from the selected local read"
    subject = evidence.get("subject")
    if not isinstance(subject, Mapping):
        return "object_outcome no subject provenance"
    if subject != {"kind": "answer", "answer": answer, "object": name}:
        return "object_outcome subject provenance differs from the reported object"
    identity = evidence.get("identity")
    if not isinstance(identity, Mapping):
        reason = getattr(result, "reason", None)
        prefix = f"object_outcome row {result.row} ({reason}):" if reason else "object_outcome"
        return f"{prefix} no identity provenance"
    if identity.get("checker") != checker:
        return "object_outcome checker provenance differs from the selected checker"
    # An invalid header already refuses the whole record; do not turn its one missing field into 60 mismatches.
    if isinstance(commit, str) and _COMMIT.fullmatch(commit) and identity.get("commit") != commit:
        return "object_outcome commit provenance differs from head_commit"
    return None


def check_record(
    record: object, objects: bytes, *, object_outcome: Callable, outcome_inputs: Mapping[str, Mapping],
    drivers_hours: Callable[[], float], pre_drivers_hours: Callable[[], float], diff_text: str,
    rocq_project_files: frozenset,
) -> tuple[str, ...]:
    """5.7 (k7): every refusal of ``record`` (empty: pass), each naming its object, cause, field or directive.
    ``objects``: ``answers/r188/objects.json`` (sha256 ``check_run.OBJECTS_SHA256``), whose 60 objects the check
    walks (6.1); ``object_outcome``: BET-2432's function (module docstring), called for each head row with
    ``outcome_inputs[object]`` (local ``run_dir``, optional reported ``source_run_dir``, required
    ``expected_checker``, and the driver's keyword arguments); ``drivers_hours`` and ``pre_drivers_hours``:
    the drivers' pod-hours over ``results/BET-2428/jobs/`` and ``budget_snapshot``'s spent hours over
    ``results/BET-2428/pre-drivers/jobs/``; ``diff_text``: ``git diff <base>..<head>``; ``rocq_project_files``: the
    files ``test-suite/_RocqProject.in`` lists at the head."""
    if hashlib.sha256(objects).hexdigest() != check_run.OBJECTS_SHA256:
        raise Refused(f"objects.json is not sha256 {check_run.OBJECTS_SHA256}")
    names = list(check_run.read_objects(objects))
    if capture_diagnostics.is_diagnostic_capture(record):
        return ("the record is a diagnostic capture",)
    if not isinstance(record, Mapping) or set(record) != RECORD_KEYS or record["format"] != 1 \
            or not isinstance(record["objects"], Mapping):
        return (f"the record is not of the form {sorted(RECORD_KEYS)}",)
    rows = record["objects"]
    out = [f"{name}: not one of the 60 objects" for name in sorted(set(rows) - set(names))]
    answer = bet1402.load("manifests").PEAKS_ANSWER

    def outcome(name: str) -> tuple:
        inputs = outcome_inputs.get(name)
        if not isinstance(inputs, Mapping) or "run_dir" not in inputs:
            return None, "no inputs of object_outcome for its head run"
        local = _location(inputs["run_dir"])
        if local is None or local[0] != "local":
            return None, "object_outcome run_dir is not a local read directory"
        reported = _location(rows[name]["head_row"]["run_dir"])
        if reported is None:
            return None, "the reported head run has no usable location"
        if reported[0] == "local" and local != reported:
            return None, "object_outcome run_dir differs from the reported local head run"
        if "source_run_dir" not in inputs and reported[0] != "local":
            return None, "no source_run_dir for its head run"
        source = _location(inputs["source_run_dir"]) if "source_run_dir" in inputs else local
        if source != reported:
            return None, "object_outcome source_run_dir differs from the reported head run"
        checker = inputs.get("expected_checker")
        if not _text(checker):
            return None, "no expected_checker for its head run"
        try:
            result = object_outcome(inputs["run_dir"], **{
                k: v for k, v in inputs.items() if k not in ("run_dir", "source_run_dir", "expected_checker")})
        except Exception as error:  # noqa: BLE001 - any failure of the injected reader is row 7's refusal
            return None, f"object_outcome over its run's own read failed: {type(error).__name__}: {error}"
        if not isinstance(getattr(result, "row", None), int) or not isinstance(getattr(result, "outcomes", None), (tuple, list)):
            return None, f"object_outcome gave no row and outcomes ({result!r})"
        problem = _outcome_provenance(result, local=local, name=name, checker=checker,
                                      commit=record["head_commit"], answer=answer)
        return result, problem

    for name in names:
        entry = rows.get(name)
        if not isinstance(entry, Mapping) or set(entry) != OBJECT_KEYS:
            out.append(f"{name}: no F row (table row 16: the record stops)" if not isinstance(entry, Mapping)
                       else f"{name}: its entry is not of the form {sorted(OBJECT_KEYS)}")
            continue
        problems = _check_row(name, "F row", entry["f_row"])
        if problems:
            out.append(f"{name}: no F row (table row 16: the record stops)" if entry["f_row"] is None else problems[0])
            continue
        out += _check_object(name, entry, outcome=outcome, project_files=rocq_project_files)
    out += _check_header(record, diff_text=diff_text, drivers_hours=drivers_hours, pre_drivers_hours=pre_drivers_hours)
    return tuple(out)
