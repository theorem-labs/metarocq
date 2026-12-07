"""The pre-force census's real native captures (plan v31, G1 census; ``bench/PROBE.md``, "Native census rows").

``test_preforce_class_inventory`` requires, in the private fixture store (``bench/private_fixtures.py``), the real
captures of every row P1-P12 of the plan's census table: the raw files that ``BET2428_PROBE=1 make -C
bench/preforce_probe capture`` wrote in an H1 build Job, kept under ``probe/preforce-v4/`` of the store. For each
process of the harness that a row names (``PROCESSES``, the Makefile's ``ROWS``): its ``.stdout``, ``.stderr`` and
``.exit`` with the probe on and its ``.off.stdout``, ``.off.stderr`` and ``.off.exit`` with the probe off, both exits
0, a format-4 probe header in the probe-on stderr, both commands in ``commands.txt``, and each file's sha256 in
``raw-sha256.txt``. The test fails, naming each missing or unusable capture, until all of them are there; it never
skips. It reads no count: ``bench/test_preforce_read.py`` checks the captured counts against the plan's table.
"""

from __future__ import annotations

import hashlib
import json
from pathlib import Path

import pytest

import private_fixtures

#: The store's folder of the census captures: the files of one ``capture`` run, side by side.
PREFORCE = "probe/preforce-v4/"
PREFIX = "BET2428-PROBE "

#: Each row of the plan's table and the harness processes that capture it (bench/preforce_probe/Makefile, ROWS).
PROCESSES: dict[str, tuple[str, ...]] = {
    "P1": ("P1",),
    "P2": ("P2",),
    "P3": ("P3",),
    "P4": ("P4",),
    "P5": ("P5",),
    "P6": ("P6",),
    "P7": ("P7",),
    "P8": ("P8",),
    "P9": ("P9",),
    "P10": ("P10",),
    "P11": ("P11",),
    "P12": ("P12-fault", "P12-critical", "P12-overflow", "P12-pending"),
}
#: The raw files of one process: with the probe on, then off.
PARTS = (".stdout", ".stderr", ".exit", ".off.stdout", ".off.stderr", ".off.exit")


def _text(path: Path) -> str | None:
    try:
        return path.read_text(encoding="utf-8")
    except (OSError, UnicodeDecodeError):
        return None


def _hashes(text: str | None) -> dict[str, str] | None:
    """``raw-sha256.txt``: ``<sha256>  <path>`` lines, by the path's file name; ``None`` for another form."""
    if text is None:
        return None
    out = {}
    for line in text.splitlines():
        digest, sep, name = line.partition("  ")
        if not sep or len(digest) != 64 or not name:
            return None
        out[Path(name).name] = digest
    return out


def _header(stderr: str) -> dict | None:
    """The first probe line of a stderr, when it is the probe event; else ``None``."""
    for line in stderr.splitlines():
        if line.startswith(PREFIX):
            try:
                doc = json.loads(line[len(PREFIX):])
            except ValueError:
                return None
            return doc if isinstance(doc, dict) and doc.get("ev") == "probe" else None
    return None


def _capture_problems(folder: Path, process: str, commands: list[str] | None, hashes: dict | None) -> list[str]:
    """Why the capture of one harness process is missing or unusable, one reason each; empty when it is usable."""
    texts = {part: _text(folder / f"{process}{part}") for part in PARTS}
    absent = [f"{process}{part}" for part, text in texts.items() if text is None]
    if absent:
        return [f"{', '.join(absent)} absent or unreadable"]
    problems = []
    for part in (".exit", ".off.exit"):
        if texts[part].strip() != "0":
            problems.append(f"{process}{part} is {texts[part].strip()!r}, not 0")
    header = _header(texts[".stderr"])
    if header is None or header.get("format") != 4:
        problems.append(f"{process}.stderr has no format-4 probe header")
    for command in (f"./preforce_probe.exe {process}", f"env -u BET2428_PROBE ./preforce_probe.exe {process}"):
        if commands is None or command not in commands:
            problems.append(f"commands.txt has no line {command!r}")
    for part in PARTS:
        name = f"{process}{part}"
        digest = hashlib.sha256((folder / name).read_bytes()).hexdigest()
        if hashes is None or hashes.get(name) != digest:
            problems.append(f"raw-sha256.txt has not the sha256 of {name}")
    return problems


def test_preforce_class_inventory():
    """plan v31, ``test_preforce_class_inventory``: every row P1-P12 has its real native capture in the store."""
    folder = private_fixtures.root() / PREFORCE
    commands_text = _text(folder / "commands.txt")
    commands = None if commands_text is None else commands_text.splitlines()
    hashes = _hashes(_text(folder / "raw-sha256.txt"))
    problems = []
    if commands is None:
        problems.append("commands.txt absent or unreadable")
    if hashes is None:
        problems.append("raw-sha256.txt absent, unreadable or of another form")
    if _text(folder / "source-sha256.txt") is None:
        problems.append("source-sha256.txt absent or unreadable")
    for row, processes in PROCESSES.items():
        for process in processes:
            problems.extend(f"{row} ({process}): {why}" for why in _capture_problems(folder, process, commands, hashes))
    if problems:
        pytest.fail(
            f"the real native census captures are not all in the private fixture store's {PREFORCE} (run "
            f"BET2428_PROBE=1 make -C bench/preforce_probe capture in an H1 build Job and add its files in a new store "
            f"version; bench/README.md, 'The private fixture store'):\n" + "\n".join(problems)
        )
