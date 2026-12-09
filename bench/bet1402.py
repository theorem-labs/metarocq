"""The one loader of BET-1402's modules for the bench tools of BET-2428.

BET-1402's drivers (``manifests``, ``records``, ``runner``, ``pins``, ``submit``, and ``grade_stage`` beside them)
are read from a checkout of theorem-labs/grading-tools at ``COMMIT``, whose root ``BET2428_GT_E68F`` names. ``load``
checks that ``git -C "$BET2428_GT_E68F" rev-parse HEAD`` prints ``COMMIT``, puts the checkout's ``SOURCE_DIRS`` at the
front of ``sys.path`` in that order (they import with the standard library alone), and imports the module by its
name. It refuses (:class:`Refused`, the message naming the cause) when the variable is unset or empty, names no
directory, git does not answer or fails there, the checkout is at another commit, or the modules were loaded from
another root already in this process.
"""

from __future__ import annotations

import importlib
import os
import subprocess
import sys
from collections.abc import Mapping
from pathlib import Path
from types import ModuleType

COMMIT = "e68f6769c57e3d58ca22c2075f5f78eb5aec2145"
ENV = "BET2428_GT_E68F"
SOURCE_DIRS = ("grade-stage/src", "grading-tools/src", "bet-l5/src", "scripts/metarocq_measurement")
GIT_SECONDS = 30

_loaded_from: Path | None = None


class Refused(RuntimeError):
    """BET-1402's modules are not loaded: the message says why."""


def checkout(environ: Mapping[str, str] | None = None) -> Path:
    """The root of the grading-tools checkout at ``COMMIT`` that ``BET2428_GT_E68F`` names, resolved."""
    value = (os.environ if environ is None else environ).get(ENV)
    if not value:
        raise Refused(f"{ENV} is not set: it names the root of a grading-tools checkout at {COMMIT}")
    root = Path(value)
    if not root.is_dir():
        raise Refused(f"{ENV}={value} is not a directory")
    argv = ["git", "-C", str(root), "rev-parse", "HEAD"]
    try:
        done = subprocess.run(argv, capture_output=True, text=True, timeout=GIT_SECONDS, stdin=subprocess.DEVNULL)
    except subprocess.TimeoutExpired:
        raise Refused(f"{' '.join(argv)}: no answer in {GIT_SECONDS} s") from None
    except OSError as error:
        raise Refused(f"git did not run: {error}") from None
    if done.returncode != 0:
        lines = [line for line in done.stderr.splitlines() if line.strip()]
        raise Refused(f"{' '.join(argv)} exited {done.returncode}: {lines[-1] if lines else 'no message'}")
    head = done.stdout.strip()
    if head != COMMIT:
        raise Refused(f"{ENV}={value} is a checkout at {head}, not {COMMIT}")
    return root.resolve()


def load(name: str, environ: Mapping[str, str] | None = None) -> ModuleType:
    """BET-1402's module ``name`` (``manifests``, ``records``, ``runner``, ``pins``, ``submit``,
    ``grade_stage.multikueue``, ...) from the checkout of :func:`checkout`."""
    global _loaded_from
    root = checkout(environ)
    if _loaded_from is None:
        sys.path[0:0] = [str(root / part) for part in SOURCE_DIRS]
        _loaded_from = root
    elif _loaded_from != root:
        raise Refused(f"BET-1402's modules are loaded from {_loaded_from} in this process, not from {root}")
    return importlib.import_module(name)
