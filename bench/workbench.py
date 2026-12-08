#!/usr/bin/env python3
"""The host side of BET-2428's workbench (plan.md v23, G1; development tooling for T5 and T6). The workbench Job
(``build/workbench.sh``, rendered by ``build/render_build.py --workbench``) builds a MetaRocq tree once and then
compiles, one at a time, the requests this tool sends it, and returns each log.

- ``send --intent ID --repo PATH --base COMMIT --cmd TEXT [--output PATH]...``: request n of the working copy at
  ``PATH`` (a jj workspace root) against ``COMMIT``, the commit the workbench built. Each path that
  ``jj -R PATH diff --from COMMIT --name-only`` lists (run in ``PATH``), but those below ``bench/`` and any below a
  ``__pycache__``, goes to ``files/<path>`` when it is a regular file on disk and to ``deleted`` when it is absent;
  ``jj diff --summary`` of the same snapshot must agree (one line a path, ``M``, ``A`` or ``C`` for a file on disk,
  ``D`` for an absent one). Refused: an intent that is not ``ledger.check_intent_id``'s, a ``--base`` that is not 40
  lower-case hex, an empty ``--cmd``, a rename that jj shows (``--name-only`` lists only its new path, so its old one
  would stay in the workbench's tree), a symbolic link or a directory, and a path or ``--output`` that the workbench's
  own path rule refuses (``workbench_sync.path_refusal``: empty, absolute, a ``..``, ``.`` or empty
  segment, below ``.git/``). n is one more than the largest ``<n>.tar.gz`` below
  ``gs://theorem-build-io/in/bet/bet2428/workbench/<ID>/`` (1 when there is none); a listing that fails, holds
  ``stop`` or another name, or lacks a number below its largest is refused. The tarball is built under ``$TMPDIR`` and
  uploaded create-only (``gcloud storage cp --if-generation-match=0``; an object there already is refused as a race
  with another send). It prints n, the tarball's sha256 and the path lists.
- ``wait --intent ID --n N [--timeout SECONDS] [--log-out PATH] [--kubeconfig FILE] [--context NAME]``: finds the
  workbench's one pod by the label ``theorem.dev/bench-intent`` in namespace ``builds-bet`` of the worker (default
  ``$TMPDIR/central-kubeconfig`` and context ``gke_theorem-agent-infra_us-central1_theorem-us-central1``, the
  builds-bet source of ``node_types.SOURCES``; ``gke-gcloud-auth-plugin`` must be on ``PATH``), reads its log with
  ``timeout --foreground SECONDS kubectl logs -f --tail=-1 <pod>`` and stops reading at the line
  ``workbench N exit <rc> seconds <s>``. A read that ends with exit 0 before that line is made again, from the log's
  first line, while time of ``--timeout`` is left (one timeout for all the reads): kubectl can end so while the pod
  still runs (request 23 of workbench 25932694c07f), so the request may not have ended. Before each read made again,
  wait pauses ``PAUSE_SECONDS`` or half the time left, if that is less; the read then gets all the time left, also
  when that is less than a second. With that line, it reads
  ``gs://theorem-build-io/results/BET-2428/bench/workbench/<ID>/N/``
  ``exit.json`` (which must agree with that line) and ``log.txt`` with ``gcloud storage cat``, writes the log to
  ``--log-out`` (default ``$TMPDIR/bet2428-impl/wb-logs/<ID>-<N>.log``, never over a file), prints its last 150 lines
  and the exit, and exits with the request's own exit code. Not one pod of the intent, a read that ends with another
  exit (124: the timeout passed), or the end of ``--timeout`` (at or after it) without that line, is a refusal that
  names the last line read; ``exit.json`` is still read once and printed, and the workbench Job is not stopped.
  After the line, ``kubectl logs`` gets no signal from this tool: its pipe is closed, so it ends at its next
  write (the workbench prints a line at least once a minute and a poll), or when its read's seconds end.
- ``stop --intent ID``: writes ``.../workbench/<ID>/stop`` create-only; the workbench ends at its next poll.

Every jj, gcloud and kubectl call has a timeout. Exit: ``send`` and ``stop``, 0 done, 1 refused (``refused: <reason>``),
2 a usage error; ``wait``, the request's exit code (0 only when it is 0), 1 refused.
"""

from __future__ import annotations

import argparse
import gzip
import hashlib
import io
import json
import os
import re
import stat
import subprocess
import sys
import tarfile
import tempfile
import time
from collections.abc import Callable, Iterable, Mapping
from pathlib import Path
from typing import NamedTuple

BENCH = Path(__file__).resolve().parent
if __name__ == "__main__":  # run as a script: its siblings are in bench/
    sys.path.insert(1, str(BENCH))

import ledger  # noqa: E402
import node_types  # noqa: E402
import workbench_sync

BUCKET = ledger.BUCKET
#: The workbench's folders: requests and ``stop`` below ``IN_PREFIX<intent>/`` (workbench.sh's ``WB_IN``), its outputs
#: below ``OUT_PREFIX<intent>/`` (``WB_OUT``); render_build.py gives the Job both.
IN_PREFIX = "in/bet/bet2428/workbench/"
OUT_PREFIX = ledger.ROOT + "bench/workbench/"
#: The builds-bet worker that runs the workbench's pod: its context, its kubeconfig below ``$TMPDIR``, the namespace.
WORKER = next(source for source in node_types.SOURCES if source.namespace == "builds-bet")
STOP = "stop"
LEFT_OUT_TOP = "bench"
PYCACHE = "__pycache__"
JJ_SECONDS = 120
GCLOUD_SECONDS = 300
KUBECTL_SECONDS = 60
WAIT_SECONDS = 10_800
#: After the end line, the seconds ``kubectl logs`` has to end at its next write before this tool goes on without it.
END_SECONDS = 180
#: After a read that ends with exit 0 before the end line, the seconds ``wait`` pauses before it reads the log again,
#: or half the time left of ``--timeout`` if that is less, so that the read after the pause has time too. A container
#: that has ended without the line ends each read at once: the pause keeps those reads apart.
PAUSE_SECONDS = 10
LOG_LINES = 150
EXIT_KEYS = frozenset(("n", "exit", "seconds", "tarball_sha256", "cmd"))
_COMMIT = re.compile(r"[0-9a-f]{40}")
_SHA256 = re.compile(r"[0-9a-f]{64}")
_REQUEST = re.compile(r"([1-9][0-9]*)\.tar\.gz")
_END = re.compile(r"workbench ([1-9][0-9]*) exit ([0-9]+) seconds ([0-9]+)")
#: What gcloud prints for a URL that names no object: ``ls``, "One or more URLs matched no objects."; ``cat``, "The
#: following URLs matched no objects or files:" (gcloud 594's command_lib/storage/list_util.py and name_expansion.py;
#: BET-1402's ``submit._NO_OBJECT``, read 2026-12-01).
_NO_OBJECT = "matched no objects"
#: What ``gcloud storage cp --if-generation-match=0`` prints when the object is there: "ERROR: (gcloud.storage.cp)
#: HTTPError 412: At least one of the pre-conditions you specified did not hold." (grade_stage's write_results tests).
_PRECONDITION = "HTTPError 412"


class Refused(Exception):
    """The command is refused: the message names the input and the cause."""


class Split(NamedTuple):
    """The paths of a request: ``files`` (on disk), ``deleted`` (absent), ``left_out`` (``bench/``, ``__pycache__``)."""

    files: list[str]
    deleted: list[str]
    left_out: list[str]


class End(NamedTuple):
    """The pod's line ``workbench <n> exit <rc> seconds <s>``."""

    n: int
    exit: int
    seconds: int


def gs(name: str) -> str:
    return f"gs://{BUCKET}/{name}"


def request_folder(intent: str) -> str:
    return f"{IN_PREFIX}{intent}/"


def output_folder(intent: str) -> str:
    return f"{OUT_PREFIX}{intent}/"


def _call(run: Callable, argv: list[str], *, seconds: int, what: str, cwd: Path | None = None):
    try:
        return run(argv, capture_output=True, timeout=seconds, stdin=subprocess.DEVNULL, cwd=cwd)
    except subprocess.TimeoutExpired:
        raise Refused(f"{what}: no answer in {seconds} s") from None
    except OSError as error:
        raise Refused(f"{what}: {argv[0]} did not run: {error}") from None


def _last_line(data: bytes) -> str:
    lines = [line for line in data.decode("utf-8", "replace").splitlines() if line.strip()]
    return lines[-1] if lines else "no message"


def _lines(text: str, what: str) -> list[str]:
    """The lines of a command's output, each ended by a newline (none: an empty list)."""
    if not text:
        return []
    if not text.endswith("\n"):
        raise Refused(f"{what} printed a last line with no newline: {text.splitlines()[-1]!r}")
    return text[:-1].split("\n")


def _jj(run: Callable, repo: Path, *args: str) -> str:
    argv = ["jj", "--no-pager", "--color=never", "-R", str(repo), *args]
    what = f"jj {' '.join(args)} in {repo}"
    done = _call(run, argv, seconds=JJ_SECONDS, what=what, cwd=repo)
    if done.returncode != 0:
        raise Refused(f"{what} exited {done.returncode}: {_last_line(done.stderr)}")
    try:
        return done.stdout.decode("utf-8")
    except UnicodeDecodeError:
        raise Refused(f"{what} printed other than UTF-8") from None


def check_path(path: str, what: str) -> None:
    why = workbench_sync.path_refusal(path)
    if why is not None:
        raise Refused(f"{what} {path!r} {why}")


def left_out(path: str) -> bool:
    parts = path.split("/")
    return parts[0] == LEFT_OUT_TOP or PYCACHE in parts


def split_paths(names_text: str, summary_text: str, repo: Path) -> Split:
    """The paths of ``jj diff --name-only`` (``names_text``, printed in ``repo``) by what the disk holds, checked
    line by line against ``jj diff --summary`` of the same snapshot (``summary_text``, one line a path, same order)."""
    names = _lines(names_text, "jj diff --name-only")
    summary = _lines(summary_text, "jj diff --summary")
    if len(names) != len(summary):
        raise Refused(f"jj diff --summary shows {len(summary)} changes and --name-only {len(names)} paths")
    files, deleted, out = [], [], []
    for name, line in zip(names, summary):
        letter, _, shown = line.partition(" ")
        if letter == "R":
            raise Refused(f"jj shows a rename, {line!r}: --name-only lists only its new path, and the old one would "
                          "stay in the workbench's tree")
        if letter not in ("M", "A", "D", "C") or not shown:
            raise Refused(f"jj diff --summary printed {line!r}, not M, A, D or C and a path")
        if letter != "C" and shown != name:
            raise Refused(f"jj diff --summary line {line!r} is not of {name!r}, the path --name-only lists there")
        if left_out(name):
            out.append(name)
            continue
        check_path(name, "jj lists the path")
        try:
            mode = os.lstat(repo / name).st_mode
        except (FileNotFoundError, NotADirectoryError):
            mode = None
        except OSError as error:
            raise Refused(f"{repo / name} cannot be read: {error}") from None
        if mode is None:
            if letter != "D":
                raise Refused(f"{name} is absent from {repo}, while jj shows {line!r}")
            deleted.append(name)
        elif stat.S_ISREG(mode):
            if letter == "D":
                raise Refused(f"{name} is on disk in {repo}, while jj shows {line!r}")
            files.append(name)
        else:
            raise Refused(f"{name} in {repo} is not a regular file: a symbolic link or a directory is never sent")
    return Split(files, deleted, out)


def changed(run: Callable, repo: Path, base: str) -> Split:
    """The request's paths of the working copy at ``repo`` against ``base``: the second jj read takes the snapshot of
    the first (``--ignore-working-copy``), so both name one state."""
    names = _jj(run, repo, "diff", "--from", base, "--name-only")
    summary = _jj(run, repo, "--ignore-working-copy", "diff", "--from", base, "--summary")
    return split_paths(names, summary, repo)


def list_requests(run: Callable, intent: str) -> list[str]:
    """The objects below the intent's request folder, one URL each (none: an empty list)."""
    url = gs(request_folder(intent))
    done = _call(run, ["gcloud", "storage", "ls", url], seconds=GCLOUD_SECONDS, what=f"gcloud storage ls {url}")
    if done.returncode != 0:
        if _NO_OBJECT in done.stderr.decode("utf-8", "replace"):
            return []
        raise Refused(f"gcloud storage ls {url} exited {done.returncode}: {_last_line(done.stderr)}")
    return [line.strip() for line in done.stdout.decode("utf-8", "replace").splitlines() if line.strip()]


def next_n(urls: list[str], intent: str) -> int:
    """One more than the largest request below the intent's folder (1 when there is none)."""
    folder = gs(request_folder(intent))
    numbers = set()
    for url in urls:
        if not url.startswith(folder):
            raise Refused(f"gcloud storage ls printed {url!r}, which is not below {folder}")
        rest = url[len(folder) :]
        if rest == STOP:
            raise Refused(f"{url} is there: this workbench was told to stop, and reads no more requests")
        match = _REQUEST.fullmatch(rest)
        if match is None:
            raise Refused(f"{url} is neither <n>.tar.gz nor {STOP}")
        numbers.add(int(match.group(1)))
    top = max(numbers, default=0)
    gaps = sorted(set(range(1, top + 1)) - numbers)
    if gaps:
        raise Refused(f"{folder} lacks request {', '.join(map(str, gaps))} below {top}: the workbench reads them in "
                      f"order and would never reach {top + 1}")
    return top + 1


def request_tarball(cmd: str, repo: Path, split: Split, outputs: list[str]) -> bytes:
    """The request's tarball (workbench.sh's layout): ``cmd``, ``files/<path>``, ``deleted`` and ``outputs`` when
    not empty, each list one path a line; no time or owner of the host in it."""
    buffer = io.BytesIO()

    def add(tar: tarfile.TarFile, name: str, data: bytes, mode: int = 0o644) -> None:
        info = tarfile.TarInfo(name)
        info.size, info.mode, info.mtime = len(data), mode, 0
        tar.addfile(info, io.BytesIO(data))

    try:
        with gzip.GzipFile(fileobj=buffer, mode="wb", mtime=0) as packed, tarfile.open(fileobj=packed, mode="w") as tar:
            add(tar, "cmd", cmd.encode("utf-8"))
            for path in split.files:
                source = repo / path
                mode = 0o755 if os.lstat(source).st_mode & 0o111 else 0o644
                add(tar, f"files/{path}", source.read_bytes(), mode)
            for name, paths in (("deleted", split.deleted), ("outputs", outputs)):
                if paths:
                    add(tar, name, "".join(f"{path}\n" for path in paths).encode("utf-8"))
    except OSError as error:
        raise Refused(f"the request's tarball was not made: {error}") from None
    except UnicodeEncodeError as error:
        raise Refused(f"--cmd is not UTF-8: {error}") from None
    return buffer.getvalue()


def create(run: Callable, local: Path, url: str, there: str) -> None:
    """Upload ``local`` to ``url`` create-only; ``there`` says what an object found there means."""
    argv = ["gcloud", "storage", "cp", "--if-generation-match=0", str(local), url]
    done = _call(run, argv, seconds=GCLOUD_SECONDS, what=f"gcloud storage cp to {url}")
    if done.returncode == 0:
        return
    if _PRECONDITION in done.stderr.decode("utf-8", "replace"):
        raise Refused(f"{url} is there already: {there} ({_last_line(done.stderr)})")
    raise Refused(f"gcloud storage cp to {url} exited {done.returncode}: {_last_line(done.stderr)}")


def cat(run: Callable, url: str) -> bytes | None:
    """The object's bytes (``gcloud storage cat``), or None when there is no such object."""
    done = _call(run, ["gcloud", "storage", "cat", url], seconds=GCLOUD_SECONDS, what=f"gcloud storage cat {url}")
    if done.returncode == 0:
        return done.stdout
    if _NO_OBJECT in done.stderr.decode("utf-8", "replace"):
        return None
    raise Refused(f"gcloud storage cat {url} exited {done.returncode}: {_last_line(done.stderr)}")


def _tmpdir(environ: Mapping[str, str], what: str) -> Path:
    tmp = environ.get("TMPDIR")
    if not tmp:
        raise Refused(f"TMPDIR is not set: {what}")
    return Path(tmp)


def send(args: argparse.Namespace, *, run: Callable, environ: Mapping[str, str], say: Callable, **_) -> int:
    ledger.check_intent_id(args.intent)
    if not _COMMIT.fullmatch(args.base):
        raise Refused(f"--base {args.base!r} is not 40 lower-case hex: the commit the workbench built")
    if not args.cmd.strip():
        raise Refused("--cmd is empty: a request runs a command")
    outputs = args.output or []
    for path in outputs:
        check_path(path, "--output")
    if len(set(outputs)) != len(outputs):
        raise Refused(f"--output names a path twice: {outputs}")
    if workbench_sync.MISSING in outputs:
        raise Refused(f"--output {workbench_sync.MISSING!r} is the name of the member that lists the missing outputs")
    repo = Path(args.repo).resolve()
    if not repo.is_dir():
        raise Refused(f"--repo {args.repo} is not a directory")
    tmp = _tmpdir(environ, "the request's tarball is built below it")
    split = changed(run, repo, args.base)
    n = next_n(list_requests(run, args.intent), args.intent)
    data = request_tarball(args.cmd, repo, split, outputs)
    sha256 = hashlib.sha256(data).hexdigest()
    url = gs(f"{request_folder(args.intent)}{n}.tar.gz")
    try:
        with tempfile.TemporaryDirectory(dir=tmp, prefix="bet2428-workbench-") as scratch:
            local = Path(scratch) / f"{n}.tar.gz"
            local.write_bytes(data)
            create(run, local, url, f"another send wrote request {n} first; send again for request {n + 1}")
    except OSError as error:
        raise Refused(f"the tarball was not written below {tmp}: {error}") from None
    say(f"request {n}: {url} ({len(data)} bytes), sha256 {sha256}")
    for name, paths in (("files", split.files), ("deleted", split.deleted), ("outputs", outputs),
                        ("left out", split.left_out)):
        say(f"{name} ({len(paths)}): {', '.join(paths)}")
    say(f"wait: python3 {Path(__file__).resolve()} wait --intent {args.intent} --n {n}")
    return 0


def end_line(line: str, n: int) -> End | None:
    """The end line of request ``n``, or None for any other line."""
    match = _END.fullmatch(line.rstrip("\r\n"))
    if match is None or int(match.group(1)) != n:
        return None
    return End(n, int(match.group(2)), int(match.group(3)))


def read_until(lines: Iterable[str], n: int) -> tuple[End | None, str | None]:
    """Read ``lines`` up to the end line of request ``n``: (that line, itself), or (None, the last line that is not
    blank, or None) when they end without it."""
    last = None
    for line in lines:
        end = end_line(line, n)
        if end is not None:
            return end, line.rstrip("\r\n")
        if line.strip():
            last = line.rstrip("\r\n")
    return None, last


def find_pod(run: Callable, intent: str, kubeconfig: str, context: str) -> str:
    """The name of the one pod in builds-bet of the worker that carries the intent label."""
    selector = f"{ledger.INTENT_LABEL}={intent}"
    argv = ["kubectl", "--kubeconfig", kubeconfig, "--context", context, "-n", WORKER.namespace, "get", "pods", "-l",
            selector, "-o", "json"]
    what = f"kubectl get pods -l {selector} ({context}, namespace {WORKER.namespace})"
    done = _call(run, argv, seconds=KUBECTL_SECONDS, what=what)
    if done.returncode != 0:
        raise Refused(f"{what} exited {done.returncode}: {_last_line(done.stderr)}")
    try:
        doc = json.loads(done.stdout)
    except ValueError as error:
        raise Refused(f"{what} printed no JSON: {error}") from None
    items = doc.get("items") if isinstance(doc, dict) else None
    if not isinstance(items, list):
        raise Refused(f"{what} printed no items list")
    names = []
    for item in items:
        meta = item.get("metadata") if isinstance(item, dict) else None
        name = meta.get("name") if isinstance(meta, dict) else None
        labels = meta.get("labels") if isinstance(meta, dict) else None
        if not isinstance(name, str) or not isinstance(labels, dict) or labels.get(ledger.INTENT_LABEL) != intent:
            raise Refused(f"{what} printed an item that is not a named pod of intent {intent}")
        names.append(name)
    if len(names) != 1:
        raise Refused(f"{what} shows {len(names)} pods ({', '.join(names) or 'none'}), not the workbench's one")
    return names[0]


def follow(popen: Callable, pod: str, n: int, seconds: float, kubeconfig: str, context: str,
           say: Callable) -> tuple[End | None, str | None, int | None]:
    """The pod's log read up to request ``n``'s end line: (the line or None, the last line read, the exit of
    ``timeout``, or None when it still runs). No signal is sent: the pipe is closed after the line."""
    # H1 request 26 accepted `timeout --foreground 1e-05 true` (exit 124).
    # Keep the positive fractional remainder instead of rounding it down to zero.
    argv = ["timeout", "--foreground", str(seconds), "kubectl", "--kubeconfig", kubeconfig, "--context", context,
            "-n", WORKER.namespace, "logs", "-f", "--tail=-1", pod]
    try:
        stream = popen(argv, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, stdin=subprocess.DEVNULL, text=True,
                       errors="replace")
    except OSError as error:
        raise Refused(f"timeout --foreground {seconds} kubectl logs -f {pod} did not run: {error}") from None
    end, last = read_until(stream.stdout, n)
    stream.stdout.close()
    try:
        code = stream.wait(timeout=END_SECONDS)
    except subprocess.TimeoutExpired:
        code = None
        say(f"kubectl logs (pid {stream.pid}) still runs {END_SECONDS} s after its pipe was closed: it ends at its "
            f"next write, or after {seconds} s")
    return end, last, code


def follow_to_end(popen: Callable, clock: Callable[[], float], sleep: Callable[[float], None], pod: str, n: int,
                  timeout: int, kubeconfig: str, context: str, say: Callable) -> End:
    """Request ``n``'s end line, read from the pod's log within ``timeout`` seconds in all. A read that ends with exit 0
    before the line (kubectl ended; the request may still run) is made again from the log's first line while time is
    left: after a pause of ``PAUSE_SECONDS`` or half the time left, if that is less, for all the time left then. The
    end of ``timeout`` (at or after it) without the line and any other end of a read are refusals."""
    line = f"'workbench {n} exit <rc> seconds <s>'"
    deadline = clock() + timeout
    seconds: float = timeout
    while True:
        end, last, code = follow(popen, pod, n, seconds, kubeconfig, context, say)
        if end is not None:
            return end
        if code != 0:
            raise Refused(f"the log of pod {pod} ended without the line {line} (timeout --foreground {seconds} kubectl "
                          f"logs ended with {code}; 124: the timeout passed); its last line: {last!r}")
        seconds = deadline - clock()
        if seconds > 0:
            pause = min(PAUSE_SECONDS, seconds / 2)
            say(f"the log of pod {pod} ended with exit 0 before the line {line} (its last line: {last!r}); the request "
                f"may still run: reading the log again from its first line in {pause:g} s, within --timeout "
                f"{timeout} s")
            sleep(pause)
            seconds = deadline - clock()
        if seconds <= 0:
            raise Refused(f"--timeout {timeout} s passed: the log of pod {pod} ended with exit 0 before the line "
                          f"{line}; its last line: {last!r}")


def check_exit(raw: bytes | None, url: str, end: End) -> dict:
    """``<n>/exit.json`` of the request whose end line is ``end``: its keys and types, and the line's n, exit and
    seconds."""
    if raw is None:
        raise Refused(f"{url} is absent, though the pod printed 'workbench {end.n} exit {end.exit}' after its upload")
    try:
        doc = json.loads(raw)
    except ValueError as error:
        raise Refused(f"{url} is not JSON: {error}") from None
    if not isinstance(doc, dict) or set(doc) != EXIT_KEYS:
        raise Refused(f"{url} is not an object of the keys {sorted(EXIT_KEYS)}")
    whole = {key: doc[key] for key in ("n", "exit", "seconds")}
    if not all(isinstance(value, int) and not isinstance(value, bool) for value in whole.values()):
        raise Refused(f"{url}: n, exit and seconds are not whole numbers: {whole}")
    if not (isinstance(doc["tarball_sha256"], str) and _SHA256.fullmatch(doc["tarball_sha256"])):
        raise Refused(f"{url}: tarball_sha256 {doc['tarball_sha256']!r} is not 64 lower-case hex")
    if doc["cmd"] is not None and not isinstance(doc["cmd"], str):
        raise Refused(f"{url}: cmd is neither text nor null")
    if (doc["n"], doc["exit"], doc["seconds"]) != tuple(end):
        raise Refused(f"{url} gives n {doc['n']}, exit {doc['exit']}, seconds {doc['seconds']}, not the pod's line "
                      f"'workbench {end.n} exit {end.exit} seconds {end.seconds}'")
    if not 0 <= doc["exit"] <= 255:
        raise Refused(f"{url}: exit {doc['exit']} is not an exit code")
    return doc


def write_new(path: Path, data: bytes) -> None:
    """Create ``path`` with ``data``, never over a file."""
    try:
        path.parent.mkdir(parents=True, exist_ok=True)
        with path.open("xb") as handle:
            handle.write(data)
    except FileExistsError:
        raise Refused(f"--log-out {path} exists: a log is never written over a file") from None
    except OSError as error:
        raise Refused(f"--log-out {path} was not written: {error}") from None


def _report_exit(run: Callable, url: str, say: Callable) -> None:
    try:
        raw = cat(run, url)
    except Refused as refusal:
        say(f"{url}: {refusal}")
        return
    say(f"{url}: absent" if raw is None else f"{url}: {' '.join(raw.decode('utf-8', 'replace').split())}")


def wait(args: argparse.Namespace, *, run: Callable, popen: Callable, environ: Mapping[str, str], say: Callable,
         clock: Callable[[], float], sleep: Callable[[float], None]) -> int:
    ledger.check_intent_id(args.intent)
    if args.n < 1:
        raise Refused(f"--n {args.n} is not a request number (1, 2, ...)")
    if args.timeout < 1:
        raise Refused(f"--timeout {args.timeout} is not a positive number of seconds")
    kubeconfig = args.kubeconfig or str(
        _tmpdir(environ, f"the kubeconfig is $TMPDIR/{WORKER.kubeconfig}") / WORKER.kubeconfig)
    log_out = Path(args.log_out) if args.log_out else (
        _tmpdir(environ, "the log goes below $TMPDIR/bet2428-impl/wb-logs/") / "bet2428-impl" / "wb-logs"
        / f"{args.intent}-{args.n}.log")
    if os.path.lexists(log_out):
        raise Refused(f"--log-out {log_out} exists: a log is never written over a file")
    folder = gs(f"{output_folder(args.intent)}{args.n}/")
    try:
        pod = find_pod(run, args.intent, kubeconfig, args.context)
        end = follow_to_end(popen, clock, sleep, pod, args.n, args.timeout, kubeconfig, args.context, say)
    except Refused as refusal:
        say(f"refused: {refusal}")
        _report_exit(run, folder + "exit.json", say)
        return 1
    doc = check_exit(cat(run, folder + "exit.json"), folder + "exit.json", end)
    log = cat(run, folder + "log.txt")
    if log is None:
        raise Refused(f"{folder}log.txt is absent, though the pod printed its end line after its upload")
    write_new(log_out, log)
    for line in log.decode("utf-8", "replace").splitlines()[-LOG_LINES:]:
        say(line)
    say(f"workbench {args.n} exit {doc['exit']} seconds {doc['seconds']} (tarball sha256 {doc['tarball_sha256']}); "
        f"log {log_out} ({len(log)} bytes)")
    return doc["exit"]


def stop(args: argparse.Namespace, *, run: Callable, environ: Mapping[str, str], say: Callable, **_) -> int:
    ledger.check_intent_id(args.intent)
    tmp = _tmpdir(environ, "the stop object is written from below it")
    url = gs(f"{request_folder(args.intent)}{STOP}")
    try:
        with tempfile.TemporaryDirectory(dir=tmp, prefix="bet2428-workbench-") as scratch:
            local = Path(scratch) / STOP
            local.write_bytes(b"stop\n")
            create(run, local, url, "the workbench was told to stop before")
    except OSError as error:
        raise Refused(f"the stop object was not written below {tmp}: {error}") from None
    say(f"wrote {url}: the workbench of intent {args.intent} ends at its next poll, after the request it runs now")
    return 0


def _parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(prog="workbench.py", description=__doc__.split("\n\n")[0], allow_abbrev=False)
    commands = parser.add_subparsers(dest="command", required=True)
    one = commands.add_parser("send", help="send the working copy's changes and a command as the next request")
    one.set_defaults(func=send)
    one.add_argument("--intent", required=True, help="the workbench Job's intent id")
    one.add_argument("--repo", required=True, help="the jj workspace root whose working copy is sent")
    one.add_argument("--base", required=True, help="the commit the workbench built (40 hex)")
    one.add_argument("--cmd", required=True, help="the bash text run in the tree")
    one.add_argument("--output", action="append", help="a repository path (file or directory) to return")
    two = commands.add_parser("wait", help="wait for request N's end, and fetch its log")
    two.set_defaults(func=wait)
    two.add_argument("--intent", required=True)
    two.add_argument("--n", type=int, required=True)
    two.add_argument("--timeout", type=int, default=WAIT_SECONDS,
                     help=f"seconds for all the reads of the log (default {WAIT_SECONDS})")
    two.add_argument("--log-out", help="the log's file (default $TMPDIR/bet2428-impl/wb-logs/<ID>-<N>.log)")
    two.add_argument("--kubeconfig", help=f"the worker's kubeconfig (default $TMPDIR/{WORKER.kubeconfig})")
    two.add_argument("--context", default=WORKER.context, help=f"the worker's context (default {WORKER.context})")
    three = commands.add_parser("stop", help="tell the workbench to end at its next poll")
    three.set_defaults(func=stop)
    three.add_argument("--intent", required=True)
    return parser


def main(
    argv: list[str] | None = None,
    *,
    run: Callable = subprocess.run,
    popen: Callable = subprocess.Popen,
    environ: Mapping[str, str] | None = None,
    out=None,
    clock: Callable[[], float] = time.monotonic,
    sleep: Callable[[float], None] = time.sleep,
) -> int:
    args = _parser().parse_args(argv)
    environ = os.environ if environ is None else environ
    out = out or sys.stdout

    def say(line: str) -> None:
        print(line, file=out, flush=True)

    try:
        return args.func(args, run=run, popen=popen, environ=environ, say=say, clock=clock, sleep=sleep)
    except (Refused, ledger.Refused) as refusal:
        say(f"refused: {refusal}")
        return 1


if __name__ == "__main__":
    sys.exit(main())
