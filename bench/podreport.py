#!/usr/bin/env python3
"""The pod's own time reports of a BET-2428 bench Job (plan.md v20, section 5.11, "Pod time reports").

Each pod of a bench Job writes its reports under ``<prefix>jobs/<intent>/pods/<pod>/`` of gs://theorem-build-io,
where ``<prefix>`` (``REPORT_PREFIXES``) is the pod's report folder, given to it as ``BET2428_REPORTS``. Every object
is create-only (``ifGenerationMatch=0``): the Job accounts hold only create under ``results/``, and a rewrite of an
existing object needs delete (measured: the first build Job, builds-bet/bet2428-bench-build-66799c56d6f7-9tclr, failed
in all 4 pods at the second write of a rewritten ``beat.json``, HTTP 403 ``storage.objects.delete``):

- ``start.json`` ``{format, job, pod, intent, started_at, cluster}``, before the pod's first run or build step;
  ``cluster`` is the metadata server's ``instance/attributes/cluster-name``, null when it does not answer;
- ``beats/<seq>.json`` ``{format, job, pod, intent, at}``, one new object every ``BEAT_SECONDS``, ``<seq>`` the
  zero-padded decimal ``000001``, ``000002``, ... counting up within the pod (:func:`beat_name`). A beat whose write
  fails is logged with its time and error, and its ``<seq>`` is skipped, never reused; the next beat is tried at the
  next interval. An ``Exists`` answer for a beat is a failure too (two writers of one pod's beats). A failed beat stops
  nothing (the architect's ruling, dispatch://BET-2428/comment/066ad4eb-dcb3-461d-b4fa-8612b74584f6). The ledger
  charges a pod with no ``end.json`` up to its newest written beat plus 60 s, which bounds its work only while its
  beats are written;
- ``end.json`` in BET-1402's exact shape (``runner.end_record``: ``{format, job, pod, started_at, ended_at, exit_code,
  setup_error}``, no intent: ``records.runner_end`` refuses any other key), the pod's last act.

Times are in the form ``date -u +%FT%TZ`` gives (``records._RUNNER_TIME``). Each write is tried for at most
``WRITE_SECONDS``. The pod's inputs are ``BET2428_REPORTS``, ``BET2428_INTENT`` (12 lower-case hex, the pod's own label
``theorem.dev/bench-intent`` by the downward API), ``BET2428_JOB_NAME`` (its label ``batch.kubernetes.io/job-name``)
and ``HOSTNAME`` (the pod); a pod whose input is absent or of another form stops before any work. Only a failed
``start.json`` stops a pod at its setup.

Python API (``check_run.py``): ``Reporter.from_environ(os.environ)``, then ``start()``, a ``Beater`` from
``beater()`` (it counts its failed writes in ``failed_writes`` with ``last_error`` and goes on; it ends only when
asked, or when its loop itself dies, which ``Beater.exited``, ``Beater.failure()`` and ``on_exit`` show), and
``end(exit_code, setup_error)``. Command line (the shell copies of ``build.sh`` and ``guard.sh``)::

    podreport.py start
    podreport.py beat-loop
    podreport.py end --exit-code N [--setup-error-step S --setup-error-message M]

Exit 0: written; 1: ``start`` or ``end`` not written or refused; 2: an input refused before any work. ``beat-loop``
runs until it is killed: it logs each failed beat and goes on, so it ends only when its process dies. Standard library
only, for the ``python3`` (3.12) of H1's image.
"""

from __future__ import annotations

import argparse
import base64
import datetime
import hashlib
import http.client
import itertools
import json
import os
import re
import sys
import threading
import time
import urllib.parse
from collections.abc import Callable, Mapping
from typing import NamedTuple

FORMAT = 1
BUCKET = "theorem-build-io"
#: This issue's folder of the bucket, and its two report folders below it (plan 5.11 and its note 1): before the
#: cutover and after it.
ISSUE_ROOT = "results/BET-2428/"
REPORT_FOLDERS = ("pre-drivers/", "bench/post-cutover/")
REPORT_PREFIXES = tuple(ISSUE_ROOT + folder for folder in REPORT_FOLDERS)
#: The pod's inputs, each from its Job's manifest (``ledger.stamp_intent`` writes the three ``BET2428_*`` entries).
REPORTS_ENV = "BET2428_REPORTS"
INTENT_ENV = "BET2428_INTENT"
JOB_NAME_ENV = "BET2428_JOB_NAME"
POD_ENV = "HOSTNAME"
#: The labels the downward API reads ``BET2428_INTENT`` and ``BET2428_JOB_NAME`` from.
INTENT_LABEL = "theorem.dev/bench-intent"
JOB_NAME_LABEL = "batch.kubernetes.io/job-name"
INTENT_ID = re.compile(r"[0-9a-f]{12}")
#: A Job's name (a label value, at most 63 characters) and a pod's name (a DNS subdomain, at most 253).
JOB_NAME = re.compile(r"[a-z0-9](?:[-a-z0-9]{0,61}[a-z0-9])?")
POD_NAME = re.compile(r"(?=.{1,253}$)[a-z0-9](?:[-a-z0-9.]*[a-z0-9])?")
CLUSTER_NAME = re.compile(r"[a-z0-9](?:[-a-z0-9]{0,61}[a-z0-9])?")
START, END = "start.json", "end.json"
#: The pod's beats: ``beats/<seq>.json`` (:func:`beat_name`, :func:`beat_seq`).
BEATS_DIR = "beats/"
_BEAT_FILE = re.compile(r"beats/([0-9]{6,})\.json")
#: The rewritten beat of this module before every report was create-only. The first two Jobs of the issue
#: (``pre-drivers/jobs/288cf6cbf394/`` and ``74b4aa05b1f1/``) left one in each pod, which the issue pod cannot delete:
#: the ledger knows the name and reads no hours from it (``ledger.pod_hours``, P8).
LEGACY_BEAT = "beat.json"
#: The folder of one Job's pod reports, and the object of one report (``start.json``, ``end.json`` or a beat's
#: :func:`beat_name`): ``prefix`` is one of ``REPORT_PREFIXES``.
PODS_FOLDER = "{prefix}jobs/{intent}/pods/"
POD_REPORT = PODS_FOLDER + "{pod}/{report}"
START_KEYS = frozenset(("format", "job", "pod", "intent", "started_at", "cluster"))
BEAT_KEYS = frozenset(("format", "job", "pod", "intent", "at"))
#: ``runner.end_record``'s keys (``records._END_KEYS`` with ``setup_error``).
END_KEYS = frozenset(("format", "job", "pod", "started_at", "ended_at", "exit_code", "setup_error"))
TIME_FORMAT = "%Y-%m-%dT%H:%M:%SZ"
#: A time of ``TIME_FORMAT``: ``records._RUNNER_TIME`` (the tests compare the two).
TIME = re.compile(r"\d{4}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2}Z")
WRITE_SECONDS = 20
BEAT_SECONDS = 30
#: How long the metadata server has to name the cluster.
METADATA_SECONDS = 5
#: ``runner.SETUP_ERROR_CHARS``: the most characters of a setup error's message that ``end.json`` keeps.
SETUP_ERROR_CHARS = 2000
#: The local copy of ``start.json``, from which ``end`` takes ``started_at`` (the shell copies run ``start`` and
#: ``end`` as two processes).
WORK = "/tmp/bet2428-podreport"

_METADATA = "metadata.google.internal"
_TOKEN_PATH = "/computeMetadata/v1/instance/service-accounts/default/token"
_CLUSTER_PATH = "/computeMetadata/v1/instance/attributes/cluster-name"
_STORAGE = "storage.googleapis.com"
_UPLOADS = "/upload/storage/v1/b/"
#: The answers of the bucket after which the write is tried again, within its ``WRITE_SECONDS``.
_RETRY_STATUSES = (408, 429, 500, 502, 503, 504)


class Refused(ValueError):
    """An input refused before any write: the message names it."""


class WriteFailed(RuntimeError):
    """A report that was not written: the message says which and why (never the token)."""


class Exists(WriteFailed):
    """A create-only report that is in the bucket already (HTTP 412)."""


class BeatFailed(WriteFailed):
    """A beat that was not written (any :class:`WriteFailed`, :class:`Exists` included): its ``seq``, its time ``at``
    and the failure."""

    def __init__(self, seq: int, at: str, error: WriteFailed):
        super().__init__(f"beat {beat_name(seq)} of {at} not written: {error}")
        self.seq, self.at, self.error = seq, at, error


class _Retry(Exception):
    """A failed attempt of a write that may pass when tried again."""


def utc_now() -> str:
    return datetime.datetime.now(datetime.timezone.utc).strftime(TIME_FORMAT)


def dumps(doc: dict) -> bytes:
    """The bytes of a report or ledger document: the one serializer of the writer and the reader (``ledger.py``),
    as ``runner._create`` writes ``end.json``."""
    return (json.dumps(doc, indent=2, sort_keys=True) + "\n").encode("utf-8")


def beat_name(seq: int) -> str:
    """The name of beat ``seq`` (1, 2, ...) in its pod's folder: ``beats/000001.json``."""
    if not isinstance(seq, int) or isinstance(seq, bool) or seq < 1:
        raise ValueError(f"a beat's seq is a whole number from 1, not {seq!r}")
    return f"{BEATS_DIR}{seq:06d}.json"


def beat_seq(name: object) -> int | None:
    """The seq of a beat's name in its pod's folder (:func:`beat_name`), or None for any other name: not
    ``beats/<digits>.json``, seq 0, or a seq spelled otherwise than :func:`beat_name` spells it (``beats/0000001.json``)."""
    matched = _BEAT_FILE.fullmatch(name) if isinstance(name, str) else None
    if matched is None or int(matched.group(1)) < 1 or beat_name(int(matched.group(1))) != name:
        return None
    return int(matched.group(1))


class Pod(NamedTuple):
    """The pod's inputs: its report folder (one of ``REPORT_PREFIXES``), Job name, pod name and intent id."""

    prefix: str
    job: str
    pod: str
    intent: str

    def object(self, report: str) -> str:
        return POD_REPORT.format(prefix=self.prefix, intent=self.intent, pod=self.pod, report=report)


def pod_from_environ(environ: Mapping[str, str]) -> Pod:
    """The pod's inputs, or :class:`Refused` naming the first one that is absent or of another form."""
    prefix = environ.get(REPORTS_ENV)
    if prefix is None:
        raise Refused(f"{REPORTS_ENV} is not set: the pod has no report folder")
    if prefix not in REPORT_PREFIXES:
        raise Refused(f"{REPORTS_ENV} is {prefix!r}, not one of {', '.join(REPORT_PREFIXES)}")
    intent = environ.get(INTENT_ENV)
    if intent is None or not INTENT_ID.fullmatch(intent):
        raise Refused(f"{INTENT_ENV} is {intent!r}, not 12 lower-case hex digits")
    job = environ.get(JOB_NAME_ENV)
    if job is None or not JOB_NAME.fullmatch(job):
        raise Refused(f"{JOB_NAME_ENV} is {job!r}, not a Job's name")
    pod = environ.get(POD_ENV)
    if pod is None or not POD_NAME.fullmatch(pod):
        raise Refused(f"{POD_ENV} is {pod!r}, not a pod's name")
    return Pod(prefix, job, pod, intent)


def start_doc(pod: Pod, *, started_at: str, cluster: str | None) -> dict:
    return {
        "format": FORMAT,
        "job": pod.job,
        "pod": pod.pod,
        "intent": pod.intent,
        "started_at": started_at,
        "cluster": cluster,
    }


def beat_doc(pod: Pod, *, at: str) -> dict:
    return {"format": FORMAT, "job": pod.job, "pod": pod.pod, "intent": pod.intent, "at": at}


def end_doc(pod: Pod, *, started_at: str, ended_at: str, exit_code: int, setup_error: dict | None) -> dict:
    """``end.json``: ``runner.end_record``'s document (the tests compare the two), so ``records.runner_end`` reads it."""
    return {
        "format": FORMAT,
        "job": pod.job,
        "pod": pod.pod,
        "started_at": started_at,
        "ended_at": ended_at,
        "exit_code": exit_code,
        "setup_error": setup_error,
    }


def setup_error_of(step: object, message: object) -> dict | None:
    """``end.json``'s ``setup_error``: ``{"step", "message"}`` with both texts not blank, the message cut at
    ``SETUP_ERROR_CHARS``; None for neither; :class:`Refused` for one without the other or a blank one."""
    if step is None and message is None:
        return None
    if not (isinstance(step, str) and step.strip() and isinstance(message, str) and message.strip()):
        raise Refused("a setup error needs both a step and a message, neither blank")
    return {"step": step, "message": message[:SETUP_ERROR_CHARS]}


class HttpTransport:
    """The metadata server and the bucket's JSON API over ``http.client``, each call with its own timeout."""

    def metadata(self, path: str, timeout: float) -> tuple[int, bytes]:
        conn = http.client.HTTPConnection(_METADATA, 80, timeout=timeout)
        try:
            conn.request("GET", path, headers={"Metadata-Flavor": "Google"})
            resp = conn.getresponse()
            return resp.status, resp.read()
        finally:
            conn.close()

    def storage(self, method: str, path: str, body: bytes, headers: dict, timeout: float) -> tuple[int, bytes]:
        conn = http.client.HTTPSConnection(_STORAGE, 443, timeout=timeout)
        try:
            conn.request(method, path, body=body, headers=headers)
            resp = conn.getresponse()
            return resp.status, resp.read()
        finally:
            conn.close()


# The bucket client is this module's own, not BET-1402's ``runner._token``/``_request``/``upload``: ``runner.upload``
# tries each write up to six times with sleeps and 600 s socket timeouts (each report write has 20 s), and importing
# ``runner`` needs ``setup_gate.py`` staged beside it. The token goes into the request's header only; no message of this
# module holds a header.
class Client:
    """The writes of the reports through the metadata server's token, each tried for at most ``WRITE_SECONDS``."""

    def __init__(
        self,
        transport,
        *,
        monotonic: Callable[[], float] = time.monotonic,
        sleep: Callable[[float], None] = time.sleep,
        bucket: str = BUCKET,
    ):
        self._transport, self._monotonic, self._sleep, self.bucket = transport, monotonic, sleep, bucket

    def cluster_name(self) -> str | None:
        """The worker cluster's name from the metadata server, or None when it does not answer it."""
        try:
            status, body = self._transport.metadata(_CLUSTER_PATH, METADATA_SECONDS)
        except (OSError, http.client.HTTPException):
            return None
        name = body.decode("utf-8", "replace").strip() if status == 200 else ""
        return name if CLUSTER_NAME.fullmatch(name) else None

    def _token(self, timeout: float) -> str:
        try:
            status, body = self._transport.metadata(_TOKEN_PATH, timeout)
        except (OSError, http.client.HTTPException) as error:
            raise _Retry(f"metadata token: {type(error).__name__}: {error}") from None
        if status != 200:
            raise _Retry(f"metadata token: HTTP {status}")
        try:
            token = json.loads(body)["access_token"]
        except (ValueError, KeyError, TypeError):
            raise _Retry("metadata token: an answer without access_token") from None
        if not isinstance(token, str) or not token:
            raise _Retry("metadata token: an answer without access_token")
        return token

    def write(self, name: str, data: bytes, *, create_only: bool) -> None:
        """Write ``gs://<bucket>/<name>`` (create-only: ``ifGenerationMatch=0``), checking the size and MD5 the bucket
        answers; :class:`Exists` for a create-only object already there, :class:`WriteFailed` for any other write not
        made within ``WRITE_SECONDS``."""
        query = {"uploadType": "media", "name": name}
        if create_only:
            query["ifGenerationMatch"] = "0"
        path = f"{_UPLOADS}{self.bucket}/o?{urllib.parse.urlencode(query)}"
        url = f"gs://{self.bucket}/{name}"
        deadline = self._monotonic() + WRITE_SECONDS
        last, delay, tried = None, 1.0, 0
        while True:
            left = deadline - self._monotonic()
            if left <= 0:
                raise WriteFailed(f"{url}: not written in {WRITE_SECONDS} s: {last}")
            tried += 1
            try:
                headers = {
                    "Authorization": "Bearer " + self._token(left),
                    "Content-Type": "application/json",
                    "Content-Length": str(len(data)),
                }
                left = deadline - self._monotonic()
                if left <= 0:
                    raise _Retry("no time left after the token")
                try:
                    status, body = self._transport.storage("POST", path, data, headers, left)
                except (OSError, http.client.HTTPException) as error:
                    raise _Retry(f"{type(error).__name__}: {error}") from None
                if status in _RETRY_STATUSES:
                    raise _Retry(f"HTTP {status}")
            except _Retry as error:
                last = str(error)
                self._sleep(max(0.0, min(delay, deadline - self._monotonic())))
                delay *= 2
                continue
            if status in (200, 201):
                self._check(url, body, data)
                return
            if create_only and status == 412:
                earlier = f" (attempt {tried}; an earlier attempt that failed with {last} may have made it)" if last else ""
                raise Exists(f"{url}: exists already: a create-only report is never replaced{earlier}")
            raise WriteFailed(f"{url}: HTTP {status}: {body[:300]!r}")

    @staticmethod
    def _check(url: str, body: bytes, data: bytes) -> None:
        md5 = base64.b64encode(hashlib.md5(data).digest()).decode("ascii")
        try:
            obj = json.loads(body)
            size, got = int(obj["size"]), obj["md5Hash"]
        except (ValueError, KeyError, TypeError):
            raise WriteFailed(f"{url}: the bucket's answer names no size and md5Hash") from None
        if (size, got) != (len(data), md5):
            raise WriteFailed(f"{url}: the bucket holds {size} bytes md5 {got}, the report is {len(data)} bytes md5 {md5}")


class Reporter:
    """The reports of one pod (module docstring), each object create-only."""

    def __init__(self, pod: Pod, client: Client, *, clock: Callable[[], str] = utc_now, work: str = WORK):
        self.pod, self.client, self._clock, self._work = pod, client, clock, work
        self._seqs = itertools.count(1)

    @classmethod
    def from_environ(cls, environ: Mapping[str, str], transport=None, **kwargs) -> Reporter:
        """The reporter of this pod (:func:`pod_from_environ`; :class:`Refused` before any work)."""
        client_args = {key: kwargs.pop(key) for key in ("monotonic", "sleep") if key in kwargs}
        return cls(pod_from_environ(environ), Client(transport or HttpTransport(), **client_args), **kwargs)

    def _local(self) -> str:
        return os.path.join(self._work, START)

    def start(self) -> dict:
        """Write ``start.json`` (create-only), after keeping its local copy for ``end``; :class:`Refused` when this
        pod started already, :class:`WriteFailed` (:class:`Exists`) when the copy or the report is not made."""
        doc = start_doc(self.pod, started_at=self._clock(), cluster=self.client.cluster_name())
        try:
            os.makedirs(self._work, exist_ok=True)
            with open(self._local(), "xb") as handle:
                handle.write(dumps(doc))
        except FileExistsError:
            raise Refused(f"{self._local()} exists: this pod has started already") from None
        except OSError as error:
            raise WriteFailed(f"the local copy of start.json was not made: {error}") from None
        self.client.write(self.pod.object(START), dumps(doc), create_only=True)
        return doc

    def beat(self) -> dict:
        """Write the next beat, ``beats/<seq>.json``, create-only. Its ``<seq>`` is taken before the write, so a beat
        that fails leaves its ``<seq>`` unused and the next beat takes the next one. :class:`BeatFailed` names the beat,
        its time and the failure; an :class:`Exists` answer is such a failure (two writers of this pod's beats)."""
        seq = next(self._seqs)
        doc = beat_doc(self.pod, at=self._clock())
        try:
            self.client.write(self.pod.object(beat_name(seq)), dumps(doc), create_only=True)
        except WriteFailed as error:
            raise BeatFailed(seq, doc["at"], error) from None
        return doc

    def end(self, exit_code: int, setup_error: dict | None = None) -> dict:
        """Write ``end.json`` (create-only) with the start of the local copy of ``start.json``; ``setup_error`` is
        None or ``{"step", "message"}`` (:func:`setup_error_of`). :class:`Refused` when there is no such copy of this
        pod or an argument is of another form."""
        if not isinstance(exit_code, int) or isinstance(exit_code, bool):
            raise Refused(f"exit code {exit_code!r} is not an integer")
        if setup_error is not None and (not isinstance(setup_error, dict) or set(setup_error) != {"step", "message"}):
            raise Refused(f"setup_error {setup_error!r} is neither None nor {{step, message}}")
        checked = None if setup_error is None else setup_error_of(setup_error["step"], setup_error["message"])
        try:
            with open(self._local(), "rb") as handle:
                local = json.loads(handle.read())
        except FileNotFoundError:
            raise Refused(f"{self._local()} is absent: this pod never started, so end.json has no start") from None
        except (OSError, ValueError) as unread:
            raise Refused(f"{self._local()} is unreadable: {unread}") from None
        if not isinstance(local, dict) or set(local) != START_KEYS:
            raise Refused(f"{self._local()} is not a start.json")
        if (local["job"], local["pod"], local["intent"]) != (self.pod.job, self.pod.pod, self.pod.intent):
            raise Refused(f"{self._local()} is the start of another pod")
        if not isinstance(local["started_at"], str) or not TIME.fullmatch(local["started_at"]):
            raise Refused(f"{self._local()}: started_at {local['started_at']!r} is not a time")
        doc = end_doc(
            self.pod,
            started_at=local["started_at"],
            ended_at=self._clock(),
            exit_code=exit_code,
            setup_error=checked,
        )
        self.client.write(self.pod.object(END), dumps(doc), create_only=True)
        return doc

    def beater(
        self,
        interval: float = BEAT_SECONDS,
        on_exit: Callable[[str | None], None] | None = None,
        log: Callable[[str], None] | None = None,
    ) -> Beater:
        return Beater(self, interval, on_exit, log)


def _log_to_stderr(line: str) -> None:
    print(f"podreport: {line}", file=sys.stderr, flush=True)


class Beater(threading.Thread):
    """A beat (:meth:`Reporter.beat`) every ``interval`` seconds, from its start until :meth:`stop`. A beat that is
    not written is logged with its time and error (``log``, the pod's stderr by default), counted in
    ``failed_writes`` with ``last_error``, and the next beat is tried at the next interval: a failed write stops
    nothing (dispatch://BET-2428/comment/066ad4eb-dcb3-461d-b4fa-8612b74584f6). The thread ends when :meth:`stop`
    asks, or when its loop itself raises something else; ``exited`` is then set, :meth:`failure` names a death (None
    after a stop), and ``on_exit(failure())`` is called from the thread as it ends. The caller stops the pod's work
    when the thread dies."""

    def __init__(
        self,
        reporter: Reporter,
        interval: float,
        on_exit: Callable[[str | None], None] | None,
        log: Callable[[str], None] | None = None,
    ):
        super().__init__(name="bet2428-beat", daemon=True)
        self._reporter, self._interval, self._on_exit = reporter, interval, on_exit
        self._log = log or _log_to_stderr
        self._stop_asked = threading.Event()
        self.exited = threading.Event()
        self.failed_writes = 0
        self.last_error: str | None = None
        self.error: str | None = None

    def run(self) -> None:
        try:
            while True:
                try:
                    self._reporter.beat()
                except WriteFailed as failure:
                    self.failed_writes += 1
                    self.last_error = str(failure)
                    self._log(f"beat thread: {failure}; the next beat is tried in {self._interval:g} s")
                if self._stop_asked.wait(self._interval):
                    return
        except Exception as error:  # noqa: BLE001 - the death of the loop is reported, never lost
            self.error = f"the beat loop raised {type(error).__name__}: {error}"
        finally:
            self.exited.set()
            if self._on_exit is not None:
                self._on_exit(self.failure())

    def stop(self, timeout: float | None = None) -> None:
        self._stop_asked.set()
        self.join(timeout)

    def failure(self) -> str | None:
        """Why the beat thread died, or None while it runs or after :meth:`stop` ended it (failed writes are not a
        death: ``failed_writes`` and ``last_error`` count them)."""
        if self.error is not None:
            return self.error
        if self.exited.is_set() and not self._stop_asked.is_set():
            return "the beat loop exited"
        return None


def _parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(prog="podreport.py", description=__doc__.split("\n\n")[0])
    commands = parser.add_subparsers(dest="command", required=True)
    commands.add_parser("start", help="write start.json (create-only) before the pod's first step")
    commands.add_parser(
        "beat-loop",
        help=f"write beats/<seq>.json every {BEAT_SECONDS} s until killed; a failed write is logged and the loop goes on",
    )
    end = commands.add_parser("end", help="write end.json (create-only) as the pod's last act")
    end.add_argument("--exit-code", type=int, required=True, help="the exit code the pod returns")
    end.add_argument("--setup-error-step", help="the step that stopped the pod's work (with --setup-error-message)")
    end.add_argument("--setup-error-message", help="why it stopped (with --setup-error-step)")
    return parser


def main(
    argv: list[str] | None = None,
    environ: Mapping[str, str] | None = None,
    *,
    transport=None,
    clock: Callable[[], str] = utc_now,
    monotonic: Callable[[], float] = time.monotonic,
    sleep: Callable[[float], None] = time.sleep,
    work: str = WORK,
    err=None,
) -> int:
    args = _parser().parse_args(argv)
    err = sys.stderr if err is None else err

    def say(line: str) -> None:
        print(f"podreport: {line}", file=err, flush=True)

    try:
        reporter = Reporter.from_environ(
            os.environ if environ is None else environ,
            transport,
            clock=clock,
            monotonic=monotonic,
            sleep=sleep,
            work=work,
        )
        error = setup_error_of(args.setup_error_step, args.setup_error_message) if args.command == "end" else None
    except Refused as refusal:
        say(f"refused before any work: {refusal}")
        return 2
    try:
        if args.command == "start":
            doc = reporter.start()
            say(f"wrote {reporter.pod.object(START)}: started {doc['started_at']}, cluster {doc['cluster']}")
        elif args.command == "end":
            doc = reporter.end(args.exit_code, error)
            say(f"wrote {reporter.pod.object(END)}: ended {doc['ended_at']}, exit {doc['exit_code']}")
        else:
            while True:
                try:
                    reporter.beat()
                except WriteFailed as failure:
                    say(f"beat-loop: {failure}; the next beat is tried in {BEAT_SECONDS} s")
                sleep(BEAT_SECONDS)
    except (Refused, WriteFailed) as failure:
        say(f"{args.command}: {failure}")
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
