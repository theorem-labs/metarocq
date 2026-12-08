#!/usr/bin/env python3
"""The instance type of the nodes BET-2428's pods run on, read from the workers while the pods run (host side).

The architect's ruling (dispatch://BET-2428/comment/d14334bd-abf8-4840-8592-59717c600ec8): each run records its node's
instance type beside its wall and CPU time. A grade pod cannot read it: the metadata server does not serve
``instance/machine-type`` there (every check record so far says ``not served``), and the pod has no Kubernetes
token. The issue pod can read a node's label ``node.kubernetes.io/instance-type`` on the worker, but only while the
node exists: a worker scales a node away after its Job. So ``snapshot`` is run while the Jobs run, and the record is
joined to its snapshots by node name with ``lookup``.

- ``snapshot`` lists the pods labelled ``theorem.dev/issue=BET-2428`` on each worker of :data:`SOURCES` (the two grade
  workers in namespace ``grade`` through ``$TMPDIR/grade-kubeconfig``, and the ``builds-bet`` worker through
  ``$TMPDIR/central-kubeconfig``), reads the label of each scheduled pod's node once, and gives one JSON line per pod:
  ``{format, time, context, namespace, job, pod, phase, node, instance_type, error}``. A pod not yet scheduled has
  ``node`` null; a node read that fails, or a node without the label, has ``instance_type`` null and ``error`` (the
  read's own message); a pod list that fails gives one line of its worker with ``pod`` null and ``error``. The lines
  go to stdout and, create-only, to ``gs://theorem-build-io/results/BET-2428/bench/node-types/<UTC time>.jsonl``
  (``ledger.GcloudBucket``). Exit 0: written, every read answered; 1: written with a failed read, or not written.
- ``lookup(node, snapshots)`` gives a node's instance type from the snapshots of that folder (each object's bytes by
  name): this module's ``.jsonl`` lines, and the hand snapshot of 2026-12-06, ``node-types-<YYYYmmddTHHMMZ>.tsv``
  (tab-separated: context, job, pod, phase, node, instance type). It refuses (:class:`Refused`) a node that no
  snapshot gives a type, two snapshots that give it two types, and any object or line of another form (a reader that
  skipped a line could miss the line that disagrees).

    python3 bench/node_types.py snapshot
    python3 bench/node_types.py lookup <node> [<node> ...]
"""

from __future__ import annotations

import argparse
import json
import os
import re
import sys
import time
from collections.abc import Callable, Mapping
from pathlib import Path
from typing import NamedTuple, Protocol

BENCH = Path(__file__).resolve().parent
if __name__ == "__main__":  # run as a script: its siblings are in bench/
    sys.path.insert(1, str(BENCH))

import bet1402  # noqa: E402
import ledger  # noqa: E402
import podreport  # noqa: E402

FORMAT = 1
PREFIX = ledger.ROOT + "bench/node-types/"
INSTANCE_TYPE_LABEL = "node.kubernetes.io/instance-type"
JOB_NAME_LABEL = podreport.JOB_NAME_LABEL
LINE_KEYS = frozenset(("format", "time", "context", "namespace", "job", "pod", "phase", "node", "instance_type", "error"))
#: The hand snapshot's name and its columns.
_HAND_TSV = re.compile(r"node-types-[0-9]{8}T[0-9]{4}Z\.tsv")
_JSONL = re.compile(r"[0-9]{8}T[0-9]{6}Z\.jsonl")
TSV_COLUMNS = ("context", "job", "pod", "phase", "node", "instance_type")
_INSTANCE_TYPE = re.compile(r"[a-z0-9][a-z0-9-]*")


class Source(NamedTuple):
    """One worker's namespace: its context, the kubeconfig file below ``$TMPDIR`` that reaches it, and the namespace."""

    context: str
    kubeconfig: str
    namespace: str


#: The two grade workers (as ``grade-submit@``) and the builds-bet worker (as the issue pod's identity, which
#: ``grade-submit@`` is not: it may not list ``builds-bet``). The builds-bet worker's context names the same cluster as
#: the first grade worker's, so a line names its namespace too.
SOURCES = (
    Source("gke_theorem-agent-infra_us-central1_theorem-us-central1", "grade-kubeconfig", "grade"),
    Source("gke_theorem-agent-infra_us-west1-b_grade-us-west1", "grade-kubeconfig", "grade"),
    Source("gke_theorem-agent-infra_us-central1_theorem-us-central1", "central-kubeconfig", "builds-bet"),
)


class Refused(Exception):
    """A snapshot not written, or a lookup refused: the message names the object, line or node, and the cause."""


class ReadFailed(Exception):
    """A read of a worker that failed: kubectl's own message."""


class Cluster(Protocol):
    def pods(self, source: Source) -> object:
        """The JSON of ``kubectl get pods -l theorem.dev/issue=BET-2428 -o json`` in the source's namespace."""

    def node(self, source: Source, name: str) -> object:
        """The JSON of ``kubectl get node <name> -o json`` on the source's worker."""


class KubectlCluster:
    """The workers through ``grade_stage.kubectl`` (``Access``, ``get_json``), each call bounded by
    ``grade_stage.READ_SECONDS``; a failed call is :class:`ReadFailed` with kubectl's message."""

    def __init__(self, environ: Mapping[str, str], kubectl: str = "kubectl"):
        tmp = environ.get("TMPDIR")
        if not tmp:
            raise Refused("TMPDIR is not set: the kubeconfigs are $TMPDIR/grade-kubeconfig and $TMPDIR/central-kubeconfig")
        self._tmp, self._kubectl = tmp, kubectl
        self._stage = bet1402.load("grade_stage")
        self._calls = bet1402.load("grade_stage.kubectl")

    def _get(self, source: Source, *args: str, what: str) -> object:
        access = self._calls.Access(source.namespace, os.path.join(self._tmp, source.kubeconfig), source.context, self._kubectl)
        what = f"{what} ({source.context}, namespace {source.namespace})"
        try:
            return self._calls.get_json(access.argv(*args), deadline=time.monotonic() + self._stage.READ_SECONDS, what=what)
        except self._stage.StageError as error:
            raise ReadFailed(str(error)) from None

    def pods(self, source: Source) -> object:
        return self._get(source, "get", "pods", "-l", ledger.ISSUE_SELECTOR, "-o", "json", what="the pods of the issue")

    def node(self, source: Source, name: str) -> object:
        return self._get(source, "get", "node", name, "-o", "json", what=f"node {name}")


def _mapping(value: object) -> dict:
    return value if isinstance(value, dict) else {}


def pod_items(listing: object) -> list:
    """The pods of one ``get pods -o json``: a JSON object with an ``items`` list, each a pod with its name."""
    items = listing.get("items") if isinstance(listing, dict) else None
    if not isinstance(items, list):
        raise Refused("the pod list has no items list")
    for item in items:
        if not isinstance(item, dict) or not isinstance(_mapping(item.get("metadata")).get("name"), str):
            raise Refused("the pod list holds an item that is no pod with a name")
    return items


def node_type(node: object, name: str) -> tuple[str | None, str | None]:
    """``(instance type, None)`` of one ``get node -o json`` of node ``name``, or ``(None, why)``."""
    metadata = _mapping(_mapping(node).get("metadata"))
    if metadata.get("name") != name:
        return None, f"the read of node {name} gave {metadata.get('name')!r}"
    value = _mapping(metadata.get("labels")).get(INSTANCE_TYPE_LABEL)
    if not isinstance(value, str) or not _INSTANCE_TYPE.fullmatch(value):
        return None, f"node {name} has no label {INSTANCE_TYPE_LABEL} of an instance type's form: {value!r}"
    return value, None


def _line(at: str, source: Source, job, pod, phase, node, instance_type, error) -> dict:
    return {"format": FORMAT, "time": at, "context": source.context, "namespace": source.namespace, "job": job,
            "pod": pod, "phase": phase, "node": node, "instance_type": instance_type, "error": error}


def snapshot(cluster: Cluster, *, clock: Callable[[], str] = podreport.utc_now, sources=SOURCES) -> list[dict]:
    """The snapshot's lines (the module docstring), each node read once per worker."""
    lines, read = [], {}
    for source in sources:
        at = clock()
        try:
            items = pod_items(cluster.pods(source))
        except (ReadFailed, Refused) as error:
            lines.append(_line(at, source, None, None, None, None, None, f"the pod list: {error}"))
            continue
        for pod in sorted(items, key=lambda item: item["metadata"]["name"]):
            labels = _mapping(pod["metadata"].get("labels"))
            node = _mapping(pod.get("spec")).get("nodeName")
            job, phase = labels.get(JOB_NAME_LABEL), _mapping(pod.get("status")).get("phase")
            if not isinstance(node, str) or not node:
                lines.append(_line(at, source, job, pod["metadata"]["name"], phase, None, None, None))
                continue
            key = (source.kubeconfig, source.context, node)
            if key not in read:
                when = clock()
                try:
                    read[key] = (when, *node_type(cluster.node(source, node), node))
                except ReadFailed as error:
                    read[key] = (when, None, str(error))
            when, instance_type, error = read[key]
            lines.append(_line(when, source, job, pod["metadata"]["name"], phase, node, instance_type, error))
    return lines


def snapshot_object(at: str) -> str:
    """The snapshot's object: ``<PREFIX><YYYYmmddTHHMMSSZ>.jsonl`` of a time of ``podreport.TIME``'s form."""
    if not podreport.TIME.fullmatch(at):
        raise Refused(f"{at!r} is not a time of the form YYYY-MM-DDTHH:MM:SSZ")
    return f"{PREFIX}{at.replace('-', '').replace(':', '')}.jsonl"


def snapshot_bytes(lines: list) -> bytes:
    return "".join(json.dumps(line, sort_keys=True) + "\n" for line in lines).encode("utf-8")


def write(bucket: ledger.Bucket, at: str, lines: list) -> str:
    """Create the snapshot's object of ``at`` with ``lines``: its name; :class:`Refused` for one there of other bytes
    or a write that failed."""
    name, data = snapshot_object(at), snapshot_bytes(lines)
    try:
        result = bucket.create(name, data)
    except ledger.BucketError as error:
        raise Refused(f"gs://{ledger.BUCKET}/{name} was not written: {error}") from None
    if result not in ("created", "same"):
        raise Refused(f"gs://{ledger.BUCKET}/{name} holds other bytes ({result}); a snapshot is never replaced")
    return name


class Entry(NamedTuple):
    """What one snapshot line says of one node: where it was read, and its instance type or the read's error."""

    snapshot: str
    line: int
    node: str
    instance_type: str | None
    error: str | None


def _jsonl_entries(name: str, data: bytes) -> list:
    entries = []
    for number, text in enumerate(data.decode("utf-8", "replace").splitlines(), 1):
        try:
            line = json.loads(text)
        except ValueError:
            raise Refused(f"{name} line {number} is not JSON") from None
        shaped = isinstance(line, dict) and set(line) == LINE_KEYS and type(line["format"]) is int and line["format"] == FORMAT
        values = [line.get(key) for key in ("node", "instance_type", "error")] if shaped else []
        if not shaped or not all(value is None or (isinstance(value, str) and value) for value in values):
            raise Refused(f"{name} line {number} is not a snapshot line of format {FORMAT}")
        node, instance_type, error = values
        if (node is None and instance_type is not None) or (instance_type is not None and error is not None):
            raise Refused(f"{name} line {number} gives an instance type with no node, or with an error")
        if instance_type is not None and not _INSTANCE_TYPE.fullmatch(instance_type):
            raise Refused(f"{name} line {number}: {instance_type!r} is not an instance type")
        if node is not None:
            entries.append(Entry(name, number, node, instance_type, error))
    return entries


def _tsv_entries(name: str, data: bytes) -> list:
    entries = []
    for number, text in enumerate(data.decode("utf-8", "replace").splitlines(), 1):
        fields = text.split("\t")
        if len(fields) != len(TSV_COLUMNS) or not all(fields) or not _INSTANCE_TYPE.fullmatch(fields[-1]):
            raise Refused(f"{name} line {number} is not {len(TSV_COLUMNS)} tab-separated fields "
                          f"({', '.join(TSV_COLUMNS)}) ending in an instance type")
        entries.append(Entry(name, number, fields[4], fields[5], None))
    return entries


def entries(snapshots: Mapping[str, bytes]) -> list:
    """Every node entry of the snapshots (each object's bytes by name); :class:`Refused` for an object that is
    neither a ``.jsonl`` snapshot of this module nor the hand ``.tsv``, or a line of another form."""
    found = []
    for name, data in sorted(snapshots.items()):
        base = name.rsplit("/", 1)[-1]
        if not isinstance(data, bytes):
            raise Refused(f"{name}: not the bytes of an object")
        if _JSONL.fullmatch(base):
            found += _jsonl_entries(name, data)
        elif _HAND_TSV.fullmatch(base):
            found += _tsv_entries(name, data)
        else:
            raise Refused(f"{name} is neither a snapshot <YYYYmmddTHHMMSSZ>.jsonl nor the hand node-types-*.tsv")
    return found


def lookup(node: str, snapshots: Mapping[str, bytes]) -> str:
    """The instance type the snapshots give ``node`` (the module docstring)."""
    said = [entry for entry in entries(snapshots) if entry.node == node]
    types: dict = {}
    for entry in said:
        if entry.instance_type is not None:
            types.setdefault(entry.instance_type, []).append(f"{entry.snapshot} line {entry.line}")
    if not types:
        errors = [f"{entry.snapshot} line {entry.line}: {entry.error}" for entry in said]
        raise Refused(f"no snapshot gives node {node} an instance type" + (f" (only failed reads: {'; '.join(errors)})" if errors else ""))
    if len(types) > 1:
        raise Refused(f"the snapshots disagree on node {node}: {json.dumps(types, sort_keys=True)}")
    return next(iter(types))


def main(argv: list[str] | None = None, *, cluster: Cluster | None = None, bucket: ledger.Bucket | None = None,
         clock: Callable[[], str] = podreport.utc_now, out=None) -> int:
    parser = argparse.ArgumentParser(prog="node_types.py", description=__doc__.split("\n\n")[0])
    commands = parser.add_subparsers(dest="command", required=True)
    commands.add_parser("snapshot", help="read the issue's pods and their nodes' instance types; write the snapshot")
    looked = commands.add_parser("lookup", help="each node's instance type from the snapshots in the bucket")
    looked.add_argument("node", nargs="+")
    args = parser.parse_args(argv)
    out = out or sys.stdout

    def say(line: str) -> None:
        print(line, file=out, flush=True)

    try:
        if args.command == "lookup":
            snapshots = (bucket or ledger.GcloudBucket()).read_all(PREFIX, without_beats=False)
            for node in args.node:
                say(f"{node}\t{lookup(node, snapshots)}")
            return 0
        at = clock()
        lines = snapshot(cluster or KubectlCluster(os.environ), clock=clock)
        for line in lines:
            say(json.dumps(line, sort_keys=True))
        name = write(bucket or ledger.GcloudBucket(), at, lines)
    except (Refused, ledger.BucketError, bet1402.Refused) as refusal:
        say(f"refused: {refusal}")
        return 1
    failed = [line for line in lines if line["error"] is not None]
    say(f"wrote gs://{ledger.BUCKET}/{name}: {len(lines)} lines, {len(failed)} with a failed read")
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
