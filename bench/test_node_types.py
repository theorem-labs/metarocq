"""``node_types.py``: the snapshot's lines over the real shapes of the workers' answers (``fixtures/nodes/``, read
2026-12-06), each read failure kept as its line's error, the create-only write, ``lookup`` over this module's
snapshots and the hand snapshot of 2026-12-06, and the exact kubectl calls through ``grade_stage.kubectl``.
"""

from __future__ import annotations

import io
import json
import stat
from pathlib import Path

import pytest

import bet1402
import ledger
import node_types as nt

FIX = Path(__file__).resolve().parent / "fixtures" / "nodes"
CENTRAL, WEST = nt.SOURCES[0].context, nt.SOURCES[1].context
ONDEMAND = "gke-theorem-us-central-grade-ondemand-2065fe1f-dhfb"
N2PD = "gke-theorem-us-central1-grade-n2-pd-fedeb732-zcnw"
GONE = "gke-theorem-us-central1-grade-n2-pd-fedeb732-zjtc"
BUILDS = "gk3-theorem-us-centr-nap-e2-standard--aa7f68fa-tr97"
PODS = {nt.SOURCES[0]: "pods-grade-theorem-us-central1.json", nt.SOURCES[1]: "pods-grade-us-west1.json",
        nt.SOURCES[2]: "pods-builds-bet.json"}
NODES = {ONDEMAND: "node-grade-ondemand.json", N2PD: "node-grade-n2-pd.json", BUILDS: "node-builds-bet.json"}
HAND = "node-types-20261206T0339Z.tsv"
NOW = "2026-12-06T04:00:00Z"


def _json(name: str) -> object:
    return json.loads((FIX / name).read_bytes())


def _not_found(source: nt.Source, node: str) -> str:
    """The message a failed node read gives: grade_stage.kubectl's, over the real stderr of a node that is gone."""
    what = f"node {node} ({source.context}, namespace {source.namespace})"
    return str(bet1402.load("grade_stage.kubectl").failure(what, 1, (FIX / "node-missing.stderr").read_text()
                                                              .replace("gke-no-such-node-xyz", node)))


class FakeCluster:
    """The workers' answers from ``fixtures/nodes/``; a node it has no capture of answers as a node that is gone."""

    def __init__(self):
        self.pod_answers = {source: _json(name) for source, name in PODS.items()}
        self.node_answers = {name: _json(file) for name, file in NODES.items()}
        self.calls = []

    def pods(self, source):
        self.calls.append(("pods", source))
        answer = self.pod_answers[source]
        if isinstance(answer, Exception):
            raise answer
        return answer

    def node(self, source, name):
        self.calls.append(("node", source, name))
        if name not in self.node_answers:
            raise nt.ReadFailed(_not_found(source, name))
        return self.node_answers[name]


def _clock():
    times = iter(f"2026-12-06T04:00:{second:02d}Z" for second in range(60))
    return lambda: next(times)


def _summary(lines):
    return [(line["context"], line["namespace"], line["job"], line["pod"], line["phase"], line["node"],
             line["instance_type"], line["error"]) for line in lines]


def test_snapshot_lines():
    cluster = FakeCluster()
    lines = nt.snapshot(cluster, clock=_clock())
    assert _summary(lines) == [
        (CENTRAL, "grade", "bet2428-bench-check-0737340dd6c6", "bet2428-bench-check-0737340dd6c6-45f2h", "Pending",
         GONE, None, _not_found(nt.SOURCES[0], GONE)),
        (CENTRAL, "grade", "bet2428-bench-check-927c4f06afe3", "bet2428-bench-check-927c4f06afe3-85chs", "Running",
         N2PD, "n2-highmem-80", None),
        (CENTRAL, "grade", "bet2428-bench-check-c9f646cdb17e", "bet2428-bench-check-c9f646cdb17e-kqflv", "Running",
         N2PD, "n2-highmem-80", None),
        (CENTRAL, "grade", "bet2428-bench-check-f57aaf7c337b", "bet2428-bench-check-f57aaf7c337b-dmjkn", "Running",
         ONDEMAND, "n2-highmem-80", None),
        (CENTRAL, "builds-bet", "bet2428-bench-build-cd5d0867a126-lcw62", "bet2428-bench-build-cd5d0867a126-lcw62-7lh9c",
         "Failed", BUILDS, "e2-standard-32", None),
    ]
    assert _not_found(nt.SOURCES[0], GONE).endswith(f'kubectl exited 1: Error from server (NotFound): nodes "{GONE}" not found')
    assert [call for call in cluster.calls if call[0] == "node"] == [
        ("node", nt.SOURCES[0], GONE), ("node", nt.SOURCES[0], N2PD), ("node", nt.SOURCES[0], ONDEMAND),
        ("node", nt.SOURCES[2], BUILDS)]
    assert [line["time"] for line in lines] == ["2026-12-06T04:00:01Z", "2026-12-06T04:00:02Z", "2026-12-06T04:00:02Z",
                                                "2026-12-06T04:00:03Z", "2026-12-06T04:00:06Z"]
    assert all(set(line) == nt.LINE_KEYS and line["format"] == 1 for line in lines)


def test_snapshot_of_an_unscheduled_pod_reads_no_node():
    cluster = FakeCluster()
    listing = cluster.pod_answers[nt.SOURCES[2]]
    del listing["items"][0]["spec"]["nodeName"]
    lines = nt.snapshot(cluster, clock=_clock(), sources=nt.SOURCES[2:])
    assert _summary(lines) == [(CENTRAL, "builds-bet", "bet2428-bench-build-cd5d0867a126-lcw62",
                                "bet2428-bench-build-cd5d0867a126-lcw62-7lh9c", "Failed", None, None, None)]
    assert [call[0] for call in cluster.calls] == ["pods"]


@pytest.mark.parametrize(
    "answer, error",
    [
        (nt.ReadFailed("the pods of the issue: kubectl exited 1: Error from server (Forbidden): pods is forbidden"),
         "the pod list: the pods of the issue: kubectl exited 1: Error from server (Forbidden): pods is forbidden"),
        ({"kind": "List"}, "the pod list: the pod list has no items list"),
        ({"items": [{"metadata": {}}]}, "the pod list: the pod list holds an item that is no pod with a name"),
    ],
    ids=["a read that fails", "a list without items", "an item without a name"],
)
def test_a_pod_list_that_fails_is_its_workers_line(answer, error):
    """One worker's failed list is one line with its error; the other workers are read."""
    cluster = FakeCluster()
    cluster.pod_answers[nt.SOURCES[0]] = answer
    lines = nt.snapshot(cluster, clock=_clock())
    assert _summary(lines)[0] == (CENTRAL, "grade", None, None, None, None, None, error)
    assert [line["pod"] for line in lines[1:]] == ["bet2428-bench-build-cd5d0867a126-lcw62-7lh9c"]


@pytest.mark.parametrize(
    "change, error",
    [
        (lambda node: node["metadata"]["labels"].pop(nt.INSTANCE_TYPE_LABEL),
         f"node {BUILDS} has no label node.kubernetes.io/instance-type of an instance type's form: None"),
        (lambda node: node["metadata"]["labels"].__setitem__(nt.INSTANCE_TYPE_LABEL, ""),
         f"node {BUILDS} has no label node.kubernetes.io/instance-type of an instance type's form: ''"),
        (lambda node: node["metadata"].__setitem__("name", ONDEMAND), f"the read of node {BUILDS} gave '{ONDEMAND}'"),
    ],
    ids=["no label", "an empty label", "another node"],
)
def test_a_node_of_another_form_is_its_pods_error(change, error):
    cluster = FakeCluster()
    change(cluster.node_answers[BUILDS])
    lines = nt.snapshot(cluster, clock=_clock(), sources=nt.SOURCES[2:])
    assert (lines[0]["instance_type"], lines[0]["error"]) == (None, error)


def test_write_is_create_only(bucket, store):
    lines = nt.snapshot(FakeCluster(), clock=_clock())
    name = nt.write(bucket, NOW, lines)
    assert name == "results/BET-2428/bench/node-types/20261206T040000Z.jsonl"
    assert store[name] == nt.snapshot_bytes(lines) and [json.loads(text) for text in store[name].splitlines()] == lines
    assert nt.write(bucket, NOW, lines) == name
    with pytest.raises(nt.Refused, match="holds other bytes"):
        nt.write(bucket, NOW, lines[:1])
    bucket.fail["create"]["results/BET-2428/bench/node-types/20261206T040001Z.jsonl"] = "AccessDeniedException: 403"
    with pytest.raises(nt.Refused, match="was not written: AccessDeniedException: 403"):
        nt.write(bucket, "2026-12-06T04:00:01Z", lines)
    with pytest.raises(nt.Refused, match="not a time"):
        nt.snapshot_object("20261206T040000Z")


def test_main_snapshot_prints_and_writes_its_lines(bucket, store):
    out = io.StringIO()
    assert nt.main(["snapshot"], cluster=FakeCluster(), bucket=bucket, clock=_clock(), out=out) == 1
    printed = out.getvalue().splitlines()
    name = "results/BET-2428/bench/node-types/20261206T040000Z.jsonl"
    assert printed[:-1] == store[name].decode().splitlines()
    assert printed[-1] == f"wrote gs://theorem-build-io/{name}: 5 lines, 1 with a failed read"
    cluster = FakeCluster()
    cluster.node_answers[GONE] = json.loads(json.dumps(cluster.node_answers[N2PD]).replace(N2PD, GONE))
    out = io.StringIO()
    assert nt.main(["snapshot"], cluster=cluster, bucket=bucket, clock=lambda: "2026-12-06T05:00:00Z", out=out) == 0
    assert out.getvalue().splitlines()[-1].endswith(": 5 lines, 0 with a failed read")


def _snapshots(bucket, store):
    nt.write(bucket, NOW, nt.snapshot(FakeCluster(), clock=_clock()))
    store[nt.PREFIX + HAND] = (FIX / HAND).read_bytes()
    return {name: data for name, data in store.items() if name.startswith(nt.PREFIX)}


def test_lookup_reads_the_snapshots_and_the_hand_one(bucket, store):
    snapshots = _snapshots(bucket, store)
    assert nt.lookup(ONDEMAND, snapshots) == "n2-highmem-80"
    assert nt.lookup(BUILDS, snapshots) == "e2-standard-32"
    hand_only = "gke-theorem-us-central-grade-ondemand-86b1b99e-tjkm"
    assert nt.lookup(hand_only, snapshots) == "n2-highmem-80"
    assert nt.lookup(GONE, snapshots) == "n2-highmem-80"  # the hand snapshot read it while it existed
    assert len(nt.entries({nt.PREFIX + HAND: snapshots[nt.PREFIX + HAND]})) == 15


def test_lookup_refuses(bucket, store):
    snapshots = _snapshots(bucket, store)
    with pytest.raises(nt.Refused, match="no snapshot gives node gke-unknown an instance type$"):
        nt.lookup("gke-unknown", snapshots)
    only_failed = {name: data for name, data in snapshots.items() if name.endswith(".jsonl")}
    with pytest.raises(nt.Refused, match=f"no snapshot gives node {GONE} an instance type \\(only failed reads: .*NotFound"):
        nt.lookup(GONE, only_failed)
    line = json.loads(snapshots[nt.PREFIX + "20261206T040000Z.jsonl"].splitlines()[3])
    disagreeing = {**snapshots, nt.PREFIX + "20261206T050000Z.jsonl": (json.dumps({**line, "instance_type": "n2-standard-8"}) + "\n").encode()}
    with pytest.raises(nt.Refused, match=f"the snapshots disagree on node {ONDEMAND}: .*n2-highmem-80.*n2-standard-8"):
        nt.lookup(ONDEMAND, disagreeing)


@pytest.mark.parametrize(
    "name, data, reason",
    [
        (HAND, b"a\tb\tc\td\te\n", "line 1 is not 6 tab-separated fields"),
        (HAND, b"a\tb\tc\td\t\tn2-highmem-80\n", "line 1 is not 6 tab-separated fields"),
        (HAND, b"a\tb\tc\td\te\tN2 HIGHMEM\n", "line 1 is not 6 tab-separated fields"),
        ("20261206T060000Z.jsonl", b"{not json\n", "line 1 is not JSON"),
        ("20261206T060000Z.jsonl", b'{"format": 1}\n', "line 1 is not a snapshot line of format 1"),
        ("20261206T060000Z.jsonl", None, "gives an instance type with no node, or with an error"),
        ("notes.txt", b"", "is neither a snapshot"),
    ],
    ids=["five columns", "an empty node", "a type of another form", "not JSON", "a line of another form",
         "a type beside an error", "another object"],
)
def test_lookup_refuses_an_object_or_line_of_another_form(bucket, store, name, data, reason):
    snapshots = _snapshots(bucket, store)
    if data is None:
        line = json.loads(snapshots[nt.PREFIX + "20261206T040000Z.jsonl"].splitlines()[0])
        data = (json.dumps({**line, "instance_type": "n2-highmem-80"}) + "\n").encode()
    with pytest.raises(nt.Refused, match=reason):
        nt.lookup(ONDEMAND, {**snapshots, nt.PREFIX + name: data})


def test_main_lookup(bucket, store):
    _snapshots(bucket, store)
    out = io.StringIO()
    assert nt.main(["lookup", ONDEMAND, BUILDS], bucket=bucket, out=out) == 0
    assert out.getvalue().splitlines() == [f"{ONDEMAND}\tn2-highmem-80", f"{BUILDS}\te2-standard-32"]
    out = io.StringIO()
    assert nt.main(["lookup", "gke-unknown"], bucket=bucket, out=out) == 1
    assert out.getvalue() == "refused: no snapshot gives node gke-unknown an instance type\n"


def test_kubectl_cluster_calls(tmp_path):
    """KubectlCluster's exact kubectl calls through grade_stage.kubectl, by a kubectl that answers from the
    fixtures and logs its argv; its snapshot is FakeCluster's."""
    log = tmp_path / "argv.jsonl"
    pods = {f"{s.kubeconfig}|{s.context}|{s.namespace}": str(FIX / name) for s, name in PODS.items()}
    nodes = {name: str(FIX / file) for name, file in NODES.items()}
    script = tmp_path / "kubectl"
    script.write_text(
        "#!/usr/bin/env python3\nimport json, sys\n"
        f"LOG, PODS, NODES, MISSING = {str(log)!r}, {pods!r}, {nodes!r}, {str(FIX / 'node-missing.stderr')!r}\n"
        "args = sys.argv[1:]\n"
        "open(LOG, 'a').write(json.dumps(sys.argv) + '\\n')\n"
        "kubeconfig, context, namespace = (args[args.index(flag) + 1] for flag in ('--kubeconfig', '--context', '-n'))\n"
        "if 'node' in args:\n"
        "    name = args[args.index('node') + 1]\n"
        "    if name not in NODES:\n"
        "        sys.stderr.write(open(MISSING).read().replace('gke-no-such-node-xyz', name)); sys.exit(1)\n"
        "    sys.stdout.write(open(NODES[name]).read())\n"
        "else:\n"
        "    sys.stdout.write(open(PODS[kubeconfig.rsplit('/', 1)[-1] + '|' + context + '|' + namespace]).read())\n"
    )
    script.chmod(script.stat().st_mode | stat.S_IXUSR)
    cluster = nt.KubectlCluster({"TMPDIR": str(tmp_path)}, kubectl=str(script))
    assert nt.snapshot(cluster, clock=_clock()) == nt.snapshot(FakeCluster(), clock=_clock())
    calls = [json.loads(text) for text in log.read_text().splitlines()]
    grade, central = str(tmp_path / "grade-kubeconfig"), str(tmp_path / "central-kubeconfig")
    head = lambda kubeconfig, context, namespace: [str(script), "--kubeconfig", kubeconfig, "--context", context, "-n", namespace]  # noqa: E731
    issue = ["get", "pods", "-l", "theorem.dev/issue=BET-2428", "-o", "json"]
    assert calls == [
        head(grade, CENTRAL, "grade") + issue,
        *[head(grade, CENTRAL, "grade") + ["get", "node", node, "-o", "json"] for node in (GONE, N2PD, ONDEMAND)],
        head(grade, WEST, "grade") + issue,
        head(central, CENTRAL, "builds-bet") + issue,
        head(central, CENTRAL, "builds-bet") + ["get", "node", BUILDS, "-o", "json"],
    ]
    with pytest.raises(nt.Refused, match="TMPDIR is not set"):
        nt.KubectlCluster({})


def test_fixtures_hold_no_env_value_and_no_image_path():
    """The captured pods keep no env value (the config of a check Job is one) and no image repository path."""
    for name in PODS.values():
        listing = _json(name)
        assert all("value" not in entry for pod in listing["items"] for container in pod["spec"]["containers"]
                   for entry in container.get("env", []))
    for path in FIX.iterdir():
        assert b"grade-mirror/" not in path.read_bytes()
