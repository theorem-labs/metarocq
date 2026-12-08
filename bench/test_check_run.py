"""``check_run.py``: 5.2's gate one case per row (``test_check_inputs`` and its declaration, driver and perf rows), the
four kind/profile combinations (``test_profiled_declaration``), 5.3's steps one case per row (``test_step_failures``),
the beat thread, the sampler, the bucket client, a record written by the runner read back by ``read_record``, and
plan.md v23's independent samples (``test_sample_identity_table``, rows I1 to I15; ``test_sample_probe_admission``;
``test_sample_fixture_inventory``).

Every case's config is ``render_job``'s (``make_runs``, ``config_doc``, ``staged_files``): objects.json is BET-1402's
at ``e68f6769c57e``, F's rows and run records the private fixture store's (``private_fixtures.root()``; a store not
fetched fails this module with the fetch command), the build.json F's (``build/fixtures/``), the build's and the tree's
sizes and sha256 F's record's. Objects, requires and declarations are read from that data, never written as literals:
this public repository holds no r188 content. BET-1402's ``runner`` is the real module; the bucket, the pod's cgroups
and processes (``FakeHost``: no fork, no cgroup, no kill) and the beat thread are fakes.
"""

from __future__ import annotations

import base64
import hashlib
import json
import re
import threading
from pathlib import Path
from types import SimpleNamespace
from typing import NamedTuple

import pytest

import bet1402
import check_run as cr
import h1
import podreport
import private_fixtures
import render_job
from test_probe_read import historical, schedule_captures

BENCH = Path(__file__).resolve().parent
STORE = private_fixtures.root()
ROWS = cr.read_f_rows((STORE / "f_rows.json").read_bytes())
#: The first object of objects.json, which F accepts, and another that F accepts.
FAST, OTHER = [name for name, row in ROWS.items() if row["verdict"]["verdict"] == "accepted"][:2]
ENTRY = ROWS[FAST]["object_entry"]
#: A qualified declaration of FAST (its first root, by its checker prefix), and its last identifier alone.
DECL = ENTRY["checker_prefix"] + ENTRY["roots"][0]
SHORT = DECL.rsplit(".", 1)[1]
F = "66799c56d6f73adcaef876c1328b96e2180c5837"
INTENT, JOB = "0123456789ab", "bet2428-bench-check-0123456789ab"
POD = JOB + "-x7k2p"
ROCQ = "/opt/opam-root/harness/bin/rocq"
PERF_PATH = "/usr/bin/perf"
NODE = "gke-theorem-us-central-grade-ondemand-2065fe1f-pphq"
BUILD_OBJECT = "results/BET-1402/builds/H1-F/metarocq.tar.gz"
BUILD_SHA = "a29607a091b449933e78385310f5812dc82271784930c20ce91c3cf80f7e0b6c"
BUILD_SIZE, TREE_SIZE = 150041823, 841723039
BUILD_JSON = (BENCH / "build" / "fixtures" / "bet1402-H1-F-build.json").read_bytes()
STACK = f"Max stack size            {16 << 30}          {16 << 30}          bytes\n"
EVENTS = "low 0\nhigh 0\nmax 0\noom 0\noom_kill 0\noom_group_kill 0\n"
EVENTS_KILLED = "low 0\nhigh 0\nmax 3\noom 1\noom_kill 1\noom_group_kill 0\n"
NOW = "2026-12-06T00:00:00Z"
#: ``/proc/cpuinfo`` and ``/proc/meminfo`` of a node, in the files' form (Linux x86-64); MemTotal and the CPU count
#: are those the real node of ``fixtures/nodes/`` reports as its capacity (kubelet takes both from these files).
CPUINFO_TEXT = ("processor\t: 0\nvendor_id\t: GenuineIntel\ncpu family\t: 6\nmodel\t\t: 85\n"
                "model name\t: Intel(R) Xeon(R) CPU @ 2.80GHz\nstepping\t: 7\ncpu MHz\t\t: 2800.218\n\n"
                "processor\t: 1\nvendor_id\t: GenuineIntel\ncpu family\t: 6\nmodel\t\t: 85\n"
                "model name\t: Intel(R) Xeon(R) CPU @ 2.80GHz\nstepping\t: 7\n")
MEMINFO_TEXT = "MemTotal:       660454944 kB\nMemFree:        650000000 kB\nMemAvailable:   655000000 kB\n"
NODE_CPU = cr.read_node_cpu({cr.CPUINFO: CPUINFO_TEXT, cr.MEMINFO: MEMINFO_TEXT}.__getitem__, lambda: 80)
QMAP = ENTRY["qmaps"][0]


class Blob(NamedTuple):
    """A large object of the fake bucket: what ``runner.download`` reports for it, not its bytes."""

    size: int
    sha256: str


def _md5(data: bytes) -> str:
    return base64.b64encode(hashlib.md5(data).digest()).decode()


class FakeBucket:
    """``check_run.GcsBucket``'s interface over ``store``: ``fail[method][name]`` raises ``BucketError`` that many
    times (always, for -1); a name in ``broken`` downloads as ``runner.download`` reports a failed download."""

    def __init__(self, store: dict):
        self.store = store
        self.fail: dict = {"list": {}, "read": {}, "stat": {}, "download": {}, "put": {}}
        self.broken: set = set()
        self.puts: list = []

    def _check(self, method: str, name: str) -> None:
        left = self.fail[method].get(name, 0)
        if left:
            self.fail[method][name] = left - 1 if left > 0 else left
            raise cr.BucketError(f"{method} {name}: TimeoutError: timed out")

    def list(self, prefix):
        self._check("list", prefix)
        return sorted(name for name in self.store if name.startswith(prefix))

    def read(self, name):
        self._check("read", name)
        return self.store.get(name)

    def stat(self, name):
        self._check("stat", name)
        value = self.store.get(name)
        if value is None:
            return None
        return {"size": value.size, "md5Hash": None} if isinstance(value, Blob) else {"size": len(value), "md5Hash": _md5(value)}

    def download(self, name, dest):
        self._check("download", name)
        value = self.store.get(name)
        if value is None or name in self.broken:
            return {"download_ok": False, "size": None, "sha256": None}
        Path(dest).write_bytes(value if isinstance(value, bytes) else b"a large object")
        if isinstance(value, Blob):
            return {"download_ok": True, "size": value.size, "sha256": value.sha256}
        return {"download_ok": True, "size": len(value), "sha256": hashlib.sha256(value).hexdigest()}

    def put(self, local, name):
        self.puts.append(name)
        self._check("put", name)
        if name in self.store:
            raise cr.BucketError(f"upload {name}: HTTP 412")
        self.store[name] = Path(local).read_bytes()


class FakeChild:
    """``runner.Child``: ready (stack set, leaf joined) as the host says; ``run`` writes the output and ends as the
    host says (by itself, at the time cap, at the leaf's OOM kill)."""

    def __init__(self, host, argv, cwd, env, leaf, output):
        self.host, self.argv, self.cwd, self.env, self.output = host, argv, cwd, env, output
        self.ready = host.child_ready
        self.limits = host.limits if host.child_ready else None
        self.pid, self.aborted, self.time_cap = 4242, False, None
        host.children.append(self)

    def abort(self):
        self.aborted = True

    def run(self, leaf, time_cap):
        self.time_cap = time_cap
        Path(self.output).write_text(self.host.output_text, encoding="utf-8")
        if self.argv[0] == PERF_PATH:
            (Path(self.cwd) / "perf.data").write_bytes(b"PERFILE2")
        if self.host.during_run is not None:
            self.host.during_run(self)
        end = self.host.end
        if end == "oom":
            self.host.files[f"{leaf}/memory.events.local"] = EVENTS_KILLED
        usage = SimpleNamespace(ru_utime=30.0, ru_stime=0.225, ru_maxrss=2566088)
        return {"status": 9 if end in ("time", "oom") else 0, "usage": usage,
                "wall": float(time_cap) if end == "time" else 30.246,
                "timer_fired": end == "time", "child_exit_seen_first": end != "time"}


class FakeHost:
    """``check_run.PodHost``: the leaf, the child and the files it reads, each scripted; ``unreadable`` paths read as
    a failed read (None)."""

    def __init__(self):
        self.env = {"PATH": "/opt/opam-root/harness/bin:/usr/bin"}
        self.leaf = "/sys/fs/cgroup/bet1402-run-0a0b0c0d0e0f"
        self.leaf_answer = None
        self.child_ready, self.limits = True, STACK
        self.end, self.output_text, self.during_run = "self", "Environment is well-formed\n", None
        self.files, self.unreadable = {}, set()
        self.children, self.killed, self.extracted, self.removed, self.ran = [], [], [], [], []
        self.perf_answer: object = (0, b"", b"")
        self.report_answer: object = (0, b"# perf report\n", b"")

    def child_environ(self, spec):
        assert spec == {"kind": "opam", "root": "/opt/opam-root", "switch": "harness"}
        return dict(self.env)

    def which(self, name, path):
        return {"rocq": ROCQ, "perf": PERF_PATH}.get(name)

    def extract(self, archive, dest):
        self.extracted.append(dest)
        return 3

    def make_leaf(self, memory_max):
        if self.leaf_answer is not None:
            return self.leaf_answer
        leaf = self.leaf
        self.files.update({f"{leaf}/memory.peak": "2570354688\n", f"{leaf}/memory.events.local": EVENTS,
                           f"{leaf}/memory.current": "1000\n", f"{leaf}/cgroup.procs": "4242\n",
                           "/proc/4242/status": "Name:\trocq\nVmRSS:\t  2566088 kB\nVmStk:\t   1024 kB\n"})
        return leaf, {"made": True, "path": leaf, "memory_max": f"{memory_max}\n", "memory_swap_max": "0\n",
                      "memory_events_local": EVENTS}

    def remove_leaf(self, path):
        self.removed.append(path)

    def child(self, argv, cwd, env, leaf, output):
        return FakeChild(self, argv, cwd, env, leaf, output)

    def read(self, path):
        return None if path in self.unreadable else self.files.get(path)

    def kill_leaf(self, leaf):
        self.killed.append(leaf)

    def run(self, argv, *, cwd, env, timeout):
        self.ran.append(argv)
        answer = self.perf_answer if argv[:2] == ["perf", "stat"] else self.report_answer
        if isinstance(answer, BaseException):
            raise answer
        return answer


class FakeBeater:
    """``podreport.Beater`` as ``check_run`` reads it: ``exited``, a count of failed writes, ``on_exit``."""

    def __init__(self, on_exit):
        self.on_exit, self.exited, self.failed_writes = on_exit, threading.Event(), 0

    def start(self):
        pass

    def stop(self, timeout=None):
        self.exited.set()


class World:
    """One Job's inputs as production makes them, the fake bucket that holds them, and the fakes of the pod."""

    def __init__(self, tmp_path: Path, runner):
        self.tmp, self.runner = tmp_path, runner
        self.staged = render_job.staged_files()
        self.rows = cr.read_f_rows(self.staged["f_rows.json"])
        self.entries = cr.read_objects(self.staged["objects.json"])
        self.tree = render_job.tree_of_r188()
        self.build = render_job.Build(BUILD_OBJECT, BUILD_SHA, BUILD_OBJECT.rpartition("/")[0] + "/build.json",
                                      hashlib.sha256(BUILD_JSON).hexdigest(), F)
        self.store = {BUILD_OBJECT: Blob(BUILD_SIZE, BUILD_SHA), self.build.build_json_object: BUILD_JSON,
                      self.tree["object"]: Blob(TREE_SIZE, cr.TREE_SHA256)}
        self.bucket, self.host = FakeBucket(self.store), FakeHost()
        self.beaters, self.sleeps, self.planted, self.probe = [], [], None, False

    def runs(self, objects=(FAST,), kind="object", profile="none", declaration=None, planted_cap=None, sample=1,
             probe_run=None, build=None):
        return render_job.make_runs(list(objects), kind=kind, profile=profile, declaration=declaration,
                                    probe_run=probe_run, planted_cap=planted_cap, build=build or self.build,
                                    entries=self.entries, rows=self.rows, sample=sample)

    def config(self, runs, build=None):
        config = render_job.config_doc(runs, build or self.build, self.staged, self.tree)
        for key, name in (("objects", "objects.json"), ("f_rows", "f_rows.json")):
            self.store.setdefault(config[key]["object"], self.staged[name])
        return config

    def other_build(self, commit: str) -> render_job.Build:
        """Another build than F's, of ``commit``: F's tarball under another folder, beside a ``build.json`` that names
        ``commit`` (BET-1402's build.json of F with only its commit changed)."""
        data = json.dumps({**json.loads(BUILD_JSON), "commit": commit}).encode()
        folder = f"results/BET-2428/bench/build-outputs/{commit}/"
        build = render_job.Build(folder + "metarocq.tar.gz", BUILD_SHA, folder + "build.json",
                                 hashlib.sha256(data).hexdigest(), commit)
        self.store.update({build.object: Blob(BUILD_SIZE, BUILD_SHA), build.build_json_object: data})
        return build

    def job(self, config, *, runner="real", driver_refused=None, client=None, pod=POD, node_cpu=NODE_CPU, job=JOB):
        runner = self.runner if runner == "real" else runner
        reporter = SimpleNamespace(pod=podreport.Pod(podreport.ISSUE_ROOT + "pre-drivers/", job, pod, INTENT))
        bucket = self.bucket if runner is not None else cr.GcsBucket(None, client)

        def beater(on_exit):
            self.beaters.append(FakeBeater(on_exit))
            return self.beaters[-1]

        return cr.CheckJob(config, environ={cr.NODE_ENV: NODE}, reporter=reporter, bucket=bucket, host=self.host,
                           runner=runner, driver_refused=driver_refused,
                           metadata=lambda path, timeout: (200, b"projects/1/machineTypes/n2-highmem-80"),
                           work=str(self.tmp / "work"), clock=lambda: NOW, monotonic=lambda: 0.0,
                           sleep=self.sleeps.append, make_beater=beater, planted=self.planted, probe=self.probe,
                           node_cpu=lambda: node_cpu)

    def record(self, run_id, pod=POD):
        return cr.read_record(self.store[f"{cr.run_dir(run_id)}{pod}/record.json"])

    def written(self, run_id):
        return sorted(name[len(cr.run_dir(run_id)):] for name in self.store if name.startswith(cr.run_dir(run_id)))


@pytest.fixture
def runner(bet):
    return bet["runner"]


@pytest.fixture
def world(tmp_path, runner):
    return World(tmp_path, runner)


def test_constants_equal_their_owners(runner):
    root = bet1402.checkout()
    assert cr.H1_IMAGE_DIGEST == h1.IMAGE_DIGEST
    objects = (root / "scripts/metarocq_measurement/answers/r188/objects.json").read_bytes()
    assert hashlib.sha256(objects).hexdigest() == cr.OBJECTS_SHA256
    compiled = json.loads((root / "scripts/metarocq_measurement/answers/r188/compile.json").read_bytes())
    assert compiled["tree"]["sha256"] == cr.TREE_SHA256
    assert runner.STACK_BYTES == 16 << 30 and runner.CHECK_FILE == "bet1402_check.v"


# --- 5.2: the inputs, one case per row -----------------------------------------------------------------------------


def _store(name):
    """The store's name of an input of the World: ``objects``, ``f_rows``, ``build``, ``build.json`` or ``tree``."""
    def of(world, config):
        return {"objects": config["objects"]["object"], "f_rows": config["f_rows"]["object"], "build": BUILD_OBJECT,
                "build.json": world.build.build_json_object, "tree": world.tree["object"]}[name]
    return of


def _delete(name):
    return lambda w, c, r: w.store.pop(_store(name)(w, c))


def _empty(name):
    return lambda w, c, r: w.store.__setitem__(_store(name)(w, c), Blob(0, hashlib.sha256(b"").hexdigest())
                                                if name in ("build", "tree") else b"")


def _other(name):
    return lambda w, c, r: w.store.__setitem__(_store(name)(w, c), Blob(10, "2" * 64)
                                                if name in ("build", "tree") else b'{"format": 1}')


def _broken(name):
    return lambda w, c, r: w.bucket.broken.add(_store(name)(w, c))


def _times_out(name):
    return lambda w, c, r: w.bucket.fail["stat"].__setitem__(_store(name)(w, c), -1)


def _run(**values):
    def change(w, c, run):
        for key, value in values.items():
            if value is _ABSENT:
                run.pop(key, None)
            else:
                run[key] = value
    return change


def _caps(**values):
    def change(w, c, run):
        caps = dict(run["caps"])
        for key, value in values.items():
            if value is _ABSENT:
                caps.pop(key)
            else:
                caps[key] = value
        run["caps"] = caps
    return change


_ABSENT = object()


def _another_tree(w, c, run):
    """The config names another tree, and the bucket holds that tree's bytes: 5.2 passes only c8d5adb5."""
    c["tree"] = {"object": "results/BET-1402/w5/other/compiled-tree.tar.gz", "sha256": "4" * 64}
    w.store[c["tree"]["object"]] = Blob(TREE_SIZE, "4" * 64)


def _another_objects(w, c, run):
    """The config names another objects.json, and the bucket holds its bytes: 5.2 passes only a0954407."""
    body = w.staged["objects.json"] + b"\n"
    c["objects"] = {"object": cr.driver_object(hashlib.sha256(body).hexdigest(), "objects.json"),
                    "sha256": hashlib.sha256(body).hexdigest()}
    w.store[c["objects"]["object"]] = body


def _entry_require(w, c, run):
    run["object_entry"] = {**run["object_entry"], "require": run["object_entry"]["require"] + "_other"}


INPUT_ROWS = {
    "image H1's: pass": (None, None),
    "image another digest": (lambda w, c, r: c.__setitem__("image_digest", "sha256:" + "0" * 64), "image"),
    "image none read": (lambda w, c, r: c.__setitem__("image_digest", None), "image"),
    "objects.json at its sha256: pass": (None, None),
    "objects.json absent": (_delete("objects"), "objects: absent"),
    "objects.json empty": (_empty("objects"), "objects: empty"),
    "objects.json other sha256": (lambda w, c, r: c["objects"].__setitem__("sha256", "1" * 64), "objects: sha256"),
    "objects.json download fails": (_broken("objects"), "objects: download"),
    "objects.json of another sha256 that its bytes match": (_another_objects, "objects: sha256"),
    "object one of the 60: pass": (None, None),
    "object absent": (_run(object=_ABSENT), "object"),
    "object not among the 60": (_run(object="no_such_object"), "object"),
    "object two names": (_run(object=f"{FAST} {OTHER}"), "object"),
    "object entry not objects.json's": (_entry_require, "object"),
    "forged case, kind object": (_run(object="bet287-sc_loop"), "object"),
    "forged case, kind declaration": (_run(object="bet287-sc_loop", kind="declaration"), "object"),
    "build at the Job's sha256: pass": (None, None),
    "build absent (404)": (_delete("build"), "build: absent"),
    "build empty": (_empty("build"), "build: empty"),
    "build other sha256": (_other("build"), "build: sha256"),
    "build download fails": (_broken("build"), "build: download"),
    "build download times out": (_times_out("build"), "build: download"),
    "build.json other sha256": (_other("build.json"), "build: build.json: sha256"),
    "tree at c8d5adb5: pass": (None, None),
    "tree absent": (_delete("tree"), "tree: absent"),
    "tree empty": (_empty("tree"), "tree: empty"),
    "tree other sha256": (_other("tree"), "tree: sha256"),
    "tree download fails": (_broken("tree"), "tree: download"),
    "tree download times out": (_times_out("tree"), "tree: download"),
    "a tree of another sha256 that its bytes match": (_another_tree, "tree: sha256"),
    "kind object: pass": (None, None),
    "kind absent": (_run(kind=_ABSENT), "kind"),
    "kind empty": (_run(kind=""), "kind"),
    "kind perf": (_run(kind="perf"), "kind"),
    "kind another word": (_run(kind="objects"), "kind"),
    "profile none: pass": (None, None),
    "profile absent": (_run(profile=_ABSENT), "profile"),
    "profile empty": (_run(profile=""), "profile"),
    "profile another word": (_run(profile="full"), "profile"),
    "a declaration given to kind object": (_run(declaration=DECL), "declaration"),
    "time cap 19,780: pass": (None, None),
    "time cap absent": (_caps(time_seconds=_ABSENT), "caps"),
    "time cap 0": (_caps(time_seconds=0), "caps"),
    "time cap negative": (_caps(time_seconds=-1), "caps"),
    "time cap not a number": (_caps(time_seconds="19780"), "caps"),
    "time cap 19,781": (_caps(time_seconds=19781), "caps"),
    "a test cap without the label": (_caps(time_seconds=60), "caps"),
    "memory cap F's row: pass": (None, None),
    "memory cap absent": (_caps(memory_bytes=_ABSENT), "caps"),
    "memory cap not a number": (_caps(memory_bytes="126976000000"), "caps"),
    "memory cap another value": (_caps(memory_bytes=257698037760), "caps"),
    "f_rows.json of other bytes": (_other("f_rows"), "caps: f_rows.json: sha256"),
    "run id the inputs give: pass": (None, None),
    "run id another": (_run(run_id=f"{F[:12]}-{FAST}-object-none-none-cap19779"), "run id"),
}


@pytest.mark.parametrize("row", list(INPUT_ROWS))
def test_check_inputs(world, row):
    change, refused = INPUT_ROWS[row]
    config = world.config(world.runs())
    run = config["runs"][0]
    if change is not None:
        change(world, config, run)
    assert world.job(config).run_one(run).kind == "recorded"
    record = world.record(run["run_id"])
    assert record["input_refused"] == refused
    if refused is None:
        assert record["exit_status"] == 0 and len(world.host.children) == 1
    else:
        assert world.host.children == [] and record["exit_status"] is None
        assert world.written(run["run_id"]) == [f"{POD}/done.json", f"{POD}/pod.log", f"{POD}/record.json"]


def test_check_inputs_test_cap_with_its_label(world):
    """A test cap of 1 to 19,779 s passes with the planted label ``cap`` (the run id names the cap)."""
    world.planted = "cap"
    for seconds in (1, 60, 19779):
        config = world.config(world.runs(planted_cap=seconds))
        run = config["runs"][0]
        world.job(config).run_one(run)
        record = world.record(run["run_id"])
        assert (record["input_refused"], record["caps"]["time_seconds"], record["planted"]) == (None, seconds, "cap")
        assert world.host.children[-1].time_cap == seconds


def _probe_run(world, names, *, sample=1, pod="probe-pod", obj=FAST, build=None, output=None):
    """A finished probe run of ``obj`` (FAST) at ``build`` (F's) of ``sample``, written by check_run itself, whose
    output names ``names``, or is ``output`` (probe lines of a real capture); its run id."""
    world.probe = True
    lines = [f"{cr.PROBE_PREFIX}{json.dumps({'ev': 'decl-start', 'name': name, 'pos': i})}" for i, name in enumerate(names)]
    world.host.output_text = output or "\n".join([*lines, "Environment is well-formed"]) + "\n"
    config = world.config(world.runs(objects=(obj,), sample=sample, build=build), build=build)
    assert world.job(config, pod=pod).run_one(config["runs"][0]).kind == "recorded"
    world.probe, world.host.output_text = False, "Environment is well-formed\n"
    world.host.children.clear()
    return config["runs"][0]["run_id"]


DECLARATION_ROWS = {
    "a qualified name the probe read names: pass": (DECL, 7200, None),
    "declaration absent": (_ABSENT, 7200, "declaration"),
    "declaration empty": ("", 7200, "declaration"),
    "declaration not qualified": (SHORT, 7200, "declaration"),
    "declaration absent from the probe read": ("Corelib.Init.Logic.not_named", 7200, "declaration"),
    "declaration time cap 19,780": (DECL, 19780, "caps"),
    "declaration time cap 7,199": (DECL, 7199, "caps"),
    "declaration time cap 7,201": (DECL, 7201, "caps"),
}


@pytest.mark.parametrize("row", list(DECLARATION_ROWS))
def test_check_inputs_declaration_rows(world, row):
    """kind=declaration: a qualified name that a probe read of the same object at the same build names passes; its
    cap is 7,200 s and no other."""
    declaration, seconds, refused = DECLARATION_ROWS[row]
    # The probe read names an unqualified declaration too (no real probe line does), so that the "not qualified" row
    # is refused by the qualified-name rule itself, not by the probe read.
    _probe_run(world, names=(DECL, "Corelib.Init.Logic.eq", SHORT))
    config = world.config(world.runs(kind="declaration", declaration=DECL))
    run = config["runs"][0]
    if declaration is _ABSENT:
        del run["declaration"]
    else:
        run["declaration"] = declaration
        if declaration:
            run["run_id"] = cr.run_id(F, FAST, "declaration", declaration, "none", seconds, sample=1)
    run["caps"] = {**run["caps"], "time_seconds": seconds}
    assert world.job(config).run_one(run).kind == "recorded"
    record = world.record(run["run_id"])
    assert record["input_refused"] == refused
    if refused is None:
        assert world.host.children[0].time_cap == 7200
        assert (Path(world.tmp) / "work" / "runs" / run["run_id"] / "bet1402_check.v").read_text() == (
            f"Require {world.entries[FAST]['require']}.\nMetaRocq SafeCheck @{DECL}.\n")


@pytest.mark.parametrize(
    "case",
    ["no probe run", "the probe run of another object", "a probe line that does not read", "a probe run not on a probe build"],
)
def test_check_inputs_declaration_probe_read(world, case):
    if case == "a probe line that does not read":
        _probe_run(world, names=(DECL,))
        key = next(name for name in world.store if name.endswith("probe-pod/output.txt"))
        world.store[key] = world.store[key] + f"{cr.PROBE_PREFIX}{{not json\n".encode()
    elif case == "a probe run not on a probe build":
        world.host.output_text = f"{cr.PROBE_PREFIX}{json.dumps({'ev': 'decl-start', 'name': DECL})}\n"
        config = world.config(world.runs())
        world.job(config, pod="probe-pod").run_one(config["runs"][0])
        world.host.children.clear()
    elif case == "the probe run of another object":
        _probe_run(world, names=(DECL,))
    config = world.config(world.runs(kind="declaration", declaration=DECL))
    run = config["runs"][0]
    if case == "the probe run of another object":
        run["probe_run"] = cr.run_id(F, OTHER, "object", None, "none", 19780, sample=1)
    world.job(config).run_one(run)
    assert world.record(run["run_id"])["input_refused"] == "declaration" and world.host.children == []


@pytest.mark.parametrize(
    "answers, refused",
    [
        ({}, None),
        ({"runner.py": 404}, "runner.py: absent"),
        ({"runner.py": b""}, "runner.py: empty"),
        ({"runner.py": b"other bytes\n"}, "runner.py: sha256"),
        ({"runner.py": OSError("connection reset")}, "runner.py: download"),
        ({"setup_gate.py": 404}, "setup_gate.py: absent"),
        ({"setup_gate.py": b"other bytes\n"}, "setup_gate.py: sha256"),
        ({"runner.py": "breaks"}, "runner.py: import"),
    ],
    ids=["both at their staged sha256 and runner.py imports: pass", "runner.py absent", "runner.py empty",
         "runner.py other sha256", "runner.py download fails", "setup_gate.py absent", "setup_gate.py other sha256",
         "runner.py import fails"],
)
def test_check_inputs_driver_rows(world, tmp_path, answers, refused):
    """5.2's driver rows, from the bootstrap's own ``fetch_all`` (``render_job.BOOTSTRAP``), which writes the
    directory that ``check_run.driver`` reads, to the refusal record written through ``podreport``'s client."""
    if answers.get("runner.py") == "breaks":
        world.staged["runner.py"] = b"raise ImportError('a runner.py that does not import')\n"
        answers = {}
    config = world.config(world.runs())
    by_object = {}
    for name, entry in config["driver"].items():
        by_object[entry["object"]] = answers.get(name, world.staged[name])
    namespace = {"__name__": "bootstrap_test"}
    exec(render_job.BOOTSTRAP, namespace)
    sleeps = []

    def fetch(bucket, name):
        answer = by_object[name]
        if isinstance(answer, BaseException):
            raise answer
        return (404, b"Not Found") if answer == 404 else (200, answer)

    directory = tmp_path / "driver"
    assert namespace["fetch_all"](config, str(directory), fetch, sleeps.append) == 0
    loaded, why = cr.driver(str(directory), config)
    assert why == refused
    if refused is None:
        assert loaded.__file__ == str(directory / "runner.py") and loaded.compile_argv is not None
        return
    writes = []

    def write(name, data, create_only):
        writes.append((name.rsplit("/", 1)[-1], create_only))
        world.store[name] = data

    run = config["runs"][0]
    world.job(config, runner=None, driver_refused=why, client=SimpleNamespace(write=write)).run_one(run)
    assert world.record(run["run_id"])["input_refused"] == f"driver: {refused}"
    assert writes == [("pod.log", True), ("record.json", True), ("done.json", True)] and world.host.children == []


def test_check_inputs_order_names_the_first_row(world):
    """Two inputs refused: the gate reports the earlier of its order (the image before the kind)."""
    config = world.config(world.runs())
    config["image_digest"] = None
    run = config["runs"][0]
    run["kind"] = "perf"
    world.job(config).run_one(run)
    assert world.record(run["run_id"])["input_refused"] == "image"


@pytest.mark.parametrize("change", ["absent", "not JSON", "a key of no run", "no run id", "one run id twice",
                                    "a driver file elsewhere", "no run", "a child environment of another form"])
def test_parse_config_refuses(world, change):
    """A config the pod cannot read stops it before any run; a run with no run id has no directory for its refusal."""
    config = world.config(world.runs())
    assert cr.parse_config(json.dumps(config)) == config
    text = json.loads(json.dumps(config))
    if change == "a key of no run":
        text["runs"][0]["case"] = "bet287-sc_loop"
    elif change == "no run id":
        del text["runs"][0]["run_id"]
    elif change == "one run id twice":
        text["runs"].append(dict(text["runs"][0]))
    elif change == "a driver file elsewhere":
        text["driver"]["runner.py"]["object"] = "in/bet/bet2428/driver/elsewhere/runner.py"
    elif change == "no run":
        text["runs"] = []
    elif change == "a child environment of another form":
        text["child_env"] = {"kind": "image"}
    given = {"absent": None, "not JSON": "{"}.get(change, json.dumps(text))
    with pytest.raises(cr.ConfigRefused):
        cr.parse_config(given)


def test_planted_and_probe_inputs():
    assert cr.planted_mode({cr.PLANTED_ENV: ""}) is None and cr.planted_mode({cr.PLANTED_ENV: "cap"}) == "cap"
    for environ in ({}, {cr.PLANTED_ENV: "eviction"}):
        with pytest.raises(cr.ConfigRefused):
            cr.planted_mode(environ)
    assert cr.probe_build({}) is False and cr.probe_build({cr.PROBE_ENV: "1"}) is True
    with pytest.raises(cr.ConfigRefused):
        cr.probe_build({cr.PROBE_ENV: "0"})


# --- the check file and the command ----------------------------------------------------------------------------------


def test_object_check_file_is_fs_for_every_object(runner):
    """kind=object: BET-1402's answer_check_file gives F's check file byte for byte for each of the 60 objects, and
    the Rocq command F's pod ran, given F's tree path."""
    assert len(ROWS) == 60
    for row in ROWS.values():
        pod_dir = STORE / "f-runs" / row["run_id"] / row["pod"]
        tree = f"/tmp/bet1402-runner/runs/{row['run_id']}/tree"
        made = cr.make_invocation("object", "none", row["object_entry"], None, runner=runner, rocq=ROCQ, tree=tree)
        assert made.check_file_sha256 == row["check_file_sha256"]
        assert made.check_text.encode() == (pod_dir / "bet1402_check.v").read_bytes()
        command = re.search(r"; command (.*)$", (pod_dir / "pod.log").read_text(), re.M).group(1)
        assert " ".join(made.argv) == command


@pytest.mark.parametrize("kind", ["object", "declaration"])
@pytest.mark.parametrize("profile", ["none", "perf"])
def test_profiled_declaration(runner, kind, profile):
    """The four kind/profile combinations: the kind's check file and Rocq command first, then, for profile=perf,
    perf's wrapper around that whole command; the file and the Rocq command are those of profile=none."""
    entry = ENTRY
    declaration = DECL if kind == "declaration" else None
    made = cr.make_invocation(kind, profile, entry, declaration, runner=runner, rocq=ROCQ, tree="/w/tree")
    rocq_argv = [ROCQ, "compile", "-native-compiler", "no", "-Q", f"/w/tree/{QMAP[0]}", QMAP[1],
                 "-require-import-from", "MetaRocq.Template", "Loader",
                 "-require-import-from", "MetaRocq.SafeCheckerPlugin", "Loader", "bet1402_check.v"]
    if kind == "declaration":
        assert made.check_text == f"Require {entry['require']}.\nMetaRocq SafeCheck @{DECL}.\n"
    else:
        assert made.check_text == runner.answer_check_file(entry["require"], entry["roots"], entry["checker_prefix"])
    assert made.argv == (["perf", "record", "-F", "99", "-g", "--", *rocq_argv] if profile == "perf" else rocq_argv)
    plain = cr.make_invocation(kind, "none", entry, declaration, runner=runner, rocq=ROCQ, tree="/w/tree")
    assert (plain.check_file_sha256, plain.argv) == (made.check_file_sha256, rocq_argv)


@pytest.mark.parametrize(
    "answer, used, probe",
    [
        ((0, b"", b""), True, "ok"),
        (FileNotFoundError(2, "No such file or directory", "perf"), False,
         "missing executable: [Errno 2] No such file or directory: 'perf'"),
        ((255, b"", b"Error:\nAccess to performance monitoring and observability operations is limited.\n"
                    b"perf_event_paranoid setting is 4\n"), False,
         "exit 255: Error: | Access to performance monitoring and observability operations is limited. | "
         "perf_event_paranoid setting is 4"),
        ((1, b"", b""), False, "exit 1: no message"),
    ],
    ids=["perf stat succeeds: wrap the command", "missing executable", "refused perf_event_open", "another non-zero"],
)
def test_check_inputs_perf_rows(world, answer, used, probe):
    """profile=perf: perf's probe decides; a refusal is recorded and the same kind runs with profile=none, the same
    check file and the unwrapped Rocq command."""
    world.host.perf_answer = answer
    config = world.config(world.runs(profile="perf"))
    run = config["runs"][0]
    world.job(config).run_one(run)
    record = world.record(run["run_id"])
    assert (record["input_refused"], record["profile"]) == (None, "perf")
    assert record["perf"] == {"probe": probe, "used": used, "report": "ok" if used else None}
    assert record["check_file_sha256"] == world.rows[FAST]["check_file_sha256"]
    assert (record["argv"][:6] == ["perf", "record", "-F", "99", "-g", "--"]) == used
    assert world.host.children[0].argv[0] == (PERF_PATH if used else ROCQ)
    assert ({f"{POD}/perf.data", f"{POD}/perf-report.txt"} <= set(world.written(run["run_id"]))) == used


# --- 5.3: the steps, one case per row --------------------------------------------------------------------------------


def _earlier(world, run_id, record):
    prefix = f"{cr.run_dir(run_id)}earlier-pod/"
    world.store[prefix + "done.json"] = b"{}"
    if record is not None:
        world.store[prefix + "record.json"] = record


def _a_record(run, **fields):
    base = {key: None for key in cr.RECORD_KEYS - {"format"}}
    base["node_cpu"] = NODE_CPU
    base.update(run_id=run["run_id"], sample=run["sample"], pod="earlier-pod", started_at=NOW, ended_at=NOW,
                time_cap=False, wall_seconds=1.0, cpu_seconds=1.0)
    base.update(fields)
    return podreport.dumps(cr.record_doc(**base))


def _leaf(**obs):
    return "/sys/fs/cgroup/x", {"made": True, "memory_max": "126976000000\n", "memory_swap_max": "0\n",
                                "memory_events_local": EVENTS, **obs}


#: A JSON integer that no float holds (the float range ends near 1.8e308).
OVERSIZED = 10 ** 400

STEP_ROWS = {
    # row: (how it changes the world before the run, the pod's exit code, what the run leaves)
    "1: an earlier pod's record shows an exit status": ("ran", {"exit_status": 0}),
    "1: an earlier pod's record shows the time cap": ("ran", {"time_cap": True}),
    "1: an earlier pod's record shows the leaf's OOM kill": ("ran", {"oom_killed": True}),
    "1: an earlier pod refused its inputs": ("again", {"input_refused": "tree: sha256"}),
    "1: an earlier pod failed its setup": ("again", {"setup_failed": "stack: null/null"}),
    "1: an earlier pod's record is absent": ("unreadable", None),
    "1: an earlier pod's record does not read": ("unreadable", b"{not json"),
    "1: an earlier pod's record is of another form": ("unreadable", b'{"format": 1}'),
    "1: an earlier pod's record has wall seconds no float holds (numeric_overflow)": (
        "unreadable", {"exit_status": 0, "wall_seconds": OVERSIZED}),
    "1: an earlier pod's record has CPU seconds no float holds (numeric_overflow)": (
        "unreadable", {"exit_status": 0, "cpu_seconds": OVERSIZED}),
    "2: an input refused": ("input", None),
    "3: the leaf not made": ("setup", {"leaf_answer": (None, {"made": False, "memory_max": None})}),
    "3: memory.max reads another value": ("setup", {"leaf_answer": _leaf(memory_max="max\n")}),
    "3: memory.swap.max reads another value": ("setup", {"leaf_answer": _leaf(memory_swap_max=None)}),
    "4: the stack refused": ("setup", {"child_ready": False}),
    "4: the stack reads back less": ("setup", {"limits": "Max stack size            8388608          unlimited          bytes\n"}),
    "4: the hard stack reads back less": ("setup", {"limits": f"Max stack size            {16 << 30}          8388608          bytes\n"}),
    "5: rocq ends by itself": ("ran-here", {"end": "self"}),
    "5: the time cap": ("ran-here", {"end": "time"}),
    "5: the leaf's own OOM kill": ("ran-here", {"end": "oom"}),
    "6: a sampler read fails": ("gap", None),
    "7: an upload fails 3 times": ("upload", None),
    "the pod evicted, its node lost (no done.json)": ("evicted", None),
}

SETUP_FAILED = {
    "3: the leaf not made": "cgroup: not made",
    "3: memory.max reads another value": 'cgroup: memory.max reads "max"',
    "3: memory.swap.max reads another value": "cgroup: memory.swap.max reads null",
    "4: the stack refused": "stack: the child did not set its stack or join the leaf",
    "4: the stack reads back less": "stack: 8192/null",
    "4: the hard stack reads back less": "stack: 16777216/8192",
}


@pytest.mark.parametrize("row", list(STEP_ROWS))
def test_step_failures(world, row, capsys):
    how, detail = STEP_ROWS[row]
    config = world.config(world.runs())
    run = config["runs"][0]
    here = f"{cr.run_dir(run['run_id'])}{POD}/"
    if how == "ran":
        _earlier(world, run["run_id"], _a_record(run, **detail))
    elif how == "again":
        _earlier(world, run["run_id"], _a_record(run, **detail))
    elif how == "unreadable":
        _earlier(world, run["run_id"], _a_record(run, **detail) if isinstance(detail, dict) else detail)
    elif how == "input":
        world.store[world.tree["object"]] = Blob(TREE_SIZE, "3" * 64)
    elif how in ("setup", "ran-here"):
        for key, value in detail.items():
            setattr(world.host, key, value)
    elif how == "gap":
        world.host.unreadable = {f"{world.host.leaf}/memory.current"}
    elif how == "upload":
        world.bucket.fail["put"][here + "record.json"] = 3
    elif how == "evicted":
        world.store[f"{cr.run_dir(run['run_id'])}evicted-pod/output.txt"] = b"partial output\n"
    before = dict(world.store)
    code, setup_error = world.job(config).run()
    out = capsys.readouterr().out
    assert setup_error is None
    ran = [child for child in world.host.children if child.time_cap is not None]
    if how == "ran":
        assert (code, world.store == before, world.host.children) == (0, True, [])
        return
    if how == "unreadable":
        assert (code, world.store == before, world.host.children) == (4, True, [])
        assert "refused: earlier pod unreadable: earlier-pod" in out
        return
    if how == "upload":
        assert code == 3 and world.sleeps == [5, 15] and world.bucket.puts.count(here + "record.json") == 3
        assert "no done.json; the record:" in out and f'"run_id": "{run["run_id"]}"' in out
        assert here + "done.json" not in world.store
        return
    assert code == 0 and here + "done.json" in world.store
    record = world.record(run["run_id"])
    if how == "input":
        assert (record["input_refused"], ran) == ("tree: sha256", [])
    elif how == "setup":
        assert (record["setup_failed"], record["exit_status"], ran) == (SETUP_FAILED[row], None, [])
        assert world.host.removed == ([] if world.host.leaf_answer and world.host.leaf_answer[0] is None else
                                      [world.host.leaf_answer[0] if world.host.leaf_answer else world.host.leaf])
    elif how in ("again", "evicted"):
        assert record["exit_status"] == 0 and len(ran) == 1
        assert all(name in world.store for name in before)
    elif how == "ran-here":
        end = detail["end"]
        assert (record["exit_status"], record["time_cap"], record["oom_killed"]) == {
            "self": (0, False, False), "time": (-9, True, False), "oom": (-9, False, True)}[end]
        assert record["memory_peak_bytes"] == 2570354688 and record["cpu_seconds"] == 30.225
        assert here + "output.txt" in world.store and ran[0].time_cap == 19780
    elif how == "gap":
        samples = [json.loads(line) for line in world.store[here + "samples.jsonl"].splitlines()]
        assert record["exit_status"] == 0 and samples and all(
            line["gaps"] == ["memory.current"] and line["memory_current"] is None and line["at"] == NOW for line in samples)


def test_sampler_gap_line_and_parts(tmp_path):
    """A failed read leaves its value null and names itself, with the line's time; a part that fails goes with the
    next."""
    host, parts, fail = FakeHost(), [], [True]
    host.files = {"/leaf/memory.current": "4096\n", "/leaf/cgroup.procs": "11\n12\n",
                  "/proc/11/status": "Name:\trocq\nVmRSS:\t 10 kB\nOther:\tx\n"}

    def upload(number, text):
        if fail and fail.pop(0):
            raise cr.BucketError("upload: HTTP 503")
        parts.append((number, text))

    sampler = cr.Sampler(host, "/leaf", str(tmp_path / "s.jsonl"), upload_part=upload, clock=lambda: NOW,
                         monotonic=lambda: 30.0, per_part=1, log=lambda text: None)
    first = sampler.sample()
    assert first == {"at": NOW, "seconds": 0.0, "memory_current": 4096, "gaps": ["/proc/12/status"],
                     "procs": [{"pid": 11, "status": {"Name": "rocq", "VmRSS": "10 kB"}}, {"pid": 12, "status": None}]}
    del host.files["/leaf/memory.current"]
    second = sampler.sample()
    assert second["memory_current"] is None and second["gaps"] == ["memory.current", "/proc/12/status"]
    assert [number for number, _ in parts] == [1] and parts[0][1].count("\n") == 2 and sampler.parts == 1
    assert [json.loads(line) for line in (tmp_path / "s.jsonl").read_text().splitlines()] == [first, second]


def test_sampler_loop_samples_until_stopped(tmp_path):
    host = FakeHost()
    host.files = {"/leaf/memory.current": "1\n", "/leaf/cgroup.procs": ""}
    sampler = cr.Sampler(host, "/leaf", str(tmp_path / "s.jsonl"), upload_part=lambda n, t: None, clock=lambda: NOW,
                         monotonic=lambda: 0.0, per_part=100, log=lambda text: None)
    waits = iter([False, False, True])
    sampler.loop(SimpleNamespace(wait=lambda seconds: next(waits)))
    assert sampler.count == 3


def test_beat_write_failures_stop_nothing(world):
    """The beat thread alive after failed writes (the architect's ruling): the run goes on to its record."""
    config = world.config(world.runs())
    run = config["runs"][0]
    job = world.job(config)
    world.host.during_run = lambda child: setattr(world.beaters[0], "failed_writes", 2)
    assert job.run() == (0, None)
    assert world.host.killed == [] and world.record(run["run_id"])["exit_status"] == 0


def test_beat_thread_ended_stops_the_child_and_the_pod(world):
    """The beat thread ended while rocq ran: cgroup.kill on the leaf, no done.json for that run, no further run, and
    end.json's setup_error names the beat (exit 6)."""
    config = world.config(world.runs(objects=(FAST, OTHER)))
    job = world.job(config)
    world.host.during_run = lambda child: world.beaters[0].on_exit("the beat loop raised RuntimeError: gone")
    assert job.run() == (6, {"step": "beat", "message": "the beat loop raised RuntimeError: gone"})
    assert world.host.killed == [world.host.leaf] and len(world.host.children) == 1
    assert [world.written(run["run_id"]) for run in config["runs"]] == [[], []]


def test_a_child_that_fails_leaves_no_leaf_and_no_done(world, capsys):
    """``runner.Child.run`` raising: the leaf is removed, the run has no done.json, and the pod exits 1 (a run failed
    without its records); the next run of the Job still runs."""
    config = world.config(world.runs(objects=(FAST, OTHER)))
    failing = [True]

    def fail_once(child):
        if failing and failing.pop():
            raise OSError("wait4: interrupted")

    world.host.during_run = fail_once
    assert world.job(config).run() == (1, None)
    first, second = (run["run_id"] for run in config["runs"])
    assert world.host.removed == [world.host.leaf, world.host.leaf]
    assert world.written(first) == [] and world.record(second)["exit_status"] == 0
    assert "failed without its records" in capsys.readouterr().out


def test_record_round_trip(world):
    """A run's record.json, written by check_run and uploaded, read back by read_record, with each field T3 names."""
    world.probe = True
    config = world.config(world.runs())
    run = config["runs"][0]
    world.job(config).run_one(run)
    record = world.record(run["run_id"])
    assert record["run_id"] == f"{F[:12]}-{FAST}-object-none-none-cap19780"
    assert {key: record[key] for key in ("build_commit", "kind", "declaration", "profile", "exit_status", "time_cap",
                                         "oom_killed", "memory_peak_bytes", "node", "instance_type", "image_digest",
                                         "build_sha256", "tree_sha256", "probe", "planted", "input_refused",
                                         "setup_failed", "wall_seconds", "cpu_seconds", "caps")} == {
        "build_commit": F, "kind": "object", "declaration": None, "profile": "none", "exit_status": 0,
        "time_cap": False, "oom_killed": False, "memory_peak_bytes": 2570354688, "node": NODE,
        "instance_type": "n2-highmem-80", "image_digest": h1.IMAGE_DIGEST, "build_sha256": BUILD_SHA,
        "tree_sha256": cr.TREE_SHA256, "probe": True, "planted": None, "input_refused": None, "setup_failed": None,
        "wall_seconds": 30.246, "cpu_seconds": 30.225, "caps": {"time_seconds": 19780, "memory_bytes": 126976000000}}
    assert (record["format"], record["sample"]) == (3, 1)
    raw = json.loads(world.store[f"{cr.run_dir(run['run_id'])}{POD}/record.json"])
    assert set(raw) == cr.RECORD_KEYS and raw == record
    assert record["node_cpu"] == {"model": "Intel(R) Xeon(R) CPU @ 2.80GHz", "cpus": 80, "mem_total_kb": 660454944,
                                  "errors": {}}
    assert record["check_file_sha256"] == world.rows[FAST]["check_file_sha256"]
    assert record["argv"][0] == ROCQ and record["argv"][-1] == "bet1402_check.v" and record["executable"] == ROCQ
    names = [name.rsplit("/", 1)[-1] for name in world.bucket.puts if name.startswith(cr.run_dir(run["run_id"]))]
    assert names == ["bet1402_check.v", "output.txt", "pod.log", "record.json", "samples.jsonl", "done.json"]
    with pytest.raises(ValueError):
        cr.read_record(world.store[f"{cr.run_dir(run['run_id'])}{POD}/done.json"])


#: Each change of a record that the runner wrote (format 3), and ``read_record``'s exact refusal.
READ_RECORD_REFUSALS = {
    "no exit status, time cap or OOM kill": "a run with no refusal, no exit status, no time cap and no OOM kill",
    "two refusals": "input_refused and setup_failed are not one text or none",
    "a key more": "not a record of check_run's form: its keys are not those of format 3: missing [], extra ['verdict']",
    "a wall that is no number": "a run that ran without its wall and CPU seconds",
    "format 3 without node_cpu": "not a record of check_run's form: its keys are not those of format 3: missing "
                                 "['node_cpu'], extra []",
    "format 3 without sample": "not a record of check_run's form: its keys are not those of format 3: missing "
                               "['sample'], extra []",
    "format 2 with sample": "not a record of check_run's form: its keys are not those of format 2: missing [], extra "
                            "['sample']",
    "format 2 without node_cpu": "not a record of check_run's form: its keys are not those of format 2: missing "
                                 "['node_cpu'], extra []",
    "format 2 with node_cpu null": "node_cpu is not {cpus, errors, mem_total_kb, model}",
    "format 1 with node_cpu": "not a record of check_run's form: its keys are not those of format 1: missing [], extra "
                              "['node_cpu', 'sample']",
    "format 4": "not a record of check_run's form: format 4 is not 1 or 2 or 3",
    "format true": "not a record of check_run's form: format True is not 1 or 2 or 3",
    "format 3.0": "not a record of check_run's form: format 3.0 is not 1 or 2 or 3",
    "node_cpu null": "node_cpu is not {cpus, errors, mem_total_kb, model}",
    "node_cpu model null without its error": "node_cpu's model is null without its error, or given with one",
    "node_cpu cpus given with an error": "node_cpu's cpus is null without its error, or given with one",
    "node_cpu cpus zero": "node_cpu's cpus 0 is not of its form",
    "node_cpu an unknown field error": "node_cpu's errors is not a mapping of its fields",
    "numeric_overflow: wall seconds no float holds": "a run that ran without its wall and CPU seconds",
    "numeric_overflow: CPU seconds no float holds": "a run that ran without its wall and CPU seconds",
}


@pytest.mark.parametrize("change", list(READ_RECORD_REFUSALS))
def test_read_record_refuses(world, change):
    config = world.config(world.runs())
    run = config["runs"][0]
    world.job(config).run_one(run)
    data = world.store[f"{cr.run_dir(run['run_id'])}{POD}/record.json"]
    format2 = ("format 2 without node_cpu", "format 2 with node_cpu null")
    doc = json.loads(historical(data, 2) if change in format2 else data)
    if change == "no exit status, time cap or OOM kill":
        doc["exit_status"] = None
    elif change == "two refusals":
        doc.update(input_refused="image", setup_failed="stack: null/null")
    elif change == "a key more":
        doc["verdict"] = "accepted"
    elif change == "a wall that is no number":
        doc["wall_seconds"] = "30"
    elif change == "numeric_overflow: wall seconds no float holds":
        doc["wall_seconds"] = OVERSIZED
    elif change == "numeric_overflow: CPU seconds no float holds":
        doc["cpu_seconds"] = OVERSIZED
    elif change in ("format 3 without node_cpu", "format 2 without node_cpu"):
        del doc["node_cpu"]
    elif change == "format 3 without sample":
        del doc["sample"]
    elif change == "format 2 with sample":
        doc["format"] = 2
    elif change == "format 1 with node_cpu":
        doc["format"] = 1
    elif change in ("format 4", "format true", "format 3.0"):
        doc["format"] = {"format 4": 4, "format true": True, "format 3.0": 3.0}[change]
    elif change in ("node_cpu null", "format 2 with node_cpu null"):
        doc["node_cpu"] = None
    elif change == "node_cpu model null without its error":
        doc["node_cpu"]["model"] = None
    elif change == "node_cpu cpus given with an error":
        doc["node_cpu"]["errors"] = {"cpus": "os.cpu_count() answered None"}
    elif change == "node_cpu cpus zero":
        doc["node_cpu"]["cpus"] = 0
    else:
        doc["node_cpu"]["errors"] = {"swap": "no such line"}
    with pytest.raises(ValueError) as refused:
        cr.read_record(json.dumps(doc).encode())
    assert str(refused.value) == READ_RECORD_REFUSALS[change]


def test_read_record_reads_format_1(world):
    """A real format-1 record, the first probe run's (the private store's ``probe/first-run/record.json``, written by
    check_run before node_cpu), reads as sample 1 (its raw keys exactly format 1's, ``sample`` set only in the record
    ``read_record`` gives); the same with ``node_cpu`` added or ``format`` 2 does not."""
    data = (STORE / "probe" / "first-run" / "record.json").read_bytes()
    doc = cr.read_record(data)
    assert set(json.loads(data)) == cr.RECORD_KEYS_V1 and doc == {**json.loads(data), "sample": 1}
    assert doc["format"] == 1 and "node_cpu" not in doc and cr.rocq_ran(doc)
    for change in ({"node_cpu": NODE_CPU}, {"format": 2}):
        with pytest.raises(ValueError, match="its keys are not those of format"):
            cr.read_record(json.dumps({**json.loads(data), **change}).encode())


def test_record_doc_refuses_a_node_cpu_of_another_form(world):
    config = world.config(world.runs())
    base = json.loads(_a_record(config["runs"][0]))
    del base["format"]
    assert cr.record_doc(**base)["format"] == cr.RECORD_FORMAT == 3
    for node_cpu in (None, {**NODE_CPU, "model": None}, {**NODE_CPU, "cpus": True}):
        with pytest.raises(ValueError, match="node_cpu"):
            cr.record_doc(**{**base, "node_cpu": node_cpu})


def test_read_node_cpu_reads_the_three_values():
    assert NODE_CPU == {"model": "Intel(R) Xeon(R) CPU @ 2.80GHz", "cpus": 80, "mem_total_kb": 660454944, "errors": {}}
    node = json.loads((BENCH / "fixtures" / "nodes" / "node-grade-ondemand.json").read_bytes())
    assert (str(NODE_CPU["cpus"]), f"{NODE_CPU['mem_total_kb']}Ki") == (node["status"]["capacity"]["cpu"],
                                                                       node["status"]["capacity"]["memory"])
    # gVisor's /proc/cpuinfo (this issue pod's, read 2026-12-06) says "unknown": the reader keeps what the file says.
    gvisor = cr.read_node_cpu({cr.CPUINFO: "processor\t: 0\nmodel name\t: unknown\n", cr.MEMINFO: MEMINFO_TEXT}.__getitem__,
                              lambda: 3)
    assert (gvisor["model"], gvisor["cpus"], gvisor["errors"]) == ("unknown", 3, {})
    assert cr.node_cpu_problem(cr.read_node_cpu()) is None


def _unreadable(path):
    raise PermissionError(13, "Permission denied", path)


@pytest.mark.parametrize(
    "files, cpus, wanted",
    [
        ({}, lambda: 80, {"model": "/proc/cpuinfo: PermissionError: [Errno 13] Permission denied: '/proc/cpuinfo'",
                          "mem_total_kb": "/proc/meminfo: PermissionError: [Errno 13] Permission denied: '/proc/meminfo'"}),
        ({cr.CPUINFO: "processor\t: 0\nvendor_id\t: GenuineIntel\n", cr.MEMINFO: MEMINFO_TEXT}, lambda: 80,
         {"model": "/proc/cpuinfo has no 'model name' line"}),
        ({cr.CPUINFO: "processor\t: 0\nmodel name\t: \n", cr.MEMINFO: MEMINFO_TEXT}, lambda: 80,
         {"model": "/proc/cpuinfo's first 'model name' line is empty"}),
        ({cr.CPUINFO: CPUINFO_TEXT, cr.MEMINFO: "MemFree:  1 kB\n"}, lambda: 80,
         {"mem_total_kb": "/proc/meminfo has no MemTotal line"}),
        ({cr.CPUINFO: CPUINFO_TEXT, cr.MEMINFO: "MemTotal:  660454944 MB\n"}, lambda: 80,
         {"mem_total_kb": "/proc/meminfo: MemTotal is not one line '<kB> kB' above 0: ['MemTotal:  660454944 MB']"}),
        ({cr.CPUINFO: CPUINFO_TEXT, cr.MEMINFO: MEMINFO_TEXT}, lambda: None, {"cpus": "os.cpu_count() answered None"}),
    ],
    ids=["both files unreadable", "no model name line", "an empty model name", "no MemTotal line",
         "MemTotal of another unit", "os.cpu_count() answers None"],
)
def test_read_node_cpu_keeps_each_read_error(files, cpus, wanted):
    """Each value that does not read is null with its error kept, never a default; the record writer takes it."""
    read = lambda path: files[path] if path in files else _unreadable(path)  # noqa: E731
    value = cr.read_node_cpu(read, cpus)
    assert value["errors"] == wanted
    assert {field for field in cr.NODE_CPU_FIELDS if value[field] is None} == set(wanted)
    assert cr.node_cpu_problem(value) is None


def test_record_of_an_unreadable_node(world):
    """A pod whose /proc files do not read still records each run, its node_cpu null with the errors."""
    config = world.config(world.runs())
    run = config["runs"][0]
    unread = cr.read_node_cpu(_unreadable, lambda: None)
    world.job(config, node_cpu=unread).run_one(run)
    record = world.record(run["run_id"])
    assert (record["exit_status"], record["node_cpu"]["model"], record["node_cpu"]["cpus"]) == (0, None, None)
    assert set(record["node_cpu"]["errors"]) == set(cr.NODE_CPU_FIELDS)


# --- plan.md v23: independent samples and historical records ---------------------------------------------------------

#: The run id every run of FAST at F's build (kind object, profile none, cap 19,780 s) had before the sample index.
HISTORICAL_RUN_ID = f"{F[:12]}-{FAST}-object-none-none-cap19780"
#: A fresh Job and pod for each try: a retry, or another sample, runs in a Job and a pod of its own.
FRESH = {n: (f"bet2428-bench-check-00000000000{n}", f"bet2428-bench-check-00000000000{n}-p0d{n}x") for n in range(1, 10)}
#: I4's values: none is a sample index.
BAD_SAMPLES = (0, -1, True, None, "", 1.5, float("nan"), float("inf"), "2")
#: I6's suffixes after HISTORICAL_RUN_ID, and read_run_id's cause for each.
MALFORMED_SUFFIXES = {
    "-sample": "its suffix -sample is not -sample<N> of a whole number N without leading zeros",
    "-sample0": "its suffix -sample0 is not -sample<N> of a whole number N without leading zeros",
    "-sample02": "its suffix -sample02 is not -sample<N> of a whole number N without leading zeros",
    "-samplex": "its suffix -samplex is not -sample<N> of a whole number N without leading zeros",
    "-sample-2": "its suffix -sample-2 is not -sample<N> of a whole number N without leading zeros",
    "-sample1": "sample 1's run id has no suffix, never -sample1",
}


def sample_of_length(base: str, length: int) -> int:
    """The sample index that makes the run id ``<base>-sample<N>`` ``length`` bytes long (``base``: sample 1's)."""
    digits = length - len(base) - len(cr.SAMPLE_SUFFIX)
    assert digits >= 2
    return 10 ** (digits - 1)


def _ran(world) -> list:
    """The fake host's children that ran ``rocq`` (``FakeChild.run`` sets the time cap)."""
    return [child for child in world.host.children if child.time_cap is not None]


def _sampled(world, sample, **kwargs) -> tuple:
    """The config of one run of ``sample`` (``render_job.make_runs`` and ``config_doc``) and that run."""
    config = world.config(world.runs(sample=sample, **kwargs))
    return config, config["runs"][0]


def _raw(world, run, pod=POD) -> dict:
    return json.loads(world.store[f"{cr.run_dir(run['run_id'])}{pod}/record.json"])


def _refusal(error_type, call, *args, **kwargs) -> str:
    with pytest.raises(error_type) as refused:
        call(*args, **kwargs)
    return str(refused.value)


def _i1(world, ctx):
    config, _ = _sampled(world, 1)
    v1 = {**config, "format": 1, "runs": [{k: v for k, v in run.items() if k != "sample"} for run in config["runs"]]}
    assert set(v1["runs"][0]) == cr.RUN_KEYS_V1
    parsed = cr.parse_config(json.dumps(v1))
    run = parsed["runs"][0]
    assert (parsed["format"], run["run_id"], run["sample"]) == (1, HISTORICAL_RUN_ID, 1)
    assert cr.run_dir(run["run_id"]) == f"results/BET-2428/bench/run-dirs/{HISTORICAL_RUN_ID}/"
    assert world.job(parsed).run_one(run) == cr.Outcome("recorded")
    assert (world.record(HISTORICAL_RUN_ID)["format"], world.record(HISTORICAL_RUN_ID)["sample"]) == (3, 1)
    written = world.store[f"{cr.run_dir(HISTORICAL_RUN_ID)}{POD}/record.json"]
    for form in (1, 2):
        old = historical(written, form)
        assert set(json.loads(old)) == cr.RECORD_KEYS_BY_FORMAT[form] and "sample" not in json.loads(old)
        assert (cr.read_record(old)["format"], cr.read_record(old)["sample"]) == (form, 1)
    real = cr.read_record((STORE / "probe" / "first-run" / "record.json").read_bytes())
    assert (real["format"], real["sample"], cr.read_run_id(real["run_id"]).sample) == (1, 1, 1)


def _i2(world, ctx):
    config, run = _sampled(world, 1)
    assert (run["run_id"], run["sample"]) == (HISTORICAL_RUN_ID, 1)
    assert cr.run_id(F, FAST, "object", None, "none", 19780, sample=1) == HISTORICAL_RUN_ID
    assert cr.parse_config(json.dumps(config)) == config
    assert world.job(config).run_one(run) == cr.Outcome("recorded")
    assert f"{POD}/record.json" in world.written(HISTORICAL_RUN_ID)
    assert (_raw(world, run)["sample"], world.record(HISTORICAL_RUN_ID)["sample"]) == (1, 1)


def _i3(world, ctx):
    runs, records = {}, {}
    for sample in (1, 2, 3):
        config, runs[sample] = _sampled(world, sample)
        job, pod = FRESH[sample]
        assert world.job(config, pod=pod, job=job).run_one(runs[sample]) == cr.Outcome("recorded")
        records[sample] = world.record(runs[sample]["run_id"], pod=pod)
    assert [runs[n]["run_id"] for n in (1, 2, 3)] == [HISTORICAL_RUN_ID, f"{HISTORICAL_RUN_ID}-sample2",
                                                     f"{HISTORICAL_RUN_ID}-sample3"]
    assert len({cr.run_dir(runs[n]["run_id"]) for n in (1, 2, 3)}) == 3

    def same(doc):
        return {key: value for key, value in doc.items() if key not in ("run_id", "sample", "pod", "job")}

    assert same(runs[1]) == same(runs[2]) == same(runs[3])
    assert same(records[1]) == same(records[2]) == same(records[3])
    assert [records[n]["sample"] for n in (1, 2, 3)] == [1, 2, 3]


def _i4(world, ctx):
    config, run = _sampled(world, 2)
    world.job(config).run_one(run)
    raw = _raw(world, run)
    for value in BAD_SAMPLES:
        reason = f"sample {value!r} is not a whole number of 1 or more"
        assert cr.sample_problem(value) == reason
        assert _refusal(ValueError, cr.run_id, F, FAST, "object", None, "none", 19780, sample=value) == reason
        changed = {**config, "runs": [{**run, "sample": value}]}
        assert _refusal(cr.ConfigRefused, cr.parse_config, json.dumps(changed)) == f"run 0: {reason}"
        fields = {key: value for key, value in raw.items() if key != "format"}
        assert _refusal(ValueError, cr.record_doc, **{**fields, "sample": value}) == reason
        assert _refusal(ValueError, cr.read_record, json.dumps({**raw, "sample": value}).encode()) == reason
    # In the pod: the config is refused before any run, end.json naming the sample (exit 2), no run directory.
    transport = ctx.fakes["FakeTransport"](ctx.store)
    environ = _pod_environ(json.dumps({**config, "runs": [{**run, "sample": 0}]}))
    assert cr.main(environ, transport=transport, directory=str(ctx.tmp_path / "d"), work=str(ctx.tmp_path / "w"),
                   reports_work=str(ctx.tmp_path / "reports")) == 2
    (end,) = [json.loads(body) for name, body in ctx.store.items() if name.endswith("/end.json")]
    assert end["setup_error"] == {"step": "config", "message": "run 0: sample 0 is not a whole number of 1 or more"}
    assert not [name for name in ctx.store if name.startswith(cr.RUN_DIRS)]


def _i5(world, ctx):
    config, run = _sampled(world, 2)
    rid = f"{HISTORICAL_RUN_ID}-sample2"
    without = {key: value for key, value in run.items() if key != "sample"}
    for runs, form, reason in (
            ([without], 2, "run 0 has no sample: each run of config format 2 gives its own"),
            ([{**run, "sample": 3}], 2, f"run 0: sample 3 disagrees with run id '{rid}', whose sample is 2"),
            ([without], 1, f"run 0: sample 1 disagrees with run id '{rid}', whose sample is 2")):
        assert _refusal(cr.ConfigRefused, cr.parse_config, json.dumps({**config, "format": form, "runs": runs})) == reason
    assert world.job(config).run_one(run) == cr.Outcome("recorded")
    raw = _raw(world, run)
    disagrees = f"sample 3 disagrees with run id '{rid}', whose sample is 2"
    assert _refusal(ValueError, cr.read_record, json.dumps({k: v for k, v in raw.items() if k != "sample"}).encode()) == (
        "not a record of check_run's form: its keys are not those of format 3: missing ['sample'], extra []")
    assert _refusal(ValueError, cr.read_record, json.dumps({**raw, "sample": 3}).encode()) == disagrees
    assert _refusal(ValueError, cr.read_record, historical(json.dumps(raw).encode(), 2)) == (
        f"sample 1 disagrees with run id '{rid}', whose sample is 2")
    assert _refusal(ValueError, cr.record_doc, **{k: v for k, v in {**raw, "sample": 3}.items() if k != "format"}) == disagrees
    # The same for sample 1: a config of format 2 or a record of format 3 without its sample is refused, never read as
    # sample 1, though its run id has no suffix.
    one, run1 = _sampled(world, 1)
    bare = {key: value for key, value in run1.items() if key != "sample"}
    assert _refusal(cr.ConfigRefused, cr.parse_config, json.dumps({**one, "runs": [bare]})) == (
        "run 0 has no sample: each run of config format 2 gives its own")
    assert world.job(one).run_one(run1) == cr.Outcome("recorded")
    raw1 = _raw(world, run1)
    assert _refusal(ValueError, cr.read_record, json.dumps({k: v for k, v in raw1.items() if k != "sample"}).encode()) == (
        "not a record of check_run's form: its keys are not those of format 3: missing ['sample'], extra []")


def _i6(world, ctx):
    config, run = _sampled(world, 2)
    for form in (3, 0, "2", True, None, 2.0):
        assert _refusal(cr.ConfigRefused, cr.parse_config, json.dumps({**config, "format": form})) == (
            f"BET2428_CONFIG's format {form!r} is not 1 or 2")
    world.job(config).run_one(run)
    raw = _raw(world, run)
    for data, reason in ((None, "absent or empty"), (b"", "absent or empty"), (b"{not json", "not JSON"),
                         (json.dumps({**raw, "format": 4}).encode(),
                          "not a record of check_run's form: format 4 is not 1 or 2 or 3")):
        assert _refusal(ValueError, cr.read_record, data) == reason
    for suffix, cause in {**MALFORMED_SUFFIXES, "-other": None}.items():
        text = HISTORICAL_RUN_ID + suffix
        reason = f"run id {text!r} is not of run_id's form" if cause is None else f"run id {text!r}: {cause}"
        assert _refusal(ValueError, cr.read_run_id, text) == reason and cr.parse_run_id(text) is None
        changed = {**config, "runs": [{**run, "run_id": text}]}
        assert _refusal(cr.ConfigRefused, cr.parse_config, json.dumps(changed)) == f"run 0: {reason}"
        assert _refusal(ValueError, cr.read_record, json.dumps({**raw, "run_id": text}).encode()) == reason
    assert cr.run_id(F, FAST, "object", None, "none", 19780, sample=1) == HISTORICAL_RUN_ID


def _i7(world, ctx):
    for length in (199, 200):
        sample = sample_of_length(HISTORICAL_RUN_ID, length)
        config, run = _sampled(world, sample)
        assert (run["run_id"], len(run["run_id"].encode())) == (f"{HISTORICAL_RUN_ID}-sample{sample}", length)
        assert cr.read_run_id(run["run_id"]).sample == sample and cr.parse_config(json.dumps(config)) == config
        assert world.job(config).run_one(run) == cr.Outcome("recorded")
        assert world.record(run["run_id"])["sample"] == sample


def _i8(world, ctx):
    sample = sample_of_length(HISTORICAL_RUN_ID, 201)
    text = f"{HISTORICAL_RUN_ID}-sample{sample}"
    reason = f"run id {text!r} (201 bytes) is not a run directory's name of at most 200 bytes"
    assert _refusal(ValueError, cr.run_id, F, FAST, "object", None, "none", 19780, sample=sample) == reason
    assert _refusal(ValueError, cr.read_run_id, text) == reason
    config, run = _sampled(world, 2)
    changed = {**config, "runs": [{**run, "run_id": text, "sample": sample}]}
    assert _refusal(cr.ConfigRefused, cr.parse_config, json.dumps(changed)) == f"run 0: {reason}"
    assert _refusal(render_job.Refused, world.runs, sample=sample) == f"the run id of {FAST}, sample {sample}: {reason}"


def _i9(world, ctx):
    config, run = _sampled(world, 1)
    assert world.job(config).run_one(run) == cr.Outcome("recorded")
    before = dict(world.store)
    ctx.capsys.readouterr()
    job, pod = FRESH[1]
    assert world.job(config, pod=pod, job=job).run_one(run) == cr.Outcome("skipped", POD)
    assert (world.store == before, len(_ran(world))) == (True, 1)
    assert f"[check_run {NOW}] run {HISTORICAL_RUN_ID} (sample 1): pod {POD} finished it; nothing run" in (
        ctx.capsys.readouterr().out.splitlines())


def _i10(world, ctx):
    one, run1 = _sampled(world, 1)
    assert world.job(one).run_one(run1) == cr.Outcome("recorded")
    first = {name: body for name, body in world.store.items() if name.startswith(cr.run_dir(run1["run_id"]))}
    two, run2 = _sampled(world, 2)
    job, pod = FRESH[2]
    assert world.job(two, pod=pod, job=job).run_one(run2) == cr.Outcome("recorded")
    assert len(_ran(world)) == 2
    record = world.record(run2["run_id"], pod=pod)
    assert (record["run_id"], record["sample"], record["exit_status"]) == (f"{HISTORICAL_RUN_ID}-sample2", 2, 0)
    assert json.loads(world.store[f"{cr.run_dir(run2['run_id'])}{pod}/done.json"]) == {
        "format": 1, "run_id": run2["run_id"], "pod": pod}
    assert {name: body for name, body in world.store.items() if name.startswith(cr.run_dir(run1["run_id"]))} == first


def _i11(world, ctx):
    runs = {sample: _sampled(world, sample) for sample in (1, 2, 3)}
    for sample, (config, run) in runs.items():
        job, pod = FRESH[sample]
        assert world.job(config, pod=pod, job=job).run_one(run) == cr.Outcome("recorded")
    before = dict(world.store)
    job, pod = FRESH[4]
    assert world.job(runs[2][0], pod=pod, job=job).run_one(runs[2][1]) == cr.Outcome("skipped", FRESH[2][1])
    assert (len(_ran(world)), world.store == before) == (3, True)
    finished = [world.record(runs[n][1]["run_id"], pod=FRESH[n][1]) for n in (1, 2, 3)]
    assert [(r["sample"], r["run_id"], cr.rocq_ran(r), r["exit_status"]) for r in finished] == [
        (n, runs[n][1]["run_id"], True, 0) for n in (1, 2, 3)]
    assert all(f"{cr.run_dir(runs[n][1]['run_id'])}{FRESH[n][1]}/done.json" in world.store for n in (1, 2, 3))


def _i12(world, ctx):
    runs = {sample: _sampled(world, sample) for sample in (1, 2, 3, 4, 5)}

    def run(sample, attempt):
        job, pod = FRESH[attempt]
        return world.job(runs[sample][0], pod=pod, job=job).run_one(runs[sample][1])

    def record(sample, attempt):
        return world.record(runs[sample][1]["run_id"], pod=FRESH[attempt][1])

    assert run(1, 1) == cr.Outcome("recorded")
    # Sample 2: its first pod refused an input (a tree of another sha256); its retry runs rocq.
    tree = world.store[world.tree["object"]]
    world.store[world.tree["object"]] = Blob(TREE_SIZE, "3" * 64)
    assert run(2, 2) == cr.Outcome("recorded") and record(2, 2)["input_refused"] == "tree: sha256"
    world.store[world.tree["object"]] = tree
    assert run(2, 3) == cr.Outcome("recorded") and record(2, 3)["exit_status"] == 0
    # Sample 3: its first pod failed its setup (the stack); its retry runs rocq.
    world.host.child_ready = False
    assert run(3, 4) == cr.Outcome("recorded")
    assert record(3, 4)["setup_failed"] == "stack: the child did not set its stack or join the leaf"
    world.host.child_ready = True
    assert run(3, 5) == cr.Outcome("recorded") and record(3, 5)["exit_status"] == 0
    # Sample 4: a lost attempt (an evicted pod: its output, no done.json); the run runs rocq.
    world.store[f"{cr.run_dir(runs[4][1]['run_id'])}evicted-pod/output.txt"] = b"partial output\n"
    assert run(4, 6) == cr.Outcome("recorded") and record(4, 6)["exit_status"] == 0
    # Sample 5: its directory holds sample 1's finished record (another run id): it neither ends nor reruns sample 5.
    stray = f"{cr.run_dir(runs[5][1]['run_id'])}stray-pod/"
    for name in ("record.json", "done.json"):
        world.store[stray + name] = world.store[f"{cr.run_dir(runs[1][1]['run_id'])}{FRESH[1][1]}/{name}"]
    before = dict(world.store)
    assert run(5, 7) == cr.Outcome("unreadable", "stray-pod") and world.store == before
    # Sample 1: none of the others' pods ends or reruns it.
    assert run(1, 8) == cr.Outcome("skipped", FRESH[1][1])
    assert len(_ran(world)) == 4


def _i13(world, ctx):
    one, run1 = _sampled(world, 1)
    two, run2 = _sampled(world, 2)
    for sample, (config, run) in ((1, (one, run1)), (2, (two, run2))):
        job, pod = FRESH[sample]
        assert world.job(config, pod=pod, job=job).run_one(run) == cr.Outcome("recorded")
    # A second finished pod of sample 1 (record_doc's record and a done.json), its name before the first's.
    second = "bet2428-bench-check-000000000000-dup0x"
    dir1, dir2 = cr.run_dir(run1["run_id"]), cr.run_dir(run2["run_id"])
    world.store[f"{dir1}{second}/record.json"] = _a_record(run1, pod=second, exit_status=0)
    world.store[f"{dir1}{second}/done.json"] = b"{}"
    listing1, listing2 = world.bucket.list(dir1), world.bucket.list(dir2)
    assert cr.done_pods(listing1, dir1) == [second, FRESH[1][1]] and cr.done_pods(listing2, dir2) == [FRESH[2][1]]
    assert not [name for name in listing1 if name.startswith(dir2)]
    records1 = {pod: world.store[f"{dir1}{pod}/record.json"] for pod in cr.done_pods(listing1, dir1)}
    records2 = {pod: world.store[f"{dir2}{pod}/record.json"] for pod in cr.done_pods(listing2, dir2)}
    assert cr.earlier_state(records1, run1["run_id"]) == (cr.FINISHED, second)
    assert cr.earlier_state(records2, run2["run_id"]) == (cr.FINISHED, FRESH[2][1])
    for sample, (config, run), ended in ((1, (one, run1), second), (2, (two, run2), FRESH[2][1])):
        job, pod = FRESH[sample + 2]
        assert world.job(config, pod=pod, job=job).run_one(run) == cr.Outcome("skipped", ended)
    assert len(_ran(world)) == 2


def _i14(world, ctx):
    probe2 = f"{HISTORICAL_RUN_ID}-sample2"
    for probe in (HISTORICAL_RUN_ID, probe2):
        assert cr.declaration_refusal("declaration", DECL, probe, world.runner.QUALID, commit=F, object_name=FAST) is None
    for sample in (2, 3):
        (run,) = world.runs(kind="declaration", declaration=DECL, sample=sample)
        assert (run["probe_run"], run["sample"]) == (HISTORICAL_RUN_ID, sample)
        assert run["run_id"] == cr.run_id(F, FAST, "declaration", DECL, "none", 7200, sample=1) + f"-sample{sample}"


def _i15(world, ctx):
    for probe in (cr.run_id("1" * 40, FAST, "object", None, "none", 19780, sample=1),
                  cr.run_id(F, OTHER, "object", None, "none", 19780, sample=1),
                  cr.run_id(F, FAST, "declaration", DECL, "none", 7200, sample=1),
                  f"{HISTORICAL_RUN_ID}-sample1", f"{HISTORICAL_RUN_ID}-sample0"):
        assert cr.declaration_refusal("declaration", DECL, probe, world.runner.QUALID, commit=F, object_name=FAST) == (
            "declaration")
        with pytest.raises(render_job.Refused):
            world.runs(kind="declaration", declaration=DECL, probe_run=probe, sample=2)


SAMPLE_IDENTITY_ROWS = {
    "I1: a historical config (format 1) or record (format 1 or 2) has no sample: sample 1, the original run id and "
    "directory": _i1,
    "I2: an explicit sample 1: the run id and directory of I1, its record says sample 1": _i2,
    "I3: samples 2 and 3: two other run ids and directories, the same inputs and caps": _i3,
    "I4: sample 0, -1, true, null, empty text, 1.5, NaN, infinity or the text 2: refused as the sample, before any "
    "run": _i4,
    "I5: a config of format 2 or a record of format 3 without its sample, or with another than its run id's": _i5,
    "I6: another format, an unreadable record, a malformed suffix, -sample1": _i6,
    "I7: run ids of 199 and 200 bytes": _i7,
    "I8: a run id of 201 bytes": _i8,
    "I9: finished sample 1 retried in a fresh Job and pod: skipped before rocq, its record kept": _i9,
    "I10: sample 2 after finished sample 1: rocq runs, sample 2's own record and done.json": _i10,
    "I11: samples 1, 2 and 3, then finished sample 2 retried: three runs of rocq, three records, the fourth skips": _i11,
    "I12: a lost attempt, an input refusal or a setup failure of one sample: its own retry; another sample's record "
    "neither ends nor reruns it": _i12,
    "I13: two finished pods of one sample: the first ends the run; the pods of two samples are no duplicates": _i13,
    "I14: a declaration of sample 2 or 3 names the full-object probe of sample 1 at the same build and object": _i14,
    "I15: a probe of another build or object, a declaration run, or a run id of another form: refused": _i15,
}


@pytest.mark.parametrize("row", list(SAMPLE_IDENTITY_ROWS), ids=list(SAMPLE_IDENTITY_ROWS))
def test_sample_identity_table(world, row, capsys, fakes, store, tmp_path):
    """plan.md v23, "Independent samples and historical records": rows I1 to I15, each through check_run's own
    identity functions (``run_id``, ``read_run_id``, ``sample_problem``, ``check_identity``, ``parse_config``,
    ``record_doc``, ``read_record``, ``earlier_state``, ``declaration_refusal``) and, for I9 to I13, through
    ``CheckJob.run_one`` on the fake host and bucket, counting the host's runs of ``rocq``. Configs are
    ``render_job``'s, records the runner's; I14 and I15 read a probe in ``test_sample_probe_admission``."""
    SAMPLE_IDENTITY_ROWS[row](world, SimpleNamespace(capsys=capsys, fakes=fakes, store=store, tmp_path=tmp_path))


#: The real format-4 captures (plan v31, G1 census) whose probe lines a format-4 probe run's output holds, and the
#: declaration that the first names in a decl-start line and the second never names.
PREFORCE_CAPTURES = ("probe/preforce-v4/control_positive.stderr", "probe/preforce-v4/control_blind.stderr")
PREFORCE_DECL = "control_positive.bet2428_positive"

SAMPLE_PROBE_ROWS = (
    "I14: declarations of samples 2 and 3 on the full-object probe of sample 1",
    "I14: a declaration of sample 1 on a full-object probe of sample 2",
    "I14: a declaration of sample 2 on a format-4 probe of the same build and object",
    "I15: a probe of another build",
    "I15: a probe of another build whose commit shares the build's first 12 hex",
    "I15: a probe of another object",
    "I15: a probe line that does not read",
    "I15: a probe record that does not read",
    "I15: a probe record whose wall seconds no float holds (numeric_overflow)",
    "I15: a declaration the probe did not reach",
    "I15: the probe's directory holds another sample's record",
    "I15: a format-4 probe of another build",
    "I15: a declaration the format-4 probe did not reach",
)


def _preforce_output(capture: str) -> str:
    """A format-4 probe run's output: the probe lines of a real capture (``capture``), then Rocq's success line."""
    return (STORE / capture).read_text(encoding="utf-8") + "Environment is well-formed\n"


@pytest.mark.parametrize("row", SAMPLE_PROBE_ROWS)
def test_sample_probe_admission(world, row):
    """plan.md v23, the row of ``declaration_refusal``, ``probe_declarations`` and ``CheckJob.probe_names``: a
    declaration run of any sample is admitted on a finished full-object probe of the same build and object, of any
    sample, that names the declaration in a ``decl-start`` line; it is refused (``declaration``, no ``rocq``) for a
    probe of another build or object, a probe that does not read, a declaration the probe did not reach, or a probe
    directory whose record is another run's. Probes and records are check_run's own, configs ``render_job``'s. Plan
    v31 (G1 census): the same holds for a probe of format 4, whose output holds the probe lines of a real format-4
    capture: admitted at the same build and object, refused at another build or for a declaration it never reached."""
    if row.startswith("I14: a declaration of sample 2 on a format-4 probe"):
        probe = _probe_run(world, names=(), output=_preforce_output(PREFORCE_CAPTURES[0]))
        config, run = _sampled(world, 2, kind="declaration", declaration=PREFORCE_DECL)
        job, pod = FRESH[2]
        assert world.job(config, pod=pod, job=job).run_one(run) == cr.Outcome("recorded")
        record = world.record(run["run_id"], pod=pod)
        assert (record["input_refused"], record["sample"], record["declaration_probe_run"]) == (None, 2, probe)
        assert probe == HISTORICAL_RUN_ID and len(_ran(world)) == 1
        return
    if "format-4" in row:
        config, run = _sampled(world, 2, kind="declaration", declaration=PREFORCE_DECL)
        if row == "I15: a format-4 probe of another build":
            _probe_run(world, names=(), output=_preforce_output(PREFORCE_CAPTURES[0]))
            other = world.other_build("0123456789abcdef" * 2 + "01234567")
            run["probe_run"] = _probe_run(world, names=(), pod="other-probe-pod", build=other,
                                          output=_preforce_output(PREFORCE_CAPTURES[0]))
        else:
            _probe_run(world, names=(), output=_preforce_output(PREFORCE_CAPTURES[1]))
        assert world.job(config).run_one(run) == cr.Outcome("recorded")
        record = world.record(run["run_id"])
        assert (record["input_refused"], record["sample"], _ran(world)) == ("declaration", 2, [])
        return
    if row.startswith("I14: declarations"):
        probe = _probe_run(world, names=(DECL,))
        for sample in (2, 3):
            config, run = _sampled(world, sample, kind="declaration", declaration=DECL)
            job, pod = FRESH[sample]
            assert world.job(config, pod=pod, job=job).run_one(run) == cr.Outcome("recorded")
            record = world.record(run["run_id"], pod=pod)
            assert (record["input_refused"], record["sample"], record["declaration_probe_run"]) == (None, sample, probe)
        assert probe == HISTORICAL_RUN_ID and len(_ran(world)) == 2
        return
    if row.startswith("I14: a declaration of sample 1"):
        probe = _probe_run(world, names=(DECL,), sample=2)
        config, run = _sampled(world, 1, kind="declaration", declaration=DECL, probe_run=probe)
        assert world.job(config).run_one(run) == cr.Outcome("recorded")
        assert (world.record(run["run_id"])["input_refused"], probe) == (None, f"{HISTORICAL_RUN_ID}-sample2")
        assert len(_ran(world)) == 1
        return
    config, run = _sampled(world, 2, kind="declaration", declaration=DECL)
    if row == "I15: a probe of another build whose commit shares the build's first 12 hex":
        # Its run id is the run id of F's probe (the same 12 hex), its record's build commit another: the record decides.
        other = world.other_build(F[:12] + "0" * 28)
        assert _probe_run(world, names=(DECL,), build=other) == run["probe_run"] == HISTORICAL_RUN_ID
    names = ("Corelib.Init.Logic.not_named",) if row == "I15: a declaration the probe did not reach" else (DECL,)
    probe = HISTORICAL_RUN_ID if "12 hex" in row else _probe_run(world, names=names)
    if row == "I15: a probe of another build":
        # A finished probe of FAST that names the declaration, at another build (its record's build commit).
        other = world.other_build("0123456789abcdef" * 2 + "01234567")
        run["probe_run"] = _probe_run(world, names=(DECL,), pod="other-probe-pod", build=other)
        written = world.store[f"{cr.run_dir(run['probe_run'])}other-probe-pod/record.json"]
        assert cr.read_record(written)["build_commit"] == other.commit
    elif row == "I15: a probe of another object":
        run["probe_run"] = _probe_run(world, names=(DECL,), pod="other-probe-pod", obj=OTHER)
    elif row == "I15: a probe line that does not read":
        world.store[f"{cr.run_dir(probe)}probe-pod/output.txt"] += f"{cr.PROBE_PREFIX}{{not json\n".encode()
    elif row == "I15: a probe record that does not read":
        world.store[f"{cr.run_dir(probe)}probe-pod/record.json"] = b"{not json"
    elif row == "I15: a probe record whose wall seconds no float holds (numeric_overflow)":
        name = f"{cr.run_dir(probe)}probe-pod/record.json"
        world.store[name] = json.dumps({**json.loads(world.store[name]), "wall_seconds": OVERSIZED}).encode()
        assert world.job(config).probe_names(run) == cr.Fetched("unreadable")
    elif row == "I15: the probe's directory holds another sample's record":
        other = _probe_run(world, names=(DECL,), sample=2, pod="probe-pod-2")
        for name in list(world.store):
            if name.startswith(cr.run_dir(probe)):
                del world.store[name]
        for name in ("record.json", "output.txt", "done.json"):
            world.store[f"{cr.run_dir(probe)}probe-pod-2/{name}"] = world.store[f"{cr.run_dir(other)}probe-pod-2/{name}"]
    assert world.job(config).run_one(run) == cr.Outcome("recorded")
    record = world.record(run["run_id"])
    assert (record["input_refused"], record["sample"], _ran(world)) == ("declaration", 2, [])


#: The private store's real format-3 captures (plan.md v27): the S-row captures of two requests and the GC captures of
#: two. They are native harness and tiny SafeCheck outputs, with no check_run record.
SCHEDULE_CAPTURES = ("rows-request23", "rows-request25", "gc-request25", "gc-request26")


def test_schedule_probe_admission_reads_real_format_3_decl_start_lines():
    """plan.md v27, the writer/reader row of ``check_run.probe_declarations``, which ``CheckJob.probe_names`` gives to
    the admission gate: unchanged, it names exactly the declarations of the ``decl-start`` lines of every real format-3
    capture, whatever the conversion and gc lines between them hold, and it still refuses a probe line that is not
    JSON. A native capture has no record: its standard error is read directly, and no record is made for it."""
    folder = schedule_captures()
    stderrs = sorted(path for request in SCHEDULE_CAPTURES for path in (folder / request).glob("*.stderr")
                     if not path.name.endswith(".off.stderr"))
    assert len(stderrs) == 2 * 19 + 12 + 4  # 18 S-row variants and the tiny SafeCheck twice; 12 and 4 GC captures
    for path in stderrs:
        text = path.read_text(encoding="utf-8")
        events = [json.loads(line[len(cr.PROBE_PREFIX):]) for line in text.splitlines()]
        assert events[0]["format"] == 3
        starts = [event["name"] for event in events if event["ev"] == cr.PROBE_DECL_START]
        assert starts and cr.probe_declarations(text) == frozenset(starts)
    lines = (folder / "rows-request25" / "S4-Conv.stderr").read_text(encoding="utf-8").split("\n")
    lines[3] = lines[3][: len(lines[3]) // 2]
    with pytest.raises(ValueError, match="^probe line 4 is not JSON$"):
        cr.probe_declarations("\n".join(lines))


#: The historical raw fixtures that the sample rows read, each byte for byte as the private fixture store's
#: ``SOURCES.md`` and ``probe/first-run/SOURCE.md`` give its sha256. No run of sample 2 or above has run yet: every
#: sampled input of these tests is its production writer's own output (``render_job.make_runs`` and ``config_doc``
#: for configs, ``CheckJob`` through ``record_doc`` for records), made in each test.
HISTORICAL_FIXTURES = {
    "f_rows.json": "e8e41ed1d5edc18c0c137faabbded3fc460b54242b04b580322961e4505a38cf",
    "probe/first-run/record.json": "eb2a8127cbe07ac465e15ebd4605719597419f50d4071c29de03b2a1b1a9ab6f",
    "probe/first-run/output.txt": "96ddcf89cc9b106b5a5b913bfd4d8e6de0c56772d47cc588b62e70a186d8608b",
    "probe/first-run/samples.jsonl": "bd012c40cec21f4832d77327d254840c08611f04a451bd7f301e79bb112fd2c6",
}


def test_sample_fixture_inventory(world):
    """plan.md v23, the row of the fixtures and their factories: each historical raw fixture keeps its bytes and its
    format (``f_rows.json`` format 1, ``check_run.FORMAT``; the first probe run's record format 1, read as sample 1 in
    its original run directory), and each sampled input, made by its production writer, reads back with its sample."""
    assert {name: hashlib.sha256((STORE / name).read_bytes()).hexdigest() for name in HISTORICAL_FIXTURES} == HISTORICAL_FIXTURES
    assert json.loads((STORE / "f_rows.json").read_bytes())["format"] == cr.FORMAT == 1 and len(ROWS) == 60
    record = cr.read_record((STORE / "probe" / "first-run" / "record.json").read_bytes())
    identity = cr.read_run_id(record["run_id"])
    assert (record["format"], record["sample"], identity.sample, identity.cap) == (1, 1, 1, 19780)
    assert record["run_id"] == cr.run_id(record["build_commit"], record["object"], "object", None, "none", 19780, sample=1)
    for sample in (1, 2, 3):
        config, run = _sampled(world, sample)
        assert cr.parse_config(json.dumps(config))["runs"][0]["sample"] == sample
        job, pod = FRESH[sample]
        world.job(config, pod=pod, job=job).run_one(run)
        assert (_raw(world, run, pod)["format"], world.record(run["run_id"], pod=pod)["sample"]) == (3, sample)


# --- the bucket and the metadata server ----------------------------------------------------------------------------


def test_gcs_bucket_reads_and_creates(tmp_path):
    """Listing by pages, a 404 read as no object, and a create that raised whose object holds these bytes."""
    def request(method, path, timeout=600):
        if "?prefix=" in path:
            page = {"items": [{"name": "p/b"}]} if "pageToken=t" in path else {"items": [{"name": "p/a"}], "nextPageToken": "t"}
            return 200, {}, json.dumps(page).encode()
        if path.endswith("o/gone?alt=media") or path.endswith("o/gone"):
            return 404, {}, b""
        if path.endswith("?alt=media"):
            return 200, {}, b"body"
        return 200, {}, json.dumps({"size": "4", "md5Hash": _md5(b"body")}).encode()

    def upload(bucket, local, name):
        raise RuntimeError(f"upload {name}: HTTP 412")

    runner = SimpleNamespace(_request=request, upload=upload, _md5_b64=lambda path: _md5(Path(path).read_bytes()))
    bucket = cr.GcsBucket(runner, None)
    assert bucket.list("p/") == ["p/a", "p/b"]
    assert bucket.read("x") == b"body" and bucket.read("gone") is None and bucket.stat("gone") is None
    same, other = tmp_path / "same", tmp_path / "other"
    same.write_bytes(b"body")
    other.write_bytes(b"else")
    bucket.put(str(same), "made-by-a-lost-answer")
    with pytest.raises(cr.BucketError):
        bucket.put(str(other), "made-by-another")


def test_machine_type():
    assert cr.machine_type(lambda path, timeout: (200, b"projects/123/machineTypes/n2-highmem-80")) == "n2-highmem-80"
    assert cr.machine_type(lambda path, timeout: (404, b"")) == "not served"

    def down(path, timeout):
        raise OSError("no route to host")

    assert cr.machine_type(down) == "not served"


# --- main: the pod's own inputs --------------------------------------------------------------------------------------


def _pod_environ(config_text):
    return {podreport.REPORTS_ENV: podreport.ISSUE_ROOT + "pre-drivers/", podreport.INTENT_ENV: INTENT,
            podreport.JOB_NAME_ENV: JOB, podreport.POD_ENV: POD, cr.PLANTED_ENV: "", cr.CONFIG_ENV: config_text}


def test_main_refuses_a_config_after_start(fakes, store, tmp_path):
    """A config of another form: start.json, then end.json naming the config (exit 2), and no run."""
    transport = fakes["FakeTransport"](store)
    code = cr.main(_pod_environ("{"), transport=transport, directory=str(tmp_path / "d"), work=str(tmp_path / "w"),
                   reports_work=str(tmp_path / "reports"))
    assert code == 2
    ends = [name for name in store if name.endswith("/end.json")]
    assert len(ends) == 1 and any(name.endswith("/start.json") for name in store)
    end = json.loads(store[ends[0]])
    assert (end["exit_code"], end["setup_error"]["step"]) == (2, "config")


def test_main_stops_without_its_inputs(fakes, store, tmp_path):
    transport = fakes["FakeTransport"](store)
    environ = _pod_environ("{}")
    del environ[podreport.INTENT_ENV]
    assert cr.main(environ, transport=transport, directory=str(tmp_path / "d"), work=str(tmp_path / "w"),
                   reports_work=str(tmp_path / "reports")) == 2
    assert store == {}
