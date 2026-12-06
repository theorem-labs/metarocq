"""Fakes of the bucket, the metadata server and the manager for the bench tests: no test reaches gs:// or a cluster.

``store`` is one dict of object name to bytes shared by ``FakeTransport`` (what a pod's ``podreport`` writes) and
``FakeBucket`` (what the host's ``ledger`` reads and writes), so the tests read the reports the real writer wrote.
"""

from __future__ import annotations

import base64
import copy
import hashlib
import json
import re
import urllib.parse
from pathlib import Path

import pytest

import bet1402
import h1
import ledger
import podreport

TOKEN = "fake-metadata-token-NEVER-LOGGED"
FIXTURES = Path(__file__).parent / "fixtures" / "ledger"


class FakeTime:
    """``monotonic`` and ``sleep`` of a clock that moves only when the code sleeps or a call takes time."""

    def __init__(self):
        self.now = 0.0
        self.slept: list[float] = []

    def monotonic(self) -> float:
        return self.now

    def sleep(self, seconds: float) -> None:
        self.slept.append(seconds)
        self.now += seconds


class FakeTransport:
    """The metadata server and the bucket's upload API as ``podreport.HttpTransport`` meets them. ``answers`` holds
    scripted answers of the next uploads (an exception to raise, or ``(status, body)``); ``refuse`` maps an object
    name to the HTTP status every upload of it gets; ``cluster`` is the metadata server's answer for the cluster name
    (a str, an exception, or ``(status, body)``); ``took`` is the seconds each upload takes on ``time``."""

    def __init__(self, store: dict, time: FakeTime | None = None, cluster: object = "theorem-us-central1"):
        self.store, self.time, self.cluster = store, time, cluster
        self.answers: list = []
        self.refuse: dict[str, int] = {}
        self.took = 0.0
        self.token_answers: list = []
        self.calls: list[tuple] = []

    def metadata(self, path: str, timeout: float):
        self.calls.append(("metadata", path, timeout))
        if path.endswith("/service-accounts/default/token"):
            if self.token_answers:
                answer = self.token_answers.pop(0)
                if isinstance(answer, BaseException):
                    raise answer
                return answer
            return 200, json.dumps({"access_token": TOKEN, "expires_in": 3599, "token_type": "Bearer"}).encode()
        assert path.endswith("/instance/attributes/cluster-name"), path
        if isinstance(self.cluster, BaseException):
            raise self.cluster
        if isinstance(self.cluster, tuple):
            return self.cluster
        return 200, self.cluster.encode()

    def storage(self, method: str, path: str, body: bytes, headers: dict, timeout: float):
        assert method == "POST" and path.startswith("/upload/storage/v1/b/theorem-build-io/o?"), path
        assert headers["Authorization"] == "Bearer " + TOKEN
        assert headers["Content-Length"] == str(len(body))
        query = dict(urllib.parse.parse_qsl(path.split("?", 1)[1]))
        name = query["name"]
        self.calls.append(("upload", name, query.get("ifGenerationMatch"), timeout))
        if self.time is not None:
            self.time.now += self.took
        if self.answers:
            answer = self.answers.pop(0)
            if isinstance(answer, BaseException):
                raise answer
            if answer is not None:
                return answer
        if name in self.refuse:
            return self.refuse[name], b'{"error": {"code": %d, "message": "refused by the test"}}' % self.refuse[name]
        if query.get("ifGenerationMatch") == "0" and name in self.store:
            return 412, b'{"error": {"code": 412, "message": "At least one of the pre-conditions you specified did not hold."}}'
        self.store[name] = body
        md5 = base64.b64encode(hashlib.md5(body).digest()).decode()
        answer = {"name": name, "bucket": "theorem-build-io", "size": str(len(body)), "md5Hash": md5, "generation": "1"}
        return 200, json.dumps(answer).encode()

    def uploads(self) -> list[tuple]:
        return [call for call in self.calls if call[0] == "upload"]


class FakeBucket:
    """``ledger.Bucket`` over ``store``. ``fail`` maps a method name to ``{name or prefix: gcloud's error}``;
    ``read_alls`` lists each ``read_all`` as ``(prefix, without_beats)``."""

    def __init__(self, store: dict):
        self.store = store
        self.fail: dict[str, dict[str, str]] = {"list": {}, "read_all": {}, "read": {}, "create": {}, "delete": {}}
        self.calls: list[tuple] = []
        self.read_alls: list[tuple[str, bool]] = []

    def _check(self, method: str, key: str) -> None:
        self.calls.append((method, key))
        if key in self.fail[method]:
            raise ledger.BucketError(self.fail[method][key])

    def list(self, prefix: str) -> list[str]:
        self._check("list", prefix)
        return sorted(name for name in self.store if name.startswith(prefix))

    def read_all(self, prefix: str, *, without_beats: bool) -> dict[str, bytes]:
        """As ``GcloudBucket.read_all``: ``--exclude ledger.BEATS_EXCLUDE`` matched against each path below ``prefix``."""
        self._check("read_all", prefix)
        self.read_alls.append((prefix, without_beats))
        return {
            name: data
            for name, data in sorted(self.store.items())
            if name.startswith(prefix)
            and not (without_beats and re.match(ledger.BEATS_EXCLUDE, name[len(prefix) :]))
        }

    def read(self, name: str) -> bytes | None:
        self._check("read", name)
        return self.store.get(name)

    def create(self, name: str, data: bytes) -> str:
        self._check("create", name)
        if name in self.store:
            return "same" if self.store[name] == data else "other"
        self.store[name] = data
        return "created"

    def delete(self, name: str) -> None:
        self._check("delete", name)
        if name not in self.store:
            raise ledger.BucketError(f"gcloud storage rm gs://theorem-build-io/{name} exited 1: matched no objects")
        del self.store[name]

    def writes(self) -> list[tuple]:
        return [call for call in self.calls if call[0] in ("create", "delete")]


def _list_text(items: list) -> str:
    """A manager read in the shape the captures of 2026-12-05 hold (``kubectl get jobs -o json``)."""
    return json.dumps({"apiVersion": "v1", "items": items, "kind": "List", "metadata": {"resourceVersion": ""}}, indent=4)


def _matches(job: dict, selector: str) -> bool:
    key, value = selector.split("=", 1)
    return (job.get("metadata", {}).get("labels") or {}).get(key) == value


class FakeManager:
    """``ledger.Manager``: Jobs per namespace, Workloads, and scripted answers. ``raw[namespace]`` replaces the read
    of a namespace by the issue label with that text; ``fail[namespace]`` makes every read of it fail."""

    def __init__(self):
        self.jobs_by_ns: dict[str, list] = {namespace: [] for namespace in ledger.NAMESPACES}
        self.workloads: list[dict] = []
        self.raw: dict[str, str] = {}
        self.fail: dict[str, str] = {}
        self.fail_reads: dict[tuple[str, str], str] = {}
        self.workload_fail: str | None = None
        self.dry_run_answer: object = "kueue.x-k8s.io/multikueue"
        self.create_fail: str | None = None
        self.create_hidden = False
        self.calls: list[tuple] = []

    def add(self, job: dict, workload: dict | None = None) -> dict:
        self.jobs_by_ns[job["metadata"]["namespace"]].append(job)
        if workload is not None:
            self.workloads.append(workload)
        return job

    def remove(self, job: dict) -> None:
        self.jobs_by_ns[job["metadata"]["namespace"]].remove(job)

    def jobs(self, namespace: str, selector: str) -> str:
        self.calls.append(("jobs", namespace, selector))
        if namespace in self.fail:
            raise ledger.ManagerError(self.fail[namespace])
        if (namespace, selector) in self.fail_reads:
            raise ledger.ManagerError(self.fail_reads[(namespace, selector)])
        if selector == ledger.ISSUE_SELECTOR and namespace in self.raw:
            return self.raw[namespace]
        return _list_text([job for job in self.jobs_by_ns[namespace] if _matches(job, selector)])

    def workload(self, namespace: str, job: dict) -> dict | None:
        uid, name = job["metadata"]["uid"], job["metadata"]["name"]
        self.calls.append(("workload", namespace, uid))
        if self.workload_fail is not None:
            raise ledger.ManagerError(self.workload_fail)
        for workload in self.workloads:
            owners = workload["metadata"].get("ownerReferences") or []
            if any(o.get("kind") == "Job" and o.get("name") == name and o.get("uid") == uid for o in owners):
                return workload
        return None

    def dry_run(self, namespace: str, path: Path) -> str:
        self.calls.append(("dry_run", namespace, Path(path).read_bytes()))
        if isinstance(self.dry_run_answer, BaseException):
            raise self.dry_run_answer
        return self.dry_run_answer

    def create(self, namespace: str, path: Path) -> str:
        manifest = json.loads(Path(path).read_bytes())
        self.calls.append(("create", namespace, Path(path).read_bytes()))
        if self.create_fail is not None:
            raise ledger.ManagerError(self.create_fail)
        job = copy.deepcopy(manifest)
        meta = job["metadata"]
        meta.setdefault("name", meta.get("generateName", "") + "z9z9z")
        meta["namespace"], meta["uid"] = namespace, "0f0e0d0c-0b0a-4908-8706-050403020100"
        job["status"] = {}
        if not self.create_hidden:
            self.jobs_by_ns[namespace].append(job)
        return json.dumps(job)


#: The H1 image repository the tests render with (``h1.REPO_ENV``); the build fixtures carry the same placeholder.
TEST_H1_IMAGE_REPO = "registry.invalid/bet2428/h1-image"


@pytest.fixture(autouse=True)
def h1_image_repo(monkeypatch):
    """Every renderer reads its image's repository from the environment (``bench/h1.py``)."""
    monkeypatch.setenv(h1.REPO_ENV, TEST_H1_IMAGE_REPO)
    return TEST_H1_IMAGE_REPO



@pytest.fixture(scope="session")
def bet():
    """BET-1402's modules, through the one loader (``BET2428_GT_E68F``)."""
    return {name: bet1402.load(name) for name in ("manifests", "records", "runner", "pins")}


@pytest.fixture
def store() -> dict:
    return {}


@pytest.fixture
def fake_time() -> FakeTime:
    return FakeTime()


@pytest.fixture
def transport(store, fake_time) -> FakeTransport:
    return FakeTransport(store, fake_time)


@pytest.fixture
def bucket(store) -> FakeBucket:
    return FakeBucket(store)


@pytest.fixture
def manager() -> FakeManager:
    return FakeManager()


@pytest.fixture
def fakes():
    """The fake classes, for tests that need more than one of a kind."""
    return {"FakeTransport": FakeTransport, "FakeBucket": FakeBucket, "FakeManager": FakeManager, "FakeTime": FakeTime}


@pytest.fixture
def write_reports(store, tmp_path):
    """Write one pod's reports with the real writer (``podreport.Reporter``) into ``store``: ``start`` at its time
    (with ``start_lost`` its upload is refused, as for a pod that could not write it, and only the pod's local copy
    holds it), a beat at each time of ``beats`` (the ones whose position, from 1, is in ``failed_beats`` refused, as a
    beat write that fails: its ``<seq>`` is skipped), and ``end`` (a time or None), in that order; the pod's objects
    in ``store``, by their name in its folder (``start.json``, ``beats/<seq>.json``, ``end.json``)."""
    counter = iter(range(1_000_000))

    def write(intent, job, pod, *, start, start_lost=False, beats=(), failed_beats=(), end=None,
              cluster="theorem-us-central1", prefix=ledger.PRE_DRIVERS, exit_code=0, setup_error=None):
        times = iter([t for t in (start, *beats, end) if t is not None])
        transport = FakeTransport(store, cluster=cluster)
        client = podreport.Client(transport, monotonic=lambda: 0.0, sleep=lambda s: None)
        reporter = podreport.Reporter(
            podreport.Pod(ledger.ROOT + prefix, job, pod, intent),
            client,
            clock=lambda: next(times),
            work=str(tmp_path / f"podreport-{next(counter)}"),
        )
        if start_lost:
            transport.refuse[reporter.pod.object(podreport.START)] = 403
            with pytest.raises(podreport.WriteFailed):
                reporter.start()
        else:
            reporter.start()
        for position, _ in enumerate(beats, 1):
            if position in failed_beats:
                transport.refuse[reporter.pod.object(podreport.beat_name(position))] = 403
                with pytest.raises(podreport.BeatFailed):
                    reporter.beat()
            else:
                reporter.beat()
        if end is not None:
            reporter.end(exit_code, setup_error)
        folder = reporter.pod.object("")
        return {name[len(folder) :]: data for name, data in sorted(store.items()) if name.startswith(folder)}

    return write


@pytest.fixture
def fx():
    """The fixture files of ``fixtures/ledger/`` (``SOURCES.md``), and the fake token."""

    class Files:
        TOKEN = TOKEN

        @staticmethod
        def bytes(name: str) -> bytes:
            return (FIXTURES / name).read_bytes()

        @staticmethod
        def json(name: str) -> dict:
            return json.loads((FIXTURES / name).read_bytes())

    return Files
