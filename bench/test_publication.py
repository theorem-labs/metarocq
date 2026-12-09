"""Publication rule table in README.md, over the existing create-only bucket fixture; no remote I/O."""

import hashlib
import io
import runpy
import types
import urllib.error
import urllib.parse
import urllib.request
import json
import shutil
from pathlib import Path

import pytest

import publication as pub
import h1
import host_ops
import ledger

COMMIT = "1" * 40
PREFIX = "results/BET-2428/bench/build-outputs/" + COMMIT


class Store:
    """File uploads and existence reads through conftest's actual bucket transport fixture."""

    def __init__(self, bucket):
        self.bucket = bucket
        self.fail_upload = None
        self.before_create = None

    def read(self, name):
        return self.bucket.read(name)

    def exists(self, name):
        return name in self.bucket.list(name)

    def upload(self, path, name):
        if name == self.fail_upload:
            raise pub.Refused("upload refused: HTTP 503")
        result = self.bucket.create(name, Path(path).read_bytes())
        if result != "created":
            raise pub.Refused(f"immutable artifact already exists: {name}")

    def create(self, name, data):
        if self.before_create is not None:
            action, self.before_create = self.before_create, None
            action()
        return self.bucket.create(name, data)


def files(tmp_path, tag, marker="build.json"):
    folder = tmp_path / tag
    folder.mkdir()
    if marker == "pod-facts.txt":
        data = {"roots.txt": (tag + " roots\n").encode(), "job.log": (tag + " log").encode(),
                "print-assumptions.out": b"Closed under the global context\n", "print-assumptions.exit": b"0\n",
                marker: f"commit {COMMIT}\n".encode()}
    else:
        name = "metarocq.tar.gz" if marker == "build.json" else "diagnostic-plugin.tar.gz"
        tarball = (tag + " tarball").encode()
        sha = hashlib.sha256(tarball).hexdigest()
        data = {name: tarball, "build.log": (tag + " log").encode(),
                name + ".sha256": f"{sha}  {name}\n".encode(),
                marker: json.dumps({"format": 1, "commit": COMMIT, "tarball": name, "sha256": sha,
                                    "host_image_digest": h1.IMAGE_DIGEST}).encode()}
    result = {}
    for name, raw in data.items():
        path = folder / name
        path.write_bytes(raw)
        result[name] = path
    return result


def publish(store, objects, attempt, marker="build.json"):
    return pub.publish(store, PREFIX, marker, COMMIT, objects, attempt=attempt)


@pytest.mark.parametrize("marker", ["build.json", "pod-facts.txt", "plugin.json"])
def test_partial_upload_replacement_uses_one_complete_attempt(tmp_path, bucket, store, marker):
    """A partial first attempt cannot poison a replacement whose artifacts have different bytes."""
    io = Store(bucket)
    first, second = files(tmp_path, "first", marker), files(tmp_path, "second", marker)
    initial = next(iter(first))
    log = "job.log" if marker == "pod-facts.txt" else "build.log"
    io.fail_upload = f"{PREFIX}/attempts/first/{log}"
    with pytest.raises(pub.Refused, match="^upload refused: HTTP 503$"):
        publish(io, first, "first", marker)
    assert store[f"{PREFIX}/attempts/first/{initial}"] == first[initial].read_bytes()
    assert pub.resolve(io, PREFIX, marker, commit=COMMIT) is None
    io.fail_upload = None
    winner = publish(io, second, "second", marker)
    assert winner == f"{PREFIX}/attempts/second"
    assert pub.resolve(io, PREFIX, marker, commit=COMMIT) == winner
    assert {name: store[f"{winner}/{name}"] for name in second} == {
        name: path.read_bytes() for name, path in second.items()
    }
    assert store[f"{PREFIX}/attempts/first/{initial}"] == first[initial].read_bytes()
    assert not [call for call in bucket.calls if call[0] == "delete"]


def test_failure_just_before_completion_is_not_finished(tmp_path, bucket, store):
    io = Store(bucket)
    bucket.fail["create"][f"{PREFIX}/complete.json"] = "HTTP 503: service unavailable"
    with pytest.raises(ledger.BucketError, match="^HTTP 503: service unavailable$"):
        publish(io, files(tmp_path, "first"), "first")
    assert f"{PREFIX}/attempts/first/build.json" in store
    assert pub.resolve(io, PREFIX, "build.json", commit=COMMIT) is None
    bucket.fail["create"].clear()
    assert publish(io, files(tmp_path, "replacement"), "replacement") == f"{PREFIX}/attempts/replacement"


def test_no_finished_marker_and_legacy_partial_do_not_block_retry(tmp_path, bucket, store):
    io = Store(bucket)
    assert pub.resolve(io, PREFIX, "build.json", commit=COMMIT) is None
    store[f"{PREFIX}/metarocq.tar.gz"] = b"old partial tarball"
    assert pub.resolve(io, PREFIX, "build.json", commit=COMMIT) is None
    assert publish(io, files(tmp_path, "replacement"), "replacement") == f"{PREFIX}/attempts/replacement"
    assert store[f"{PREFIX}/metarocq.tar.gz"] == b"old partial tarball"


@pytest.mark.parametrize("marker", ["build.json", "pod-facts.txt", "plugin.json"])
def test_legacy_complete_layout_stays_readable_and_unchanged(tmp_path, bucket, store, marker):
    io = Store(bucket)
    originals = {f"{PREFIX}/{name}": path.read_bytes() for name, path in files(tmp_path, "legacy", marker).items()}
    store.update(originals)
    assert pub.resolve(io, PREFIX, marker, commit=COMMIT) == PREFIX
    assert pub.resolve(io, PREFIX, marker) == PREFIX
    assert store == originals
    assert bucket.writes() == []


@pytest.mark.parametrize("marker,raw", [
    ("build.json", json.dumps({"commit": "2" * 40}).encode()),
    ("build.json", b"not JSON"),
    ("build.json", b'{"format": 1}'),
    ("pod-facts.txt", ("commit " + "2" * 40 + "\n").encode()),
    ("pod-facts.txt", b"commit not-a-commit\n"),
    ("pod-facts.txt", b"host H1\n"),
])
@pytest.mark.parametrize("boundary", ["host", "pod"])
def test_legacy_completion_requires_the_expected_commit(tmp_path, bucket, store, transport, marker, raw, boundary):
    store[f"{PREFIX}/{marker}"] = raw
    before = dict(store)
    if boundary == "host":
        reader = host_ops.PublicationReader(bucket)
    else:
        client, _denied = gcs_client(tmp_path, transport)
        reader = pub.GcsStore(client)
    prefix = PREFIX if boundary == "host" else host_ops.gs(PREFIX)
    with pytest.raises(pub.Refused) as refused:
        pub.resolve(reader, prefix, marker, commit=COMMIT)
    for cause in (marker, "commit", COMMIT):
        assert cause in str(refused.value)
    assert pub.resolve(reader, prefix, marker) == prefix
    assert store == before
    assert bucket.writes() == []


@pytest.mark.parametrize("mutate,reason", [
    (lambda d: {**d, "format": 9}, "reference has another form"),
    (lambda d: {**d, "commit": "2" * 40}, "reference is of commit"),
    (lambda d: {**d, "attempt": "../other"}, "reference has another form"),
    (lambda d: {**d, "files": ["build.json", "../escape"]}, "reference has another form"),
    (lambda d: {**d, "files": ["build.log"]}, "reference has another form"),
    (lambda d: {**d, "marker": "plugin.json"}, "reference has another form"),
])
def test_malformed_or_other_commit_reference_is_refused(tmp_path, bucket, store, mutate, reason):
    io = Store(bucket)
    publish(io, files(tmp_path, "first"), "first")
    key = f"{PREFIX}/complete.json"
    store[key] = json.dumps(mutate(json.loads(store[key]))).encode()
    with pytest.raises(pub.Refused, match=reason):
        pub.resolve(io, PREFIX, "build.json", commit=COMMIT)


@pytest.mark.parametrize("mutate,expected", [
    (lambda d: d, None),
    (lambda d: {k: v for k, v in d.items() if k != "commit"}, "reference has another form"),
    (lambda d: {**d, "extra": 1}, "reference has another form"),
    (lambda d: {**d, "format": True}, "reference has another form"),
    (lambda d: {**d, "commit": "2" * 40}, f"reference is of commit {'2' * 40}, not {COMMIT}"),
    (lambda d: {**d, "commit": "A" * 40}, "reference has another form"),
    (lambda d: {**d, "files": [f for f in d["files"] if f != "build.json"]}, "reference has another form"),
    (lambda d: {**d, "files": sorted(d["files"], reverse=True)}, "reference has another form"),
    (lambda d: {**d, "files": [*d["files"], d["files"][0]]}, "reference has another form"),
    (lambda d: {**d, "marker": "plugin.json"}, "reference has another form"),
])
@pytest.mark.parametrize("commit", [COMMIT, "HEAD", None])
def test_check_reference_is_resolve_s_one_reference_rule(tmp_path, bucket, store, mutate, expected, commit):
    """check_reference is the reference contract resolve applies, exposed for readers of a retained complete.json:
    over a reference publish wrote and each change of it, it refuses exactly where resolve refuses, with resolve's
    message, and accepts a reference resolve accepts. A supplied expected commit that is not 40 lower-case hex is
    refused before the reference is read; None compares no commit (resolve then still refuses the attempt's
    build.json of another commit)."""
    io = Store(bucket)
    publish(io, files(tmp_path, "first"), "first")
    key = f"{PREFIX}/complete.json"
    reference = mutate(json.loads(store[key]))
    store[key] = json.dumps(reference).encode()
    if commit == "HEAD":
        expected = "expected commit 'HEAD' is not 40 lower-case hex"
    elif commit is None and expected is not None and expected.startswith("reference is of commit"):
        assert pub.check_reference(reference, key, "build.json", commit=None) == reference
        with pytest.raises(pub.Refused, match=r"^build\.json: completion record is not of commit 2{40}$"):
            pub.resolve(io, PREFIX, "build.json", commit=None)
        return
    if expected is None:
        assert pub.check_reference(reference, key, "build.json", commit=commit) == reference
        assert pub.resolve(io, PREFIX, "build.json", commit=commit) == f"{PREFIX}/attempts/first"
        return
    for check in (lambda: pub.check_reference(reference, key, "build.json", commit=commit),
                  lambda: pub.resolve(io, PREFIX, "build.json", commit=commit)):
        with pytest.raises(pub.Refused) as refused:
            check()
        assert str(refused.value) == f"{key}: {expected}"


@pytest.mark.parametrize("raw", [b"", b"not JSON", b"null", b"[]"])
def test_unreadable_reference_never_falls_back_to_legacy(raw, bucket, store):
    io = Store(bucket)
    store[f"{PREFIX}/complete.json"] = raw
    store[f"{PREFIX}/build.json"] = json.dumps({"commit": COMMIT}).encode()
    with pytest.raises(pub.Refused, match="reference"):
        pub.resolve(io, PREFIX, "build.json", commit=COMMIT)


def test_incomplete_reference_cannot_borrow_another_attempt(tmp_path, bucket, store):
    io = Store(bucket)
    winner = publish(io, files(tmp_path, "first"), "first")
    del store[f"{winner}/build.log"]
    store[f"{PREFIX}/build.log"] = b"legacy log"
    store[f"{PREFIX}/attempts/second/build.log"] = b"second log"
    with pytest.raises(pub.Refused, match="incomplete attempt: .*first/build.log is absent"):
        pub.resolve(io, PREFIX, "build.json", commit=COMMIT)


def test_reference_marker_must_name_its_commit(tmp_path, bucket, store):
    io = Store(bucket)
    winner = publish(io, files(tmp_path, "first"), "first")
    store[f"{winner}/build.json"] = json.dumps({"commit": "2" * 40}).encode()
    with pytest.raises(pub.Refused, match="completion record is not of commit"):
        pub.resolve(io, PREFIX, "build.json", commit=COMMIT)


def test_two_attempts_racing_resolve_complete_winner(tmp_path, bucket, store):
    io = Store(bucket)
    first, second = files(tmp_path, "first"), files(tmp_path, "second")
    io.before_create = lambda: publish(io, second, "second")
    assert publish(io, first, "first") == f"{PREFIX}/attempts/second"
    assert pub.resolve(io, PREFIX, "build.json", commit=COMMIT) == f"{PREFIX}/attempts/second"
    assert store[f"{PREFIX}/attempts/first/metarocq.tar.gz"] == b"first tarball"
    assert store[f"{PREFIX}/attempts/second/metarocq.tar.gz"] == b"second tarball"


def test_racing_broken_reference_reports_conflict(tmp_path, bucket, store):
    io = Store(bucket)
    io.before_create = lambda: store.update({f"{PREFIX}/complete.json": b"broken winner"})
    with pytest.raises(pub.Refused, match="publication conflict: .*reference"):
        publish(io, files(tmp_path, "first"), "first")


@pytest.mark.parametrize("method,key", [
    ("read", f"{PREFIX}/complete.json"),
    ("list", f"{PREFIX}/attempts/first/build.log"),
    ("read", f"{PREFIX}/attempts/first/build.json"),
])
@pytest.mark.parametrize("message", ["HTTP 401: authentication required", "HTTP 403: permission denied", "HTTP 503: service unavailable"])
def test_resolution_preserves_service_refusal(tmp_path, bucket, method, key, message):
    io = Store(bucket)
    publish(io, files(tmp_path, "first"), "first")
    bucket.fail[method][key] = message
    with pytest.raises(ledger.BucketError, match="^" + message + "$"):
        pub.resolve(io, PREFIX, "build.json", commit=COMMIT)


def test_attempt_is_immutable_and_bad_local_completion_is_never_published(tmp_path, bucket, store):
    io = Store(bucket)
    objects = files(tmp_path, "first")
    objects["build.json"].write_text(json.dumps({"commit": "2" * 40}))
    with pytest.raises(pub.Refused, match="completion record is not of commit"):
        publish(io, objects, "first")
    assert bucket.writes() == []
    objects["build.json"].write_text(json.dumps({"commit": COMMIT}))
    publish(io, objects, "first")
    before = dict(store)
    with pytest.raises(pub.Refused, match="immutable artifact already exists"):
        publish(io, files(tmp_path, "second"), "first")
    assert store == before


def gcs_client(tmp_path, transport):
    """Execute the shared client's actual source; replace only its HTTP endpoints with the existing transport."""
    block = host_ops.gcs_block((host_ops.BUILD_DIR / "build.sh").read_text())
    path = tmp_path / "gcs.py"
    path.write_text(block.split("\n", 1)[1].rsplit("\nPY\n", 1)[0])
    namespace = runpy.run_path(str(path))
    client = types.SimpleNamespace(**namespace)
    denied_reads = {}

    class Response(io.BytesIO):
        def __init__(self, status, body):
            super().__init__(body)
            self.status = status

    def urlopen(request, *, timeout):
        url = urllib.parse.urlsplit(request.full_url)
        if url.hostname == "metadata.google.internal":
            status, body = transport.metadata(url.path.removeprefix("/computeMetadata/v1"), timeout)
        else:
            name = urllib.parse.unquote(url.path.split("/o/", 1)[1])
            status = denied_reads.get(name, 200 if name in transport.store else 404)
            body = transport.store.get(name, b"")
        if status != 200:
            raise urllib.error.HTTPError(request.full_url, status, "refused by the test", {}, None)
        return Response(status, body)

    class Connection:
        def __init__(self, host, *, timeout, blocksize):
            assert (host, timeout, blocksize) == ("storage.googleapis.com", 900, 1 << 20)

        def request(self, method, path, *, body, headers):
            self.answer = transport.storage(method, path, body.read(), headers, 900)

        def getresponse(self):
            return Response(*self.answer)

    globals_ = namespace["put"].__globals__
    globals_["http"] = types.SimpleNamespace(client=types.SimpleNamespace(HTTPSConnection=Connection))
    globals_["urllib"] = types.SimpleNamespace(
        request=types.SimpleNamespace(Request=urllib.request.Request, urlopen=urlopen),
        error=urllib.error, parse=urllib.parse)
    return client, denied_reads


def test_shared_gcs_client_publishes_and_resolves_replacement(tmp_path, transport, bucket, store):
    client, _denied = gcs_client(tmp_path, transport)
    remote = pub.GcsStore(client)
    url = host_ops.gs(PREFIX)
    transport.refuse[f"{PREFIX}/attempts/first/build.log"] = 503
    with pytest.raises(pub.Refused, match="upload of .*first/build.log failed"):
        pub.publish(remote, url, "build.json", COMMIT, files(tmp_path, "first"), attempt="first")
    assert pub.resolve(remote, url, "build.json", commit=COMMIT) is None
    transport.refuse.clear()
    winner = pub.publish(remote, url, "build.json", COMMIT, files(tmp_path, "second"), attempt="second")
    assert winner == url + "/attempts/second"
    assert host_ops.resolve_output(bucket, PREFIX, "build.json", commit=COMMIT) == PREFIX + "/attempts/second"
    # HTTP 412 on the final reference resolves that winner, not the new attempt's different tarball/log.
    assert pub.publish(remote, url, "build.json", COMMIT, files(tmp_path, "third"), attempt="third") == winner
    assert store[f"{PREFIX}/attempts/second/metarocq.tar.gz"] == b"second tarball"
    assert [call[2] for call in transport.uploads()] == ["0"] * len(transport.uploads())
    assert [call[1] for call in transport.uploads()][-2:] == [
        f"{PREFIX}/attempts/third/build.json", f"{PREFIX}/complete.json"]


@pytest.mark.parametrize("status", [401, 403, 503])
def test_gcs_service_refusal_is_not_a_publication_race(tmp_path, transport, capsys, status):
    client, denied = gcs_client(tmp_path, transport)
    remote = pub.GcsStore(client)
    url = host_ops.gs(PREFIX)
    pub.publish(remote, url, "build.json", COMMIT, files(tmp_path, "first"), attempt="first")
    transport.refuse[f"{PREFIX}/complete.json"] = status
    with pytest.raises(pub.Refused, match=f"^upload of {url}/complete.json failed$"):
        pub.publish(remote, url, "build.json", COMMIT, files(tmp_path, "second"), attempt="second")
    body = b'{"error": {"code": %d, "message": "refused by the test"}}' % status
    assert capsys.readouterr().err == f"gcs put {url}/complete.json: HTTP {status} {body!r}\n"
    denied[f"{PREFIX}/complete.json"] = status
    with pytest.raises(RuntimeError, match=f"^gcs get {url}/complete.json: HTTP {status}$"):
        pub.resolve(remote, url, "build.json", commit=COMMIT)


def minimal_checkout(tmp_path, renderer):
    """The renderer and its ordinary dependencies, with neither sibling renderer available."""
    source = Path(__file__).resolve().parent
    target = tmp_path / "checkout" / "bench"
    (target / "build").mkdir(parents=True)
    for name in ("bet1402.py", "h1.py", "ledger.py", "podreport.py", "host_ops.py", "publication.py",
                 "check_run.py", "private_fixtures.py", "private_fixtures.lock", "workbench.py", "workbench_sync.py",
                 "node_types.py", "k3_inventory.py", "extraction_compare.py", "gt_checkpoint.py", "diagnostic_fuel.v",
                 "diagnostic_stack.v", renderer):
        shutil.copyfile(source / name, target / name)
    for name in ("build.sh", "guard.sh", "workbench.sh", "reports.sh", "test_build_end.sh"):
        shutil.copyfile(source / "build" / name, target / "build" / name)
    assert [name for name in ("render_job.py", "capture_diagnostics.py", "build/render_build.py")
            if (target / name).exists()] == [renderer]
    return target


@pytest.mark.parametrize("mode", ["schedule-capture", "p2-capture"])
@pytest.mark.parametrize("suite", [False, True])
@pytest.mark.parametrize("layout", ["legacy", "reference"])
def test_capture_prefix_binds_its_commit_without_an_explicit_argument(tmp_path, bucket, store, suite, layout, mode):
    if mode == "p2-capture":
        # P2's producer path has no test-suite variant: build_output ignores the suite flag for it.
        prefix = host_ops.build_output(COMMIT, suite, p2_capture=True)
        assert prefix == PREFIX + "-p2-capture"
    else:
        prefix = host_ops.build_output(COMMIT, suite, schedule_capture=True)
        assert prefix == PREFIX + ("-test-suite" if suite else "") + "-schedule-capture"
    artifacts = files(tmp_path, "capture")
    if layout == "legacy":
        store[prefix + "/build.json"] = artifacts["build.json"].read_bytes()
        winner = prefix
    else:
        winner = pub.publish(Store(bucket), prefix, "build.json", COMMIT, artifacts, attempt="capture")
        assert winner == prefix + "/attempts/capture"
    before = dict(store)
    assert host_ops.resolve_output(bucket, prefix, "build.json") == winner
    assert host_ops.resolve_output(bucket, winner, "build.json") == winner
    assert store == before
    other = "2" * 40
    marker = winner + "/build.json"
    store[marker] = json.dumps({"commit": other}).encode()
    for path in (prefix, winner):
        with pytest.raises(pub.Refused) as refused:
            host_ops.resolve_output(bucket, path, "build.json")
        assert str(refused.value) == f"build.json: completion record is not of commit {COMMIT}"
    if layout == "reference":
        # A well-formed reference of another commit, whose attempt marker agrees with it, is still refused.
        reference = json.loads(store[prefix + "/complete.json"])
        store[prefix + "/complete.json"] = (json.dumps({**reference, "commit": other}, sort_keys=True) + "\n").encode()
        with pytest.raises(pub.Refused) as refused:
            host_ops.resolve_output(bucket, prefix, "build.json")
        assert str(refused.value) == f"{prefix}/complete.json: reference is of commit {other}, not {COMMIT}"


def capture_evidence(artifacts):
    """Deliberately partial publication bytes, not successful traces or comparison reports."""
    for name in ("extraction-clean.tar.gz", "extraction-clean/inventory.json", "baseline-clean/recovery.json",
                 "baseline-clean/inventory.json", "extraction-comparison.json", "p1-checks/commands.tsv",
                 "schedule-probe-gc/gc-shadow-Conv.cap.stderr"):
        path = artifacts["build.log"].parent / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(b"partial publication evidence\n")
        artifacts[name] = path
    return artifacts


@pytest.mark.parametrize("suite", [False, True])
def test_capture_files_belong_to_one_complete_attempt(tmp_path, bucket, store, suite):
    prefix = host_ops.build_output(COMMIT, suite, schedule_capture=True)
    artifacts = capture_evidence(files(tmp_path, "capture"))
    # Deliberately partial raw bytes, not a fabricated valid trace fixture.
    raw = artifacts["build.log"].parent / "raw.stderr"
    raw.write_bytes(b"partial raw capture\n")
    artifacts["schedule-probe/S1-Conv.stderr"] = raw
    io = Store(bucket)
    winner = pub.publish(io, prefix, "build.json", COMMIT, artifacts, attempt="capture")
    reference = json.loads(store[prefix + "/complete.json"])
    assert reference["files"] == sorted(artifacts)
    assert store[winner + "/schedule-probe/S1-Conv.stderr"] == raw.read_bytes()
    writes = [key for operation, key in bucket.writes()]
    assert writes[-2:] == [winner + "/build.json", prefix + "/complete.json"]
    assert writes.index(winner + "/schedule-probe/S1-Conv.stderr") < writes.index(winner + "/build.json")
    for name in artifacts:
        assert store[f"{winner}/{name}"] == artifacts[name].read_bytes()
        assert writes.index(f"{winner}/{name}") <= writes.index(winner + "/build.json")
    assert host_ops.resolve_output(bucket, prefix, "build.json") == winner
    del store[winner + "/schedule-probe/S1-Conv.stderr"]
    store[prefix + "/schedule-probe/S1-Conv.stderr"] = raw.read_bytes()
    with pytest.raises(pub.Refused) as refused:
        host_ops.resolve_output(bucket, prefix, "build.json")
    assert str(refused.value) == (
        f"{prefix}/complete.json: incomplete attempt: {winner}/schedule-probe/S1-Conv.stderr is absent")


def test_failed_capture_upload_keeps_partial_attempt_without_completion(tmp_path, bucket, store):
    prefix = host_ops.build_output(COMMIT, False, schedule_capture=True)
    artifacts = capture_evidence(files(tmp_path, "capture"))
    raw = artifacts["build.log"].parent / "raw.stderr"
    raw.write_bytes(b"partial raw capture\n")
    artifacts["schedule-probe/S1-Conv.stderr"] = raw
    artifacts["schedule-probe/S2-Conv.stderr"] = raw
    io = Store(bucket)
    io.fail_upload = prefix + "/attempts/first/schedule-probe/S2-Conv.stderr"
    with pytest.raises(pub.Refused, match="^upload refused: HTTP 503$"):
        pub.publish(io, prefix, "build.json", COMMIT, artifacts, attempt="first")
    assert store[prefix + "/attempts/first/schedule-probe/S1-Conv.stderr"] == raw.read_bytes()
    assert prefix + "/attempts/first/build.json" not in store
    assert prefix + "/complete.json" not in store
    assert host_ops.resolve_output(bucket, prefix, "build.json") is None
    io.fail_upload = None
    winner = pub.publish(io, prefix, "build.json", COMMIT, artifacts, attempt="replacement")
    assert host_ops.resolve_output(bucket, prefix, "build.json") == winner
    for name in artifacts:
        assert store[f"{winner}/{name}"] == artifacts[name].read_bytes()
