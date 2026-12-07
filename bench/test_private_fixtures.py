"""``private_fixtures.py``: the tarball ``make`` writes is the same bytes for the same files, ``fetch`` extracts only
the locked store and refuses every other tarball or directory, ``root`` refuses a store not fetched (naming the fetch
command), and ``test_no_task_data_in_repo`` keeps the r188 answer's content out of every file of ``bench/``.
"""

from __future__ import annotations

import gzip
import hashlib
import io
import json
import os
import subprocess
import tarfile
from pathlib import Path

import pytest

import bet1402
import ledger
import private_fixtures as pf

BENCH = Path(__file__).resolve().parent
OBJECTS_PATH = "scripts/metarocq_measurement/answers/r188/objects.json"


def _source(path: Path) -> Path:
    for name, body in (("f_rows.json", b'{"format": 1}\n'), ("f-runs/r1/p1/record.json", b"{}\n"),
                       ("f-jobs/j1.json", b'{"job": "j1"}\n'), ("SOURCES.md", b"# sources\n")):
        (path / name).parent.mkdir(parents=True, exist_ok=True)
        (path / name).write_bytes(body)
    return path


class FakeBucket:
    def __init__(self, store: dict, error: str | None = None):
        self.store, self.error, self.reads = store, error, []

    def read(self, name):
        self.reads.append(name)
        if self.error is not None:
            raise ledger.BucketError(self.error)
        return self.store.get(name)


@pytest.fixture
def made(tmp_path):
    """A store made from a small source, its lock, and its bucket."""
    source = _source(tmp_path / "src")
    tarball = tmp_path / "store.tar.gz"
    sha256 = pf.make(source, tarball, say=lambda line: None)
    lock = tmp_path / "private_fixtures.lock"
    lock.write_text(pf.lock_text(sha256))
    bucket = FakeBucket({pf.read_lock(lock).object: tarball.read_bytes()})
    return {"source": source, "tarball": tarball, "sha256": sha256, "lock": lock, "bucket": bucket,
            "environ": {pf.ENV: str(tmp_path / "extracted")}}


def test_make_writes_the_same_bytes_for_the_same_files(tmp_path, made):
    again = tmp_path / "again"
    _source(again)
    os.utime(again / "f_rows.json", (1_000_000_000, 1_000_000_000))
    os.chmod(again / "SOURCES.md", 0o600)
    out = tmp_path / "again.tar.gz"
    lines = []
    assert pf.make(again, out, say=lines.append) == made["sha256"]
    assert out.read_bytes() == made["tarball"].read_bytes()
    assert lines[-1] == (f"upload (not run here): gcloud storage cp --if-generation-match=0 {out} "
                         f"gs://theorem-build-io/results/BET-2428/bench/private-fixtures/{made['sha256']}.tar.gz")
    data = made["tarball"].read_bytes()
    assert data[3] & 0x08 == 0 and data[4:8] == b"\0\0\0\0"  # gzip -n: no file name, mtime 0
    with tarfile.open(fileobj=io.BytesIO(gzip.decompress(data))) as tar:
        members = tar.getmembers()
    assert [m.name for m in members] == ["SOURCES.md", "f-jobs/j1.json", "f-runs/r1/p1/record.json", "f_rows.json"]
    assert {(m.mode, m.mtime, m.uid, m.gid, m.uname, m.gname, m.isreg()) for m in members} == {(0o644, 0, 0, 0, "", "", True)}


def test_make_refuses(tmp_path, made):
    (tmp_path / "empty").mkdir()
    with pytest.raises(pf.Refused, match="holds no file"):
        pf.make(tmp_path / "empty", tmp_path / "e.tar.gz", say=lambda line: None)
    linked = _source(tmp_path / "linked")
    (linked / "link").symlink_to(linked / "f_rows.json")
    with pytest.raises(pf.Refused, match="neither a regular file nor a directory"):
        pf.make(linked, tmp_path / "l.tar.gz", say=lambda line: None)
    other = tmp_path / "other.tar.gz"
    other.write_bytes(b"other")
    with pytest.raises(pf.Refused, match="never written over"):
        pf.make(made["source"], other, say=lambda line: None)


def test_fetch_extracts_the_locked_store_and_root_finds_it(made):
    dest = pf.fetch(bucket=made["bucket"], environ=made["environ"], lock=made["lock"], say=lambda line: None)
    assert dest == Path(made["environ"][pf.ENV]) and made["bucket"].reads == [pf.read_lock(made["lock"]).object]
    assert (dest / "f-runs/r1/p1/record.json").read_bytes() == b"{}\n"
    assert json.loads((dest / pf.MARKER).read_text())["sha256"] == made["sha256"]
    assert pf.root(made["environ"], lock=made["lock"]) == dest
    lines = []
    assert pf.fetch(bucket=made["bucket"], environ=made["environ"], lock=made["lock"], say=lines.append) == dest
    assert lines == [f"the store {made['sha256']} is at {dest} already"]
    assert pf.fetch(tarball=made["tarball"], environ=made["environ"], lock=made["lock"], say=lambda line: None) == dest


def test_root_refuses_a_store_not_fetched_naming_the_fetch_command(tmp_path, made):
    empty = tmp_path / "empty"
    empty.mkdir()
    for environ in ({pf.ENV: str(empty)}, {pf.ENV: str(tmp_path / "absent")}):
        with pytest.raises(pf.Refused) as refused:
            pf.root(environ, lock=made["lock"])
        assert pf.FETCH_COMMAND in str(refused.value) and made["sha256"] in str(refused.value)
    with pytest.raises(pf.Refused, match="neither BET2428_PRIVATE_FIXTURES nor TMPDIR"):
        pf.root({}, lock=made["lock"])
    assert pf.store_dir("a" * 64, {"TMPDIR": "/t"}) == Path("/t/bet2428-private-fixtures/" + "a" * 64)


def test_root_and_fetch_refuse_a_store_of_other_content(made):
    dest = pf.fetch(bucket=made["bucket"], environ=made["environ"], lock=made["lock"], say=lambda line: None)
    (dest / "f_rows.json").write_bytes(b'{"format": 2}\n')
    with pytest.raises(pf.Refused, match="absent, or of other content"):
        pf.root(made["environ"], lock=made["lock"])
    with pytest.raises(pf.Refused, match="holds other content"):
        pf.fetch(bucket=made["bucket"], environ=made["environ"], lock=made["lock"], say=lambda line: None)


def test_fetch_into_an_empty_directory(tmp_path, made):
    (tmp_path / "extracted").mkdir()
    assert pf.fetch(bucket=made["bucket"], environ=made["environ"], lock=made["lock"], say=lambda line: None).is_dir()
    assert pf.root(made["environ"], lock=made["lock"]) == tmp_path / "extracted"


def _tarball(members) -> bytes:
    buffer = io.BytesIO()
    with tarfile.open(fileobj=buffer, mode="w", format=tarfile.GNU_FORMAT) as tar:
        for name, kind, body in members:
            info = tarfile.TarInfo(name)
            info.type = kind
            if kind == tarfile.SYMTYPE:
                info.linkname = "f_rows.json"
                tar.addfile(info)
            else:
                info.size = len(body)
                tar.addfile(info, io.BytesIO(body))
    return gzip.compress(buffer.getvalue(), mtime=0)


@pytest.mark.parametrize(
    "case, members, reason",
    [
        ("a member that leaves the directory", [("../escape", tarfile.REGTYPE, b"x")], "relative path"),
        ("an absolute member", [("/etc/x", tarfile.REGTYPE, b"x")], "relative path"),
        ("a symlink", [("f_rows.json", tarfile.REGTYPE, b"x"), ("link", tarfile.SYMTYPE, b"")], "regular file"),
        ("a member twice", [("a", tarfile.REGTYPE, b"x"), ("a", tarfile.REGTYPE, b"y")], "twice"),
        ("the marker", [(pf.MARKER, tarfile.REGTYPE, b"{}")], "marker"),
        ("members out of make's order", [("b", tarfile.REGTYPE, b"x"), ("a", tarfile.REGTYPE, b"y")], "not one that make writes"),
    ],
)
def test_fetch_refuses_a_tarball_make_never_writes(tmp_path, case, members, reason):
    data = _tarball(members)
    lock = tmp_path / "lock"
    lock.write_text(pf.lock_text(hashlib.sha256(data).hexdigest()))
    bucket = FakeBucket({pf.read_lock(lock).object: data})
    with pytest.raises(pf.Refused, match=reason):
        pf.fetch(bucket=bucket, environ={pf.ENV: str(tmp_path / "x")}, lock=lock, say=lambda line: None)
    assert not (tmp_path / "x").exists()


def test_fetch_refuses_an_absent_object_another_sha256_and_a_failed_read(tmp_path, made):
    with pytest.raises(pf.Refused, match="is absent: upload it first"):
        pf.fetch(bucket=FakeBucket({}), environ=made["environ"], lock=made["lock"], say=lambda line: None)
    object_name = pf.read_lock(made["lock"]).object
    with pytest.raises(pf.Refused, match="not the locked"):
        pf.fetch(bucket=FakeBucket({object_name: b"other"}), environ=made["environ"], lock=made["lock"], say=lambda line: None)
    denied = "gcloud storage cp exited 1: AccessDeniedException: 403"
    with pytest.raises(pf.Refused, match=denied):
        pf.fetch(bucket=FakeBucket({}, error=denied), environ=made["environ"], lock=made["lock"], say=lambda line: None)
    assert not Path(made["environ"][pf.ENV]).exists()


@pytest.mark.parametrize("text", ["", "{}", '{"object": "x", "sha256": "' + "a" * 64 + '"}',
                                  '{"object": "results/BET-2428/bench/private-fixtures/b.tar.gz", "sha256": "b"}'])
def test_read_lock_refuses(tmp_path, text):
    path = tmp_path / "lock"
    path.write_text(text)
    with pytest.raises(pf.Refused):
        pf.read_lock(path)


def test_the_repository_pins_the_fetched_store():
    pinned = pf.read_lock()
    assert pf.root() == pf.store_dir(pinned.sha256)
    assert sorted(path.name for path in pf.root().iterdir()) == [pf.MARKER, "SOURCES.md", "f-jobs", "f-runs", "f_rows.json",
                                                                 "forged", "probe", "v4-calibration"]


def _task_words() -> set:
    """Actual r188 object names, answer libraries and qualified checked roots from the inventory.
    A generic root-name fragment is not task data: the checker itself exports [Checked_c]."""
    objects = json.loads((bet1402.checkout() / OBJECTS_PATH).read_bytes())["objects"]
    words = {entry["name"] for entry in objects}
    words |= {entry["require"].split(".")[0] for entry in objects}
    words |= {root for entry in objects for root in entry["roots"]}
    return words


def _task_hits(text: bytes, words: set) -> list:
    return sorted(word for word in words if word.encode() in text)


@pytest.mark.parametrize("field", ["name", "require", "roots"])
def test_task_data_detection_distinguishes_inventory_markers_from_checker_api(field):
    entry = json.loads((bet1402.checkout() / OBJECTS_PATH).read_bytes())["objects"][0]
    value = entry["roots"][0] if field == "roots" else entry[field]
    expected = value.split(".")[0] if field == "require" else value
    words = _task_words()
    assert expected in _task_hits(value.encode(), words)
    assert _task_hits(b"Checked_c", words) == []


def test_no_task_data_in_repo():
    """No tracked bench file holds an actual r188 object, answer library or qualified checked root."""
    words = _task_words()
    done = subprocess.run(["jj", "--no-pager", "file", "list", "bench"], cwd=BENCH.parent, capture_output=True,
                          text=True, timeout=120, stdin=subprocess.DEVNULL)
    assert done.returncode == 0, done.stderr
    files = [line for line in done.stdout.splitlines() if line.strip()]
    assert "bench/test_private_fixtures.py" in files and "bench/private_fixtures.lock" in files
    found = {}
    for name in files:
        text = (BENCH.parent / name).read_bytes()
        hits = _task_hits(text, words)
        if hits:
            found[name] = hits
    assert found == {}
