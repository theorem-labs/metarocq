"""Shared host operations for the bench renderers; no renderer is imported here."""

from __future__ import annotations

import hashlib
import os
import re
import shlex
import subprocess
from collections.abc import Callable, Mapping
from pathlib import Path

import bet1402
import ledger
import publication

BENCH = Path(__file__).resolve().parent
BUILD_DIR = BENCH / "build"
REPO = BENCH.parent
BUCKET = ledger.BUCKET
BUILD_NAMESPACE = "builds-bet"
TTL_SECONDS = 86_400
BUILD_INPUTS = "in/bet/bet2428/build-inputs/"
BENCH_INPUTS = "in/bet/bet2428/bench/"
BUILD_OUTPUTS = ledger.ROOT + "bench/build-outputs/"
GUARD_OUTPUTS = ledger.ROOT + "bench/guard-axioms/"
TEST_SUITE_SUFFIX = "-test-suite"
SCHEDULE_CAPTURE_SUFFIX = "-schedule-capture"
PREFORCE_CAPTURE_SUFFIX = "-preforce-capture"
GIT_SECONDS = 120
GCS_BLOCK_START = "cat > /scratch/gcs.py <<'PY'\n"
GCS_BLOCK_END = "\nPY\n"
GCS_MARKER = "# BET2428-GCS-BLOCK"


class Refused(Exception):
    """A host operation failed; the message preserves the input and cause."""


def helper_object(sha256: str, name: str) -> str:
    return f"{BENCH_INPUTS}{sha256}/{name}"


def helper_bytes(name: str) -> bytes:
    try:
        return (BENCH / name).read_bytes()
    except OSError as error:
        raise Refused(f"{BENCH / name} cannot be read: {error}") from None


def helper_env(name: str, variable: str) -> list[dict]:
    sha = hashlib.sha256(helper_bytes(name)).hexdigest()
    return [{"name": variable, "value": gs(helper_object(sha, name))},
            {"name": variable + "_SHA256", "value": sha}]


def helper_input(name: str) -> tuple[str, bytes]:
    data = helper_bytes(name)
    return helper_object(hashlib.sha256(data).hexdigest(), name), data


def compose_gcs(script: str, build_script: str, name: str) -> str:
    """Replace the script's one marker line with build.sh's single GCS client."""
    count = script.count(GCS_MARKER)
    if count != 1:
        raise Refused(f"{name} holds {GCS_MARKER!r} {count} times, not once")
    if f"\n{GCS_MARKER}\n" not in f"\n{script}":
        raise Refused(f"{name} holds {GCS_MARKER!r} other than as a line of its own")
    return script.replace(GCS_MARKER + "\n", gcs_block(build_script), 1)


def container_command(prelude: str, bootstrap: str) -> list:
    """BET-1402's strict cgroup prelude with the caller's bootstrap as its last command."""
    submit = bet1402.load("submit")
    try:
        shell, flag, text = submit.container_command(prelude)
    except submit.Refused as refusal:
        raise Refused(f"the prelude: {refusal}") from None
    theirs = f"exec python3 -I -c {shlex.quote(submit.BOOTSTRAP)}\n"
    if not text.endswith(theirs):
        raise Refused("submit.container_command's text does not end in its bootstrap")
    return [shell, flag, text[:-len(theirs)] + f"exec python3 -I -c {shlex.quote(bootstrap)}\n"]


class PublicationReader:
    """Adapt the host bucket without downloading large artifacts to check their presence."""

    def __init__(self, bucket):
        self.bucket = bucket

    def read(self, name):
        try:
            return self.bucket.read(name)
        except ledger.BucketError as error:
            raise Refused(f"the read of {gs(name)} failed: {error}") from None

    def exists(self, name):
        try:
            return name in self.bucket.list(name)
        except ledger.BucketError as error:
            raise Refused(f"the read of {gs(name)} failed: {error}") from None


def resolve_output(bucket, prefix: str, marker: str, *, commit: str | None = None) -> str | None:
    """``publication.resolve`` over the host bucket. Without ``commit``, a build or guard output path binds the commit
    its folder name encodes (``<commit>``, ``-test-suite``, ``-schedule-capture``, ``-preforce-capture``, both capture
    suffixes after ``-test-suite``, ``-diagnostic-plugin``), so a marker or reference of another commit is refused."""
    if commit is None:
        for root in (BUILD_OUTPUTS, GUARD_OUTPUTS):
            if prefix.startswith(root):
                leaf = prefix[len(root):].split("/", 1)[0]
                match = re.fullmatch(
                    r"([0-9a-f]{40})(?:(?:-test-suite)?-(?:schedule|preforce)-capture|-test-suite|-diagnostic-plugin)?",
                    leaf)
                if match is not None:
                    commit = match[1]
                break
    return publication.resolve(PublicationReader(bucket), prefix, marker, commit=commit)


def gs(name: str) -> str:
    return f"gs://{BUCKET}/{name}"


def build_output(commit: str, with_test_suite: bool, *, schedule_capture: bool = False,
                 preforce_capture: bool = False) -> str:
    """Build outputs without the final slash; each capture mode has its own folder and completion reference, and a
    build runs at most one capture."""
    if schedule_capture and preforce_capture:
        raise Refused("a build runs one capture: schedule capture and preforce capture are both asked for")
    return (BUILD_OUTPUTS + commit + (TEST_SUITE_SUFFIX if with_test_suite else "")
            + (SCHEDULE_CAPTURE_SUFFIX if schedule_capture else "")
            + (PREFORCE_CAPTURE_SUFFIX if preforce_capture else ""))


def guard_output(commit: str, with_test_suite: bool) -> str:
    """The folder of a guard read's outputs (guard.sh's ``DEST``), without its final slash."""
    return GUARD_OUTPUTS + commit + (TEST_SUITE_SUFFIX if with_test_suite else "")


def source_tarball(commit: str) -> str:
    return f"{BUILD_INPUTS}metarocq-{commit}.tar.gz"


def podreport_object(sha256: str) -> str:
    return f"{BENCH_INPUTS}{sha256}/podreport.py"


def git_archive(
    commit: str, repo: Path = REPO, *, run: Callable = subprocess.run, environ: Mapping[str, str] | None = None
) -> bytes:
    """``git archive --format=tar.gz --prefix=metarocq/ <commit>`` of ``repo``, the source tarball of a build (for F,
    BET-1402's staged tarball byte for byte). Git runs with no system, global or ``GIT_*`` configuration of
    ``environ`` (the process's), with its own gzip and no line-ending conversion, so no setting of the caller chooses
    the bytes; bounded by ``GIT_SECONDS``."""
    environ = os.environ if environ is None else environ
    env = {key: value for key, value in environ.items() if not key.startswith("GIT_")}
    env.update(GIT_CONFIG_NOSYSTEM="1", GIT_CONFIG_GLOBAL=os.devnull)
    settings = ("tar.tar.gz.command=git archive gzip", "core.autocrlf=false", "core.eol=lf")
    argv = ["git", *(word for s in settings for word in ("-c", s)), "-C", str(repo)]
    argv += ["archive", "--format=tar.gz", "--prefix=metarocq/", commit]
    try:
        done = run(argv, capture_output=True, timeout=GIT_SECONDS, stdin=subprocess.DEVNULL, env=env)
    except subprocess.TimeoutExpired:
        raise Refused(f"git archive of {commit}: no answer in {GIT_SECONDS} s") from None
    except OSError as error:
        raise Refused(f"git did not run: {error}") from None
    if done.returncode != 0:
        lines = [line for line in done.stderr.decode("utf-8", "replace").splitlines() if line.strip()]
        raise Refused(f"git archive of {commit} in {repo} exited {done.returncode}: {lines[-1] if lines else 'no message'}")
    if not done.stdout:
        raise Refused(f"git archive of {commit} in {repo} printed no tarball")
    return done.stdout


def gcs_block(script: str) -> str:
    """The lines of ``script`` (build.sh) that write /scratch/gcs.py, from ``GCS_BLOCK_START`` to its ``PY`` line."""
    if script.count(GCS_BLOCK_START) != 1:
        raise Refused(f"build.sh does not hold the line {GCS_BLOCK_START.strip()!r} exactly once")
    start = script.index(GCS_BLOCK_START)
    end = script.find(GCS_BLOCK_END, start)
    if end < 0:
        raise Refused("build.sh's GCS client block has no closing PY line")
    return script[start : end + len(GCS_BLOCK_END)]


def stage(bucket: ledger.Bucket, objects: list[tuple[str, bytes]], say: Callable[[str], None]) -> None:
    """Write each object create-only, in order; one there with the same bytes passes, one with other bytes stops."""
    for name, data in objects:
        sha = hashlib.sha256(data).hexdigest()
        try:
            result = bucket.create(name, data)
        except ledger.BucketError as error:
            raise Refused(f"the write of {gs(name)} failed: {error}") from None
        if result == "other":
            raise Refused(f"{gs(name)} holds other bytes than these (sha256 {sha}); it is never replaced")
        if result not in ("created", "same"):
            raise Refused(f"the write of {gs(name)} answered {result!r}")
        say(f"staged {gs(name)}: sha256 {sha} ({'written' if result == 'created' else 'there already, same bytes'})")


def write_out(path: Path, data: bytes) -> None:
    """Create ``path`` with ``data``: a manifest is never written over another (note 2: never created twice)."""
    try:
        fd = os.open(path, os.O_WRONLY | os.O_CREAT | os.O_EXCL, 0o644)
    except FileExistsError:
        raise Refused(f"--out {path} exists: a rendered manifest is never written twice") from None
    except OSError as error:
        raise Refused(f"--out {path} cannot be created: {error}") from None
    try:
        with os.fdopen(fd, "wb") as handle:
            handle.write(data)
    except OSError as error:
        path.unlink(missing_ok=True)
        raise Refused(f"--out {path} was not written: {error}") from None


