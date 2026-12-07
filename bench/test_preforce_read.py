"""Tests of the pre-force census's read side (plan.md v31, G1).

``test_preforce_capture_resolution``: a build tarball below a pre-force census capture's folder,
``<commit>-preforce-capture`` or ``<commit>-test-suite-preforce-capture`` (``host_ops.build_output``), read through
``render_job.read_build`` and ``capture_diagnostics.resolved_tarball`` over the fake bucket of ``bench/conftest.py``,
in the direct (historical) layout and below a completion reference (``publication.publish``). A complete same-commit
capture resolves to its one attempt, or to its direct folder. A marker or a reference of another commit is refused
with the commit as its cause. An incomplete capture is never read as a build: an attempt file absent, a direct folder
without its ``build.json``, an attempt whose upload failed before its reference, or raw files kept only under
``failed/<pod>/``. The build outputs are ``test_publication.files``' and the publisher's own; no capture bytes are
made up beyond one deliberately partial raw file.
"""

from __future__ import annotations

import hashlib
import json
from types import SimpleNamespace

import pytest

import capture_diagnostics as cd
import host_ops
import publication
import render_job as rj
from test_publication import COMMIT, Store, files

OTHER = "2" * 40
#: One raw file of the capture's folder in the attempt, deliberately partial (not a fabricated census output).
RAW = "preforce-probe/P5.stderr"


def _capture(ctx, tag: str = "census", *, commit: str = COMMIT,
             fail_upload: str | None = None) -> tuple[str, str | None, str]:
    """COMMIT's build outputs and ``RAW`` (local files in ``tag``), below the pre-force capture folder of ``commit`` in
    ``ctx.layout``: (that folder, the folder a reader resolves, the tarball's sha256). ``fail_upload``: the attempt's
    file whose upload fails (the publication raises, no reference is made, and the resolved folder is None)."""
    prefix = host_ops.build_output(commit, ctx.suite, preforce_capture=True)
    artifacts = files(ctx.tmp_path, tag)
    raw = artifacts["build.log"].parent / "P5.stderr"
    raw.write_bytes(b"partial raw capture\n")
    artifacts[RAW] = raw
    sha = hashlib.sha256(artifacts["metarocq.tar.gz"].read_bytes()).hexdigest()
    if ctx.layout == "direct":
        for name, path in artifacts.items():
            ctx.store[f"{prefix}/{name}"] = path.read_bytes()
        return prefix, prefix, sha
    writer = Store(ctx.bucket)
    writer.fail_upload = None if fail_upload is None else f"{prefix}/attempts/census/{fail_upload}"
    if fail_upload is not None:
        with pytest.raises(publication.Refused, match="^upload refused: HTTP 503$"):
            publication.publish(writer, prefix, "build.json", COMMIT, artifacts, attempt="census")
        return prefix, None, sha
    return prefix, publication.publish(writer, prefix, "build.json", COMMIT, artifacts, attempt="census"), sha


def _refusals(ctx, prefix: str, sha: str) -> list[tuple[type, str]]:
    """The refusal of each reader for the tarball below ``prefix``: ``read_build``'s, then ``resolved_tarball``'s."""
    tarball = prefix + "/metarocq.tar.gz"
    result = []
    for read in (lambda: rj.read_build(ctx.bucket, tarball, sha),
                 lambda: cd.resolved_tarball(ctx.bucket, tarball, "build.json")):
        with pytest.raises((publication.Refused, rj.Refused, cd.Refused)) as refused:
            read()
        result.append((type(refused.value), str(refused.value)))
    return result


def _not_done(prefix: str) -> list[tuple[type, str]]:
    name = host_ops.gs(prefix + "/build.json")
    return [(rj.Refused, f"{name} is absent or empty"), (cd.Refused, f"{name} is absent: that build is not done")]


def _valid(ctx):
    prefix, folder, sha = _capture(ctx)
    marker = ctx.store[folder + "/build.json"]
    for tarball in (prefix + "/metarocq.tar.gz", folder + "/metarocq.tar.gz"):
        assert rj.read_build(ctx.bucket, tarball, sha) == rj.Build(
            folder + "/metarocq.tar.gz", sha, folder + "/build.json", hashlib.sha256(marker).hexdigest(), COMMIT)
        assert cd.resolved_tarball(ctx.bucket, tarball, "build.json") == folder + "/metarocq.tar.gz"
    assert ctx.store[f"{folder}/{RAW}"] == b"partial raw capture\n"


def _other_marker(ctx):
    prefix, folder, sha = _capture(ctx)
    record = json.loads(ctx.store[folder + "/build.json"])
    ctx.store[folder + "/build.json"] = json.dumps({**record, "commit": OTHER}).encode()
    reason = f"build.json: completion record is not of commit {COMMIT}"
    assert _refusals(ctx, prefix, sha) == [(publication.Refused, reason)] * 2


def _other_folder(ctx):
    prefix, _folder, sha = _capture(ctx, commit=OTHER)
    if ctx.layout == "direct":
        reason = f"build.json: completion record is not of commit {OTHER}"
    else:
        reason = f"{prefix}/complete.json: reference is of commit {COMMIT}, not {OTHER}"
    assert _refusals(ctx, prefix, sha) == [(publication.Refused, reason)] * 2


def _incomplete(ctx):
    if ctx.layout == "direct":
        # A direct folder whose build.json was never written.
        prefix, _folder, sha = _capture(ctx)
        del ctx.store[prefix + "/build.json"]
        assert _refusals(ctx, prefix, sha) == _not_done(prefix)
        return
    # A reference whose attempt lacks one of its files: never filled from the folder itself.
    prefix, folder, sha = _capture(ctx)
    del ctx.store[f"{folder}/{RAW}"]
    ctx.store[f"{prefix}/{RAW}"] = b"partial raw capture\n"
    reason = f"{prefix}/complete.json: incomplete attempt: {folder}/{RAW} is absent"
    assert _refusals(ctx, prefix, sha) == [(publication.Refused, reason)] * 2
    # An attempt whose upload failed before its reference, and the raw files a failed pod keeps under failed/<pod>/.
    ctx.store.clear()
    prefix, _folder, sha = _capture(ctx, "failed-upload", fail_upload="build.json")
    assert f"{prefix}/attempts/census/{RAW}" in ctx.store
    ctx.store[f"{prefix}/failed/pod/{RAW}"] = b"partial raw capture\n"
    ctx.store[f"{prefix}/failed/pod/preforce-probe/capture.exit"] = b"2\n"
    assert host_ops.resolve_output(ctx.bucket, prefix, "build.json") is None
    assert _refusals(ctx, prefix, sha) == _not_done(prefix)


CAPTURE_CASES = {
    "a complete same-commit capture": _valid,
    "its marker names another commit": _other_marker,
    "COMMIT's marker or reference below another commit's folder": _other_folder,
    "an incomplete capture": _incomplete,
}


@pytest.mark.parametrize("case", list(CAPTURE_CASES), ids=list(CAPTURE_CASES))
@pytest.mark.parametrize("layout", ["direct", "reference"])
@pytest.mark.parametrize("suite", [False, True], ids=["preforce-capture", "test-suite-preforce-capture"])
def test_preforce_capture_resolution(tmp_path, bucket, store, suite, layout, case):
    """plan.md v31, G1, row B8 on the read side: ``render_job.read_build`` and ``capture_diagnostics.resolved_tarball``
    resolve a valid capture, and refuse a wrong-commit or incomplete one with its cause, in both layouts."""
    prefix = host_ops.build_output(COMMIT, suite, preforce_capture=True)
    assert prefix == (f"results/BET-2428/bench/build-outputs/{COMMIT}" + ("-test-suite" if suite else "")
                      + "-preforce-capture")
    CAPTURE_CASES[case](SimpleNamespace(tmp_path=tmp_path, bucket=bucket, store=store, suite=suite, layout=layout))
