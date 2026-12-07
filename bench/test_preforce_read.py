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

The census's reading reads the real native captures of the private store's ``probe/preforce-v4/``
(``bench/test_preforce_probe.py`` requires them), always through ``private_fixtures.root()``: no test pins a
capture's bytes, times or pids, so a store version with the H1 build Job's capture passes the same tests.

- ``test_preforce_class_rows``: the recorded class of every case of the plan's rows P1 to P12, read through
  ``probe_read.read_native_capture``, with the fields it returns (format 4, the census object, no run identity).
- ``test_preforce_protocol_rows``: every scope, number, reset and null of the envelopes, a ``gc`` line during the
  observer's update, the envelopes kept without copying, and every malformed census field refused with its line and
  cause (one line of a real capture changed in memory; the stored file is left unchanged).
- ``test_preforce_legacy_reads``: the format-2 and format-3 reads of the store's real inputs are those of the reader
  before format 4, and a record-bound format-4 read is format 2's read plus the census.
- ``test_preforce_fixture_inventory``: the older members of the store keep their bytes, and the format-4 captures
  and the V4 calibration runs are listed with their command and each file's sha256.
- ``test_preforce_control_rows`` (V1 to V4, and V4's calibration rows C1 to C15 of plan v35) and
  ``test_preforce_summary_rows`` (V5 to V10): ``bench/preforce_read.py`` over run directories made in the test
  (records by ``check_run.record_doc``, through ``test_probe_read.record_bytes``; outputs of a real format-4 capture's
  probe lines, of the same lines as format 2 prints them, and of F's real outputs and rows from the store), over copies
  of the store's real same-day F controls and DIAG runs (``v4-calibration/``) with the real node sources of
  ``bench/fixtures/nodes/``, and over the real native captures.
- ``test_preforce_record_evidence``: census counts change no row-17 decision, a format-4 native fold gives no
  evidence, and diagnostic captures and actual Rocq errors keep their readers.
"""

from __future__ import annotations

import functools
import hashlib
import json
import math
import re
from collections.abc import Sequence
from pathlib import Path
from types import SimpleNamespace

import pytest

import capture_diagnostics as cd
import check_run
import host_ops
import node_types as nt
import podreport
import preforce_read as fr
import private_fixtures
import probe_read as pr
import publication
import render_job as rj
import x4_record as xr
from test_capture_diagnostics import FUEL_OUTPUT, FakeHost, _capture as _diagnostic_capture
from test_preforce_probe import PROCESSES
from test_private_fixtures import _task_hits, _task_words
from test_probe_read import ProbeLines, _both, _drop, _line, _put, record_bytes, schedule_captures
from test_publication import COMMIT, Store, files
from test_x4_record import FORMS, OPERATION, _evidence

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


# --- the census: real native captures ---------------------------------------------------------------------------------

PREFORCE = "probe/preforce-v4/"
#: The harness's declarations are ``Bet2428PreforceProbe.<case>`` (PROBE.md, "Native census rows").
CASE = "Bet2428PreforceProbe."
#: The plan's commit F, and a DIAG-like build commit for the run directories made here.
F_COMMIT = "66799c56d6f73adcaef876c1328b96e2180c5837"
DIAG = "4" * 40
#: The SafeCheck control whose census holds free_same_id visits (PROBE.md, "Native census rows").
POSITIVE = "control_positive.stderr"


@functools.cache
def _store() -> Path:
    """The private fixture store: ``private_fixtures.root()``, which checks each of its files, once a session."""
    return private_fixtures.root()


def _path(name: str) -> Path:
    return _store() / PREFORCE / name


def _raw(name: str) -> str:
    """A file of the store's format-4 captures, as text."""
    return _path(name).read_text(encoding="utf-8")


def _native(process: str) -> dict:
    return pr.read_native_capture(_raw(f"{process}.stderr"))


def _cases(read: dict) -> dict:
    """A read's declarations by name, the harness's case name without its ``Bet2428PreforceProbe.``."""
    return {d["name"].removeprefix(CASE): d for d in read["declarations"]}


def _events(text: str) -> list[tuple[int, dict]]:
    """A capture's probe lines and their numbers, by a plain scan, to find a line: the reader's result is what the
    tests check."""
    return [(number, json.loads(line[len(pr.PREFIX):])) for number, line in enumerate(text.split("\n"), 1)
            if line.startswith(pr.PREFIX)]


def _number(text: str, ev: str, **match) -> int:
    """The number of the first probe line of event ``ev`` whose fields have the values ``match`` gives."""
    return next(number for number, event in _events(text)
                if event["ev"] == ev and all(event.get(key) == value for key, value in match.items()))


def _cut(text: str, last: int) -> str:
    """A capture's first ``last`` lines: what a run that stopped after them had written."""
    return "\n".join(text.split("\n")[:last]) + "\n"


def _seen(counts: dict) -> tuple:
    """A counter object as (visits, the cell pairs with a visit, the classes with a visit, faults, overflow)."""
    return (counts["visits"], {pair: n for pair, n in counts["cell_pairs"].items() if n},
            {name: n for name, n in counts["classes"].items() if n}, counts["faults"], counts["overflow"])


def _one(cls: str | None, pair: str = "susp/susp") -> tuple:
    """One visit of the cell pair ``pair`` and, for two suspensions, of class ``cls``."""
    return (1, {pair: 1}, {cls: 1} if cls else {}, 0, False)


NOT_CALLED = (0, {}, {}, 0, False)
FAULT = (1, {}, {}, 1, False)

#: The plan's table (P1 to P12), case by case: the harness process that captures each row and, for each of its cases
#: (PROBE.md, "Native census rows"), the counts the plan's recorded class gives its declaration. P2's ``susp`` cell
#: is P5's suspension, so ``susp/susp`` is P5's ``free_same_id``; no other cell pair has a class. P11 compares slots
#: that are inline, or no slot at all: the observer is not called. Its positive path control builds the same closures
#: with two distinct address slots of two ``CbnCDone`` cells: one visit, ``done/done``, no class, which shows that the
#: construction reaches ``cbn_conv_slot`` on environment position 0. ``limits`` is Section 13's limit rule (plan v31,
#: "Census implementation notes"): lengths 255/256 are invalid, 256/257 and 257/300 at the inspection limit, and a
#: length error before position 256 stays invalid.
CLASS_ROWS = {
    "P1": ("P1", {"P1": NOT_CALLED}),
    "P2": ("P2", {f"P2.{a}.{b}": _one("free_same_id" if a == b == "susp" else None, f"{a}/{b}")
                  for a in pr.CELLS for b in pr.CELLS}),
    "P3": ("P3", {case: _one("shape_mismatch") for case in ("P3.goff", "P3.nvals", "P3.goff-and-code")}),
    "P4": ("P4", {case: _one("unknown_code") for case in ("P4.entry", "P4.path", "P4.environment-too")}),
    "P5": ("P5", {"P5": _one("free_same_id")}),
    "P6": ("P6", {f"P6.{case}": _one("free_same_id") for case in ("1", "8", "256", "shared", "goff")}),
    "P7": ("P7", {f"P7.{case}": _one("unknown_environment")
                  for case in ("address", "inline-left", "inline-right", "inline-both")}),
    "P8": ("P8", {f"P8.{case}": _one("invalid_environment")
                  for case in ("left-short", "right-short", "nvals-above", "nvals-below", "255-256")}),
    "P9": ("P9", {"P9.255": _one("free_same_id"), "P9.256": _one("free_same_id"), "P9.257": _one("inspection_limit"),
                  "P9.256-257": _one("inspection_limit"), "P9.257-300": _one("inspection_limit"),
                  "P9.100-300": _one("invalid_environment"), "P9.300-nvals-10": _one("invalid_environment"),
                  "P9.256-nvals-300": _one("invalid_environment")}),
    "P10": ("P10", {f"P10.{case}": _one("unknown_code")
                    for case in ("equal-structure", "different-structure", "ill-formed")}),
    "P11": ("P11", {**{f"P11.{case}": NOT_CALLED for case in ("inline-inline", "address-inline", "inline-address",
                                                               "direct")},
                    "P11.address-address-control": _one(None, "done/done")}),
    "P12-fault": ("P12-fault", {"P12.fault": FAULT}),
    "P12-critical": ("P12-critical", {"P12.critical": FAULT}),
    "limits": (("P8", "P9"), {"P8.255-256": _one("invalid_environment"), "P9.256-257": _one("inspection_limit"),
                              "P9.257-300": _one("inspection_limit"), "P9.100-300": _one("invalid_environment")}),
}


def _check_returned(read: dict, process: str) -> None:
    """What ``read_native_capture`` returns for a format-4 capture: format 2's fold, ``format`` and the top-level
    census object with the header's values, and no run identity, verdict or censoring."""
    assert set(read) == {"format", "declarations", "phases", "open_phases", "gc_lines", "lost_lines", "preforce"}
    header = _events(_raw(f"{process}.stderr"))[0][1]
    census = read["preforce"]
    assert (read["format"], set(census)) == (4, {"schema", "env_limit", "counter_max", "outside"})
    assert (census["schema"], census["env_limit"], census["counter_max"]) == (1, 256, header["preforce_counter_max"])
    assert census["counter_max"] > 0 and (read["lost_lines"], read["open_phases"]) == (0, [])
    assert census["outside"]["line"] == read["phases"][-1]["end_line"]
    assert census["outside"]["envelope"] is read["phases"][-1]["preforce"]
    for d in read["declarations"]:
        assert d["preforce_line"] == d["end_line"] and "censored" not in d and "ended_by" not in d


def _summary(*runs: tuple[str, str | None]) -> list[dict]:
    """``preforce_read.summary`` of native captures, each given by its name and its text (None: absent)."""
    entries = []
    for name, text in runs:
        try:
            entries.append(fr.Run("native", {"capture": name}, pr.read_native_capture(text), output=text))
        except pr.Refused as refusal:
            entries.append(fr.Run("native", {"capture": name}, cause=f"refused: {refusal}", output=text))
    return fr.summary(entries)["runs"]


def _class_row(row: str) -> None:
    processes, expected = CLASS_ROWS[row]
    got, raw = {}, []
    for process in (processes,) if isinstance(processes, str) else processes:
        read = _native(process)
        _check_returned(read, process)
        lines = _raw(f"{process}.stderr").split("\n")
        cases = _cases(read)
        if isinstance(processes, str):
            assert set(cases) == set(expected)
        for case, d in cases.items():
            if case in expected:
                got[case] = _seen(d["preforce"]["declaration"])
                if got[case] != expected[case]:
                    raw.append(lines[d["end_line"] - 1])
        stdout = _raw(f"{process}.stdout")
        assert (stdout, _raw(f"{process}.off.stderr")) == (_raw(f"{process}.off.stdout"), "")
    assert got == expected, "the captured decl-end lines that differ from the plan's class:\n" + "\n".join(raw)


def _p1_p11(row: str) -> None:
    """P1 and P11 are controls of the observation scope: F's own path runs and answers, unchanged. P1 runs ``cbn_run``
    (``CbnYes``); P11 runs ``cbn_conv_term`` itself (``CbnCOk true``), its control included."""
    _class_row(row)
    process = CLASS_ROWS[row][0]
    answer = {"P1": "CbnYes", "P11": "CbnCOk true"}[row]
    assert _raw(f"{process}.stdout") == "".join(f"{case} {answer}\n" for case in CLASS_ROWS[row][1])


def _p12_fault(row: str) -> None:
    """A noncritical fault is counted and the observer returns; a critical one is counted and comes out of it. Either
    way the scope is invalid: the census is unknown, never a zero finding."""
    _class_row(row)
    process = CLASS_ROWS[row][0]
    said = {"P12-fault": "the observer returned", "P12-critical": "it came out of the observer"}[process]
    assert said in _raw(f"{process}.stdout")
    (entry,) = _summary((process, _raw(f"{process}.stderr")))
    (unknown,) = entry["unknown"]
    assert unknown["cause"] == "observer fault: 1 of its 1 visits" and unknown["counts"]["faults"] == 1
    assert entry["finding"]["kind"] == "unknown"


def _p12_overflow(row: str) -> None:
    """The support module presets the counts to max-2, max-1 and max: one visit more reaches max-1 and max, and the
    third attempt sets overflow, its counts kept at max. The overflowed scope is listed as invalid, never zero."""
    read = _native("P12-overflow")
    _check_returned(read, "P12-overflow")
    top = read["preforce"]["counter_max"]
    cases = _cases(read)
    assert {case: _seen(d["preforce"]["declaration"]) for case, d in cases.items()} == {
        case: (count, {"susp/susp": count}, {"free_same_id": count}, 0, case == "P12.max+1")
        for case, count in (("P12.max-1", top - 1), ("P12.max", top), ("P12.max+1", top))}
    (entry,) = _summary(("P12-overflow", _raw("P12-overflow.stderr")))
    assert [(u["name"], u["cause"]) for u in entry["unknown"]] == [(CASE + "P12.max+1", "counter overflow")]
    assert entry["finding"]["kind"] == "positive" and entry["finding"]["complete"] is False


def _p12_pending(row: str) -> None:
    """A gc line made during the observer's update (31 s after the phase start, ``Gc.full_major`` at the observer's
    first allocation): pending, its scopes null, so unknown; the declaration's end line then holds the visit. A run
    that stopped after that gc line has unknown counts, never zero."""
    text = _raw("P12-pending.stderr")
    read = pr.read_native_capture(text)
    _check_returned(read, "P12-pending")
    (d,) = read["declarations"]
    assert d["last_gc"]["preforce"] == {"declaration": None, "conversion": None, "outside": None,
                                        "conversion_index": None, "pending": True}
    assert _seen(d["preforce"]["declaration"]) == _one("free_same_id")
    (entry,) = _summary(("P12-pending", _cut(text, d["last_gc"]["line"])))
    (unknown,) = [u for u in entry["unknown"] if u["scope"] == "declaration"]
    assert (unknown["cause"], unknown["counts"]) == ("pending snapshot: the observer's update was running", None)
    assert entry["finding"]["kind"] == "unknown" and entry["observed"] is None


def _p12_unreadable(row: str) -> None:
    """An absent, empty or unreadable capture: the census is unknown with its cause, never a zero finding."""
    text = _raw("P5.stderr")
    broken = text.split("\n")
    broken[0] = broken[0][: len(broken[0]) // 2]
    entries = _summary(("absent", None), ("empty", ""), ("a cut header", "\n".join(broken)))
    assert [e["finding"] for e in entries] == [
        {"kind": "unknown", "causes": ["refused: the output is not text"]},
        {"kind": "unknown", "causes": ["refused: not a probe run"]},
        {"kind": "unknown", "causes": [entries[2]["finding"]["causes"][0]]}]
    assert entries[2]["finding"]["causes"][0].startswith("refused: probe line 1 does not parse: not JSON")
    assert all(e["observed"] is None for e in entries)


CLASS_CHECKS = {**{row: _class_row for row in CLASS_ROWS}, "P1": _p1_p11, "P11": _p1_p11, "P12-fault": _p12_fault,
                "P12-critical": _p12_fault, "P12-overflow": _p12_overflow, "P12-pending": _p12_pending,
                "P12-unreadable": _p12_unreadable}


@pytest.mark.parametrize("row", list(CLASS_CHECKS))
def test_preforce_class_rows(row):
    """plan v31, ``test_preforce_class_rows``: each row of the plan's table P1 to P12 replayed from its real native
    capture through ``read_native_capture``: each case's recorded class (cell pair, class, faults, overflow), the
    fields the reader returns, and the run with the probe off printing the same stdout and nothing on stderr. The
    P12 rows add the counter limit (max-1, max, max+1), the noncritical and the critical fault, the pending snapshot,
    and absent or unreadable captures, each read by ``preforce_read.summary`` as unknown, never a zero finding."""
    CLASS_CHECKS[row](row)


def _stderrs() -> list[Path]:
    """Every probe-on standard error of the store's format-4 captures: the P rows, the protocol rows and the two
    SafeCheck controls."""
    return sorted(path for path in (_store() / PREFORCE).glob("*.stderr")
                  if not path.name.endswith(".off.stderr"))


def _proto_header():
    """Each capture's census header: schema 1, environment limit 256, and the counter maximum it prints."""
    assert len(_stderrs()) == sum(map(len, PROCESSES.values())) + 4
    for path in _stderrs():
        _check_returned(pr.read_native_capture(path.read_text(encoding="utf-8")), path.name[: -len(".stderr")])


def _proto_declaration_end():
    """A ``decl-end`` envelope holds the declaration's counts alone, and the declaration keeps it."""
    for path in _stderrs():
        for d in pr.read_native_capture(path.read_text(encoding="utf-8"))["declarations"]:
            envelope = d["preforce"]
            assert envelope["declaration"] is not None and d["preforce_line"] == d["end_line"]
            assert (envelope["conversion"], envelope["outside"], envelope["conversion_index"], envelope["pending"]) == (
                None, None, None, False)


def _proto_phase_end():
    """A ``phase`` end envelope holds the outside counts alone, for every phase."""
    for path in _stderrs():
        for phase in pr.read_native_capture(path.read_text(encoding="utf-8"))["phases"]:
            envelope = phase["preforce"]
            assert envelope["outside"] is not None
            assert (envelope["declaration"], envelope["conversion"], envelope["conversion_index"], envelope["pending"]) == (
                None, None, None, False)


def _proto_outside_conversion():
    """A conversion outside any declaration, before the first one: its counts, the outside counts that include them,
    no declaration counts, and number 1 of the outside conversions."""
    text = _raw("PROTO-scopes.stderr")
    number = _number(text, "convert", decl=None)
    read = pr.read_native_capture(_cut(text, number))
    snapshot = read["preforce"]["outside"]
    envelope = snapshot["envelope"]
    assert (snapshot["line"], read["declarations"]) == (number, [])
    assert (envelope["declaration"], envelope["conversion_index"], envelope["pending"]) == (None, 1, False)
    assert 0 < envelope["conversion"]["visits"] <= envelope["outside"]["visits"]


def _proto_numbers():
    """Conversions are numbered from 1 in each declaration, the conversions outside a declaration apart."""
    text = _raw("PROTO-scopes.stderr")
    cases = _cases(pr.read_native_capture(text))
    assert [[c["preforce"]["conversion_index"] for c in cases[case]["conversions"]] for case in ("PROTO.D1", "PROTO.D2")] == [
        [1, 2], [1]]
    outside = [number for number, event in _events(text) if event["ev"] == "convert" and event["decl"] is None]
    assert [pr.read_native_capture(_cut(text, number))["preforce"]["outside"]["envelope"]["conversion_index"]
            for number in outside] == [1, 2]


def _proto_resets():
    """The conversion counts restart at each conversion, the declaration counts at each declaration, and the outside
    counts at each ``checking`` phase: the second phase's end holds its one visit only (a shape mismatch)."""
    read = _native("PROTO-scopes")
    cases = _cases(read)
    first, second = (c["preforce"] for c in cases["PROTO.D1"]["conversions"])
    assert first["declaration"] == first["conversion"]
    assert second["declaration"]["visits"] == first["conversion"]["visits"] + second["conversion"]["visits"]
    assert second["conversion"]["visits"] < second["declaration"]["visits"]
    (only,) = cases["PROTO.D2"]["conversions"]
    assert cases["PROTO.D2"]["preforce"]["declaration"] == only["preforce"]["declaration"] == only["preforce"]["conversion"]
    phases = [phase for phase in read["phases"] if phase["phase"] == "checking"]
    assert len(phases) == 2 and phases[0]["preforce"]["outside"]["visits"] > 0
    assert _seen(phases[1]["preforce"]["outside"]) == _one("shape_mismatch")


def _proto_phase_end_keeps_outside():
    """The outside counts are not reset at a phase end: the glue's end shows the ``checking`` phase's, and the phases
    before it show none."""
    ends = {phase["phase"]: phase["preforce"]["outside"] for phase in _native("control_positive")["phases"]}
    assert ends["glue-checking"] == ends["checking"]
    assert ends["quoting"]["visits"] == ends["translation"]["visits"] == 0


def _proto_unprinted():
    """A declaration's counts include the conversions that print no ``convert`` line (each under 1 s)."""
    d = next(d for d in _native("control_positive")["declarations"] if d["name"].endswith(".bet2428_positive"))
    assert d["conversions"] == [] and d["conv"]["n"] > 0 and d["preforce"]["declaration"]["visits"] > 0


def _proto_gc_outside():
    """A ``gc`` line outside a declaration: the outside counts alone, no conversion number."""
    text = _raw("PROTO-gc.stderr")
    number = _number(text, "gc", decl=None)
    snapshot = pr.read_native_capture(_cut(text, number))["preforce"]["outside"]
    envelope = snapshot["envelope"]
    assert snapshot["line"] == number and envelope["outside"]["visits"] > 0
    assert (envelope["declaration"], envelope["conversion"], envelope["conversion_index"], envelope["pending"]) == (
        None, None, None, False)


def _proto_gc_conversion():
    """A ``gc`` line in a running conversion (the oracle runs ``Gc.full_major``): the declaration's and the
    conversion's counts through it, and the conversion's number, which its ``convert`` line then prints."""
    (d,) = _native("PROTO-gc")["declarations"]
    gc, (conversion,) = d["last_gc"], d["conversions"]
    envelope = gc["preforce"]
    assert (gc["conv_stage"], envelope["outside"], envelope["pending"]) == ("oracle", None, False)
    assert envelope["conversion_index"] == conversion["preforce"]["conversion_index"] == 1
    assert envelope["conversion"] == conversion["preforce"]["conversion"]
    assert envelope["declaration"] is not None and gc["line"] < conversion["line"]


def _proto_pending():
    """A ``gc`` line during the observer's update: pending, its three scopes null, no conversion number."""
    (d,) = _native("P12-pending")["declarations"]
    assert d["last_gc"]["preforce"] == {"declaration": None, "conversion": None, "outside": None,
                                        "conversion_index": None, "pending": True}
    assert d["preforce"]["pending"] is False and d["preforce_line"] == d["end_line"]


def _proto_no_copy():
    """The reader keeps each parsed envelope where its line is kept, in one result; two snapshots, or two reads, are
    never one object."""
    text = _raw("PROTO-gc.stderr")
    number = _number(text, "gc", conv_stage="oracle")
    (d,) = pr.read_native_capture(_cut(text, number))["declarations"]
    assert d["preforce"] is d["last_gc"]["preforce"] and d["preforce_line"] == d["last_gc"]["line"] == number
    whole = pr.read_native_capture(text)
    (d,) = whole["declarations"]
    assert whole["preforce"]["outside"]["envelope"] is whole["phases"][-1]["preforce"]
    assert d["last_gc"]["preforce"]["conversion"] is not d["conversions"][0]["preforce"]["conversion"]
    again = pr.read_native_capture(text)
    assert again == whole and again["phases"][-1]["preforce"] is not whole["phases"][-1]["preforce"]


def _copy_scope(source: str, target: str):
    def change(doc):
        doc["preforce"][target] = json.loads(json.dumps(doc["preforce"][source]))
    return change


def _above_max(*path):
    """An edit that sets a count of a decl-end line one above the capture's counter maximum."""
    def edit(lines):
        top = json.loads(lines[0][len(pr.PREFIX):])["preforce_counter_max"]
        number = next(n for n, event in _events("\n".join(lines)) if event["ev"] == "decl-end")
        _line(number, _put(*path, value=top + 1))(lines)
    return edit


_HEADER, _END, _CONVERT = ("P5", "probe", {}), ("P5", "decl-end", {}), ("PROTO-gc", "convert", {})
_GC = ("PROTO-gc", "gc", {"conv_stage": "oracle"})
_DONE_DONE = ("P2", "decl-end", {"name": CASE + "P2.done.done"})
_COUNTS = ("preforce", "declaration")
_NO_CENSUS_HEADER = (_drop("preforce_schema"), _drop("preforce_env_limit"), _drop("preforce_counter_max"))
#: Each malformed census field: the capture and line it is made in, the change (or an edit of the whole text), the
#: line refused when it is not that one, and the reason (a function of the counter maximum when it names it).
MALFORMED = {
    "a census header of another schema": (_HEADER, _put("preforce_schema", value=2), None,
                                          "preforce_schema is 2, not 1, the census this reader reads"),
    "a census header of another environment limit": (_HEADER, _put("preforce_env_limit", value=255), None,
                                                     "preforce_env_limit is 255, not 256, the census this reader reads"),
    "a schema that is a bool": (_HEADER, _put("preforce_schema", value=True), None, "preforce_schema is True, not 1"),
    "a header without its counter maximum": (_HEADER, _drop("preforce_counter_max"), None, "a probe line has the keys"),
    "a counter maximum of 0": (_HEADER, _put("preforce_counter_max", value=0), None,
                               "preforce_counter_max is 0, not a positive whole number"),
    "a format-2 header over format-4 lines": (_HEADER, _both(_put("format", value=2), *_NO_CENSUS_HEADER), _END,
                                              "a decl-end line has the keys"),
    "a format-3 header over format-4 lines": (_HEADER, _both(_put("format", value=3), *_NO_CENSUS_HEADER), _END,
                                              "a decl-end line has the keys"),
    "a line without its envelope": (_END, _drop("preforce"), None, "a decl-end line has the keys"),
    "an envelope with another key": (_END, _put("preforce", "scope", value=None), None, "preforce has the keys"),
    "a counter object without its faults": (_END, _drop(*_COUNTS, "faults"), None, "preforce.declaration has the keys"),
    "24 cell pairs": (_END, _drop(*_COUNTS, "cell_pairs", "missing/missing"), None,
                      "preforce.declaration.cell_pairs has the keys"),
    "an unknown class": (_END, _put(*_COUNTS, "classes", "shared", value=0), None,
                         "preforce.declaration.classes has the keys"),
    "a negative count": (_END, _put(*_COUNTS, "faults", value=-1), None,
                         "preforce.declaration.faults is -1, not a whole number"),
    "a count that is a bool": (_END, _put(*_COUNTS, "classes", "free_same_id", value=True), None,
                               "preforce.declaration.classes.free_same_id is True, not a whole number"),
    "a fractional count": (_END, _put(*_COUNTS, "visits", value=0.5), None,
                           "preforce.declaration.visits is 0.5, not a whole number"),
    "a count written as a float": (_END, _put(*_COUNTS, "visits", value=1.0), None,
                                   "preforce.declaration.visits is 1.0, not a whole number"),
    "a count as text": (_END, _put(*_COUNTS, "visits", value="1"), None,
                        "preforce.declaration.visits is '1', not a whole number"),
    "a count above the counter maximum": (("P5", None, {}), _above_max(*_COUNTS, "cell_pairs", "done/done"), _END,
                                          lambda top: f"preforce.declaration.cell_pairs.done/done is {top + 1}, above "
                                                      f"preforce_counter_max {top}"),
    "a count beyond the float range": (_END, _put(*_COUNTS, "faults", value=10 ** 400), None,
                                       "preforce.declaration.faults is 1000"),
    "an overflow that is not a bool": (_END, _put(*_COUNTS, "overflow", value=0), None,
                                       "preforce.declaration.overflow is 0, not a bool"),
    "a pending flag that is not a bool": (_END, _put("preforce", "pending", value=0), None,
                                          "preforce.pending is 0, not a bool"),
    "a pending snapshot on a declaration's end line": (
        _END, _put("preforce", "pending", value=True), None,
        "preforce.pending is true on a decl-end line: only a gc line is made during the observer's update"),
    "a declaration's end line without its counts": (_END, _put(*_COUNTS, value=None), None,
                                                    "preforce.declaration is null, not the declaration counts of this "
                                                    "decl-end line"),
    "outside counts on a declaration's end line": (_END, _copy_scope("declaration", "outside"), None,
                                                   "preforce.outside is set on a decl-end line where it does not apply"),
    "a conversion number on a declaration's end line": (_END, _put("preforce", "conversion_index", value=1), None,
                                                        "preforce.conversion_index is 1: it is set exactly while a "
                                                        "conversion runs"),
    "a conversion line without its number": (_CONVERT, _put("preforce", "conversion_index", value=None), None,
                                             "preforce.conversion_index is None: it is set exactly while a conversion "
                                             "runs"),
    "a conversion number of 0": (_CONVERT, _put("preforce", "conversion_index", value=0), None,
                                 "preforce.conversion_index is 0, not a whole number from 1"),
    "a conversion number that is a bool": (_CONVERT, _put("preforce", "conversion_index", value=True), None,
                                           "preforce.conversion_index is True, not a whole number from 1"),
    "a conversion line without its counts": (_CONVERT, _put("preforce", "conversion", value=None), None,
                                             "preforce.conversion is null, not the conversion counts of this convert "
                                             "line"),
    "a pending gc line with counts": (_GC, _put("preforce", "pending", value=True), None,
                                      "preforce.declaration is set on a gc line whose observer update is pending"),
    "a gc line in a conversion without its counts": (_GC, _put("preforce", "conversion", value=None), None,
                                                     "preforce.conversion is null, not the conversion counts of this gc "
                                                     "line"),
    "visits that are not the sum of the cell pairs": (_END, _put(*_COUNTS, "visits", value=2), None,
                                                      "preforce.declaration.visits is 2, not the sum 1 of its cell "
                                                      "pairs, with no fault or overflow"),
    "classes that do not sum to susp/susp": (_END, _put(*_COUNTS, "classes", "free_same_id", value=0), None,
                                             "preforce.declaration.classes sum to 0, not its susp/susp 1, with no "
                                             "fault or overflow"),
    "a class given to another cell pair": (_DONE_DONE, _put(*_COUNTS, "classes", "free_same_id", value=1), None,
                                           "preforce.declaration.classes sum to 1, not its susp/susp 0, with no "
                                           "fault or overflow"),
}


def _malformed(case: str) -> None:
    """One malformed census field, made in one line of a real capture in memory: the read refuses it, naming the line
    and the cause, never a zero count. The unchanged capture reads, and its stored bytes stay unchanged."""
    (process, ev, match), change, at, reason = MALFORMED[case]
    path = _path(f"{process}.stderr")
    original = path.read_bytes()
    text = original.decode("utf-8")
    pr.read_native_capture(text)
    lines = text.split("\n")
    (change if ev is None else _line(_number(text, ev, **match), change))(lines)
    refused = _number(text, ev, **match) if at is None else _number(text, at[1], **at[2])
    top = json.loads(lines[0][len(pr.PREFIX):]).get("preforce_counter_max")
    expected = reason(top) if callable(reason) else reason
    with pytest.raises(pr.Refused, match="^" + re.escape(f"probe line {refused} does not parse: {expected}")):
        pr.read_native_capture("\n".join(lines))
    assert path.read_bytes() == original


PROTOCOL_ROWS = {
    "the census header of every capture": _proto_header,
    "a declaration's end line: its counts alone": _proto_declaration_end,
    "a phase's end line: the outside counts alone": _proto_phase_end,
    "a conversion outside a declaration, before the first": _proto_outside_conversion,
    "conversion numbers: from 1 in each declaration, outside ones apart": _proto_numbers,
    "resets: at a conversion's, a declaration's and a checking phase's start": _proto_resets,
    "no reset at a phase's end": _proto_phase_end_keeps_outside,
    "a declaration counts its unprinted conversions": _proto_unprinted,
    "a gc line outside a declaration": _proto_gc_outside,
    "a gc line in a running conversion": _proto_gc_conversion,
    "a gc line during the observer's update": _proto_pending,
    "envelopes kept without copying": _proto_no_copy,
    **{f"malformed: {case}": (lambda case=case: _malformed(case)) for case in MALFORMED},
}


@pytest.mark.parametrize("row", list(PROTOCOL_ROWS))
def test_preforce_protocol_rows(row):
    """plan v31, ``test_preforce_protocol_rows``: every scope, number, reset and null of format 4's envelopes, through
    the actual events of the real captures (``PROTO-scopes``, ``PROTO-gc``, ``P12-pending`` and the controls), as
    ``read_native_capture`` keeps them; a capture cut after a line is what a run stopped there had written. Every
    malformed census field (wrong keys, a bool, a fraction, a negative or oversized count, a scope against the
    event's table, a pending snapshot where none can be, totals that do not hold) is refused with its line."""
    PROTOCOL_ROWS[row]()


# --- the historical formats and the store -----------------------------------------------------------------------------

#: The historical reads of the store's real format-2 and format-3 inputs by the reader of DIAG
#: (``fa22a71c679916c8098b535bbdb3e8fbd7486b8f``), which read formats 2 and 3 only: the sha256 of each read's JSON
#: (sorted keys) and of the first run's ``profile.md``. A reader that also reads format 4 gives the same bytes.
LEGACY = {
    "first-run read": "51340d9ec0ba9aad5c13e13e2db08959d871840183b406560cafe49fbfe5496d",
    "first-run profile": "5fe8dffdcdcd4d1d059463d7dd8bc8f0f0946ab86e4b00996818095db528911f",
    "schedule-v3 folds": "7082bb7eb110e1f2a36950afddafb2c7e4f1919416a4333294986b5479c22cfb",
}


def _sha(data: bytes | str) -> str:
    return hashlib.sha256(data.encode("utf-8") if isinstance(data, str) else data).hexdigest()


def _first_run() -> tuple[str, dict]:
    """T2's first real probe run (format 2) and its read."""
    folder = _store() / pr.REAL_FIXTURE
    text = (folder / "output.txt").read_text(encoding="utf-8")
    return text, pr.read_probe(text, (folder / "samples.jsonl").read_text(encoding="utf-8"),
                               (folder / "record.json").read_bytes())


def _no_census(read: dict) -> None:
    """A read of format 2 or 3 has no census field anywhere: its shape is the historical one."""
    assert "preforce" not in read and all("preforce" not in phase for phase in read["phases"])
    for d in read["declarations"]:
        assert not {"preforce", "preforce_line"} & set(d)
        assert all("preforce" not in c for c in d["conversions"]) and "preforce" not in (d["last_gc"] or {})


def _format2(text: str) -> str:
    """A format-4 capture's probe lines as format 2 prints them (format 4 is format 2 with the census): the header of
    format 2 without its census fields, each line without its envelope, every other byte unchanged."""
    out = []
    for line in text.split("\n"):
        if line.startswith(pr.PREFIX + '{"ev":"probe",'):
            line = re.sub(r',"preforce_schema":[0-9]+,"preforce_env_limit":[0-9]+,"preforce_counter_max":[0-9]+}$', "}",
                          line.replace('"format":4,', '"format":2,', 1))
        elif line.startswith(pr.PREFIX) and ',"preforce":{' in line:
            line = line[: line.index(',"preforce":{')] + "}"
        out.append(line)
    return "\n".join(out)


def _without_census(read: dict) -> dict:
    """A format-4 read without its census fields."""
    def drop(doc, *keys):
        return None if doc is None else {key: value for key, value in doc.items() if key not in keys}
    return {**drop(read, "preforce"), "phases": [drop(phase, "preforce") for phase in read["phases"]],
            "declarations": [{**drop(d, "preforce", "preforce_line"), "last_gc": drop(d["last_gc"], "preforce"),
                              "conversions": [drop(c, "preforce") for c in d["conversions"]]}
                             for d in read["declarations"]]}


def _legacy_format_2():
    """T2's first real run, of format 2: its read and its ``profile.md`` are the historical bytes."""
    _text, read = _first_run()
    assert (_sha(json.dumps(read, sort_keys=True)), _sha(pr.profile_md([read]))) == (
        LEGACY["first-run read"], LEGACY["first-run profile"])
    _no_census(read)


def _legacy_format_3():
    """The real format-3 captures: their native folds are the historical bytes, of the historical keys."""
    folder = schedule_captures()
    names = sorted(str(path.relative_to(folder)) for path in folder.glob("*/*.stderr")
                   if not path.name.endswith(".off.stderr"))
    reads = {name: pr.read_native_capture((folder / name).read_text(encoding="utf-8")) for name in names}
    assert (len(reads), _sha(json.dumps(reads, sort_keys=True))) == (54, LEGACY["schedule-v3 folds"])
    for read in reads.values():
        assert set(read) == {"format", "declarations", "phases", "open_phases", "gc_lines", "lost_lines"}
        assert read["format"] == 3
        _no_census(read)


def _legacy_formats():
    """The formats read are 2, 3 and 4; format 4's stages are format 2's; a header of another format is refused."""
    assert (pr.FORMATS, pr.STAGES_BY_FORMAT[4]) == ((2, 3, 4), pr.STAGES_BY_FORMAT[2])
    for fmt in (1, 5):
        lines = _raw("P5.stderr").split("\n")
        _line(1, _put("format", value=fmt))(lines)
        with pytest.raises(pr.Refused, match="^probe line 1 is not the probe line of format 2 or 3 or 4 at seq 0$"):
            pr.read_native_capture("\n".join(lines))


def _legacy_census_header_over_format_2():
    """A format-4 header over format-2 lines: the first line that format 4 gives an envelope is refused."""
    text, _read = _first_run()
    header = _number(text, "probe")
    lines = text.split("\n")
    _line(header, _both(_put("format", value=4), _put("preforce_schema", value=1), _put("preforce_env_limit", value=256),
                        _put("preforce_counter_max", value=2 ** 62 - 1)))(lines)
    number, event = next((n, e) for n, e in _events(text) if e["ev"] in ("decl-end", "convert", "gc")
                         or (e["ev"], e.get("edge")) == ("phase", "end"))
    folder = _store() / pr.REAL_FIXTURE
    with pytest.raises(pr.Refused, match="^" + re.escape(f"probe line {number} does not parse: a {event['ev']} line has "
                                                         "the keys")):
        pr.read_probe("\n".join(lines), "", (folder / "record.json").read_bytes())


def _legacy_record_bound():
    """A record-bound format-4 read is format 2's read of the same lines without the census, plus the census object
    and envelopes; its ``profile.md`` is format 2's; ``read_or_refusal`` gives the read or its refusal."""
    stdout = _raw("control_positive.stdout")
    four, two = _raw(POSITIVE) + stdout, _format2(_raw(POSITIVE)) + stdout
    record = record_bytes(time_cap=False, exit_status=0, wall=5.0)
    read4, read2 = pr.read_probe(four, "", record), pr.read_probe(two, "", record)
    assert set(read4) == set(read2) | {"preforce"}
    assert _without_census(read4) == {**read2, "output_sha256": read4["output_sha256"]}
    assert pr.profile_md([read4]) == pr.profile_md([read2])
    assert pr.read_or_refusal(four, "", record) == read4
    lines = four.split("\n")
    number = _number(four, "decl-end")
    _line(number, _put("preforce", "pending", value=True))(lines)
    assert pr.read_or_refusal("\n".join(lines), "", record) == {
        "refused": f"probe line {number} does not parse: preforce.pending is true on a decl-end line: only a gc line "
                   "is made during the observer's update"}


LEGACY_ROWS = {
    "format 2: T2's first run reads and renders as before": _legacy_format_2,
    "format 3: the schedule captures fold as before": _legacy_format_3,
    "the formats read, and headers of others refused": _legacy_formats,
    "a format-4 header over format-2 lines": _legacy_census_header_over_format_2,
    "a record-bound format-4 read: format 2's read and the census": _legacy_record_bound,
}


@pytest.mark.parametrize("row", list(LEGACY_ROWS))
def test_preforce_legacy_reads(row):
    """plan v31, ``test_preforce_legacy_reads``: ``probe_read`` reads formats 2, 3 and 4 without changing the old
    meanings. The historical results of the store's real format-2 and format-3 inputs are byte for byte those of the
    reader before format 4 (``LEGACY``; the t4/t4d profile inputs are compared outside the tests, bench/README.md,
    "Rebuilding profile inputs from local raw runs"), no census field enters them, and a record-bound format-4 read is
    format 2's read plus the census."""
    LEGACY_ROWS[row]()


#: The store's members before the format-4 captures (store d60ad15c0dd235b8ecf5c7c4cec9c830e732b49e1732fd2f8a7a3fc08c9efa64):
#: each member's or folder's listing digest (the sha256 of its ``<sha256>  <path>`` lines in path order) and its file
#: count. Appending the captures changes none of them.
HISTORICAL_MEMBERS = {
    "SOURCES.md": ("9fbc49693d0b29b21ed9404ec533e2dccd6ece127d0085546c9989ba12d59e64", 1),
    "f_rows.json": ("e298a84c10354f3596e2d0eb06736134a0f82bd5be54a700bc613785b5e8af8e", 1),
    "f-runs": ("37ce0a01e4c1e573eb1c3c245a303170b3d9567a309b610215f1c287f69c0dd0", 300),
    "f-jobs": ("effdbbd6e5a680a0aedb4685f6d2114df914a92fbea209106bb65f0c567c1e64", 60),
    "forged": ("fc5665cbeaa7c00880f3cb28709e9f4448ead30cac515e417b64663b098de9a6", 223),
    "probe/first-run": ("47fd5f73a905e8bba4efc02c1330f2a9ffa262acf151b7ffd8e69823ec025611", 4),
    "probe/schedule-v3": ("37aa119980b14fe386ed2a06e776cc3579f9344995e5ac626056bfc2baf3faf5", 296),
}
#: The processes of one capture run besides the P rows' (``test_preforce_probe.PROCESSES``), and its six files each.
OTHER_PROCESSES = ("PROTO-scopes", "PROTO-gc", "control_positive", "control_blind")
PARTS = (".stdout", ".stderr", ".exit", ".off.stdout", ".off.stderr", ".off.exit")


def _listing(member: str) -> tuple[str, int]:
    base = _store() / member
    paths = [base] if base.is_file() else sorted(path for path in base.rglob("*") if path.is_file())
    return _sha("".join(f"{_sha(path.read_bytes())}  {path.relative_to(_store())}\n" for path in paths)), len(paths)


def test_preforce_fixture_inventory():
    """plan v31 and v35, ``test_preforce_fixture_inventory``: the private store keeps every older member's bytes and
    appends the real format-4 captures under ``probe/preforce-v4/``, whose ``SOURCES.md`` names the capture command and
    gives each file of the folder its sha256 (``<sha256>  <name>`` lines, as ``sha256sum`` prints them): no file
    unlisted, none listed and absent. Each process of the capture has its six raw files, the run exited 0, the target's
    own ``raw-sha256.txt`` holds for every file it lists, and no file holds r188 task data. The V4 calibration runs
    (``v4-calibration/``) are listed the same way, with their Jobs and copy commands: for each of the three fast objects
    one same-day F control (F's build, no probe, sample 2) and one fa22a71c DIAG run, and the node sources they name by
    sha256 are the repository's ``bench/fixtures/nodes/`` files."""
    assert {member: _listing(member) for member in HISTORICAL_MEMBERS} == HISTORICAL_MEMBERS
    folder = _store() / PREFORCE
    sources = (folder / "SOURCES.md").read_text(encoding="utf-8")
    assert "BET2428_PROBE=1 make -C bench/preforce_probe capture" in sources
    listed = {name: digest for digest, name in re.findall(r"^([0-9a-f]{64})  (\S+)$", sources, flags=re.M)}
    assert set(listed) == {path.name for path in folder.iterdir()} - {"SOURCES.md"}
    assert {name: _sha((folder / name).read_bytes()) for name in listed} == listed
    processes = [process for row in PROCESSES.values() for process in row] + list(OTHER_PROCESSES)
    assert {f"{process}{part}" for process in processes for part in PARTS} <= set(listed)
    assert (folder / "capture.exit").read_text(encoding="utf-8") == "0\n"
    raw = {Path(path).name: digest for digest, path in
           (line.split("  ", 1) for line in (folder / "raw-sha256.txt").read_text(encoding="utf-8").splitlines())}
    assert raw and {name: listed[name] for name in raw} == raw
    words = _task_words()
    assert {name: _task_hits((folder / name).read_bytes(), words) for name in listed
            if _task_hits((folder / name).read_bytes(), words)} == {}
    calibration = _store() / CALIBRATION
    sources = (calibration / "SOURCES.md").read_text(encoding="utf-8")
    assert "gcloud storage cp" in sources and "bet2428-bench-check-44459ae8c61f" in sources
    listed = {name: digest for digest, name in re.findall(r"^([0-9a-f]{64})  (\S+)$", sources, flags=re.M)}
    files = {str(path.relative_to(calibration)) for path in calibration.rglob("*") if path.is_file()} - {"SOURCES.md"}
    assert set(listed) == files and {name: _sha((calibration / name).read_bytes()) for name in listed} == listed
    controls = [_real(obj, "f-control") for obj in _objects()]
    assert len(controls) == 3 and {(doc["build_commit"], doc["build_sha256"], doc["probe"], doc["sample"])
                                   for doc in controls} == {(F_COMMIT, fr.F_BUILD_SHA256, False, 2)}
    assert all(_real(obj, "diag-fa22a71c")["probe"] is True for obj in _objects())
    for node_source in NODES:
        assert _sha(node_source.read_bytes()) in sources and not _task_hits(node_source.read_bytes(), words)


# --- preforce_read: the control (V1 to V4) ----------------------------------------------------------------------------


def _rows() -> dict:
    return check_run.read_f_rows((_store() / "f_rows.json").read_bytes())


def _object(verdict: str) -> tuple[str, dict]:
    """The first object whose F row has ``verdict``, and that row: read from the store, never named here."""
    return next((name, row) for name, row in _rows().items() if row["verdict"]["verdict"] == verdict)


def _f_dir(row: dict) -> Path:
    """F's run directory of a row (the store's ``f-runs/``): BET-1402's pod folder."""
    return _store() / "f-runs" / row["run_id"] / row["pod"]


def _run_entry(tmp_path: Path, name: str, record: bytes, output: str | bytes) -> dict:
    """A run directory ``name`` of ``record`` and ``output``, and its index entry."""
    folder = tmp_path / name
    folder.mkdir()
    data = output.encode("utf-8") if isinstance(output, str) else output
    (folder / "record.json").write_bytes(record)
    (folder / "output.txt").write_bytes(data)
    doc = json.loads(record)
    return {"run_id": doc["run_id"], "sample": doc["sample"], "dir": name,
            "files": {"record.json": _sha(record), "output.txt": _sha(data)}}


def _f_entry(row: dict) -> dict:
    return {"f_run": row["run_id"], "dir": str(_f_dir(row)),
            "files": {"output.txt": _sha((_f_dir(row) / "output.txt").read_bytes())}}


def _write_index(tmp_path: Path, runs: list, name: str = "index.json", *, nodes: Sequence[Path] | None = None) -> Path:
    """An index of ``runs`` beside F's rows of the store: format 1 without ``nodes``, else format 2 with ``nodes`` as
    its pinned node sources."""
    rows = _store() / "f_rows.json"
    doc = {"format": 1, "f_rows": {"path": str(rows), "sha256": _sha(rows.read_bytes())}, "runs": runs}
    if nodes is not None:
        doc.update(format=2, node_facts=[{"path": str(path), "sha256": _sha(path.read_bytes())} for path in nodes])
    path = tmp_path / name
    path.write_text(json.dumps(doc), encoding="utf-8")
    return path


def _controls(tmp_path: Path, *, verdict: str = "accepted", diag_probe: str | None = None, f_probe: str | None = None,
              wall: float = 1.05, exit_status: int = 0, extra: str = "") -> list:
    """The DIAG run, F's probe run and F's plain run of the first object of F's rows with ``verdict``, read through an
    index. The DIAG run prints ``diag_probe`` (the real format-4 lines of control_positive) and then F's real output of
    the object (and ``extra``), its wall ``wall`` times F's row's; F's probe run prints ``f_probe`` (the same lines as
    format 2 prints them) and the same output, at F's wall."""
    name, row = _object(verdict)
    rocq = (_f_dir(row) / "output.txt").read_text(encoding="utf-8")
    diag = _run_entry(tmp_path, "diag", record_bytes(name, commit=DIAG, time_cap=False, exit_status=exit_status,
                                                     wall=row["wall_seconds"] * wall),
                      (_raw(POSITIVE) if diag_probe is None else diag_probe) + rocq + extra)
    f = _run_entry(tmp_path, "f-probe", record_bytes(name, commit=F_COMMIT, time_cap=False, exit_status=0,
                                                     wall=row["wall_seconds"]),
                   (_format2(_raw(POSITIVE)) if f_probe is None else f_probe) + rocq)
    runs = fr.read_index(_write_index(tmp_path, [diag, f, _f_entry(row)])).runs
    assert [(run.role, run.cause) for run in runs] == [("probe", None), ("probe", None), ("f_plain", None)]
    return runs


def _plus(*path):
    def change(doc):
        for key in path[:-1]:
            doc = doc[key]
        doc[path[-1]] = (doc[path[-1]] or 0) + 1
    return change


#: V2: a change of each logical counter of V1 in F's copy of one declaration's end line.
V2_CHANGES = {
    "n": _plus("conv", "n"),
    "decided": _plus("conv", "decided", "oracle", "n"),
    "refused": _plus("conv", "refused"),
    "refused_fuel": _plus("conv", "refused_fuel"),
    "answers": _plus("conv", "machine", "answers", "CbnNoRule"),
    "why": _put("conv", "machine", "why", "CbnWSteps", value=1),
    "steps_sum": _plus("conv", "machine", "steps_sum"),
    "steps_max": _plus("conv", "machine", "steps_max"),
    "steps_unknown": _plus("conv", "machine", "steps_unknown"),
    "stuck": lambda doc: doc["stuck"].append({"name": "Diag.example.ax", "by": "machine", "n": 1}),
}
LAST = "control_positive.bet2428_positive"


def _v1(ctx):
    """V1: every declaration complete in both runs has the same logical counters: a valid control."""
    diag, f, plain = _controls(ctx.tmp_path)
    result = fr.compare_control(diag, f, plain)
    complete = [d for d in diag.read["declarations"] if d["end_line"] is not None]
    assert complete and result["V1"] == {"compared": len(complete), "equal": len(complete)}
    assert (result["V2"]["status"], result["V2"]["differences"], result["V3"]["coverage"]) == ("valid control", [], [])
    assert (result["diag"]["object"], result["f_probe"]["object"]) == (diag.read["object"], f.read["object"])


def _v2(ctx):
    """V2: any logical counter that differs makes the control invalid, naming the declaration, the counter, both
    values and both raw runs."""
    text = _format2(_raw(POSITIVE))
    number = _number(text, "decl-end", name=LAST)
    for field, change in V2_CHANGES.items():
        lines = text.split("\n")
        _line(number, change)(lines)
        (folder := ctx.tmp_path / field).mkdir()
        diag, f, plain = _controls(folder, f_probe="\n".join(lines))
        result = fr.compare_control(diag, f, plain)
        (difference,) = result["V2"]["differences"]
        assert (result["V2"]["status"], difference["name"], difference["field"]) == ("invalid control", LAST, field)
        assert difference["f"] != difference["diag"] and result["V1"]["equal"] == result["V1"]["compared"] - 1
        runs = result["V2"]["runs"]
        assert [(runs[side]["run_id"], runs[side]["output_sha256"], runs[side]["dir"]) for side in ("f", "diag")] == [
            (run.read["run_id"], run.read["output_sha256"], run.identity["dir"]) for run in (f, diag)]


def _v3(ctx):
    """V3: a declaration complete in one run only, open in either, or absent from one gets no equality claim: it is
    listed with its state in each run, beside each run's captured prefix."""
    text = _format2(_raw(POSITIVE))
    gone = "Corelib.Init.Nat.sub"
    dropped = {_number(text, "decl-start", name=gone), _number(text, "decl-end", name=gone)}
    cut = _number(text, "decl-end", name=LAST)
    f_probe = "\n".join(line for n, line in enumerate(text.split("\n"), 1) if n not in dropped and n < cut) + "\n"
    diag, f, plain = _controls(ctx.tmp_path, f_probe=f_probe)
    result = fr.compare_control(diag, f, plain)
    pos = {d["name"]: d["pos"] for d in diag.read["declarations"]}
    assert result["V3"]["coverage"] == [
        {"name": LAST, "pos": pos[LAST], "occurrence": 1, "f": "open", "diag": "complete"},
        {"name": gone, "pos": pos[gone], "occurrence": 1, "f": "absent", "diag": "complete"}]
    prefix = result["V3"]["prefix"]
    assert (prefix["f"]["completed"], prefix["diag"]["completed"]) == (len(pos) - 2, len(pos))
    assert (prefix["f"]["open"]["name"], prefix["f"]["open"]["timing_basis"], prefix["diag"]["open"]) == (
        LAST, "no usable timing observation", None)
    assert result["V1"]["compared"] == result["V1"]["equal"] == len(pos) - 2
    four = _raw(POSITIVE)
    (folder := ctx.tmp_path / "diag-open").mkdir()
    diag, f, plain = _controls(folder, diag_probe=_cut(four, _number(four, "decl-end", name=LAST) - 1))
    assert fr.compare_control(diag, f, plain)["V3"]["coverage"] == [
        {"name": LAST, "pos": pos[LAST], "occurrence": 1, "f": "complete", "diag": "open"}]


def _v4(ctx):
    """V4's output and verdict checks, against BET-1402's historical plain output and row: the output without the
    probe lines byte for byte F's, and F's verdict. Without a same-day F control the wall stays unknown (C4), whatever
    the historical wall gives. An object F's row does not accept takes no V4."""
    cases = {"the same output and verdict": ({}, [], "unknown"),
             "one Rocq line more": ({"extra": "Warning: one line more\n"}, ["output"], "fail"),
             "another verdict": ({"exit_status": 1}, ["verdict"], "fail")}
    for number, (case, (changes, failed, status)) in enumerate(cases.items()):
        (folder := ctx.tmp_path / str(number)).mkdir()
        diag, f, plain = _controls(folder, **changes)
        v4 = fr.compare_control(diag, f, plain)["V4"]
        assert (v4["applies"], v4["failed"], v4["status"]) == (True, failed, status), case
        assert v4["output"]["identical"] == ("output" not in failed)
        assert (v4["timing"]["status"], v4["timing"]["controls"]) == ("unknown", []), case
    (folder := ctx.tmp_path / "capped").mkdir()
    diag, f, plain = _controls(folder, verdict="no verdict: time")
    assert fr.compare_control(diag, f, plain)["V4"] == {
        "applies": False, "status": None, "reason": "F's row is 'no verdict: time', not accepted"}


def _v_overhead(ctx):
    """Wall, CPU and memory are kept as diagnostic overhead: a slower DIAG run is still a valid control, and with no
    same-day control its V4 wall is unknown, not failed."""
    diag, f, plain = _controls(ctx.tmp_path, wall=1.5)
    result = fr.compare_control(diag, f, plain)
    assert result["V2"]["status"] == "valid control"
    assert (result["V4"]["status"], result["V4"]["failed"]) == ("unknown", [])
    overhead = result["overhead"]
    assert overhead["wall_seconds"] == {"f": f.read["wall_seconds"], "diag": diag.read["wall_seconds"]}
    assert set(overhead) == {"note", "wall_seconds", "cpu_seconds", "memory_peak_bytes", "common_declaration_wall_s"}


def _v_refusals(ctx):
    """compare_control refuses a DIAG read of format 2, a native capture (no run, no object), F runs of another
    object, an F run of format 3's stages, and a probe run or native fold given as a plain control (C7)."""
    (folder := ctx.tmp_path / "one").mkdir()
    diag, f, plain = _controls(folder)
    with pytest.raises(fr.Refused, match="^the DIAG read is not a format-4 run's"):
        fr.compare_control(f, diag)
    native = fr.Run("native", {"capture": POSITIVE}, _native("control_positive"), output=_raw(POSITIVE))
    with pytest.raises(fr.Refused, match="^the DIAG read is not a format-4 run's"):
        fr.compare_control(native, f)
    for other in (native, f, plain):
        with pytest.raises(fr.Refused, match=f"^a {other.role} run is not a plain F control"):
            fr.compare_control(diag, f, plain, [other])
    (folder := ctx.tmp_path / "other").mkdir()
    _other_diag, other_f, other_plain = _controls(folder, verdict="no verdict: time")
    with pytest.raises(fr.Refused, match="^F's probe run is of "):
        fr.compare_control(diag, other_f)
    with pytest.raises(fr.Refused, match="^F's plain run is of "):
        fr.compare_control(diag, None, other_plain)
    s4 = (schedule_captures() / "rows-request25" / "S4-Conv.stderr").read_text(encoding="utf-8")
    three = pr.read_probe(s4, "", record_bytes(diag.read["object"], commit=F_COMMIT, time_cap=False, exit_status=0,
                                               wall=1.0))
    with pytest.raises(fr.Refused, match="^F's run's declaration .* has the stages"):
        fr.compare_control(diag, fr.Run("probe", {}, three, output=s4))


def _v_index(ctx):
    """The index is the denominator: each run listed with its files' sha256, a missing run kept with its cause, and
    nothing read that it does not list; an index of another form, a file of another sha256, a run listed twice or a
    record of another run is refused. A format-1 index holds no node source."""
    name, row = _object("accepted")
    record = record_bytes(name, commit=DIAG, time_cap=False, exit_status=0, wall=1.0)
    good = _run_entry(ctx.tmp_path, "good", record, _raw(POSITIVE))
    _run_entry(ctx.tmp_path, "unlisted", record_bytes(name, commit=DIAG, sample=2, time_cap=False, exit_status=0,
                                                      wall=1.0), _raw(POSITIVE))
    broken = _run_entry(ctx.tmp_path, "broken", record_bytes(name, commit=DIAG, sample=3, time_cap=False, exit_status=0,
                                                             wall=1.0), _raw(POSITIVE).encode("utf-8") + b"\xff\n")
    missing = {"run_id": f"{good['run_id']}-sample4", "sample": 4, "missing": "its Job was lost"}
    index = fr.read_index(path := _write_index(ctx.tmp_path, [good, broken, missing, _f_entry(row)]))
    assert (index.sha256, index.format, index.node_facts) == (_sha(path.read_bytes()), 1, {})
    runs = index.runs
    assert [(run.role, run.identity.get("run_id"), run.cause) for run in runs] == [
        ("probe", good["run_id"], None), ("probe", broken["run_id"], "refused: output.txt is not UTF-8"),
        ("probe", missing["run_id"], "missing: its Job was lost"), ("f_plain", None, None)]
    assert runs[0].record == check_run.read_record(record) and runs[3].record is None
    assert [entry["identity"].get("sample") for entry in fr.summary(runs)["runs"]] == [1, 3, 4, None]
    refusals = {
        "another sha256": ([{**good, "files": {**good["files"], "output.txt": "0" * 64}}], "output.txt: sha256 "),
        "listed twice": ([good, good], "the index lists this run twice"),
        "a record of another run": ([{**good, "run_id": f"{good['run_id']}-sample2", "sample": 2}],
                                    "its record is of run "),
        "a run of other keys": ([{"dir": "good"}], "keys ['dir'] are not a run's"),
        "a missing run that says nothing": ([{**missing, "missing": " "}], "missing does not say why"),
    }
    for case, (entries, reason) in refusals.items():
        with pytest.raises(fr.Refused, match=re.escape(reason)):
            fr.read_index(_write_index(ctx.tmp_path, entries, f"{case}.json"))
    for doc in ({"format": 2, "f_rows": None, "runs": []}, {"format": 1, "runs": []},
                {"format": 1, "f_rows": None, "node_facts": [], "runs": []}, {"format": 3, "f_rows": None, "runs": []}):
        (path := ctx.tmp_path / "form.json").write_text(json.dumps(doc), encoding="utf-8")
        with pytest.raises(fr.Refused, match="not an index"):
            fr.read_index(path)


def _v_command(ctx):
    """The command writes summary.json and comparison.json into a new directory, naming both indexes and their
    sha256; it refuses an existing directory and a refused index (exit 2, the reason on standard error)."""
    name, row = _object("accepted")
    diag = _run_entry(ctx.tmp_path, "diag", record_bytes(name, commit=DIAG, time_cap=False, exit_status=0,
                                                         wall=row["wall_seconds"]),
                      _raw(POSITIVE) + (_f_dir(row) / "output.txt").read_text(encoding="utf-8"))
    f = _run_entry(ctx.tmp_path, "f", record_bytes(name, commit=F_COMMIT, time_cap=False, exit_status=0,
                                                   wall=row["wall_seconds"]),
                   _format2(_raw(POSITIVE)) + (_f_dir(row) / "output.txt").read_text(encoding="utf-8"))
    lost = {"run_id": f"{diag['run_id']}-sample2", "sample": 2, "missing": "its Job was lost"}
    inputs = _write_index(ctx.tmp_path, [diag, lost], "input.json")
    baseline = _write_index(ctx.tmp_path, [f, _f_entry(row), {"f_run": "f-run-lost", "missing": "not copied"}],
                            "baseline.json")
    out = ctx.tmp_path / "evidence"
    argv = ["--input", str(inputs), "--baseline", str(baseline), "--out", str(out)]
    assert fr.main(argv) == 0
    summary = json.loads((out / "summary.json").read_text(encoding="utf-8"))
    comparison = json.loads((out / "comparison.json").read_text(encoding="utf-8"))
    for doc in (summary, comparison):
        assert (doc["input_index"]["sha256"], doc["baseline_index"]["sha256"]) == (
            _sha(inputs.read_bytes()), _sha(baseline.read_bytes()))
    assert [entry["finding"]["kind"] for entry in summary["runs"]] == ["positive", "unknown"]
    first, second = comparison["comparisons"]
    assert (first["V2"]["status"], first["V4"]["status"], first["V4"]["failed"]) == ("valid control", "unknown", [])
    assert second == {"diag": {"role": "probe", "run_id": lost["run_id"], "sample": 2},
                      "coverage": "missing: its Job was lost"}
    assert comparison["baseline_unread"] == [{"identity": {"role": "f_plain", "f_run": "f-run-lost"},
                                              "cause": "missing: not copied"}]
    assert [(entry["object"], entry["status"]) for entry in comparison["v4_objects"]] == [(name, "missing")]
    ctx.capsys.readouterr()
    assert fr.main(argv) == 2
    assert ctx.capsys.readouterr().err == f"preforce_read.py: {out} exists: give a new directory\n"
    assert fr.main(["--input", str(ctx.tmp_path / "absent.json"), "--baseline", str(baseline),
                    "--out", str(ctx.tmp_path / "other")]) == 2
    assert ctx.capsys.readouterr().err.startswith("preforce_read.py: ") and not (ctx.tmp_path / "other").exists()


# --- V4: the same-day calibration (plan v35, C1 to C15) ---------------------------------------------------------------

CALIBRATION = "v4-calibration/"
NODE_FIXTURES = Path(__file__).resolve().parent / "fixtures" / "nodes"
#: The node sources of the real runs: the snapshot taken while F's control Job waited, and the hand TSV of the day
#: before, which alone names the DIAG runs' node (older evidence).
SNAPSHOT, HAND_TSV = NODE_FIXTURES / "20261207T130723Z.jsonl", NODE_FIXTURES / "node-types-20261206T0339Z.tsv"
NODES = (SNAPSHOT, HAND_TSV)


@functools.cache
def _calibration() -> dict:
    """The store's real calibration runs by object: ``{object: {"f-control": pod dir, "diag-fa22a71c": pod dir}}``."""
    found: dict = {}
    for kind in ("f-control", "diag-fa22a71c"):
        for pod in sorted((_store() / CALIBRATION / kind).glob("*/*/")):
            found.setdefault(json.loads((pod / "record.json").read_bytes())["object"], {})[kind] = pod
    return found


def _objects() -> list[str]:
    return sorted(_calibration())


def _real(obj: str, kind: str) -> dict:
    """The real record of the ``kind`` run of ``obj``."""
    return json.loads((_calibration()[obj][kind] / "record.json").read_bytes())


def _set(**fields):
    def change(doc):
        doc.update(fields)
    return change


def _sample(number: int):
    """A change to another sample of the same run: its sample index and its run id's suffix."""
    def change(doc):
        doc.update(sample=number, run_id=re.sub(r"-sample[0-9]+$", "", doc["run_id"]) + f"-sample{number}")
    return change


def _rerun(**fields):
    """A change of a control's profile or caps together with its run id, which names them."""
    def change(doc):
        doc.update(fields)
        doc["run_id"] = check_run.run_id(doc["build_commit"], doc["object"], doc["kind"], None, doc["profile"],
                                         doc["caps"]["time_seconds"], sample=doc["sample"])
    return change


def _arm(folder: Path, kind: str, obj: str, change=None, *, output: str | None = None, record: bytes | None = None,
         label: str | None = None) -> dict:
    """A run directory below ``folder`` copied from the store's real ``kind`` run of ``obj``, its record changed by
    ``change`` (or its bytes replaced by ``record``) and its output by ``output``, and its index entry: an
    ``f_control_run`` entry for F's control, a probe run entry for DIAG."""
    source = _calibration()[obj][kind]
    raw = (source / "record.json").read_bytes()
    doc = json.loads(raw)
    if change is not None:
        change(doc)
        raw = podreport.dumps(doc)
    raw = raw if record is None else record
    data = (source / "output.txt").read_bytes() if output is None else output.encode("utf-8")
    pod = folder / (label or kind) / doc["pod"]
    pod.mkdir(parents=True)
    (pod / "record.json").write_bytes(raw)
    (pod / "output.txt").write_bytes(data)
    key = "f_control_run" if kind == "f-control" else "run_id"
    return {key: doc["run_id"], "sample": doc["sample"], "dir": str(pod.relative_to(folder)),
            "files": {"record.json": _sha(raw), "output.txt": _sha(data)}}


def _snapshot(folder: Path, name: str, types: dict, body: bytes | None = None) -> Path:
    """A node source named ``name`` in ``node_types``' snapshot form that gives each node of ``types`` its type (or
    the bytes ``body``)."""
    lines = [{"format": 1, "time": "2026-12-07T12:00:00Z", "context": "gke_test", "namespace": "grade",
              "job": "bet2428-bench-check-000000000000", "pod": f"bet2428-bench-check-000000000000-{number}",
              "phase": "Running", "node": node, "instance_type": kind, "error": None}
             for number, (node, kind) in enumerate(types.items())]
    path = folder / "nodes" / name
    path.parent.mkdir(exist_ok=True)
    path.write_bytes(nt.snapshot_bytes(lines) if body is None else body)
    return path


def _indexes(ctx, label: str, *, obj=0, diag=None, diag_output: str | None = None, controls=(None,), nodes=NODES,
             plain: bool = True, extra=(), control_object=None):
    """The two format-2 indexes of one V4 case, read: the input names the real DIAG run of object ``obj`` (an index
    of :func:`_objects`), changed by ``diag``; the baseline names F's historical row and output, one same-day F
    control per entry of ``controls`` (each a change of the real control of ``control_object``, by default ``obj``'s
    own) and ``extra`` entries. ``nodes``: the node sources of both (or a function of the case's folder)."""
    folder = ctx.tmp_path / label
    folder.mkdir()
    name = _objects()[obj]
    nodes = nodes(folder) if callable(nodes) else nodes
    entries = [_arm(folder, "f-control", control_object or name, change, label=f"f-control-{number}")
               for number, change in enumerate(controls)]
    inputs = fr.read_index(_write_index(folder, [_arm(folder, "diag-fa22a71c", name, diag, output=diag_output)],
                                        "input.json", nodes=nodes))
    baseline = fr.read_index(_write_index(folder, [*([_f_entry(_rows()[name])] if plain else []), *entries, *extra],
                                          "baseline.json", nodes=nodes))
    return inputs, baseline


def _calibrate(ctx, label: str, **kwargs) -> dict:
    """The V4 result of one case (:func:`_indexes`): ``comparisons``' one entry for the DIAG run."""
    (entry,) = fr.comparisons(*_indexes(ctx, label, **kwargs))
    return entry["V4"]


def _facts_of(control: dict) -> list[str]:
    """The facts a control comparison was rejected on: the part of each reason before its colon."""
    return [reason.split(":")[0] for reason in control["rejected"]]


def _c1(ctx):
    """C1: an eligible same-day control of wall C = 100.000 s. The DIAG walls 90.000, 100.000 and 110.000 s pass, at
    both boundaries, compared as the decimals recorded in seconds; 89.999 s (C3) and 110.001 s (C2) are outside. Only
    the control's wall enters the predicate."""
    expected = {90.0: "pass", 100.0: "pass", 110.0: "pass", 89.999: "unknown", 110.001: "fail"}
    for number, (wall, status) in enumerate(expected.items()):
        v4 = _calibrate(ctx, f"c1-{number}", diag=_set(wall_seconds=wall), controls=(_set(wall_seconds=100.0),))
        (control,) = v4["timing"]["controls"]
        assert (control["eligible"], control["rejected"], control["status"], v4["timing"]["status"]) == (
            True, [], status, status), wall
        assert (control["facts"]["wall_seconds"], v4["diag"]["wall_seconds"], control["bounds"]) == (
            100.0, wall, {"low": "90.00", "high": "110.00"})
        assert (v4["status"], v4["failed"]) == (status, ["wall_seconds"] if status == "fail" else [])
        assert v4["historical"]["f_wall_seconds"] == _rows()[_objects()[0]]["wall_seconds"]


def _c2(ctx):
    """C2: an eligible control and a DIAG wall above 1.1C: V4 fails the wall check and holds for diagnosis; the result
    gives both walls and names no cause."""
    wall = _real(_objects()[0], "f-control")["wall_seconds"]
    v4 = _calibrate(ctx, "c2", diag=_set(wall_seconds=round(wall * 1.2, 3)))
    (control,) = v4["timing"]["controls"]
    assert (v4["status"], v4["failed"], v4["timing"]["status"], control["eligible"], control["status"]) == (
        "fail", ["wall_seconds"], "fail", True, "fail")
    assert (control["facts"]["wall_seconds"], v4["diag"]["wall_seconds"]) == (wall, round(wall * 1.2, 3))


def _c3(ctx):
    """C3: a DIAG wall below 0.9C: an unmatched calibration, V4 unknown and held, never an optimization success."""
    wall = _real(_objects()[0], "f-control")["wall_seconds"]
    v4 = _calibrate(ctx, "c3", diag=_set(wall_seconds=round(wall * 0.8, 3)))
    (control,) = v4["timing"]["controls"]
    assert (v4["status"], v4["failed"], v4["timing"]["status"], control["eligible"], control["status"]) == (
        "unknown", [], "unknown", True, "unknown")


def _c4(ctx):
    """C4: only BET-1402's historical row and output, no same-day control: the output and verdict results stand, the
    wall is unknown and held, and the historical wall, within 10% here, is reported but never used. A format-1
    baseline cannot name a control at all."""
    obj = next(n for n, o in enumerate(_objects())
               if abs(_real(o, "diag-fa22a71c")["wall_seconds"] - _rows()[o]["wall_seconds"]) * 10
               <= _rows()[o]["wall_seconds"])
    v4 = _calibrate(ctx, "c4", obj=obj, controls=())
    assert v4["historical"]["within_10_percent"] is True
    assert (v4["output"]["identical"], v4["verdict"]["diag"], v4["failed"]) == (True, "accepted", [])
    assert (v4["status"], v4["timing"]["status"], v4["timing"]["controls"]) == ("unknown", "unknown", [])
    (folder := ctx.tmp_path / "format-1").mkdir()
    control = _arm(folder, "f-control", _objects()[obj])
    with pytest.raises(fr.Refused, match=re.escape("keys ['dir', 'f_control_run', 'files', 'sample'] are not")):
        fr.read_index(_write_index(folder, [control], "baseline.json"))


def _c5(ctx):
    """C5: a missing, unknown or different date (a run across UTC midnight included), instance type, CPU model or CPU
    count: unmatched, the wall unknown and held, the rejection naming that fact alone."""
    obj = _objects()[0]
    control_node = _real(obj, "f-control")["node"]
    other = {"controls": (_set(started_at="2026-12-08T13:08:55Z", ended_at="2026-12-08T13:10:11Z"),)}
    cases = {
        "another date": (other, "date"),
        "an unreadable date": ({"controls": (_set(started_at="in the morning"),)}, "date"),
        "across UTC midnight": ({"controls": (_set(started_at="2026-12-07T23:59:50Z",
                                                   ended_at="2026-12-08T00:00:20Z"),)}, "date"),
        "the DIAG run's node in no source": ({"nodes": (SNAPSHOT,)}, "instance type"),
        "the control's node in no source": ({"nodes": (HAND_TSV,)}, "instance type"),
        "another instance type": ({"nodes": lambda folder: (
            _snapshot(folder, "20261207T120000Z.jsonl", {control_node: "n2-highmem-96"}), HAND_TSV)}, "instance type"),
        "conflicting instance types": ({"nodes": lambda folder: (
            *NODES, _snapshot(folder, "20261207T120000Z.jsonl", {control_node: "e2-standard-32"}))}, "instance type"),
        "another CPU model": ({"controls": (lambda doc: doc["node_cpu"].update(model="AMD EPYC 7B13"),)}, "cpu model"),
        "an unknown CPU model": ({"controls": (lambda doc: doc["node_cpu"].update(
            model=None, errors={"model": "no model name line"}),)}, "cpu model"),
        "another CPU count": ({"controls": (lambda doc: doc["node_cpu"].update(cpus=96),)}, "cpus"),
    }
    for number, (case, (kwargs, fact)) in enumerate(cases.items()):
        v4 = _calibrate(ctx, f"c5-{number}", **kwargs)
        (control,) = v4["timing"]["controls"]
        assert (control["eligible"], _facts_of(control), control["status"]) == (False, [fact], None), case
        assert (v4["status"], v4["timing"]["status"], v4["failed"]) == ("unknown", "unknown", []), case


def _c6(ctx):
    """C6: another object, check file, input digest, driver hash, argument, profile or cap: unmatched, the wall unknown
    and held, the rejection naming each differing input."""
    cases = {
        "another check file": ({"controls": (_set(check_file_sha256="0" * 64),)}, ["check_file_sha256"]),
        "another image": ({"controls": (_set(image_digest="sha256:" + "0" * 64),)}, ["image_digest"]),
        "another tree": ({"controls": (_set(tree_sha256="0" * 64),)}, ["tree_sha256"]),
        "another objects.json": ({"controls": (_set(objects_sha256="0" * 64),)}, ["objects_sha256"]),
        "another driver hash": ({"controls": (lambda doc: doc["driver"].update({"check_run.py": "0" * 64}),)},
                                ["driver"]),
        "another argument": ({"controls": (lambda doc: doc["argv"].append("-w"),)}, ["argv"]),
        "another profile": ({"controls": (_rerun(profile="perf"),)}, ["profile"]),
        "another cap": ({"controls": (_rerun(caps={"memory_bytes": 126976000000, "time_seconds": 19779}),)}, ["caps"]),
    }
    for number, (case, (kwargs, facts)) in enumerate(cases.items()):
        v4 = _calibrate(ctx, f"c6-{number}", **kwargs)
        (control,) = v4["timing"]["controls"]
        assert (control["eligible"], _facts_of(control), v4["status"]) == (False, facts, "unknown"), case
    v4 = _calibrate(ctx, "c6-object", control_object=_objects()[1])
    (control,) = v4["timing"]["controls"]
    assert (control["eligible"], _facts_of(control)[0], v4["status"]) == (False, "object", "unknown")


def _c7(ctx):
    """C7: a control of another build than F's, with probe true, a native fold, a contradictory run id or sample, a
    malformed index or snapshot, an unreadable source file, a bad hash or a repeated identity: the index, or the
    comparison, is refused with its cause, never a pass."""
    obj = _objects()[0]
    native = _raw("P5.stderr")
    control_node = _real(obj, "f-control")["node"]

    def control_index(label, change=None, *, edit=None, nodes=NODES, **arm):
        (folder := ctx.tmp_path / label).mkdir()
        nodes = nodes(folder) if callable(nodes) else nodes
        entry = _arm(folder, "f-control", obj, change, **arm)
        return _write_index(folder, edit(folder, entry) if edit else [entry], "baseline.json", nodes=nodes)

    def doc_edit(path, change):
        doc = json.loads(path.read_text(encoding="utf-8"))
        change(doc)
        path.write_text(json.dumps(doc), encoding="utf-8")
        return path

    def unlink_output(folder, entry):
        (folder / entry["dir"] / "output.txt").unlink()
        return [entry]

    cases = {
        "another build": (lambda: control_index("a", _set(build_commit="4" * 40)), "is not F's build"),
        "another build tarball": (lambda: control_index("b", _set(build_sha256="0" * 64)), "is not F's build"),
        "probe true": (lambda: control_index("c", _set(probe=True)), "probe is true"),
        "a native fold's probe lines": (lambda: control_index("d", output=native), "probe lines in a plain control"),
        "a native capture's files": (lambda: control_index("e", edit=lambda folder, entry: [
            {**entry, "files": {"P5.stderr": entry["files"]["output.txt"]}}]), "files are"),
        "a contradictory run id": (lambda: control_index("f", edit=lambda folder, entry: [
            {**entry, "f_control_run": entry["f_control_run"].replace("-sample2", "-sample3"), "sample": 3}]),
                                   "its record is of run"),
        "a contradictory sample": (lambda: control_index("g", edit=lambda folder, entry: [{**entry, "sample": 3}]),
                                   "sample 3 disagrees with run id"),
        "a record that names another object than its run id": (
            lambda: control_index("h", _set(object="Diag_object")), "contradicts its run id"),
        "a record that is no JSON object": (lambda: control_index("i", record=b"[]\n"),
                                            "record.json is not a JSON object"),
        "a record of another format": (lambda: control_index("j", _set(format=9)),
                                       "record.json is not a record of check_run's form"),
        "a record with another key": (lambda: control_index("k", _set(extra=1)), "record.json's keys are not"),
        "a missing wall key": (lambda: control_index("l", lambda doc: doc.pop("wall_seconds")),
                               "record.json's keys are not"),
        "an index with another key": (lambda: doc_edit(control_index("m"), lambda doc: doc.update(extra=1)),
                                      "not an index"),
        "node_facts that are no list": (lambda: doc_edit(control_index("n"), lambda doc: doc.update(node_facts={})),
                                        "node_facts is not a list"),
        "a node source of other keys": (lambda: doc_edit(control_index("o"), lambda doc: doc["node_facts"][0].update(
            when="now")), "node_facts 1 is not {path, sha256}"),
        "a malformed snapshot": (lambda: control_index("p", nodes=lambda folder: (
            _snapshot(folder, "20261207T120002Z.jsonl", {}, b"not json\n"),)), "node_facts: "),
        "a source of another form": (lambda: control_index("q", nodes=lambda folder: (
            _snapshot(folder, "nodes.txt", {control_node: "n2-highmem-80"}),)), "node_facts: "),
        "an unreadable node source": (lambda: doc_edit(control_index("r"), lambda doc: doc["node_facts"][0].update(
            path=str(ctx.tmp_path / "absent.jsonl"))), "unreadable"),
        "a node source of another sha256": (lambda: doc_edit(control_index("s"), lambda doc: doc["node_facts"][0].update(
            sha256="0" * 64)), "sha256 "),
        "two node sources of one name and other bytes": (lambda: control_index("t", nodes=lambda folder: (
            SNAPSHOT, _snapshot(folder, SNAPSHOT.name, {control_node: "n2-highmem-80"}))), "two node sources named"),
        "an unreadable output": (lambda: control_index("u", edit=unlink_output), "unreadable"),
        "a record of another sha256": (lambda: control_index("v", edit=lambda folder, entry: [
            {**entry, "files": {**entry["files"], "record.json": "0" * 64}}]), "sha256 "),
        "a repeated identity": (lambda: control_index("w", edit=lambda folder, entry: [entry, entry]),
                                "the index lists this run twice"),
    }
    for case, (make, reason) in cases.items():
        path = make()
        with pytest.raises(fr.Refused, match=re.escape(reason)):
            fr.read_index(path)
    inputs, _baseline = _indexes(ctx, "c7-union", nodes=(SNAPSHOT,))
    other = _snapshot(ctx.tmp_path / "c7-union", SNAPSHOT.name, {control_node: "n2-highmem-80"})
    baseline = fr.read_index(_write_index(ctx.tmp_path / "c7-union", [], "other.json", nodes=(other,)))
    with pytest.raises(fr.Refused, match=re.escape(f"two node sources named {SNAPSHOT.name}")):
        fr.comparisons(inputs, baseline)


def _c8(ctx):
    """C8: a control that did not run or accept (an input refusal, a setup failure, an exit without an accepted
    verdict, the cap, an OOM kill), or one given as its missing form because it was skipped, lost, or has an unresolved
    conflict of finished pods: unusable, the wall unknown and held, its evidence kept in the result."""
    control = _real(_objects()[0], "f-control")
    absent = {"input_refused": "tree: sha256", "exit_status": None, "wall_seconds": None, "cpu_seconds": None}

    def missing(why):
        return {"controls": (), "extra": ({"f_control_run": control["run_id"], "sample": control["sample"],
                                           "missing": why},)}

    cases = {
        "an input refusal": ({"controls": (_set(**absent),)}, None),
        "a setup failure": ({"controls": (_set(**{**absent, "input_refused": None, "setup_failed": "rocq: not found"}),)},
                            None),
        "an exit without an accepted verdict": ({"controls": (_set(exit_status=1),)}, control["wall_seconds"]),
        "the cap": ({"controls": (_set(time_cap=True, exit_status=None),)}, control["wall_seconds"]),
        "an OOM kill": ({"controls": (_set(oom_killed=True, exit_status=None),)}, control["wall_seconds"]),
        "skipped": (missing("skipped: an earlier pod had finished it, nothing ran"), "absent"),
        "lost": (missing("lost: its pod was evicted"), "absent"),
        "conflicting finished pods": (missing("two finished pods of this run, not settled"), "absent"),
    }
    for number, (case, (kwargs, wall)) in enumerate(cases.items()):
        v4 = _calibrate(ctx, f"c8-{number}", **kwargs)
        (row,) = v4["timing"]["controls"]
        assert (row["eligible"], _facts_of(row), row["status"]) == (False, ["unusable"], None), case
        assert (v4["status"], v4["timing"]["status"], v4["failed"]) == ("unknown", "unknown", []), case
        assert (row["control"]["f_control_run"], row["control"]["sample"]) == (control["run_id"], control["sample"])
        assert (row["facts"] is None) if wall == "absent" else (row["facts"]["wall_seconds"] == wall), case


def _c9(ctx):
    """C9: a control wall that is null, a bool, empty text, negative or not finite leaves the wall unknown with the
    read's cause, never divided by; zero, of either arm, is unknown before any division; an invalid DIAG wall leaves
    the DIAG run unread with its cause. (A wall key that is absent is refused with the record: C7.)"""
    for number, value in enumerate((None, True, "", -1.0, math.nan, math.inf)):
        v4 = _calibrate(ctx, f"c9-{number}", controls=(_set(wall_seconds=value),))
        (row,) = v4["timing"]["controls"]
        assert (row["eligible"], _facts_of(row), v4["status"]) == (False, ["unusable"], "unknown"), value
        assert "wall_seconds" in row["rejected"][0], value
    v4 = _calibrate(ctx, "c9-zero-control", controls=(_set(wall_seconds=0),))
    (row,) = v4["timing"]["controls"]
    assert (row["eligible"], _facts_of(row), row["status"], v4["status"]) == (False, ["wall"], None, "unknown")
    v4 = _calibrate(ctx, "c9-zero-diag", diag=_set(wall_seconds=0.0))
    (row,) = v4["timing"]["controls"]
    assert (row["eligible"], _facts_of(row), v4["status"]) == (False, ["diag"], "unknown")
    (entry,) = fr.comparisons(*_indexes(ctx, "c9-diag", diag=_set(wall_seconds=-1.0)))
    assert entry["coverage"].startswith("refused: no record: ")


def _c10(ctx):
    """C10: the historical F wall differs from the DIAG wall by more than 10%, yet the same-day pair is within the
    tolerance: V4 passes, and both the historical and the calibration values stay in the result."""
    obj = next(n for n, o in enumerate(_objects())
               if abs(_real(o, "diag-fa22a71c")["wall_seconds"] - _rows()[o]["wall_seconds"]) * 10
               > _rows()[o]["wall_seconds"])
    name = _objects()[obj]
    v4 = _calibrate(ctx, "c10", obj=obj)
    (control,) = v4["timing"]["controls"]
    assert (v4["status"], v4["failed"], control["status"]) == ("pass", [], "pass")
    assert v4["historical"] == {"f_run": _rows()[name]["run_id"], "f_wall_seconds": _rows()[name]["wall_seconds"],
                                "diag_wall_seconds": _real(name, "diag-fa22a71c")["wall_seconds"],
                                "within_10_percent": False, "note": v4["historical"]["note"]}
    assert control["facts"]["wall_seconds"] == _real(name, "f-control")["wall_seconds"]


def _c11(ctx):
    """C11: an output other than F's or another DIAG verdict fails V4, with a passing control or with none."""
    source = (_calibration()[_objects()[0]]["diag-fa22a71c"] / "output.txt").read_text(encoding="utf-8")
    cases = (("one Rocq line more", {"diag_output": source + "Warning: one line more\n"}, ["output"]),
             ("another verdict", {"diag": _set(exit_status=1)}, ["verdict"]))
    for number, (case, kwargs, failed) in enumerate(cases):
        for controls in ((None,), ()):
            v4 = _calibrate(ctx, f"c11-{number}-{len(controls)}", controls=controls, **kwargs)
            assert (v4["status"], v4["failed"]) == ("fail", failed), (case, controls)


def _c12(ctx):
    """C12: several eligible controls: every comparison is reported and all must pass; no control is chosen for being
    first, best or closest."""
    wall = _real(_objects()[0], "diag-fa22a71c")["wall_seconds"]
    both = _calibrate(ctx, "c12-pass", controls=(None, _sample(3)))
    assert both["status"] == "pass"
    assert [(c["facts"]["sample"], c["eligible"], c["status"]) for c in both["timing"]["controls"]] == [
        (2, True, "pass"), (3, True, "pass")]
    slow = _both(_sample(3), _set(wall_seconds=round(wall / 1.2, 3)))
    fast = _both(_sample(3), _set(wall_seconds=round(wall / 0.8, 3)))
    for number, (controls, status) in enumerate((((None, slow), "fail"), ((slow, None), "fail"),
                                                 ((None, fast), "unknown"), ((fast, None), "unknown"))):
        v4 = _calibrate(ctx, f"c12-{number}", controls=controls)
        assert v4["status"] == status and len(v4["timing"]["controls"]) == 2, number
        assert sorted(c["status"] for c in v4["timing"]["controls"]) == sorted(["pass", status]), number


def _preflight(ctx, label: str, *, drop_control=None, missing_diag=None, slow=None) -> tuple[dict, dict]:
    """The command over the three named fast objects: each object's DIAG run (or its missing form), F's historical row
    and its same-day control (but ``drop_control``'s); ``slow``'s DIAG wall at 1.2 times its control's. The
    per-object V4 statuses of comparison.json, and the document."""
    (folder := ctx.tmp_path / label).mkdir()
    diags, baseline = [], []
    for number, obj in enumerate(_objects()):
        if obj == missing_diag:
            doc = _real(obj, "diag-fa22a71c")
            diags.append({"run_id": doc["run_id"], "sample": doc["sample"], "missing": "its Job was lost"})
        else:
            change = _set(wall_seconds=round(_real(obj, "f-control")["wall_seconds"] * 1.2, 3)) if obj == slow else None
            diags.append(_arm(folder, "diag-fa22a71c", obj, change, label=f"diag-{number}"))
        baseline.append(_f_entry(_rows()[obj]))
        if obj != drop_control:
            baseline.append(_arm(folder, "f-control", obj, label=f"f-control-{number}"))
    inputs = _write_index(folder, diags, "input.json", nodes=NODES)
    base = _write_index(folder, baseline, "baseline.json", nodes=NODES)
    assert fr.main(["--input", str(inputs), "--baseline", str(base), "--out", str(folder / "evidence")]) == 0
    comparison = json.loads((folder / "evidence" / "comparison.json").read_text(encoding="utf-8"))
    return {entry["object"]: entry["status"] for entry in comparison["v4_objects"]}, comparison


def _c13(ctx):
    """C13: all three named fast objects with eligible passing V4 results: each object's status is pass, each names
    its control, the historical wall beside it, and the type evidence of each arm with its age (the DIAG node's type
    comes from the older hand TSV, named so)."""
    statuses, comparison = _preflight(ctx, "c13")
    assert list(statuses.items()) == [(obj, "pass") for obj in _objects()]
    for entry in comparison["comparisons"]:
        v4 = entry["V4"]
        (control,) = [c for c in v4["timing"]["controls"] if c["eligible"]]
        assert (control["status"], control["control"]["role"]) == ("pass", "f_control")
        assert [_facts_of(c)[0] for c in v4["timing"]["controls"] if not c["eligible"]] == ["object"] * 2
        assert [(e["kind"], e["relation"]) for e in v4["diag"]["instance_type"]["evidence"]] == [
            ("hand TSV", "before the run")]
        assert v4["diag"]["instance_type"]["type"] == control["facts"]["instance_type"]["type"] == "n2-highmem-80"
        assert "f_wall_seconds" in v4["historical"]


def _c14(ctx):
    """C14: an object without a control (unknown), without its DIAG run (missing) or with a failed timing: its status
    is not pass, the others keep theirs, and all three named objects stay listed, two passes with one unknown
    included."""
    objs = _objects()
    for number, (kwargs, expected) in enumerate((
            ({"drop_control": objs[2]}, ["pass", "pass", "unknown"]),
            ({"missing_diag": objs[1]}, ["pass", "missing", "pass"]),
            ({"slow": objs[0]}, ["fail", "pass", "pass"]))):
        statuses, _comparison = _preflight(ctx, f"c14-{number}", **kwargs)
        assert list(statuses.items()) == list(zip(objs, expected)), kwargs


def _c15(ctx):
    """C15: both arms on one known instance type other than n2-highmem-80, every other fact matching: eligible, the
    type named, the tolerance unchanged."""
    obj = _objects()[0]
    both = {_real(obj, "diag-fa22a71c")["node"]: "c3-highmem-88", _real(obj, "f-control")["node"]: "c3-highmem-88"}
    wall = _real(obj, "f-control")["wall_seconds"]
    for number, (diag, status) in enumerate(((None, "pass"), (_set(wall_seconds=round(wall * 1.2, 3)), "fail"))):
        v4 = _calibrate(ctx, f"c15-{number}", diag=diag,
                        nodes=lambda folder: (_snapshot(folder, "20261207T120000Z.jsonl", both),))
        (control,) = v4["timing"]["controls"]
        assert (control["eligible"], control["status"], v4["status"]) == (True, status, status)
        assert control["facts"]["instance_type"]["type"] == v4["diag"]["instance_type"]["type"] == "c3-highmem-88"


CONTROL_ROWS = {
    "V1: the same declarations complete in both runs": _v1,
    "V2: any logical counter differs": _v2,
    "V3: complete in one run only, open, or absent": _v3,
    "V4: output and verdict against the historical plain run": _v4,
    "V4: wall, CPU and memory kept as overhead": _v_overhead,
    "refused comparisons": _v_refusals,
    "the run index": _v_index,
    "the command": _v_command,
    "C1: the tolerance boundaries, against the same-day control": _c1,
    "C2: a DIAG wall above 1.1C fails": _c2,
    "C3: a DIAG wall below 0.9C is unknown": _c3,
    "C4: only the historical row: the wall unknown": _c4,
    "C5: date, instance type or CPU facts that do not match": _c5,
    "C6: inputs that do not match": _c6,
    "C7: refused controls and indexes": _c7,
    "C8: a control that did not run or accept": _c8,
    "C9: an invalid or zero wall": _c9,
    "C10: the historical wall off, the same-day pair within": _c10,
    "C11: another output or verdict fails": _c11,
    "C12: several eligible controls": _c12,
    "C13: three named objects all pass": _c13,
    "C14: a named object missing, unknown or failed": _c14,
    "C15: one other known instance type in both arms": _c15,
}


@pytest.mark.parametrize("row", list(CONTROL_ROWS))
def test_preforce_control_rows(row, tmp_path, capsys):
    """plan v31 rows V1 to V4 and plan v35 rows C1 to C15 of ``preforce_read.compare_control`` and ``_v4``, and the
    command's run index. V1 to V3 read run directories made here (records of ``check_run.record_doc``, outputs of a
    real format-4 capture's probe lines and of the same lines as format 2 prints them). The C rows read the private
    store's real same-day F controls and fa22a71c DIAG runs (``v4-calibration/``), changed in copies, with BET-1402's
    historical row and output and the real node sources of ``bench/fixtures/nodes/``."""
    CONTROL_ROWS[row](SimpleNamespace(tmp_path=tmp_path, capsys=capsys))


# --- preforce_read: the summary (V5 to V10) ---------------------------------------------------------------------------


def _s_v5(ctx):
    """V5: a complete, valid census with no positive visit is zero for the narrow class in the observed scope only,
    never a general lost-sharing rejection; a positive census names its declarations."""
    blind, positive = _summary(("control_blind", _raw("control_blind.stderr")), ("control_positive", _raw(POSITIVE)))
    assert blind["finding"] == {"kind": "zero", "free_same_id": 0, "scope": fr.ZERO_SCOPE}
    assert fr.ZERO_SCOPE.startswith("zero only for the narrow class free_same_id in the observed scope")
    assert fr.ZERO_SCOPE.endswith("no general lost-sharing rejection follows")
    assert (positive["finding"]["kind"], positive["finding"]["complete"]) == ("positive", True)
    (named,) = positive["positives"]["declarations"]
    assert (named["name"], named["free_same_id"]) == (LAST, positive["finding"]["free_same_id"])


def _s_v6(ctx):
    """V6: positive visits in a printed (expensive or refused) conversion or the open one at the last gc line: their
    co-location and counts, with no saved ticks, time or speedup."""
    text = _raw("PROTO-gc.stderr")
    (entry,) = _summary(("PROTO-gc", text))
    (printed,) = entry["positives"]["conversions"]
    assert (printed["open"], printed["stage"], printed["result"], printed["conversion_index"]) == (
        False, "oracle", "refused", 1)
    assert printed["free_same_id"] > 0 and set(printed) == {
        "declaration", "pos", "line", "open", "conversion_index", "s", "stage", "result", "machine_answer",
        "machine_why", "steps", "free_same_id", "visits"}
    number = _number(text, "gc", conv_stage="oracle")
    (stopped,) = _summary(("PROTO-gc stopped at its gc line", _cut(text, number)))
    (running,) = stopped["positives"]["conversions"]
    assert (running["open"], running["line"], running["conv_stage"], running["cause"]) == (True, number, "oracle", None)
    assert running["free_same_id"] == printed["free_same_id"]
    assert not re.search(r"saved|speedup|ticks", json.dumps([entry, stopped]))


def _s_v7(ctx):
    """V7: an open declaration and conversion at the last gc line or the cap: counts through the last captured
    snapshot only, with its line and timing basis; a record-bound run stopped at the cap reads the same."""
    text = _raw("PROTO-gc.stderr")
    number = _number(text, "gc", conv_stage="oracle")
    cut = _cut(text, number)
    (d,) = pr.read_native_capture(cut)["declarations"]
    (entry,) = _summary(("PROTO-gc stopped at its gc line", cut))
    (opened,) = entry["open"]
    assert (opened["snapshot_line"], opened["timing_line"], opened["timing_basis"], opened["cause"]) == (
        number, number, "through last captured event", None)
    assert opened["counts"] == d["last_gc"]["preforce"]["declaration"]
    assert opened["conversion"]["counts"] == d["last_gc"]["preforce"]["conversion"]
    assert entry["finding"]["kind"] == "positive" and entry["finding"]["complete"] is False
    assert {"phases open at the end: checking", "declarations open at the end: 1"} <= set(entry["finding"]["causes"])
    name, _row = _object("accepted")
    capped = _run_entry(ctx.tmp_path, "capped", record_bytes(name, commit=DIAG, time_cap=True, wall=19780.0), cut)
    runs = fr.read_index(_write_index(ctx.tmp_path, [capped])).runs
    (run_entry,) = fr.summary(runs)["runs"]
    assert runs[0].read["declarations"][0]["censored"] is True
    assert run_entry["open"] == entry["open"] and run_entry["finding"] == entry["finding"]


def _s_v8(ctx):
    """V8: an absent, empty, unreadable or refused capture, an unknown format or key, a malformed count, an invalid
    total, a missing snapshot or a sequence gap: each is unknown with its cause, never a zero."""
    p5, blind = _raw("P5.stderr"), _raw("control_blind.stderr")

    def edited(text, number, change):
        lines = text.split("\n")
        _line(number, change)(lines)
        return "\n".join(lines)

    end = _number(p5, "decl-end")
    dropped = {_number(blind, "decl-start", name="Corelib.Init.Logic.eq"),
               _number(blind, "decl-end", name="Corelib.Init.Logic.eq")}
    gap = "\n".join(line for n, line in enumerate(blind.split("\n"), 1) if n not in dropped)
    entries = _summary(
        ("empty", ""), ("unknown format", edited(p5, 1, _put("format", value=5))),
        ("unknown key", edited(p5, end, _put("preforce", "scope", value=None))),
        ("negative count", edited(p5, end, _put(*_COUNTS, "faults", value=-1))),
        ("invalid total", edited(p5, end, _put(*_COUNTS, "visits", value=2))),
        ("missing snapshot", _cut(p5, _number(p5, "decl-start"))), ("sequence gap", gap),
        ("format 2", _format2(blind)))
    entries += fr.summary([fr.Run("probe", {"run_id": "lost"}, cause="missing: its Job was lost")])["runs"]
    causes = [entry["finding"]["causes"] for entry in entries]
    assert [entry["finding"]["kind"] for entry in entries] == ["unknown"] * 9
    assert causes[0] == ["refused: not a probe run"]
    assert causes[1] == ["refused: probe line 1 is not the probe line of format 2 or 3 or 4 at seq 0"]
    for refused in causes[2:5]:
        assert len(refused) == 1 and refused[0].startswith(f"refused: probe line {end} does not parse: preforce")
    assert "no census snapshot" in causes[5][-1] and "declarations open at the end: 1" in causes[5]
    assert causes[6] == ["sequence gap: 2 probe lines lost"] and entries[6]["observed"]["classes"]["free_same_id"] == 0
    assert causes[7:] == [["no census: a probe format without the pre-force census"], ["missing: its Job was lost"]]
    assert [entry["observed"] for entry in entries[:6] + entries[7:]] == [None] * 8


def _s_v9(ctx):
    """V9: the environment cap, invalid and unknown environments, abnormal cell pairs, faults and overflows are listed
    apart, as counted; nothing is extrapolated to missed visits."""
    p9, p8, p7, p2, fault, overflow = _summary(*((process, _raw(f"{process}.stderr")) for process in (
        "P9", "P8", "P7", "P2", "P12-fault", "P12-overflow")))
    expected = {process: {name: sum(1 for case in CLASS_ROWS[process][1].values() if name in case[2])
                          for name in fr.UNKNOWN_CLASSES} for process in ("P9", "P8", "P7")}
    assert [entry["unknown_coverage"] for entry in (p9, p8, p7)] == [expected["P9"], expected["P8"], expected["P7"]]
    assert p2["abnormal_cell_pairs"] == {f"{a}/{b}": 1 for a in pr.CELLS for b in pr.CELLS
                                         if {a, b} & set(fr.ABNORMAL_CELLS)}
    assert [(u["cause"], u["counts"]["faults"], u["counts"]["overflow"]) for u in fault["unknown"]] == [
        ("observer fault: 1 of its 1 visits", 1, False)]
    assert [(u["cause"], u["counts"]["overflow"]) for u in overflow["unknown"]] == [("counter overflow", True)]
    for entry in (p9, p8, p7, p2, fault, overflow):
        assert set(entry) == {"identity", "observed", "unknown", "unknown_coverage", "abnormal_cell_pairs",
                              "positives", "open", "finding"}


def _s_v10(ctx):
    """V10: runs, samples and conversions keep their own identities: two samples of one run are two entries, the
    summary has no total across runs, and conversions of one number in two declarations are two entries."""
    name, _row = _object("accepted")
    text = _raw(POSITIVE) + _raw("control_positive.stdout")
    samples = [_run_entry(ctx.tmp_path, f"sample{sample}", record_bytes(name, commit=DIAG, time_cap=False, exit_status=0,
                                                                        wall=5.0, sample=sample), text)
               for sample in (1, 2)]
    runs = fr.read_index(_write_index(ctx.tmp_path, samples)).runs
    result = fr.summary(runs)
    assert set(result) == {"runs"}
    assert [(entry["identity"]["run_id"], entry["identity"]["sample"]) for entry in result["runs"]] == [
        (entry["run_id"], entry["sample"]) for entry in samples]
    assert result["runs"][0]["finding"] == result["runs"][1]["finding"]
    read = _native("PROTO-scopes")
    (entry,) = _summary(("PROTO-scopes", _raw("PROTO-scopes.stderr")))
    expected = [(d["name"], c["preforce"]["conversion_index"], c["line"]) for d in read["declarations"]
                for c in d["conversions"] if c["preforce"]["conversion"]["classes"]["free_same_id"]]
    assert [(p["declaration"], p["conversion_index"], p["line"]) for p in entry["positives"]["conversions"]] == expected
    assert len({(name, index) for name, index, _line_number in expected}) == len(expected)


SUMMARY_ROWS = {
    "V5: zero only for the narrow class in the observed scope": _s_v5,
    "V6: positives in printed and open conversions": _s_v6,
    "V7: open declarations and conversions through the last snapshot": _s_v7,
    "V8: refused, missing and malformed inputs are unknown": _s_v8,
    "V9: unknown and invalid coverage listed apart": _s_v9,
    "V10: identities kept apart": _s_v10,
}


@pytest.mark.parametrize("row", list(SUMMARY_ROWS))
def test_preforce_summary_rows(row, tmp_path):
    """plan v31, rows V5 to V10 of ``preforce_read.summary``, over the real native captures (read by
    ``read_native_capture``, cut where a stopped run would end, or one line changed in memory) and over run
    directories made here with ``check_run.record_doc``'s records."""
    SUMMARY_ROWS[row](SimpleNamespace(tmp_path=tmp_path))


# --- consumers: row 17 and the diagnostic captures --------------------------------------------------------------------


def _counts(free: int = 0) -> dict:
    """A valid counter object of ``free`` free_same_id visits, each of two suspensions."""
    counts = {"visits": free, "cell_pairs": dict.fromkeys(pr.CELL_PAIRS, 0), "classes": dict.fromkeys(pr.CLASSES, 0),
              "faults": 0, "overflow": False}
    counts["cell_pairs"]["susp/susp"] = counts["classes"]["free_same_id"] = free
    return counts


class ProbeLines4(ProbeLines):
    """Format 4 in the exact form of the writer: :class:`ProbeLines`'s format-2 lines, with the header's census fields
    and each line's envelope, whose every scope that applies holds ``free`` free_same_id visits."""

    def __init__(self, free: int = 0):
        super().__init__()
        self.free = free

    def add(self, ev, fields, **kwargs):
        if ev == "probe":
            fields = {**fields, "format": 4, "preforce_schema": 1, "preforce_env_limit": 256,
                      "preforce_counter_max": 2 ** 62 - 1}
        elif ev in ("decl-end", "convert", "gc") or (ev, fields.get("edge")) == ("phase", "end"):
            opened = ev == "decl-end" or (ev != "phase" and fields["decl"] is not None)
            running = ev == "convert" or (ev == "gc" and fields["conv_stage"] is not None)
            fields = {**fields, "preforce": {
                "declaration": _counts(self.free) if opened else None, "conversion": _counts(self.free) if running else None,
                "outside": None if opened else _counts(), "conversion_index": 1 if running else None, "pending": False}}
        super().add(ev, fields, **kwargs)


STOPPED = "Diag.example.decl_stopped"


def _stopped_output(free: int, stuck=(OPERATION,)) -> str:
    """A format-4 run capped in a declaration whose last gc line holds its stuck constants and ``free`` visits."""
    w = ProbeLines4(free)
    w.probe()
    w.phase_start("checking", cpu=1.0)
    w.decl_start("Diag.example.done", 0, cpu=1.0)
    w.decl_end("Diag.example.done", 0, wall_s=2.0)
    w.decl_start(STOPPED, 1, cpu=3.0)
    w.gc("checking", STOPPED, 1, stuck=[{"name": name, "by": "reducer-prim-no-denotation", "n": 7} for name in stuck])
    return w.text()


def _r_counts(ctx):
    """Census counts change no row-17 decision: two capped format-4 runs that differ only in their counts give the
    same evidence but for the output's hash and the quoted line, and the same refusal without the operation."""
    form = sorted(FORMS)[0]
    record = record_bytes(form, time_cap=True)
    for stuck, reason in (((OPERATION,), None), (("Corelib.Init.Nat.add",), "stops for another cause")):
        decisions = []
        for free in (0, 5):
            read = pr.read_or_refusal(_stopped_output(free, stuck), "", record)
            assert read["declarations"][1]["preforce"]["declaration"]["classes"]["free_same_id"] == free
            result = _evidence(read=read)
            stop = None if result.evidence is None else {
                key: value for key, value in result.evidence["operation_stop"].items() if key not in ("sha256", "quoted")}
            decisions.append((result.reason, stop))
        assert decisions[0] == decisions[1] and decisions[0][0] == reason
    assert decisions[0][1] is None


def _r_native(ctx):
    """A format-4 native fold names no run, sample, directory or verdict: row 17 takes it for no evidence, even with
    the object added."""
    for process in ("control_positive", "PROTO-gc", "P5"):
        fold = _native(process)
        assert fold["format"] == 4 and not {"run_id", "sample", "run_dir", "ended"} & set(fold)
        assert _evidence(read=fold) == xr.Row17(None, "no evidence")
        assert _evidence(read={**fold, "object": sorted(FORMS)[0]}) == xr.Row17(None, "no evidence")


def _r_diagnostic(ctx):
    """A diagnostic capture stays one: ``read_probe`` refuses its record before any format-4 check, and a record-bound
    format-4 read is no diagnostic capture."""
    _code, doc, _output, _logged = _diagnostic_capture(ctx.tmp_path, "fuel", FakeHost(printed=FUEL_OUTPUT,
                                                                                       stack=16 << 20))
    text = _raw(POSITIVE)
    for output in (text, text.replace('"preforce_schema":1', '"preforce_schema":2', 1)):
        with pytest.raises(pr.Refused, match="^diagnostic capture$"):
            pr.read_probe(output, "", json.dumps(doc).encode())
    read = pr.read_probe(text + _raw("control_positive.stdout"), "", record_bytes(time_cap=False, exit_status=0,
                                                                                   wall=5.0))
    assert cd.is_diagnostic_capture(doc) and not cd.is_diagnostic_capture(read)


def _r_errors(ctx):
    """An actual Rocq error ends an open format-4 declaration with the verdict and that error's message, read from
    the Rocq lines alone (``capture_diagnostics.error_messages``), never from a probe line."""
    message = 'The term "x" has type "nat" while it is expected to have type "bool".'
    rocq = ['File "./bet1402_check.v", line 2, characters 0-10:', f"Error: {message}"]
    w = ProbeLines4(3)
    w.probe()
    w.phase_start("checking")
    w.decl_start("Diag.example.error", 0)
    w.gc("checking", "Diag.example.error", 0)
    read = pr.read_probe(w.text(rocq), "", record_bytes(time_cap=False, exit_status=1, wall=40.0))
    stopped = read["stopped_in"]
    assert cd.error_messages("\n".join(rocq)) == [message]
    assert (stopped["ended_by"], stopped["censored"]) == (f"{read['ended']['verdict']}: {message}", False)
    (d,) = read["declarations"]
    assert d["preforce"] is d["last_gc"]["preforce"]


RECORD_ROWS = {
    "census counts change no row-17 decision": _r_counts,
    "a format-4 native fold gives no evidence": _r_native,
    "diagnostic captures stay distinct": _r_diagnostic,
    "actual Rocq errors are kept": _r_errors,
}


@pytest.mark.parametrize("row", list(RECORD_ROWS))
def test_preforce_record_evidence(row, tmp_path):
    """plan v31, ``test_preforce_record_evidence``: ``x4_record.row17_evidence`` and its callers consume the
    normalized refusal and primitive evidence unchanged, and ``capture_diagnostics.is_diagnostic_capture`` and
    ``error_messages`` keep their meaning, for reads of format 4 (constructed in the writer's exact form, or the real
    native captures)."""
    RECORD_ROWS[row](SimpleNamespace(tmp_path=tmp_path))
