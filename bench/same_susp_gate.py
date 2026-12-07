#!/usr/bin/env python3
"""The step gate of a candidate same-suspension rule, from the probes alone, and the targets of its declaration A/B
(plan v38, G1 "a proved same-suspension rule", measurements 3 and 4):

```sh
python3 bench/same_susp_gate.py --index GATE_INDEX --out NEW_FILE
```

Machine steps are deterministic, so the gate compares each object's candidate probe run with F's profile-v2 probe run
of the same object (build 5b1a7a05) declaration by declaration, with no wall time, day or node in the decision. It
reads the runs through ``preforce_read``'s index reader and ``probe_read`` (format-2 reads), and the census classes
from the census record's pinned ``summary.json`` (``preforce_read.summary``'s document).

**Gate index.** A JSON object of exactly ``{"format": 1, "census": {"path", "sha256"}, "builds": {"f",
"candidate"}, "objects": [...]}``. ``builds`` gives each arm's expected build, exactly ``{"build_commit",
"build_sha256"}`` (a commit and a tarball sha256), one for all objects: F's is its probe build of profile v2. Each
object is exactly ``{"object", "f", "candidate"}``: the object's name, and F's and the candidate's probe run, each a run
directory entry of ``preforce_read``'s index, exactly ``{"run_id", "sample", "dir", "files"}``, ``files`` naming
``record.json``, ``output.txt`` and the samples with their sha256 (``preforce_read._probe_run`` reads it). A path is
the index file's folder's when relative. The index lists every object: nothing is found by a directory glob. Every
file is read by its sha256 before it is parsed. Refused (exit 1, the reason on standard error, nothing written): an
index of another form, an object listed twice, a run that is missing, that ``probe_read`` refuses (a record without
``probe`` true among its reasons) or that names another object, a run that is not of format 2 (a census run's format
4, or a read whose stages are not F's three), a record of another ``kind`` than ``object``, or whose
``build_commit`` or ``build_sha256`` is not its arm's build in the index (null included), a pair whose records'
``check_file_sha256``, ``tree_sha256`` or ``objects_sha256`` differ or are null, a file of another sha256 or that
does not read, a census summary that is not ``preforce_read``'s summary or holds not exactly one run of an object,
or whose run lists a declaration at a position where F's run has a declaration of another name (a summary of
another object's declarations).

**Census class** of a declaration (name, position, occurrence) that both runs completed, from the summary's one run
``R`` of the same object (its ``identity.object``):

1. ``unknown`` when its (name, position) occurs more than once in F's run, the candidate's run, ``R``'s positive
   declarations or ``R``'s declaration scopes without a valid snapshot: the summary names no occurrence.
2. ``unknown`` when ``R.positives`` is null: the census run has no census read (``R.finding.causes`` say why).
3. ``positive`` when ``R.positives.declarations`` lists it: its latest snapshot is valid and counts ``free_same_id``
   above 0 (``preforce_read._positives``). This holds also when the census run was still in it at its end.
4. ``unknown`` when ``R.unknown`` lists it as a declaration scope: its latest snapshot is missing, pending, faulted
   or overflowed (``preforce_read._run_summary``), with that cause.
5. Otherwise ``zero`` inside the census run's completed prefix, where ``_run_summary`` lists under 3 or 4 every
   declaration whose latest snapshot is not valid with a ``free_same_id`` count of 0, and ``unknown`` outside it. A
   complete census run (``R.finding.kind`` ``zero``, or ``positive`` with ``complete`` true) completed every
   declaration. Else the prefix is the positions below the position of ``R``'s one open declaration (``R.open``),
   provided every cause of ``R.finding.causes`` is accounted for: ``phases open at the end: ...``, ``declarations
   open at the end: 1``, or the cause of one of ``R.unknown``'s scopes as ``_run_summary`` writes it
   (``preforce_read._where``). A sequence gap, any other cause, or a number of open declarations other than one
   bounds no prefix: the declaration is ``unknown``. A declaration at or past the open declaration's position is
   ``unknown``: beyond the completed prefix.

Positions are ``decl-start``'s ``pos``, the number of older declarations, so the census run and F's run of one object
give one declaration one position; the refusal above checks each declaration the summary lists at a position that F's
run holds.

**Rules**, per object, over the declarations both runs completed, matched by name, position and occurrence
(``preforce_read._by_occurrence``, as V1 matches); a declaration complete in only one run, or in neither, is excluded
from every rule and listed with its state in each run.

- Zero-fire identity: on each ``zero`` declaration, the candidate's V1 counters (``preforce_read.LOGICAL`` of
  ``_logical``) equal F's. Each difference is a defect, with the field and both values.
- No step increase: on each common completed declaration (every class), the candidate's machine ``steps_sum`` and
  ``steps_max`` are at most F's, its ``CbnYes`` answers at least F's, and its ``refused`` and ``refused_fuel`` equal
  F's. A null ``steps_max`` is the maximum of no known step count, below every count. Each violation is a defect.
- Primary measure: over the common completed ``positive`` declarations, the sum of the candidate's ``steps_sum``
  divided by F's, an exact fraction, also printed as a decimal of 6 places (the decision never reads the decimal).
  Passed when the fraction is at most 9/10. No such declaration (0/0), or an F sum of 0, is not passed, with the
  reason. An ``unknown`` declaration is excluded from the measure and listed with its cause; it stays under the rule
  above. ``steps_unknown`` over the measured declarations is reported beside the sums, which do not hold those runs.
- Result of an object: ``defect`` when it has a defect, else ``passed`` or ``not passed``. The gate's result is
  ``defect`` when an object has one, else ``passed`` when an object passed, else ``not passed``.
- Reported per object, over the common completed declarations: the census classes, the decisions per stage, the
  machine's ``CbnWSteps`` failures and the seconds in the oracle stage (``stage_s.oracle``) of each run; each run's
  captured prefix (``preforce_read._prefix``: declarations completed, the last one, the open one) and its record's
  ``memory_peak_bytes``.

**Targets** (measurement 4), only when the gate's result is ``passed`` (no defect in any object). A declaration of a
passing object is eligible when both runs completed it, its reduction (F's ``steps_sum`` minus the candidate's) is
above 0, and F's ``wall_s`` of it is at most 6,000 s, compared as the decimal the probe printed. Order: larger
reduction first, then lower position, then name, then object name, then occurrence. Each passing object gives its
first eligible declaration (``largest reduction of its object``), in the index's order; while fewer than three are
chosen, the next eligible declarations of any passing object in that order are added (``next largest``). Fewer than
three eligible declarations in all is reported as a shortfall, never filled.

**Command.** ``--out`` must not exist; the command writes it create-only, one JSON document: the inputs with their
sha256 (the index, the census summary, the two builds, each run's identity and files), the gate's result, each
object's result, census bound, measure, defects, exclusions, eligible declarations and report, and the targets; and
prints one line per object, one for the gate, and the output's path. Exit 0 when the gate evaluated, whatever its
result; 1 for a refused input; 2 for a usage error, an output path that exists or cannot be written.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import math
import sys
from collections import Counter, defaultdict
from collections.abc import Mapping, Sequence
from decimal import Decimal
from fractions import Fraction
from pathlib import Path

BENCH = Path(__file__).resolve().parent
if __name__ == "__main__":  # run as a script: its siblings are in bench/
    sys.path.insert(1, str(BENCH))

import check_run  # noqa: E402
import podreport  # noqa: E402
import preforce_read as fr  # noqa: E402
import probe_read as pr  # noqa: E402

INDEX_KEYS = frozenset(("format", "census", "builds", "objects"))
OBJECT_KEYS = frozenset(("object", "f", "candidate"))
ARMS = ("f", "candidate")
BUILD_KEYS = frozenset(("build_commit", "build_sha256"))
#: The record fields that name a pair's inputs: both runs hold each, known (not null) and equal.
INPUTS = ("check_file_sha256", "tree_sha256", "objects_sha256")
#: The primary measure's pass bound, the A/B targets' F wall bound, and the number of A/B targets.
LIMIT = Fraction(9, 10)
WALL_LIMIT_S = Decimal(6000)
TARGETS = 3
KINDS = ("positive", "zero", "unknown")
PHASES_OPEN = "phases open at the end: "
REPEATED = "named more than once in a probe run or in the census summary, which names no occurrence"
BEST, NEXT = "largest reduction of its object", "next largest"


# --- the inputs -------------------------------------------------------------------------------------------------------


def _format2(read: Mapping, where: str) -> None:
    """A format-2 read: no census (format 4) and F's three stages (format 3 has four)."""
    if "preforce" in read:
        raise fr.Refused(f"{where}: a format-4 census run: the gate compares format-2 probe runs")
    fr._three_stages(read, where)


def _builds(builds: object, path: Path) -> dict:
    """The index's expected build of each arm, ``{arm: {build_commit, build_sha256}}``."""
    if not isinstance(builds, dict) or set(builds) != set(ARMS) or not all(
            isinstance(builds[arm], dict) and set(builds[arm]) == BUILD_KEYS
            and isinstance(builds[arm]["build_commit"], str) and pr._COMMIT.fullmatch(builds[arm]["build_commit"])
            and isinstance(builds[arm]["build_sha256"], str) and fr._SHA256.fullmatch(builds[arm]["build_sha256"])
            for arm in ARMS):
        raise fr.Refused(f"{path}: builds is not {{f, candidate}}, each {{build_commit, build_sha256}}")
    return builds


def _whole_object_run(record: Mapping, build: Mapping, arm: str, where: str) -> None:
    """A run's record (``check_run.read_record``'s) of a whole object, at the index's build of its arm."""
    if record["kind"] != check_run.OBJECT:
        raise fr.Refused(f"{where}: a run of kind {record['kind']!r}: the gate compares whole-object runs (kind "
                         f"{check_run.OBJECT})")
    if (record["build_commit"], record["build_sha256"]) != (build["build_commit"], build["build_sha256"]):
        raise fr.Refused(f"{where}: build {record['build_commit']!r} with tarball {record['build_sha256']!r} is not "
                         f"the index's {arm} build ({build['build_commit']}, {build['build_sha256']})")


def _same_inputs(f_record: Mapping, candidate: Mapping, where: str) -> None:
    """Both records of a pair name the same known inputs (:data:`INPUTS`)."""
    for fact in INPUTS:
        if f_record[fact] is None or candidate[fact] is None or f_record[fact] != candidate[fact]:
            raise fr.Refused(f"{where}: {fact} is {f_record[fact]!r} in F's run and {candidate[fact]!r} in the "
                             "candidate's: not the same known inputs")


def read_index(path: Path) -> tuple[list, object, dict]:
    """The gate index at ``path`` (the module docstring): ``(object, F's read, the candidate's read)`` for each
    object, the census summary's document, and the inputs with their sha256; :class:`preforce_read.Refused` for an
    input that does not read."""
    try:
        data = path.read_bytes()
        index = json.loads(data)
    except (OSError, ValueError) as error:
        raise fr.Refused(f"{path}: not a readable JSON index: {error}") from None
    if not isinstance(index, dict) or set(index) != INDEX_KEYS or type(index["format"]) is not int \
            or index["format"] != 1:
        raise fr.Refused(f"{path}: not a gate index {{format: 1, census: {{path, sha256}}, builds: {{f, candidate}}, "
                         "objects: [...]}")
    builds = _builds(index["builds"], path)
    folder, census = path.parent, index["census"]
    if not isinstance(census, dict) or set(census) != {"path", "sha256"} or not isinstance(census["path"], str) \
            or not census["path"] or not isinstance(census["sha256"], str) \
            or not fr._SHA256.fullmatch(census["sha256"]):
        raise fr.Refused(f"{path}: census is not {{path, sha256}}")
    census_path = folder / census["path"]
    census_bytes = fr._file(census_path, census["sha256"])
    try:
        summary = json.loads(census_bytes)
    except ValueError as error:
        raise fr.Refused(f"{census_path}: not JSON: {error}") from None
    objects = index["objects"]
    if not isinstance(objects, list) or not objects:
        raise fr.Refused(f"{path}: objects is not a list of one or more objects")
    pairs, named, seen = [], [], set()
    for number, entry in enumerate(objects, 1):
        where = f"{path}: object {number}"
        if not isinstance(entry, dict) or set(entry) != OBJECT_KEYS or not isinstance(entry["object"], str) \
                or not entry["object"]:
            raise fr.Refused(f"{where}: not {{object, f, candidate}}")
        obj = entry["object"]
        if obj in seen:
            raise fr.Refused(f"{where}: {obj} is listed twice")
        seen.add(obj)
        runs = {}
        for arm in ARMS:
            here = f"{where}: {arm}"
            if not isinstance(entry[arm], dict) or set(entry[arm]) != fr.PROBE_RUN_KEYS:
                raise fr.Refused(f"{here}: not a probe run {{run_id, sample, dir, files}}")
            run = fr._probe_run(entry[arm], folder, here)
            if run.cause is not None:
                raise fr.Refused(f"{here}: {run.cause}")
            if run.read["object"] != obj:
                raise fr.Refused(f"{here}: a run of {run.read['object']}, not of {obj}")
            _format2(run.read, here)
            _whole_object_run(run.record, builds[arm], arm, here)
            runs[arm] = run
        _same_inputs(runs["f"].record, runs["candidate"].record, where)
        pairs.append((obj, runs["f"].read, runs["candidate"].read))
        named.append({"object": obj, **{arm: fr._identity(runs[arm]) for arm in ARMS}})
    inputs = {"index": {"path": str(path), "sha256": hashlib.sha256(data).hexdigest()},
              "census": {"path": str(census_path), "sha256": census["sha256"]}, "builds": builds, "objects": named}
    return pairs, summary, inputs


# --- the census classes -----------------------------------------------------------------------------------------------


def _bad(obj: str, what: str) -> fr.Refused:
    return fr.Refused(f"census summary: its run of {obj}: {what}")


def _is_int(value: object) -> bool:
    return type(value) is int


def _declarations(value: object, obj: str, what: str, *, keys: tuple = ()) -> list:
    """A list of declaration entries, each with a string ``name`` and an integer ``pos`` (and ``keys``)."""
    if not isinstance(value, list) or not all(isinstance(entry, dict) and isinstance(entry.get("name"), str)
                                              and _is_int(entry.get("pos")) and set(keys) <= set(entry)
                                              for entry in value):
        raise _bad(obj, f"{what} is not a list of declarations")
    return value


def census_run(summary: object, obj: str) -> dict:
    """The summary's one run of ``obj``, the fields the classes read checked; :class:`preforce_read.Refused` else."""
    runs = summary.get("runs") if isinstance(summary, dict) else None
    if not isinstance(runs, list) or not all(isinstance(run, dict) and isinstance(run.get("identity"), dict)
                                             for run in runs):
        raise fr.Refused("census summary: not a preforce_read summary {runs: [...]}")
    # A run whose read names no object (a missing census run) is no run of ``obj``.
    found = [run for run in runs if run["identity"].get("object") == obj]
    if len(found) != 1:
        raise fr.Refused(f"census summary: {len(found)} runs of {obj}, not one")
    run = found[0]
    if not {"finding", "positives", "unknown", "open"} <= set(run):
        raise _bad(obj, "it lacks finding, positives, unknown or open")
    finding = run["finding"]
    if not isinstance(finding, dict) or finding.get("kind") not in KINDS:
        raise _bad(obj, "finding is not of kind positive, zero or unknown")
    if finding["kind"] == "positive" and not isinstance(finding.get("complete"), bool):
        raise _bad(obj, "a positive finding without complete")
    if finding["kind"] != "zero" and not (isinstance(finding.get("causes"), list)
                                          and all(isinstance(cause, str) for cause in finding["causes"])):
        raise _bad(obj, "finding.causes is not a list of text")
    scopes = run["unknown"]
    if not isinstance(scopes, list) or not all(
            isinstance(u, dict) and u.get("scope") in ("declaration", "outside") and isinstance(u.get("cause"), str)
            and "line" in u for u in scopes):
        raise _bad(obj, "unknown is not a list of scopes with their cause")
    _declarations([u for u in scopes if u["scope"] == "declaration"], obj, "unknown")
    if run["positives"] is None:
        if finding["kind"] != "unknown" or run["open"] is not None:
            raise _bad(obj, "positives is null, but its finding is not unknown or it lists open declarations")
        return run
    if not isinstance(run["positives"], dict):
        raise _bad(obj, "positives is not an object")
    for entry in _declarations(run["positives"].get("declarations"), obj, "positives.declarations",
                               keys=("free_same_id",)):
        if not _is_int(entry["free_same_id"]) or entry["free_same_id"] <= 0:
            raise _bad(obj, f"positive declaration {entry['name']} at {entry['pos']} counts no free_same_id visit")
    _declarations(run["open"], obj, "open")
    return run


def _listed(run: Mapping) -> list:
    """The declarations ``run`` names: positive, unknown and open ones, by position (a stable sort)."""
    positives = [] if run["positives"] is None else run["positives"]["declarations"]
    unknown = [u for u in run["unknown"] if u["scope"] == "declaration"]
    opened = [] if run["open"] is None else run["open"]
    return sorted([*positives, *unknown, *opened], key=lambda entry: entry["pos"])


def _same_declarations(run: Mapping, f_read: Mapping, obj: str) -> None:
    """Refused when ``run`` names a declaration at a position where F's run has another one."""
    names = defaultdict(set)
    for d in f_read["declarations"]:
        names[d["pos"]].add(d["name"])
    for entry in _listed(run):
        if entry["pos"] in names and entry["name"] not in names[entry["pos"]]:
            raise fr.Refused(f"census summary: its run of {obj} has {entry['name']} at {entry['pos']}, where F's run "
                             f"has {', '.join(sorted(names[entry['pos']]))}: not this object's declarations")


def census_prefix(run: Mapping) -> dict:
    """The census run's completed prefix as its summary bounds it (the module docstring, classes 2 and 5)."""
    finding = run["finding"]
    if run["positives"] is None:
        return {"kind": "no census read",
                "cause": f"the census run has no census read: {'; '.join(finding['causes'])}"}
    if finding["kind"] == "zero" or (finding["kind"] == "positive" and finding["complete"]):
        return {"kind": "every declaration"}
    causes, opened = finding["causes"], run["open"]
    if len(opened) != 1:
        return {"kind": "none", "cause": f"{len(opened)} open declarations, not one: {'; '.join(causes)}"}
    accounted = {"declarations open at the end: 1", *(f"{fr._where(u)}: {u['cause']}" for u in run["unknown"])}
    other = [cause for cause in causes if cause not in accounted and not cause.startswith(PHASES_OPEN)]
    if other:
        return {"kind": "none", "cause": "; ".join(other)}
    return {"kind": "below", "open": {"name": opened[0]["name"], "pos": opened[0]["pos"]}}


def _classifier(run: Mapping, prefix: Mapping, f_read: Mapping, candidate: Mapping):
    """The census class of a declaration key (name, position, occurrence): ``{"class", "cause"}``, or
    ``{"class": "positive", "free_same_id"}``."""
    repeated = set()
    named = [[(d["name"], d["pos"]) for d in read["declarations"]] for read in (f_read, candidate)]
    if run["positives"] is not None:
        named.append([(d["name"], d["pos"]) for d in run["positives"]["declarations"]])
    named.append([(u["name"], u["pos"]) for u in run["unknown"] if u["scope"] == "declaration"])
    for keys in named:
        repeated |= {key for key, count in Counter(keys).items() if count > 1}
    positives = {} if run["positives"] is None else {(d["name"], d["pos"]): d["free_same_id"]
                                                     for d in run["positives"]["declarations"]}
    unsnapped = {(u["name"], u["pos"]): u["cause"] for u in run["unknown"] if u["scope"] == "declaration"}

    def classify(key: tuple) -> dict:
        name_pos = key[:2]
        if name_pos in repeated:
            return {"class": "unknown", "cause": REPEATED}
        if prefix["kind"] == "no census read":
            return {"class": "unknown", "cause": prefix["cause"]}
        if name_pos in positives:
            return {"class": "positive", "free_same_id": positives[name_pos]}
        if name_pos in unsnapped:
            return {"class": "unknown", "cause": f"no valid census snapshot: {unsnapped[name_pos]}"}
        if prefix["kind"] == "every declaration" or (prefix["kind"] == "below" and key[1] < prefix["open"]["pos"]):
            return {"class": "zero"}
        if prefix["kind"] == "below":
            opened = prefix["open"]
            return {"class": "unknown", "cause": f"beyond the census run's completed prefix: its open declaration "
                                                 f"{opened['name']} at {opened['pos']}"}
        return {"class": "unknown", "cause": f"the census summary bounds no completed prefix of its run: "
                                             f"{prefix['cause']}"}

    return classify


# --- the gate ---------------------------------------------------------------------------------------------------------


def _above(candidate: int | None, f: int | None) -> bool:
    """Whether a candidate maximum is above F's, a null maximum (no known step count) below every count."""
    return candidate is not None and (f is None or candidate > f)


def _increases(a: Mapping, b: Mapping) -> list:
    """The no-step-increase violations of a candidate's V1 counters ``b`` against F's ``a``: (field, F's, the
    candidate's)."""
    out = []
    if b["steps_sum"] > a["steps_sum"]:
        out.append(("steps_sum", a["steps_sum"], b["steps_sum"]))
    if _above(b["steps_max"], a["steps_max"]):
        out.append(("steps_max", a["steps_max"], b["steps_max"]))
    if b["answers"]["CbnYes"] < a["answers"]["CbnYes"]:
        out.append(("CbnYes", a["answers"]["CbnYes"], b["answers"]["CbnYes"]))
    out += [(field, a[field], b[field]) for field in ("refused", "refused_fuel") if a[field] != b[field]]
    return out


def _measure(n: int, f_steps: int, candidate_steps: int, unknown: dict) -> dict:
    out = {"declarations": n, "f_steps": f_steps, "candidate_steps": candidate_steps, "ratio": None, "decimal": None,
           "limit": str(LIMIT), "passed": False, "reason": None, "steps_unknown": unknown}
    if n == 0:
        return {**out, "reason": "no common completed positive declaration: 0/0"}
    if f_steps == 0:
        return {**out, "reason": f"F's steps over the {n} common completed positive declarations sum to 0: "
                                 f"{candidate_steps}/0"}
    ratio = Fraction(candidate_steps, f_steps)
    passed = ratio <= LIMIT
    return {**out, "ratio": str(ratio), "decimal": f"{Decimal(candidate_steps) / Decimal(f_steps):.6f}",
            "passed": passed, "reason": None if passed else f"{ratio} is above {LIMIT}"}


def _run(read: Mapping) -> dict:
    return {key: read[key] for key in ("run_id", "sample", "build_commit", "output_sha256")}


def _order(target: Mapping) -> tuple:
    return (-target["reduction"], target["pos"], target["name"], target["object"], target["occurrence"])


def compare_object(obj: str, f_read: Mapping, candidate: Mapping, run: Mapping) -> dict:
    """The rules of the module docstring for one object, with its census run ``run`` (:func:`census_run`)."""
    _same_declarations(run, f_read, obj)
    prefix = census_prefix(run)
    classify = _classifier(run, prefix, f_read, candidate)
    f_decls, c_decls = fr._by_occurrence(f_read), fr._by_occurrence(candidate)
    defects, exclusions, eligible = [], [], []
    classes = dict.fromkeys(KINDS, 0)
    stages = pr.STAGES_BY_FORMAT[2]
    decided = {"f": dict.fromkeys(stages, 0), "candidate": dict.fromkeys(stages, 0)}
    why_steps, oracle = {"f": 0, "candidate": 0}, {"f": [], "candidate": []}
    n = f_steps = candidate_steps = 0
    unknown_steps = {"f": 0, "candidate": 0}
    common = 0
    for key in [*f_decls, *(key for key in c_decls if key not in f_decls)]:
        left, right = f_decls.get(key), c_decls.get(key)
        where = {"name": key[0], "pos": key[1], "occurrence": key[2]}
        states = (fr._state(left), fr._state(right))
        if states != ("complete", "complete"):
            exclusions.append({**where, "reason": "not complete in both runs", "f": states[0], "candidate": states[1]})
            continue
        common += 1
        census = classify(key)
        classes[census["class"]] += 1
        a, b = fr._logical(left), fr._logical(right)
        if census["class"] == "zero":
            defects += [{"rule": "zero-fire identity", **where, "field": field, "f": a[field], "candidate": b[field]}
                        for field in fr.LOGICAL if a[field] != b[field]]
        defects += [{"rule": "no step increase", **where, "field": field, "f": f_value, "candidate": c_value}
                    for field, f_value, c_value in _increases(a, b)]
        if census["class"] == "positive":
            n += 1
            f_steps += a["steps_sum"]
            candidate_steps += b["steps_sum"]
            unknown_steps["f"] += a["steps_unknown"]
            unknown_steps["candidate"] += b["steps_unknown"]
        elif census["class"] == "unknown":
            exclusions.append({**where, "reason": "unknown census class", "cause": census["cause"]})
        for arm, logical, declaration in (("f", a, left), ("candidate", b, right)):
            for stage in stages:
                decided[arm][stage] += logical["decided"][stage]
            # PROBE.md, ``machine.why``: a reason that is not a key has count 0.
            why_steps[arm] += logical["why"].get("CbnWSteps", 0)
            oracle[arm].append(declaration["conv"]["stage_s"]["oracle"])
        reduction = a["steps_sum"] - b["steps_sum"]
        if reduction > 0 and fr._decimal(left["wall_s"]) <= WALL_LIMIT_S:
            eligible.append({"object": obj, **where, "class": census["class"], "f_steps": a["steps_sum"],
                             "candidate_steps": b["steps_sum"], "reduction": reduction, "f_wall_s": left["wall_s"]})
    measure = _measure(n, f_steps, candidate_steps, unknown_steps)
    result = "defect" if defects else "passed" if measure["passed"] else "not passed"
    identity = run["identity"]
    return {
        "object": obj, "result": result, "f": _run(f_read), "candidate": _run(candidate),
        # Reported as the summary names them; a run of another role than ``probe`` names no run id or sample.
        "census": {"run_id": identity.get("run_id"), "sample": identity.get("sample"),
                   "finding": run["finding"]["kind"], "prefix": prefix},
        "measure": measure, "defects": defects, "exclusions": exclusions, "eligible": sorted(eligible, key=_order),
        "report": {"common_completed": common, "classes": classes,
                   "reached": {"f": fr._prefix(f_read), "candidate": fr._prefix(candidate)},
                   "memory_peak_bytes": {"f": f_read["memory_peak_bytes"],
                                         "candidate": candidate["memory_peak_bytes"]},
                   "decided": decided, "CbnWSteps": why_steps,
                   "oracle_s": {arm: round(math.fsum(seconds), 6) for arm, seconds in oracle.items()}},
    }


def targets(results: Sequence[Mapping]) -> dict:
    """Measurement 4's targets from the objects' results (the module docstring, "Targets")."""
    out = {"computed": False, "reason": None, "eligible": None, "shortfall": None, "chosen": []}
    if any(entry["result"] == "defect" for entry in results):
        return {**out, "reason": "a defect: the plan stops and returns the rule to G1, with no A/B"}
    passing = [entry for entry in results if entry["result"] == "passed"]
    if not passing:
        return {**out, "reason": "no object passed the step gate"}
    chosen = [{**entry["eligible"][0], "chosen": BEST} for entry in passing if entry["eligible"]]
    taken = {(t["object"], t["name"], t["pos"], t["occurrence"]) for t in chosen}
    rest = sorted((t for entry in passing for t in entry["eligible"]
                   if (t["object"], t["name"], t["pos"], t["occurrence"]) not in taken), key=_order)
    chosen += [{**t, "chosen": NEXT} for t in rest[:max(0, TARGETS - len(chosen))]]
    eligible = sum(len(entry["eligible"]) for entry in passing)
    return {**out, "computed": True, "eligible": eligible, "chosen": chosen,
            "shortfall": None if len(chosen) >= TARGETS else
            f"{len(chosen)} of {TARGETS} targets: the passing objects have {eligible} eligible declarations"}


def evaluate(pairs: Sequence[tuple], summary: object) -> dict:
    """The gate over ``pairs`` (object, F's read, the candidate's read) with the census summary's document: each
    object's result, the gate's result and the targets; :class:`preforce_read.Refused` for a summary that does not
    give each object its census run."""
    results = [compare_object(obj, f_read, candidate, census_run(summary, obj)) for obj, f_read, candidate in pairs]
    gate = ("defect" if any(entry["result"] == "defect" for entry in results) else
            "passed" if any(entry["result"] == "passed" for entry in results) else "not passed")
    return {"result": gate, "objects": results, "targets": targets(results)}


# --- the command ------------------------------------------------------------------------------------------------------


def _line(entry: Mapping) -> str:
    measure = entry["measure"]
    if measure["ratio"] is None:
        told = f"no ratio ({measure['reason']})"
    else:
        told = (f"positive steps {measure['candidate_steps']}/{measure['f_steps']} = {measure['decimal']} over "
                f"{measure['declarations']} declarations (pass at most {LIMIT})")
    reasons = Counter(e["reason"] for e in entry["exclusions"])
    return (f"same_susp_gate.py: {entry['object']}: {entry['result']}: {told}; {len(entry['defects'])} defects; "
            f"excluded {reasons['not complete in both runs']} not complete in both runs, "
            f"{reasons['unknown census class']} of unknown census class")


def _targets_line(chosen: Mapping) -> str:
    if not chosen["computed"]:
        return f"no targets: {chosen['reason']}"
    named = "; ".join(f"{t['name']} at {t['pos']} of {t['object']} ({t['reduction']} steps fewer, F wall "
                      f"{t['f_wall_s']} s)" for t in chosen["chosen"])
    return f"targets: {named}" + ("" if chosen["shortfall"] is None else f"; {chosen['shortfall']}")


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(prog="same_susp_gate.py", description=__doc__.split("\n\n")[0])
    parser.add_argument("--index", type=Path, required=True, help="the gate index (the module docstring)")
    parser.add_argument("--out", type=Path, required=True, help="a new file for the gate's JSON document")
    args = parser.parse_args(argv)
    if args.out.exists():
        print(f"same_susp_gate.py: {args.out} exists: give a new path", file=sys.stderr)
        return 2
    try:
        pairs, summary, inputs = read_index(args.index)
        doc = {"inputs": inputs, **evaluate(pairs, summary)}
    except fr.Refused as refusal:
        print(f"same_susp_gate.py: {refusal}", file=sys.stderr)
        return 1
    try:
        with open(args.out, "xb") as handle:
            handle.write(podreport.dumps(doc))
    except FileExistsError:
        print(f"same_susp_gate.py: {args.out} exists: give a new path", file=sys.stderr)
        return 2
    except OSError as error:
        print(f"same_susp_gate.py: {args.out}: cannot be written: {error.strerror or error}", file=sys.stderr)
        return 2
    for entry in doc["objects"]:
        print(_line(entry))
    print(f"same_susp_gate.py: gate {doc['result']}; {_targets_line(doc['targets'])}")
    print(args.out)
    return 0


if __name__ == "__main__":
    sys.exit(main())
