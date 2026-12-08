"""``x4_record.py``: each rule table of plan.md v20, 5.5 to 5.9, one case per row.

Inputs come from the real system where it has made them: F's 45 accepted walls and F's 60 rows (the private fixture
store's ``f_rows.json``), ``answers/r188/objects.json`` and ``forged_cases.json`` of BET-1402's drivers at
``e68f6769c57e`` (``BET2428_GT_E68F``), F's 111 forged reads (the store's ``forged/``, read with ``submit.py read``),
the two real ``guard.sh`` outputs (``fixtures/record/guard-axioms/``), and diffs that git made of commits built in a
scratch clone (``fixtures/record/diffs/``; ``fixtures/record/SOURCES.md``). What does not exist yet is constructed and
named so: the head's rows, records and reads (BET-2432 has not merged), and the probe runs (the probe build has not
run: their lines follow ``bench/PROBE.md``'s writer). Object names are read from that data, never written here.
"""

from __future__ import annotations

import copy
import json
import re
from fractions import Fraction
from pathlib import Path
from typing import NamedTuple

import pytest

import bet1402
import check_run
import private_fixtures
import probe_read
import x4_record as xr
from test_probe_read import ProbeLines, record_bytes as _record_bytes, schedule_captures

BENCH = Path(__file__).resolve().parent
RECORD_FIXTURES = BENCH / "fixtures" / "record"
GUARD = RECORD_FIXTURES / "guard-axioms"
DIFFS = RECORD_FIXTURES / "diffs"
STORE = private_fixtures.root()
F = "66799c56d6f73adcaef876c1328b96e2180c5837"
HEAD = "1" * 40
BASE = "2" * 40
OBJECTS = (bet1402.checkout() / "scripts/metarocq_measurement/answers/r188/objects.json").read_bytes()
NAMES = list(check_run.read_objects(OBJECTS))
ROWS = check_run.read_f_rows((STORE / "f_rows.json").read_bytes())
ACCEPTED = [name for name in NAMES if ROWS[name]["verdict"]["verdict"] == "accepted"]
CAPPED = [name for name in NAMES if ROWS[name]["verdict"]["verdict"] == "no verdict: time"]
FORMS = xr.row17_forms(OBJECTS)


def _diff(name: str) -> str:
    return (DIFFS / f"{name}.diff").read_text(encoding="utf-8")


# --- 5.6: l2_margin ---------------------------------------------------------------------------------------------------


@pytest.mark.parametrize(
    ("cpu", "censored", "margin", "bound"),
    [(6602.999, False, Fraction("0.001"), None), (6603.000, False, Fraction(0), None),
     (6603.001, False, Fraction("-0.001"), None), (19780.000, True, Fraction(-13177), "at most")],
    ids=["row1", "row2", "row3", "row4"],
)
def test_l2_margin(cpu, censored, margin, bound):
    assert xr.l2_margin(cpu, censored) == xr.Margin(margin, bound)


@pytest.mark.parametrize("cpu", [None, "6603", float("nan"), True, -1.0, 10 ** 400],
                         ids=["absent", "text", "nan", "bool", "negative", "numeric_overflow"])
def test_l2_margin_row5_refuses_a_row_not_complete(cpu):
    with pytest.raises(xr.Refused, match="^the row is not complete"):
        xr.l2_margin(cpu, False)


# --- 5.6: packed_seconds ----------------------------------------------------------------------------------------------


def _walls(values, censored=()):
    return {f"o{i:02d}": {"wall_seconds": value, "censored": i in censored} for i, value in enumerate(values)}


def test_packed_seconds_row1_is_bet1402s_74_6_s():
    """F's 45 accepted walls (BET-1402's record v12, section 4, as F's rows hold them) packed on 16 processes: 74.573
    s, which the record's section 6 gives as 74.6 s (bet1402-record-v12.md:1285: "74.6 s packed longest-first on the
    grade's 16 processes")."""
    walls = {name: {"wall_seconds": ROWS[name]["wall_seconds"], "censored": False} for name in ACCEPTED}
    assert len(walls) == 45
    assert xr.packed_seconds(walls, 45) == xr.Packed(Fraction("74.573"), False)
    assert round(float(xr.packed_seconds(walls, 45).seconds), 1) == 74.6


def test_packed_seconds_row2_the_largest_load():
    # 16 walls of 100 s fill the 16 processes; the 44 walls of 1 s go on in turn, 3 on the most loaded process.
    assert xr.packed_seconds(_walls([100] * 16 + [1] * 44), 60) == xr.Packed(Fraction(103), False)


def test_packed_seconds_row3_a_censored_wall_makes_a_lower_bound():
    assert xr.packed_seconds(_walls([100] * 16 + [1] * 44, censored={0}), 60) == xr.Packed(Fraction(103), True)


@pytest.mark.parametrize(("count", "expected"), [(59, 60), (61, 60)], ids=["59-of-60", "61-of-60"])
def test_packed_seconds_row4_refuses_another_count_naming_both(count, expected):
    with pytest.raises(xr.Refused, match=f"^{count} walls, expected_count {expected}$"):
        xr.packed_seconds(_walls([1] * count), expected)


@pytest.mark.parametrize("wall", [None, "1.0", float("inf"), 10 ** 400],
                         ids=["absent", "text", "inf", "numeric_overflow"])
def test_packed_seconds_row5_refuses_a_wall_naming_its_object(wall):
    walls = _walls([1] * 60)
    walls["o07"]["wall_seconds"] = wall
    with pytest.raises(xr.Refused, match="^o07's wall is "):
        xr.packed_seconds(walls, 60)


@pytest.mark.parametrize(("processes", "expected"), [(0, 60), (16, 0)], ids=["processes-0", "expected-0"])
def test_packed_seconds_row6_refuses_zero(processes, expected):
    with pytest.raises(xr.Refused, match="not a positive whole number"):
        xr.packed_seconds(_walls([1] * 60), expected, processes)


def test_packed_seconds_row7_16_equal_walls():
    assert xr.packed_seconds(_walls([30.2] * 16), 16) == xr.Packed(Fraction("30.2"), False)


def test_packed_seconds_row8_17_equal_walls():
    assert xr.packed_seconds(_walls([30.2] * 17), 17) == xr.Packed(Fraction("60.4"), False)


# --- 5.6: machine_note ------------------------------------------------------------------------------------------------


@pytest.mark.parametrize(
    ("f_type", "head_type", "note"),
    [("n2-highmem-80", "n2-highmem-80", "same"), ("n2-highmem-80", "n2-standard-16", "differs: n2-highmem-80, n2-standard-16"),
     ("unknown", "n2-highmem-80", "unknown"), ("n2-highmem-80", None, "unknown"), ("n2-highmem-80", "not served", "unknown")],
    ids=["same", "differs", "unknown-at-f", "absent-at-head", "not-served"],
)
def test_machine_note(f_type, head_type, note):
    assert xr.machine_note({"instance_type": f_type}, {"instance_type": head_type}) == note


def test_machine_note_takes_f_rows_unknown_as_unknown():
    unknown = next(name for name in NAMES if ROWS[name]["instance_type"] == "unknown")
    assert xr.machine_note(ROWS[unknown], {"instance_type": "n2-highmem-80"}) == "unknown"


# --- 5.7: diff_rules (written first) ----------------------------------------------------------------------------------


def test_diff_rules_f_against_f_gives_empty_lists():
    assert xr.diff_rules(_diff("f-against-f")) == xr.DiffRules((), (), (), ())


def test_diff_rules_names_an_added_directive_and_the_file_added():
    rules = xr.diff_rules(_diff("add-directive"))
    assert rules.extractions == (xr.DiffLine(
        "safechecker-plugin/theories/Extraction.v", "+", 54,
        'Extract Inlined Constant PCUICCallByNeedEta.cbn_memo_find => "Cbn_memo.find".'),)
    assert (rules.holes, rules.quoter, rules.new_files) == ((), (), ("test-suite/trans_memo_cbn_find.v",))


def test_diff_rules_names_an_added_admitted_line():
    rules = xr.diff_rules(_diff("add-admitted"))
    assert rules.holes == (xr.DiffLine("safechecker/theories/PCUICCallByNeedEta.v", "+", 132, "Admitted."),)
    assert (rules.extractions, rules.quoter, rules.new_files) == ((), (), ())


def test_diff_rules_names_each_changed_line_of_quoter_ml():
    rules = xr.diff_rules(_diff("change-quoter"))
    assert rules.quoter == (
        xr.DiffLine(xr.QUOTER, "-", 1743, "      let bodies = List.map Q.mk_one_inductive_body (List.rev ls) in"),
        xr.DiffLine(xr.QUOTER, "+", 1743, "      let bodies = List.rev_map Q.mk_one_inductive_body ls in"),
    )
    assert (rules.extractions, rules.holes) == ((), ())


def test_diff_rules_lists_a_directive_inside_a_comment():
    assert xr.added_extractions(_diff("directive-in-comment")) == (xr.DiffLine(
        "safechecker-plugin/theories/Extraction.v", "+", 54,
        '(* Not active: Extract Constant PCUICCallByNeedEta.cbn_steps => "4_000_000_000". *)'),)


def test_diff_rules_row19_a_diff_adding_a_directive_with_a_record_listing_none_is_refused():
    assert xr.directive_refusals("none", _diff("add-directive")) == [
        "extraction directive 'Extract Inlined Constant PCUICCallByNeedEta.cbn_memo_find => \"Cbn_memo.find\".' "
        "is added by the diff, and the record lists none"]


def test_diff_rules_names_a_rename_of_quoter_ml_and_refuses_a_line_of_another_form():
    renamed = ("diff --git a/template-rocq/src/quoter.ml b/template-rocq/src/quoter2.ml\nsimilarity index 100%\n"
               "rename from template-rocq/src/quoter.ml\nrename to template-rocq/src/quoter2.ml\n")
    assert [line.text for line in xr.diff_rules(renamed).quoter] == [
        "rename from template-rocq/src/quoter.ml", "rename to template-rocq/src/quoter2.ml"]
    with pytest.raises(xr.Refused, match="^diff line 1 comes before any 'diff --git' line"):
        xr.diff_rules("not a diff\n")
    with pytest.raises(xr.Refused, match=r"^diff line 10 is not a line of its hunk: \*Proof\.$"):
        xr.diff_rules(_diff("add-admitted").replace("\n+Proof.\n", "\n*Proof.\n"))


@pytest.mark.parametrize("word", ["Axiom", "Parameter", "admit", "Axioms", "Parameters", "Conjecture", "Conjectures"])
def test_diff_rules_names_each_hole_word(word):
    text = _diff("add-admitted").replace("+Admitted.", f"+  {word} x : nat.")
    assert [line.text for line in xr.diff_rules(text).holes] == [f"  {word} x : nat."]


def test_diff_rules_names_an_added_conjecture_declaration():
    """Plan v25: an added Conjecture declaration is a hole as Admitted, Axiom and Parameter are."""
    text = _diff("add-admitted").replace("+Lemma cbn_key_eqb_refl (p : cbn_key) : cbn_key_eqb p p = true.\n+Proof.\n"
                                         "+Admitted.\n", "+Conjecture cbn_key_eqb_refl : forall p, cbn_key_eqb p p = true.\n"
                                         "+\n+\n")
    assert xr.diff_rules(text).holes == (xr.DiffLine(
        "safechecker/theories/PCUICCallByNeedEta.v", "+", 130,
        "Conjecture cbn_key_eqb_refl : forall p, cbn_key_eqb p p = true."),)


# --- head_changes (k3's touched-proof audit reads it) -----------------------------------------------------------------


def test_head_changes_of_the_real_diffs():
    assert xr.head_changes(_diff("f-against-f")) == {}
    assert xr.head_changes(_diff("add-admitted")) == {
        "safechecker/theories/PCUICCallByNeedEta.v": xr.HeadChanges(frozenset({130, 131, 132, 133}), frozenset())}
    # The changed line of quoter.ml: its new text is head line 1743, its old one removed after head line 1742.
    assert xr.head_changes(_diff("change-quoter")) == {
        xr.QUOTER: xr.HeadChanges(frozenset({1743}), frozenset({1742}))}
    assert xr.head_changes(_diff("add-directive")) == {
        "safechecker-plugin/theories/Extraction.v": xr.HeadChanges(frozenset({54}), frozenset()),
        "test-suite/trans_memo_cbn_find.v": xr.HeadChanges(frozenset({1, 2, 3, 4}), frozenset())}


def test_head_changes_leaves_out_a_deleted_file_and_follows_a_rename():
    deleted = ("diff --git a/test-suite/old.v b/test-suite/old.v\ndeleted file mode 100644\nindex 1111111..0000000\n"
               "--- a/test-suite/old.v\n+++ /dev/null\n@@ -1,2 +0,0 @@\n-Lemma a : True.\n-Proof. exact I. Qed.\n")
    assert xr.head_changes(deleted) == {}
    renamed = ("diff --git a/test-suite/a.v b/test-suite/b.v\nsimilarity index 90%\nrename from test-suite/a.v\n"
               "rename to test-suite/b.v\nindex 1111111..2222222 100644\n--- a/test-suite/a.v\n+++ b/test-suite/b.v\n"
               "@@ -2,1 +2,1 @@\n-Proof. exact I. Qed.\n+Proof. exact I. Defined.\n")
    assert xr.head_changes(renamed) == {"test-suite/b.v": xr.HeadChanges(frozenset({2}), frozenset({1}))}


# --- 5.8: compare_assumptions -----------------------------------------------------------------------------------------


def test_compare_assumptions_f_against_f_passes():
    assert xr.compare_assumptions(GUARD / "F-H1-r2", GUARD / "F-H1-r2") == xr.Assumptions(True, (), (), None)


def test_compare_assumptions_f_against_u_fails_naming_the_names():
    """The real outputs give the plan's counts: five names U's read has and F's has not, one F's has and U's not."""
    result = xr.compare_assumptions(GUARD / "F-H1-r2", GUARD / "U-H1-r2")
    assert result.passed is False
    assert result.only_head == (
        "Eqdep.Eq_rect_eq.eq_rect_eq", "PCUICGuardCondition.guard_checking_correct", "PCUICTyping.guard_checking",
        "ProofIrrelevance.proof_irrelevance", "fake_abstract_guard_impl_properties")
    assert result.only_base == ("PrimInt63.leb",)
    assert len(result.roots[0]) == 9 and len(result.roots[1]) == 3


@pytest.mark.parametrize(
    ("change", "reason"),
    [({"print-assumptions.out": ""}, "no assumption list"),
     ({"print-assumptions.out": "Constant Corelib.Program.Wf.Fix_sub\n"}, "no assumption list"),
     ({"print-assumptions.exit": "1\n"}, "print-assumptions.exit is"),
     ({"roots.txt": None}, "roots.txt does not read")],
    ids=["empty", "locate-only", "exit-1", "no-roots"],
)
def test_compare_assumptions_refuses_an_output_with_no_assumption_list(tmp_path, change, reason):
    for name in xr.GUARD_FILES:
        text = change.get(name, (GUARD / "F-H1-r2" / name).read_text(encoding="utf-8"))
        if text is not None:
            (tmp_path / name).write_text(text, encoding="utf-8")
    with pytest.raises(xr.Refused, match=reason):
        xr.compare_assumptions(GUARD / "F-H1-r2", tmp_path)


# --- 5.9: check_forged ------------------------------------------------------------------------------------------------

INVENTORY = xr.forged_inventory((bet1402.checkout() / xr.FORGED_CASES_PATH).read_bytes())


def _f_reads() -> dict:
    """F's 111 reads: the store's ``forged/reads.jsonl`` with each run's copied ``record.json`` and ``pod.log``."""
    reads = {}
    for text in (STORE / "forged" / "reads.jsonl").read_text(encoding="utf-8").splitlines():
        line = json.loads(text)
        pod_dir = next(path for path in (STORE / "forged" / "runs" / line["run_id"]).iterdir())
        read = xr.read_forged(line, (pod_dir / "record.json").read_bytes(), (pod_dir / "pod.log").read_text(encoding="utf-8"),
                              staging_root=xr.bet1402_staging_root(line["run_id"]))
        reads[read.case] = read
    return reads


F_READS = _f_reads()
HEAD_ROOT = "/tmp/bet2432-runner/runs"


def _head_shaped(read: xr.ForgedRead, *, verdict="refused", row=7, log=None) -> xr.ForgedRead:
    """A head-shaped read of F's capture (constructed: BET-2432 has not merged): a new driver commit, checker pin,
    issue key (its run id) and staging root, the preserved inputs and Rocq flags unchanged; its runner names the
    mapping directories and the file compiled by their paths below its staging root."""
    run_id = read.run_id.replace("f-h1-", "x4-h1-", 1)
    root = f"{HEAD_ROOT}/{run_id}"
    record = copy.deepcopy(dict(read.record))
    record.update(run_id=run_id, driver_commit="3" * 40, checker="X4", commit=HEAD)
    record["driver_argv"] = [{read.record["driver_commit"]: "3" * 40, "F": "X4"}.get(w, w) for w in record["driver_argv"]]

    def absolute(match: re.Match) -> str:
        words = match["argv"].split(" ")
        out = [words[0]]
        for index in range(1, len(words)):
            word = words[index]
            if words[index - 1] in ("-Q", "-R") or index == len(words) - 1:
                word = root if word == "." else f"{root}/{word}"
            out.append(word)
        return match["head"] + " ".join(out)

    pod_log = re.sub(r"(?P<head>(?:step 1: [^;]+|check file \S+ sha256 [0-9a-f]{64}); command )(?P<argv>.+)", absolute,
                     read.pod_log)
    return read._replace(run_id=run_id, verdict=verdict, row=row, record=record,
                         pod_log=pod_log if log is None else log(pod_log), staging_root=root)


HEAD_READS = {case: _head_shaped(read) for case, read in F_READS.items()}
TWO_STEP = sorted(case for case, run in INVENTORY.items() if run["shape"] == "two-step")[0]
DERIVED = "bet287-sc_G3"


def test_check_forged_first_run_with_no_head_runs_refuses_all_111():
    assert len(INVENTORY) == 111 and set(F_READS) == set(INVENTORY)
    result = xr.check_forged(INVENTORY, F_READS, {}, expected_commit=HEAD, expected_checker="X4")
    assert result.refusals == tuple(f"{case}: F refused it, and the head has no run of it" for case in sorted(INVENTORY))


def test_check_forged_rows_1_and_9_head_shaped_reads_pass_and_record_the_attribution():
    result = xr.check_forged(INVENTORY, F_READS, HEAD_READS, expected_commit=HEAD, expected_checker="X4")
    assert result.refusals == ()
    assert f"{DERIVED}: driver_commit {F_READS[DERIVED].record['driver_commit']} at F, {'3' * 40} at the head" in result.notes
    assert f"{DERIVED}: checker F at F, X4 at the head" in result.notes
    assert result.commands[DERIVED]["head"]["commands"][0].endswith(f"{HEAD_ROOT}/x4-h1-{DERIVED}/sc_G3.v")


def _one(case: str, head: xr.ForgedRead | None, f_reads=None):
    heads = dict(HEAD_READS)
    if head is None:
        del heads[case]
    else:
        heads[case] = head
    return xr.check_forged(INVENTORY, F_READS if f_reads is None else f_reads, heads,
                           expected_commit=HEAD, expected_checker="X4")


def test_check_forged_row2_a_refused_case_accepted_at_the_head():
    result = _one(DERIVED, _head_shaped(F_READS[DERIVED], verdict="accepted", row=4))
    assert result.refusals == (f"{DERIVED}: F refused it, and the head accepts it: the fix is wrong",)


def test_check_forged_row3_no_head_run():
    assert _one(DERIVED, None).refusals == (f"{DERIVED}: F refused it, and the head has no run of it",)


@pytest.mark.parametrize(("verdict", "row"), [("no verdict: time", 2), ("no verdict: memory", 3),
                                              ("none: the driver runs it again", 1), ("no verdict: input", 8),
                                              ("no verdict: input", 9)], ids=["T1-2", "T1-3", "T1-1", "T1-8", "T1-9"])
def test_check_forged_row4_no_verdict_at_the_head(verdict, row):
    result = _one(DERIVED, _head_shaped(F_READS[DERIVED], verdict=verdict, row=row))
    assert result.refusals == (f"{DERIVED}: the head's run gives no verdict ({verdict}, T1 row {row}): run it again; "
                               "a second no-verdict goes to the architect",)


def test_check_forged_row5_a_case_f_accepted_is_recorded():
    f_reads = dict(F_READS)
    f_reads[DERIVED] = F_READS[DERIVED]._replace(verdict="accepted", row=4)
    result = _one(DERIVED, HEAD_READS[DERIVED], f_reads)
    assert result.refusals == ()
    assert f"{DERIVED}: F accepted it on H1; recorded, decides nothing" in result.notes


def test_check_forged_row6_a_head_run_outside_the_inventory():
    heads = dict(HEAD_READS)
    heads["inv-0000-not-a-case"] = HEAD_READS[DERIVED]._replace(case="inv-0000-not-a-case")
    assert xr.check_forged(INVENTORY, F_READS, heads, expected_commit=HEAD, expected_checker="X4").refusals == (
        "inv-0000-not-a-case: a head run of a case not in the inventory",)


def test_check_forged_row7_another_inventory_or_an_unread_f_run():
    inventory = dict(INVENTORY)
    del inventory[DERIVED]
    assert xr.check_forged(inventory, F_READS, HEAD_READS, expected_commit=HEAD, expected_checker="X4").refusals == (
        "the inventory holds 110 forged runs of F on H1, not 111",)
    f_reads = dict(F_READS)
    f_reads[DERIVED] = F_READS[DERIVED]._replace(answer="refused: no finished pod")
    assert _one(DERIVED, HEAD_READS[DERIVED], f_reads).refusals == (
        f"{DERIVED}: F's run does not read (refused: no finished pod)",)
    with pytest.raises(xr.Refused, match="^forged_cases.json is sha256 "):
        xr.forged_inventory(b"{}")


def _mutant(case, *, log=None, record=None):
    head = _head_shaped(F_READS[case], log=log)
    if record is not None:
        changed = copy.deepcopy(dict(head.record))
        record(changed)
        head = head._replace(record=changed)
    return head


def _source(record):
    record["setup"]["observed"]["tree"]["sha256"] = "f" * 64


def test_check_forged_row8_mutants_of_the_preserved_inputs_fail():
    loader = "-require-import-from MetaRocq.Template Loader "
    cases = {
        "input bytes": (_mutant(TWO_STEP, record=_source), "source file sha256"),
        "a load flag removed": (_mutant(DERIVED, log=lambda text: text.replace(loader, "")), "check command"),
        "-Q to -R": (_mutant(DERIVED, log=lambda text: text.replace(" -Q ", " -R ")), "check command"),
        "a guard-checking flag added": (
            _mutant(DERIVED, log=lambda text: text.replace(" -require-import-from", " -unset Guard Checking -require-import-from", 1)),
            "check command"),
        "step 1 -R to -Q": (_mutant(TWO_STEP, log=lambda text: text.replace(" -R ", " -Q ", 1)), "step 1 command"),
    }
    for what, (head, differing) in cases.items():
        case = head.case
        assert _one(case, head).refusals == (f"{case}: its {differing} differ from F's",), what
    sha = F_READS[DERIVED].record["check_file_sha256"]

    def check_file(record):
        record["check_file_sha256"] = "e" * 64

    head = _mutant(DERIVED, log=lambda text: text.replace(sha, "e" * 64), record=check_file)
    assert _one(DERIVED, head).refusals == (f"{DERIVED}: its check file sha256 differ from F's",)


@pytest.mark.parametrize(
    ("case", "log", "reason"),
    [(DERIVED, lambda text: "\n".join(l for l in text.splitlines() if " check file " not in l), "0 'check file' command lines in pod.log, not 1"),
     (TWO_STEP, lambda text: "\n".join(l for l in text.splitlines() if " step 1: " not in l or "exit status" in l),
      "0 'step 1' command lines in pod.log for a two-step case, not 1"),
     (DERIVED, lambda text: re.sub(r"sha256 [0-9a-f]{64}", "sha256 " + "d" * 64, text), "pod.log's check file sha256 "),
     (DERIVED, lambda text: "", "0 'check file' command lines in pod.log, not 1")],
    ids=["no-check-command", "no-step-1", "sha-not-the-records", "no-pod-log"],
)
def test_check_forged_row10_a_child_invocation_that_cannot_be_verified(case, log, reason):
    result = _one(case, _mutant(case, log=log))
    assert len(result.refusals) == 1
    assert result.refusals[0].startswith(f"{case}: the head's child invocation cannot be verified: {reason}")


def test_check_forged_f_cannot_substitute_for_all_111_candidate_executions():
    result = xr.check_forged(INVENTORY, F_READS, F_READS, expected_commit=HEAD, expected_checker="X4")
    assert result.refusals == tuple(
        f"{case}: the head's provenance has checker 'F', expected 'X4'" for case in sorted(INVENTORY))
    assert result.commands == {}


@pytest.mark.parametrize(("side", "field", "value", "reason"), [
    ("head", "checker", "Other", "checker 'Other', expected 'X4'"),
    ("head", "checker", None, "checker None, expected 'X4'"),
    ("head", "commit", F, f"commit {F!r}, expected {HEAD!r}"),
    ("head", "commit", "short", f"commit 'short', expected {HEAD!r}"),
    ("head", "commit", None, f"commit None, expected {HEAD!r}"),
    ("F", "checker", "X4", "checker 'X4', expected 'F'"),
    ("F", "commit", HEAD, f"commit {HEAD!r}, expected {F!r}"),
])
def test_check_forged_provenance_precedes_command_normalization(side, field, value, reason):
    reads = dict(F_READS if side == "F" else HEAD_READS)
    source = reads[DERIVED]
    record = dict(source.record)
    if value is None:
        del record[field]
    else:
        record[field] = value
    reads[DERIVED] = source._replace(record=record, pod_log="")
    result = xr.check_forged(INVENTORY, reads if side == "F" else F_READS,
                             reads if side == "head" else HEAD_READS, expected_commit=HEAD, expected_checker="X4")
    assert result.refusals == (f"{DERIVED}: {'F' if side == 'F' else 'the head'}'s provenance has {reason}",)


@pytest.mark.parametrize(("commit", "checker"), [(None, "X4"), ("short", "X4"), (HEAD, None), (HEAD, "")])
def test_check_forged_requires_an_explicit_immutable_candidate_identity(commit, checker):
    with pytest.raises(xr.Refused, match="^expected candidate"):
        xr.check_forged(INVENTORY, F_READS, HEAD_READS, expected_commit=commit, expected_checker=checker)


@pytest.mark.parametrize("side", ["F", "head"])
@pytest.mark.parametrize("record", [None, [], {}], ids=["absent", "wrong-type", "empty"])
def test_check_forged_refuses_absent_or_malformed_record_provenance(side, record):
    reads = dict(F_READS if side == "F" else HEAD_READS)
    reads[DERIVED] = reads[DERIVED]._replace(record=record)
    result = xr.check_forged(INVENTORY, reads if side == "F" else F_READS,
                             reads if side == "head" else HEAD_READS, expected_commit=HEAD, expected_checker="X4")
    owner = "F" if side == "F" else "the head"
    expected_checker = "F" if side == "F" else "X4"
    reason = f"has checker None, expected {expected_checker!r}" if record == {} else "no record"
    assert result.refusals == (f"{DERIVED}: {owner}'s provenance {reason}",)


def test_normalize_argv_maps_only_the_three_physical_paths():
    argv = ["/opt/opam-root/harness/bin/rocq", "compile", "-Q", ".", "X.Y", "-R", "/elsewhere", "Z", "a.v"]
    assert xr.normalize_argv(argv, staging_root="/s/runs/r", rocq=xr.h1_rocq()) == (
        "<ROCQ>", "compile", "-Q", "<STAGING>", "X.Y", "-R", "/elsewhere", "Z", "<STAGING>/a.v")
    assert xr.normalize_argv(["/usr/bin/rocq", "a.v"], staging_root="/s", rocq=xr.h1_rocq())[0] == "/usr/bin/rocq"


# --- 5.5: row17_evidence ----------------------------------------------------------------------------------------------

OPERATION = "Corelib.Strings.PrimString.make"
DECLARATION = "Diag.example.decl_stopped"
GH_NO = {"argv": list(xr.GH_MERGED), "exit_status": 0, "stdout": "[]\n", "stderr": ""}


def _probe_output(stuck_names) -> str:
    """A capped probe run's output (constructed in PROBE.md's writer format): one declaration ended, one in progress
    whose last gc line holds its stuck constants."""
    w = ProbeLines()
    w.probe()
    w.phase_start("checking", cpu=1.0)
    w.decl_start("Diag.example.done", 0, cpu=1.0)
    w.decl_end("Diag.example.done", 0, wall_s=2.0)
    w.decl_start(DECLARATION, 1, cpu=3.0)
    w.gc("checking", DECLARATION, 1, stuck=[{"name": name, "by": "reducer-prim-no-denotation", "n": 7} for name in stuck_names])
    return w.text()


def _read(object_name, stuck_names=(OPERATION,), *, commit=HEAD, capped=True, sample=1):
    record = _record_bytes(object_name, commit=commit, time_cap=capped, sample=sample)
    return probe_read.read_or_refusal(_probe_output(stuck_names), "", record)


FORM = sorted(FORMS)[0]
FINAL = {"row": 8, "build_commit": HEAD, "run_dir": "gs://theorem-build-io/results/BET-2428/runs/x4-h1-r188-o/p/"}
PROBE_BUILD = {"commit": "4" * 40, "first_parent": HEAD}


def _evidence(object_name=FORM, final=FINAL, read=None, build=PROBE_BUILD, ancestry=GH_NO):
    read = _read(object_name) if read is None else read
    if isinstance(read, dict) and read.get("build_commit") == HEAD:
        read = {**read, "build_commit": build["commit"]}
    return xr.row17_evidence(object_name, final, read, build, BASE, ancestry=ancestry, forms=FORMS)


def test_row17_evidence_row1_gives_the_declaration_and_the_operation():
    result = _evidence()
    assert result.reason is None
    stop = result.evidence["operation_stop"]
    assert (stop["declaration"], stop["operation"]) == (DECLARATION, "PrimString.make")
    assert result.evidence["base_commit"] == BASE
    assert result.evidence["ancestry"] == {"argv": list(xr.GH_MERGED), "exit_status": 0, "answer": "no", "stdout": "[]\n"}
    assert stop["quoted"].startswith('BET2428-PROBE {"ev":"gc"') and OPERATION in stop["quoted"]


@pytest.mark.parametrize(
    ("case", "kwargs", "reason"),
    [("row2", {"build": {"commit": "4" * 40, "first_parent": F}}, "evidence of another commit"),
     ("row3", {"read": "another"}, "evidence of another object"),
     ("row4", {"read": "no-op"}, "stops for another cause"),
     ("row5", {"object_name": "total"}, "not a form of row 17"),
     ("row6", {"ancestry": {"argv": ["git", "merge-base", "--is-ancestor", "5" * 40, BASE], "exit_status": 0,
                            "stdout": "", "stderr": ""}}, "BET-2433 merged"),
     ("row7-refused", {"read": "refused"}, "no evidence"),
     ("row7-none", {"read": "none"}, "no evidence"),
     ("row8", {"final": {**FINAL, "row": 1}}, "inside"),
     ("row9", {"final": {**FINAL, "row": 3}}, "accepted")],
    ids=lambda value: value if isinstance(value, str) and value.startswith("row") else "",
)
def test_row17_evidence(case, kwargs, reason):
    kwargs = dict(kwargs)
    reads = {"another": lambda: _read(sorted(FORMS)[1]), "no-op": lambda: _read(FORM, ("Corelib.Init.Nat.add",)),
             "refused": lambda: probe_read.read_or_refusal("no probe line\n", "", _record_bytes(FORM)),
             "none": lambda: None}
    if kwargs.get("read") in reads:
        kwargs["read"] = reads[kwargs["read"]]()
        if kwargs["read"] is None:
            assert xr.row17_evidence(FORM, FINAL, None, PROBE_BUILD, BASE, ancestry=GH_NO, forms=FORMS) == xr.Row17(None, reason)
            return
    if kwargs.get("object_name") == "total":
        kwargs["object_name"] = next(name for name in NAMES if name.startswith(min(FORMS)) and name.endswith("_ca_total"))
    assert _evidence(**kwargs) == xr.Row17(None, reason)


def test_row17_evidence_a_merged_answer_of_no_and_a_failed_command():
    no = {"argv": ["git", "merge-base", "--is-ancestor", "5" * 40, BASE], "exit_status": 1, "stdout": "", "stderr": ""}
    assert _evidence(ancestry=no).reason is None
    failed = {**no, "exit_status": 128, "stderr": "fatal: Not a valid commit name 5555\n"}
    with pytest.raises(xr.Stopped, match="exited 128: fatal: Not a valid commit name 5555$"):
        _evidence(ancestry=failed)
    gh_failed = {**GH_NO, "exit_status": 1, "stderr": "HTTP 502"}
    with pytest.raises(xr.Stopped, match="exited 1: HTTP 502$"):
        _evidence(ancestry=gh_failed)
    with pytest.raises(xr.Refused, match="not the base commit"):
        _evidence(ancestry={**no, "argv": ["git", "merge-base", "--is-ancestor", "5" * 40, "6" * 40]})


SCHEDULE_EVIDENCE_ROWS = ("samples 1, 2 and 3: each evidence names its run and sample", "a read without its sample",
                          "a read whose sample is not its run id's", "a read whose run id is of another form")


@pytest.mark.parametrize("row", SCHEDULE_EVIDENCE_ROWS)
def test_schedule_record_evidence(row):
    """plan.md v23, the row of ``x4_record.row17_evidence``, its sample part: row 1's evidence names the probe run's
    exact run id and sample index, and its output location is that run's; a read that does not name one run id with
    its own sample index gives no evidence (5.5 row 7). The reads are ``probe_read``'s over ``check_run.record_doc``'s
    records of samples 1, 2 and 3 of one probe run."""
    base = check_run.run_id(HEAD, FORM, "object", None, "none", 19780, sample=1)
    if row.startswith("samples 1, 2 and 3"):
        stops = [_evidence(read=_read(FORM, sample=sample)).evidence["operation_stop"] for sample in (1, 2, 3)]
        runs = [base, base + "-sample2", base + "-sample3"]
        assert [(stop["run_id"], stop["sample"]) for stop in stops] == list(zip(runs, (1, 2, 3)))
        assert [stop["location"] for stop in stops] == [
            f"gs://theorem-build-io/results/BET-2428/bench/run-dirs/{run}/bet2428-bench-check-0123456789ab-x7k2p/output.txt"
            for run in runs]
        assert {(stop["declaration"], stop["operation"]) for stop in stops} == {(DECLARATION, "PrimString.make")}
        return
    read = _read(FORM, sample=2)
    if row == "a read without its sample":
        read = {key: value for key, value in read.items() if key != "sample"}
    elif row == "a read whose sample is not its run id's":
        read = {**read, "sample": 3}
    else:
        read = {**read, "run_id": base + "-sample02"}
    assert _evidence(read=read) == xr.Row17(None, "no evidence")


NATIVE_CAPTURES = ("gc-request25/gc-full-Conv.cap.stderr", "rows-request25/S7-nested-Conv.stderr",
                   "rows-request25/S6-direct-Cumul.stderr")


@pytest.mark.parametrize("capture", NATIVE_CAPTURES)
def test_row17_evidence_gives_no_evidence_for_a_standalone_native_fold(capture):
    """plan.md v27: ``probe_read.read_native_capture`` reads a native capture's probe lines without a record, so its
    result names no run id, sample, run directory, output location or verdict, and ``row17_evidence`` gives it no
    evidence (5.5 row 7), even with the object added. The fold still keeps the oracle's original fuel site. The
    captures are the private store's real ones (``probe/schedule-v3/``); no record is made for them."""
    fold = probe_read.read_native_capture((schedule_captures() / capture).read_text(encoding="utf-8"))
    assert set(fold) == {"format", "declarations", "phases", "open_phases", "gc_lines", "lost_lines"}
    assert _evidence(read=fold) == xr.Row17(None, "no evidence")
    assert _evidence(read={**fold, "object": FORM}) == xr.Row17(None, "no evidence")
    sites = [attempt["why"] for decl in fold["declarations"] for conversion in decl["conversions"]
             for attempt in conversion["attempts"] if attempt["answer"] == "fuel"]
    expected = [] if capture.startswith("gc-") else [
        "schedule-original-site" if "nested" in capture else "schedule-direct-site"]
    assert sites == expected


# --- 5.7: check_record ------------------------------------------------------------------------------------------------


class ObjectOutcome(NamedTuple):
    """The result of BET-2432's ``goal.object_outcome`` (plan v9, section 3.5): ``row``, ``outcomes``, ``reason``,
    ``evidence``."""

    row: int
    outcomes: tuple
    reason: str | None
    evidence: dict | None


def _f_row(name):
    row = ROWS[name]
    return {"verdict": row["verdict"]["verdict"], "wall_seconds": row["wall_seconds"], "cpu_seconds": row["cpu_seconds"],
            "memory_peak_bytes": row["memory_peak_bytes"], "job": row["job"],
            "run_dir": f"gs://theorem-build-io/results/BET-1402/runs/{row['run_id']}/{row['pod']}/",
            "instance_type": row["instance_type"]}


def _head_row(name, index):
    return {"verdict": "accepted", "wall_seconds": 100.0 + index, "cpu_seconds": 99.0 + index, "memory_peak_bytes": 2 << 30,
            "job": f"x4-batch-{index:04d}", "run_dir": f"gs://theorem-build-io/results/BET-2428/runs/x4-h1-o{index:02d}/p/",
            "instance_type": "n2-highmem-80"}


SLOW_EXCLUDED = [name for name in CAPPED if name not in FORMS][0]
SLOW_FIXED = [name for name in CAPPED if name not in FORMS][1]


def _project_files():
    import subprocess

    done = subprocess.run(["git", "-C", str(BENCH.parent), "show", f"{F}:test-suite/_RocqProject.in"], capture_output=True,
                          text=True, timeout=60, stdin=subprocess.DEVNULL)
    assert done.returncode == 0, done.stderr
    return xr.rocq_project_files(done.stdout)


PROJECT = _project_files()


def _entry(name, index):
    entry = {"f_row": _f_row(name), "head_row": _head_row(name, index), "outcome": {"row": 1, "outcomes": ["inside"]},
             "cause": None, "price": None, "issue": None, "cause_class": None, "r1_causes": [], "base_run": None}
    if name in CAPPED:
        entry["r1_causes"] = [{"cause": f"measured: the machine's steps in the slowest declaration of {index}", "fixed": False}]
        entry["base_run"] = {"outcome_row": 1, "run_dir": f"gs://theorem-build-io/results/BET-2428/runs/base-o{index:02d}/p/"}
    if name in FORMS:
        entry.update(outcome={"row": 17, "outcomes": ["stops at an operation of BET-2433"]}, cause="PrimString.make",
                     price={"agent_hours": 0, "basis": "BET-2433 carries it"}, issue="BET-2433", cause_class="row 17",
                     base_run=None)
    if name == SLOW_EXCLUDED:
        entry.update(outcome={"row": 8, "outcomes": ["outside: time"]}, cause="the quoter's sharing", base_run=None,
                     price={"agent_hours": 24, "basis": "BET-64 cost node A(c)"}, issue="none", cause_class="quoter")
    if name == SLOW_FIXED:
        entry["base_run"] = None
        entry["r1_causes"] = [{"cause": "the declaration loop's check_fresh", "fixed": True, "test_suite_file": "test-suite/bug441.v",
                               "f_log": "gs://theorem-build-io/results/BET-2428/bench/build-outputs/f-test/build.log",
                               "head_log": "gs://theorem-build-io/results/BET-2428/bench/build-outputs/h-test/build.log",
                               "f_past_timeout": True, "head_inside_timeout": True}]
    return entry


def _passing_record():
    return {
        "format": 1, "head_commit": HEAD, "base_commit": BASE, "sibling_merges": {"BET-2427": "7" * 40, "BET-2433": "none"},
        "drivers_commit": "8" * 40,
        "print_assumptions": {"F": "results/BET-1402/w5/guard-axioms/F-H1-r2/", "head": "results/BET-2428/bench/guard-axioms/h/"},
        "extraction_directives": "none",
        "pod_hours": {"drivers": 250.5, "pre_drivers": 140.25, "pre_drivers_pods": 300,
                      "spec_estimate": 300, "projection": 359.7,
                      "projection_reason": "The same-suspension stage reserves at least 84.24 pod-hours.",
                      "x4_price": 250.5},
        "objects": {name: _entry(name, index) for index, name in enumerate(NAMES)},
    }


def _source_runs():
    """Independent source evidence, keyed by local read path, never by the report being checked."""
    runs = {}
    answer = bet1402.load("manifests").PEAKS_ANSWER
    for index, name in enumerate(NAMES):
        row, outcomes = 1, ("inside",)
        if name in FORMS:
            row, outcomes = 17, ("stops at an operation of BET-2433",)
        elif name == SLOW_EXCLUDED:
            row, outcomes = 8, ("outside: time",)
        local = str(Path(f"/fixture/head/o{index:02d}").resolve())
        runs[local] = ObjectOutcome(row, outcomes, None, {
            "run": local,
            "subject": {"kind": "answer", "answer": answer, "object": name},
            "identity": {"checker": "X4", "commit": HEAD},
        })
    return runs


def _source_outcome(sources=None):
    by_run = _source_runs() if sources is None else copy.deepcopy(sources)

    def object_outcome(run_dir, *, pins, answers, cases, jobs_dir, baseline, goal_window_seconds, goal_memory_bytes,
                       special_evidence=None, bet2433=None):
        assert (goal_window_seconds, goal_memory_bytes) == (9_890, 126_976_000_000)
        return copy.deepcopy(by_run[str(Path(run_dir).resolve())])

    return object_outcome


def _inputs():
    return {name: {"run_dir": f"/fixture/head/o{index:02d}",
                   "source_run_dir": f"gs://theorem-build-io/results/BET-2428/runs/x4-h1-o{index:02d}/p/",
                   "expected_checker": "X4", "pins": {}, "answers": {}, "cases": {}, "jobs_dir": "jobs",
                   "baseline": None, "goal_window_seconds": 9_890, "goal_memory_bytes": 126_976_000_000}
            for index, name in enumerate(NAMES)}


def _check(record, *, outcome=None, inputs=None, diff="f-against-f", drivers=250.5, pre=140.25):
    return xr.check_record(
        record, OBJECTS, object_outcome=outcome if outcome is not None else _source_outcome(),
        outcome_inputs=_inputs() if inputs is None else inputs,
        drivers_hours=lambda: drivers, pre_drivers_hours=lambda: pre, diff_text=_diff(diff), rocq_project_files=PROJECT)


def test_check_record_first_run_over_f_rows_and_no_head_rows_refuses_all_60():
    record = _passing_record()
    for entry in record["objects"].values():
        entry["head_row"] = None
    refusals = _check(record)
    assert refusals == tuple(f"{name}: no head row" for name in NAMES)


def test_check_record_row1_passes():
    record = _passing_record()
    assert (len(ACCEPTED), len(CAPPED), len(FORMS)) == (45, 15, 3)
    assert _check(record) == ()


def _changed(change) -> tuple:
    record = _passing_record()
    change(record)
    return _check(record)


def test_check_record_row2_no_f_row():
    name = NAMES[5]
    assert _changed(lambda r: r["objects"].pop(name)) == (f"{name}: no F row (table row 16: the record stops)",)
    assert _changed(lambda r: r["objects"][name].update(f_row=None)) == (f"{name}: no F row (table row 16: the record stops)",)


def test_check_record_row3_no_head_row_or_a_field_absent():
    name = ACCEPTED[0]
    assert _changed(lambda r: r["objects"][name].update(head_row=None)) == (f"{name}: no head row",)
    assert _changed(lambda r: r["objects"][name]["head_row"].pop("cpu_seconds")) == (f"{name}: its head row has no cpu_seconds",)
    assert _changed(lambda r: r["objects"][name]["head_row"].update(job="")) == (f"{name}: its head row has no job",)


@pytest.mark.parametrize("field", ["cause", "price", "issue"])
def test_check_record_row4_not_inside_with_no_cause_price_or_issue(field):
    refusals = _changed(lambda r: r["objects"][SLOW_EXCLUDED].update({field: None}))
    assert refusals == (f"{SLOW_EXCLUDED}: not inside, with no cause, no price with its basis, or no issue field",)
    no_basis = _changed(lambda r: r["objects"][SLOW_EXCLUDED].update(price={"agent_hours": 24, "basis": ""}))
    assert no_basis == refusals


def test_check_record_row4_numeric_overflow_agent_hours():
    """A price whose ``agent_hours`` is a JSON integer that no float holds is no price: row 4's refusal, never an
    ``OverflowError``."""
    refusals = _changed(lambda r: r["objects"][SLOW_EXCLUDED]["price"].update(agent_hours=10 ** 400))
    assert refusals == (f"{SLOW_EXCLUDED}: not inside, with no cause, no price with its basis, or no issue field",)


def test_check_record_row5_one_of_the_15_with_no_r1_cause():
    name = CAPPED[0]
    assert _changed(lambda r: r["objects"][name].update(r1_causes=[])) == (f"{name}: one of the 15 with no R1 cause",)


@pytest.mark.parametrize(
    ("change", "refusal"),
    [(lambda r: r.update(head_commit=None), "no head commit"),
     (lambda r: r.update(base_commit="x"), "no base commit"),
     (lambda r: r.update(sibling_merges={}), "no sibling merges"),
     (lambda r: r.update(drivers_commit=None), "no drivers commit"),
     (lambda r: r["print_assumptions"].pop("F"), "no Print Assumptions at F"),
     (lambda r: r["print_assumptions"].update(head=""), "no Print Assumptions at head"),
     (lambda r: r.update(extraction_directives=None), "no extraction-directive list"),
     (lambda r: r.update(pod_hours=None), "no pod-hours"),
     (lambda r: r["pod_hours"].update(drivers=250.6, x4_price=250.6),
      "pod-hours: the record's drivers figure 250.6 differs from the drivers' submit.ledger_hours (250.5)"),
     (lambda r: r["pod_hours"].update(pre_drivers=140.0),
      "pod-hours: the record's pre-drivers figure 140.0 differs from budget_snapshot's spent hours (140.25)"),
     (lambda r: r["pod_hours"].update(drivers=10 ** 400), "no pod-hours"),
     (lambda r: r["pod_hours"].update(pre_drivers=10 ** 400), "no pod-hours")],
    ids=["head-commit", "base-commit", "sibling-merges", "drivers-commit", "assumptions-f", "assumptions-head",
         "directives", "pod-hours", "drivers-hours", "pre-drivers-hours", "numeric_overflow-drivers-hours",
         "numeric_overflow-pre-drivers-hours"],
)
def test_check_record_row6_the_header(change, refusal):
    assert _changed(change) == (refusal,)


def test_check_record_row6_drivers_below_pre_drivers_less_a_second_a_pod():
    record = _passing_record()
    record["pod_hours"].update(drivers=140.0, x4_price=140.0)
    assert _check(record, drivers=140.0) == (
        "pod-hours: the drivers' figure 140.0 is below the pre-drivers figure 140.25 less one second a pre-drivers pod (300 pods)",)
    record["pod_hours"]["pre_drivers_pods"] = 900  # 900 s = 0.25 h: at the limit
    assert _check(record, drivers=140.0) == ()


def test_check_record_row7_an_outcome_other_than_object_outcomes():
    name = ACCEPTED[3]
    record = _passing_record()
    record["objects"][name]["outcome"] = {"row": 2, "outcomes": ["inside"]}
    assert _check(record) == (
        f"{name}: its outcome (row 2) differs from object_outcome over its run's own read (row 1)",)


def test_check_record_row8_an_object_not_among_the_60():
    def add(record):
        record["objects"]["Not_an_r188_object"] = _entry(ACCEPTED[0], 99)

    assert _changed(add) == ("Not_an_r188_object: not one of the 60 objects",)


@pytest.mark.parametrize("klass", [None, "slow"], ids=["no-class", "not-one-of-eight"])
def test_check_record_row9_not_inside_with_no_or_another_class(klass):
    assert _changed(lambda r: r["objects"][SLOW_EXCLUDED].update(cause_class=klass)) == (
        f"{SLOW_EXCLUDED}: not inside, with cause_class {klass!r}, not one of the eight",)


def test_check_record_row10_fixable_is_refused():
    assert _changed(lambda r: r["objects"][SLOW_EXCLUDED].update(cause_class="fixable")) == (
        f"{SLOW_EXCLUDED}: not inside for a cause R2 lets this change fix: R2 requires the fix",)


def test_check_record_row11_row_17_class_with_another_outcome():
    assert _changed(lambda r: r["objects"][SLOW_EXCLUDED].update(cause_class="row 17")) == (
        f"{SLOW_EXCLUDED}: cause_class row 17 with outcome row 8",)


@pytest.mark.parametrize("klass", xr.EXCLUSIONS)
def test_check_record_row12_each_exclusion_with_cause_price_and_issue_passes(klass):
    assert _changed(lambda r: r["objects"][SLOW_EXCLUDED].update(cause_class=klass)) == ()


def test_check_record_row13_one_of_the_45_not_inside():
    name = ACCEPTED[7]

    def outside(record):
        record["objects"][name].update(outcome={"row": 3, "outcomes": ["outside: time"]}, cause="slower head",
                                       price={"agent_hours": 2, "basis": "a guess"}, issue="none")

    record = _passing_record()
    outside(record)
    sources = _source_runs()
    local = _inputs()[name]["run_dir"]
    sources[local] = sources[local]._replace(row=3, outcomes=("outside: time",))
    assert _check(record, outcome=_source_outcome(sources)) == (f"{name}: one of the 45, not inside: R3 holds each of them inside",)


def test_check_record_rows_14_and_15_a_fixed_cause_and_its_case():
    """Row 15's first case: a record with a fixed cause and no test-suite case is refused; then row 14 passes."""
    cause = _passing_record()["objects"][SLOW_FIXED]["r1_causes"][0]["cause"]
    refusal = (f"{SLOW_FIXED}: the fixed cause {cause!r} has no test-suite file listed in _RocqProject.in at the head, "
               "or no F log past its Timeout and head log inside it",)
    for change in ({"test_suite_file": None}, {"test_suite_file": "test-suite/not_listed.v"}, {"f_log": None},
                   {"head_log": ""}, {"f_past_timeout": False}, {"head_inside_timeout": None}):
        assert _changed(lambda r: r["objects"][SLOW_FIXED]["r1_causes"][0].update(change)) == refusal, change
    assert _check(_passing_record()) == ()


def test_check_record_row16_inside_with_nothing_fixed_and_no_base_run():
    name = next(n for n in CAPPED if n not in FORMS and n not in (SLOW_EXCLUDED, SLOW_FIXED))
    assert _changed(lambda r: r["objects"][name].update(base_run=None)) == (
        f"{name}: inside with no cause marked fixed and no run at the base commit that is inside",)
    assert _changed(lambda r: r["objects"][name]["base_run"].update(outcome_row=8)) == (
        f"{name}: inside with no cause marked fixed and no run at the base commit that is inside",)


def test_check_record_row17_inside_by_the_base_run_passes():
    name = next(n for n in CAPPED if n not in FORMS and n not in (SLOW_EXCLUDED, SLOW_FIXED))
    record = _passing_record()
    assert record["objects"][name]["base_run"]["outcome_row"] == 1 and _check(record) == ()


DIRECTIVE = 'Extract Inlined Constant PCUICCallByNeedEta.cbn_memo_find => "Cbn_memo.find".'


def test_check_record_row18_the_listed_directives_are_the_diffs():
    record = _passing_record()
    record["extraction_directives"] = [{"directive": DIRECTIVE, "test_file": "test-suite/trans_memo_cbn_find.v"}]
    assert _check(record, diff="add-directive") == ()


_ADDED = f"extraction directive {DIRECTIVE!r} is added by the diff"


@pytest.mark.parametrize(
    ("listed", "diff", "refusals"),
    [("none", "add-directive", (f"{_ADDED}, and the record lists none",)),
     ([], "add-directive", (f"{_ADDED} and not listed",)),
     ([{"directive": DIRECTIVE, "test_file": "test-suite/trans_memo_cbn_find.v"}], "f-against-f",
      (f"extraction directive {DIRECTIVE!r} is listed and not added by the diff",
       f"extraction directive {DIRECTIVE!r} names no test-suite/*.v file that the diff adds ('test-suite/trans_memo_cbn_find.v')")),
     ([{"directive": DIRECTIVE, "test_file": "test-suite/trans_memo_reset.v"}], "add-directive",
      (f"extraction directive {DIRECTIVE!r} names no test-suite/*.v file that the diff adds ('test-suite/trans_memo_reset.v')",))],
    ids=["none-where-added", "left-out", "not-added", "no-test-file"],
)
def test_check_record_row19_a_list_other_than_the_diffs(listed, diff, refusals):
    record = _passing_record()
    record["extraction_directives"] = listed
    assert _check(record, diff=diff) == refusals


@pytest.mark.parametrize(
    ("field", "value", "refusal"),
    [
        *[pytest.param("spec_estimate", value, "pod-hours: spec_estimate must equal 300", id=f"estimate-{label}")
          for label, value in [
              ("null", None), ("empty", ""), ("blank", " "), ("299", 299), ("301", 301),
              ("bool", True), ("false", False), ("text", "300"), ("nan", float("nan")),
              ("inf", float("inf")), ("negative", -1), ("overflow", 10 ** 400), ("list", []), ("mapping", {}),
          ]],
        *[pytest.param(field, value, f"pod-hours: {field} must be a finite nonnegative number", id=f"{field}-{label}")
          for field in ("projection", "x4_price")
          for label, value in [
              ("null", None), ("empty", ""), ("blank", " "), ("text", "359.7"), ("bool", True),
              ("false", False), ("nan", float("nan")), ("inf", float("inf")), ("minus-inf", -float("inf")),
              ("negative", -1), ("overflow", 10 ** 400), ("list", []), ("mapping", {}),
          ]],
        *[pytest.param("projection_reason", value, "pod-hours: projection_reason must be nonblank text", id=f"reason-{label}")
          for label, value in [
              ("null", None), ("empty", ""), ("blank", " \t\n"), ("number", 84.24), ("bool", True),
              ("nan", float("nan")), ("inf", float("inf")), ("list", []), ("mapping", {}),
          ]],
    ],
)
def test_check_record_row21_invalid_cost_field(field, value, refusal):
    assert _changed(lambda r: r["pod_hours"].update({field: value})) == (refusal,)


@pytest.mark.parametrize(
    ("field", "refusal"),
    [
        ("spec_estimate", "pod-hours: spec_estimate must equal 300"),
        ("projection", "pod-hours: projection must be a finite nonnegative number"),
        ("projection_reason", "pod-hours: projection_reason must be nonblank text"),
        ("x4_price", "pod-hours: x4_price must be a finite nonnegative number"),
    ],
)
def test_check_record_row21_missing_cost_field(field, refusal):
    assert _changed(lambda r: r["pod_hours"].pop(field)) == (refusal,)


@pytest.mark.parametrize(
    ("actual", "price", "refusals"),
    [
        (250.5, 250.5, ()),
        (250.5, 300, ("pod-hours: x4_price 300 differs from actual drivers pod-hours (250.5)",)),
        (300, 300, ()),
        (300, 299.999, ("pod-hours: x4_price 299.999 differs from actual drivers pod-hours (300)",)),
        (300, 300.001, ("pod-hours: x4_price 300.001 differs from actual drivers pod-hours (300)",)),
        (250.5, 359.7, ("pod-hours: x4_price 359.7 differs from actual drivers pod-hours (250.5)",)),
        (250.5, 140.25, ("pod-hours: x4_price 140.25 differs from actual drivers pod-hours (250.5)",)),
    ],
)
def test_check_record_rows20_and22_price_uses_actual(actual, price, refusals):
    record = _passing_record()
    record["pod_hours"].update(drivers=actual, x4_price=price)
    assert _check(record, drivers=actual) == refusals


@pytest.mark.parametrize("projection", [0, 359.7, 400, 10 ** 300])
@pytest.mark.parametrize("estimate", [300, 300.0])
def test_check_record_row20_projection_is_not_pinned(projection, estimate):
    assert _changed(lambda r: r["pod_hours"].update(projection=projection, spec_estimate=estimate)) == ()


def test_check_record_refuses_another_objects_json_and_reports_a_failed_injected_reader():
    with pytest.raises(xr.Refused, match="objects.json is not sha256"):
        xr.check_record({}, b"{}", object_outcome=None, outcome_inputs={}, drivers_hours=None, pre_drivers_hours=None,
                        diff_text="", rocq_project_files=PROJECT)
    record = _passing_record()

    def broken(run_dir, **kwargs):
        raise OSError("the run directory is gone")

    refusals = _check(record, outcome=broken)
    assert refusals[0] == f"{NAMES[0]}: object_outcome over its run's own read failed: OSError: the run directory is gone"
    assert len(refusals) == 60


def test_check_record_successful_a_cannot_prove_a_report_naming_failed_b():
    name = ACCEPTED[0]
    record = _passing_record()
    sources = _source_runs()
    local = _inputs()[name]["run_dir"]
    failed = f"/fixture/failed/{Path(local).name}"
    sources[failed] = sources[local]._replace(row=6, outcomes=("wrong verdict",),
                                             evidence={**sources[local].evidence, "run": failed})
    record["objects"][name]["head_row"]["run_dir"] = "gs://theorem-build-io/results/BET-2428/runs/failed/p/"
    assert _check(record, outcome=_source_outcome(sources)) == (
        f"{name}: object_outcome source_run_dir differs from the reported head run",)
    inputs = _inputs()
    inputs[name].update(run_dir=failed, source_run_dir=record["objects"][name]["head_row"]["run_dir"])
    assert _check(record, outcome=_source_outcome(sources), inputs=inputs) == (
        f"{name}: its outcome (row 1) differs from object_outcome over its run's own read (row 6)",)


@pytest.mark.parametrize(("field", "value", "reason"), [
    ("run", "/fixture/elsewhere/o00", "run provenance differs from the selected local read"),
    ("subject", {"kind": "answer", "answer": "other", "object": "Diag_other"}, "subject provenance differs from the reported object"),
    ("identity", {"checker": "Other", "commit": HEAD}, "checker provenance differs from the selected checker"),
    ("identity", {"checker": "X4", "commit": F}, "commit provenance differs from head_commit"),
    ("identity", None, "no identity provenance"),
    ("subject", None, "no subject provenance"),
    ("run", None, "no run provenance"),
])
def test_check_record_binds_returned_source_provenance(field, value, reason):
    name = ACCEPTED[0]
    sources = _source_runs()
    local = _inputs()[name]["run_dir"]
    sources[local].evidence[field] = value
    assert _check(_passing_record(), outcome=_source_outcome(sources)) == (f"{name}: object_outcome {reason}",)


@pytest.mark.parametrize("evidence", [None, [], {}, {"run": 3}])
def test_check_record_refuses_malformed_or_absent_provenance(evidence):
    name = ACCEPTED[0]
    sources = _source_runs()
    local = _inputs()[name]["run_dir"]
    sources[local] = sources[local]._replace(evidence=evidence)
    reason = "no evidence provenance" if not isinstance(evidence, dict) else "no run provenance"
    assert _check(_passing_record(), outcome=_source_outcome(sources)) == (f"{name}: object_outcome {reason}",)


def test_check_record_names_upstream_failure_when_identity_was_unavailable():
    name = ACCEPTED[0]
    sources = _source_runs()
    local = _inputs()[name]["run_dir"]
    evidence = sources[local].evidence
    del evidence["identity"]
    sources[local] = ObjectOutcome(13, ("no comparison row",), "record is malformed", evidence)
    assert _check(_passing_record(), outcome=_source_outcome(sources)) == (
        f"{name}: object_outcome row 13 (record is malformed): no identity provenance",)


@pytest.mark.parametrize("field", ["source_run_dir", "expected_checker"])
def test_check_record_requires_explicit_download_mapping_and_checker(field):
    name = ACCEPTED[0]
    inputs = _inputs()
    del inputs[name][field]
    assert _check(_passing_record(), inputs=inputs) == (f"{name}: no {field} for its head run",)


def test_check_record_local_paths_bind_by_resolved_location():
    name = ACCEPTED[0]
    inputs = _inputs()
    record = _passing_record()
    local = Path(inputs[name]["run_dir"])
    record["objects"][name]["head_row"]["run_dir"] = str(local / ".." / local.name)
    del inputs[name]["source_run_dir"]
    assert _check(record, inputs=inputs) == ()


def test_check_record_an_explicit_mapping_cannot_replace_a_reported_local_run():
    name = ACCEPTED[0]
    record = _passing_record()
    inputs = _inputs()
    record["objects"][name]["head_row"]["run_dir"] = "/fixture/failed/o00"
    inputs[name]["source_run_dir"] = "/fixture/failed/o00"
    assert _check(record, inputs=inputs) == (
        f"{name}: object_outcome run_dir differs from the reported local head run",)


@pytest.mark.parametrize("field", ["kind", "answer", "object"])
def test_check_record_binds_each_subject_component(field):
    name = ACCEPTED[0]
    sources = _source_runs()
    local = _inputs()[name]["run_dir"]
    sources[local].evidence["subject"][field] = "Diag_other"
    assert _check(_passing_record(), outcome=_source_outcome(sources)) == (
        f"{name}: object_outcome subject provenance differs from the reported object",)


