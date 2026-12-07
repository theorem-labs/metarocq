#!/usr/bin/env python3
"""BET-2428's probe hooks in F's extracted OCaml (branch bet-2428/preforce-census only; plan v31, G1 census).

``python3 probe_patch.py <src dir>`` rewrites the extracted modules of ``<src dir>`` so that they call
``Bet2428_probe`` (``src/bet2428_probe.ml``), which prints the lines of ``bench/PROBE.md`` (format 4). Every hook
prints and returns: it changes no value of the checker. The pre-force census observer ``bet2428_preforce_observe``
is written into ``pCUICCallByNeedEta.ml`` next to F's ``cbn_slot_same``, its signature into
``pCUICCallByNeedEta.mli``, and its one call into the unequal-address arm of ``cbn_conv_slot``, before that arm's
unchanged tail call. ``clean_extraction.sh`` runs this patch after each extraction and on each later build.

Each rewrite replaces one text by another in one file. Before anything is written, every rewrite of every file is
checked on the files as they are:

- the text to rewrite is found exactly once and its result nowhere: the rewrite is made (an extraction);
- the text to rewrite is found only inside its result, and the result exactly once: the rewrite is already made (a
  later build of a patched tree);
- any other count refuses, and so do a missing file, a file in which some rewrites are made and others are not, a
  tree in which the rewrites of some files are made and those of others are not, and a rewrite whose ``requires``
  text (a declaration it relies on, such as the constructors it lists) is not found exactly once.

A refusal writes nothing, prints ``probe_patch: refused: <reason>`` and exits 1, so the build stops; the probe
build never runs without a hook. Exit 0 prints one line per rewrite, ``made`` or ``already made``. Each file is
replaced through a temporary file in the same directory.

The texts are F's extraction (commit 66799c56d6f7). Tested by ``bench/test_probe_patch.py`` over F's real files.
"""

from __future__ import annotations

import os
import sys
from pathlib import Path
from typing import NamedTuple


class Rewrite(NamedTuple):
    file: str  # the extracted file, in the src directory (lower-cased by clean_extraction.sh)
    function: str  # the top-level function the text is in
    name: str  # what the hook does (printed, and named in a refusal)
    before: str
    after: str
    requires: str = ""  # a text of the same file that the rewrite relies on, found exactly once


class Refused(Exception):
    """A rewrite or a file is not in a state the patch can write or accept: the message says which."""


# ---------------------------------------------------------------------------------------------------- the rewrites

_PHASES = Rewrite(
    file="safeTemplateCheckerEta.ml",
    function="infer_and_print_template_program",
    name="phases translation and checking",
    before="""\
  let p' = trans_program p in
  (match infer_translated_program cf guard p' _UU03c6_ with
""",
    after="""\
  let p' = Bet2428_probe.phase "translation" (fun () -> trans_program p) in
  (match
     Bet2428_probe.phase "checking" (fun () ->
       infer_translated_program cf guard p' _UU03c6_)
   with
""",
)

_DECLS = Rewrite(
    file="pCUICSafeCheckerEta.ml",
    function="check_wf_decls",
    name="declaration start, steps and end",
    before="""\
    (Obj.magic check_wf_decls cf x_impl univs retro decls1) (fun x ->
    bind envcheck_monad (Obj.magic check_fresh cf x_impl (fst d0) decls1)
      (fun _ ->
      let udecl = universes_decl_of_decl (snd d0) in
      bind envcheck_monad
        (Obj.magic make_abstract_env_ext cf x_impl x (fst d0) udecl)
        (fun x' ->
        bind envcheck_monad
          (Obj.magic check_wf_decl cf x_impl x x' (fst d0) (snd d0))
          (fun _ ->
          bind envcheck_monad
            (Obj.magic check_prim_op_decl cf x_impl x' (fst d0) (snd d0))
            (fun _ ->
            ret envcheck_monad
              (abstract_env_add_decl cf
                (abstract_env_impl_abstract_env_struct cf x_impl) x (fst d0)
                (snd d0)))))))
""",
    after="""\
    (Obj.magic check_wf_decls cf x_impl univs retro decls1) (fun x ->
    let bet2428_r =
    bind envcheck_monad
      (Bet2428_probe.decl_start (fst d0) decls1;
       Bet2428_probe.fresh_done
         (Obj.magic check_fresh cf x_impl (fst d0) decls1))
      (fun _ ->
      Bet2428_probe.decl_step Bet2428_probe.Make_abstract_env_ext;
      let udecl = universes_decl_of_decl (snd d0) in
      bind envcheck_monad
        (Obj.magic make_abstract_env_ext cf x_impl x (fst d0) udecl)
        (fun x' ->
        Bet2428_probe.decl_step Bet2428_probe.Check_wf_decl;
        bind envcheck_monad
          (Obj.magic check_wf_decl cf x_impl x x' (fst d0) (snd d0))
          (fun _ ->
          Bet2428_probe.decl_step Bet2428_probe.Check_prim_op_decl;
          bind envcheck_monad
            (Obj.magic check_prim_op_decl cf x_impl x' (fst d0) (snd d0))
            (fun _ ->
            ret envcheck_monad
              (abstract_env_add_decl cf
                (abstract_env_impl_abstract_env_struct cf x_impl) x (fst d0)
                (snd d0)))))) in
    Bet2428_probe.decl_end
      (match bet2428_r with CorrectDecl _ -> true | EnvError _ -> false);
    bet2428_r)
""",
)

_CONVERT = Rewrite(
    file="pCUICTypeCheckerEta.ml",
    function="convert",
    name="conversion stages and outcome",
    before="""\
let convert cf x_type x cO le _UU0393_ t0 u =
  if inspect
       (eqb_term_upto_univ_napp
         (abstract_env_compare_universe cf
           (abstract_env_impl_abstract_env_struct cf x_type) x)
         (abstract_env_compare_sort cf
           (abstract_env_impl_abstract_env_struct cf x_type) x)
         (abstract_env_compare_global_instance cf x_type x) le O t0 u)
  then Checked_c __
  else if inspect (cbn_conv cf x_type x le _UU0393_ t0 u)
       then Checked_c __
       else (match inspect (oracle_conv cf cO x_type x _UU0393_ le t0 u) with
             | Some c ->
               (match conv_error_fuel c with
                | Some s -> Refused_c (NotEnoughFuel s)
                | None ->
                  let t' =
                    match hnf cf x_type x _UU0393_ t0 with
                    | Some t' -> t'
                    | None -> t0
                  in
                  let u' =
                    match hnf cf x_type x _UU0393_ u with
                    | Some u' -> u'
                    | None -> u
                  in
                  Refused_c (NotCumulSmaller (false, x, _UU0393_, t0, u, t',
                  u', c)))
             | None -> Checked_c __)
""",
    after="""\
let convert cf x_type x cO le _UU0393_ t0 u =
  Bet2428_probe.conv_begin t0 u;
  if inspect
       (eqb_term_upto_univ_napp
         (abstract_env_compare_universe cf
           (abstract_env_impl_abstract_env_struct cf x_type) x)
         (abstract_env_compare_sort cf
           (abstract_env_impl_abstract_env_struct cf x_type) x)
         (abstract_env_compare_global_instance cf x_type x) le O t0 u)
  then (Bet2428_probe.conv_ok (); Checked_c __)
  else if (Bet2428_probe.conv_to_machine ();
           inspect (cbn_conv cf x_type x le _UU0393_ t0 u))
       then (Bet2428_probe.conv_ok (); Checked_c __)
       else (match (Bet2428_probe.conv_to_oracle ();
                    inspect (oracle_conv cf cO x_type x _UU0393_ le t0 u)) with
             | Some c ->
               (match conv_error_fuel c with
                | Some s ->
                  Bet2428_probe.conv_refused_fuel t0 u;
                  Refused_c (NotEnoughFuel s)
                | None ->
                  let t' =
                    match hnf cf x_type x _UU0393_ t0 with
                    | Some t' -> t'
                    | None -> t0
                  in
                  let u' =
                    match hnf cf x_type x _UU0393_ u with
                    | Some u' -> u'
                    | None -> u
                  in
                  Bet2428_probe.conv_refused t0 u t' u';
                  Refused_c (NotCumulSmaller (false, x, _UU0393_, t0, u, t',
                  u', c)))
             | None -> Bet2428_probe.conv_ok (); Checked_c __)
""",
)

# The CbnCFail arm lists every constructor of [cbn_why] by its name. [requires] pins the type to these ten, so an
# extraction with another constructor refuses here instead of building a match that can fail at run time.
_MACHINE = Rewrite(
    file="pCUICCallByNeedEta.ml",
    function="cbn_run",
    name="machine answer, reason and steps",
    before="""\
   | CbnCOk x0 ->
     let (p, _) = x0 in let (b, _) = p in if b then CbnYes else CbnNoRule
   | CbnCFail w -> CbnFail w)
""",
    after="""\
   | CbnCOk x0 ->
     let (p, bet2428_s) = x0 in let (b, _) = p in
     Bet2428_probe.machine_ok b cbn_steps bet2428_s.cbn_st_steps;
     if b then CbnYes else CbnNoRule
   | CbnCFail w ->
     (if Bet2428_probe.on then
        match w with
        | CbnWDepth -> Bet2428_probe.machine_fail "CbnWDepth" None
        | CbnWSteps -> Bet2428_probe.machine_fail "CbnWSteps" (Some cbn_steps)
        | CbnWDangling -> Bet2428_probe.machine_fail "CbnWDangling" None
        | CbnWBusy -> Bet2428_probe.machine_fail "CbnWBusy" None
        | CbnWShape -> Bet2428_probe.machine_fail "CbnWShape" None
        | CbnWCtx -> Bet2428_probe.machine_fail "CbnWCtx" None
        | CbnWDelta -> Bet2428_probe.machine_fail "CbnWDelta" None
        | CbnWGcDangling -> Bet2428_probe.machine_fail "CbnWGcDangling" None
        | CbnWGcFuel -> Bet2428_probe.machine_fail "CbnWGcFuel" None
        | CbnWRoots -> Bet2428_probe.machine_fail "CbnWRoots" None);
     CbnFail w)
""",
    requires="""\
type cbn_why =
| CbnWDepth
| CbnWSteps
| CbnWDangling
| CbnWBusy
| CbnWShape
| CbnWCtx
| CbnWDelta
| CbnWGcDangling
| CbnWGcFuel
| CbnWRoots

""",
)

# The live count of the running conversion's machine steps: one test of a boolean and, when the probe is on, one
# increment of an int ref for each step that [cbn_tick] allows (the [Npos] branch), no allocation. [cbn_run]'s
# final steps (the rewrite above) are counted as before.
_TICK = Rewrite(
    file="pCUICCallByNeedEta.ml",
    function="cbn_tick",
    name="machine steps so far",
    before="""\
let cbn_tick s =
  match s.cbn_st_steps with
  | N0 -> None
  | Npos p ->
    Some { cbn_st_heap = s.cbn_st_heap; cbn_st_next = s.cbn_st_next;
""",
    after="""\
let cbn_tick s =
  match s.cbn_st_steps with
  | N0 -> None
  | Npos p ->
    if Bet2428_probe.on then Stdlib.incr Bet2428_probe.machine_ticks;
    Some { cbn_st_heap = s.cbn_st_heap; cbn_st_next = s.cbn_st_next;
""",
)

_DELTA_MEMO = Rewrite(
    file="pCUICCallByNeedEta.ml",
    function="cbn_delta",
    name="stuck machine: an axiom in the memo",
    before="""\
     | CbnDAxiom -> CbnCOk (None, s)
""",
    after="""\
     | CbnDAxiom -> Bet2428_probe.machine_stuck kn; CbnCOk (None, s)
""",
)

_DELTA_LOOKUP = Rewrite(
    file="pCUICCallByNeedEta.ml",
    function="cbn_delta",
    name="stuck machine: a constant with no body",
    before="""\
           | None ->
             CbnCOk (None,
""",
    after="""\
           | None ->
             Bet2428_probe.machine_stuck kn;
             CbnCOk (None,
""",
)

# The pre-force census (plan v31, G1 census; bench/PROBE.md, "The pre-force census"). The observer is written between
# the last arm of F's [cbn_slot_same] and F's [cbn_conv_term], whose local [cbn_conv_slot] calls it. The text to
# rewrite spans both, through the first lines of [cbn_conv_slot], so that an extraction where these definitions are
# apart or in another order refuses. The observer reads cells, compares code IDs, goff/nvals and address slots with
# F's own functions, and calls no conversion.
_PREFORCE_OBSERVER = Rewrite(
    file="pCUICCallByNeedEta.ml",
    function="bet2428_preforce_observe",
    name="pre-force census observer",
    before="""\
  | CbnSInl (_, _, _, _) -> false

(** val cbn_conv_term :
    checker_flags -> abstract_env_impl -> __ -> PCUICEnvironment.context ->
    nat -> cbn_fuel -> nat -> conv_pb -> cbn_env -> cbn_code -> cbn_env ->
    cbn_code -> cbn_root list -> cbn_state -> ((bool * cbn_root
    list) * cbn_state) cbn_res **)

let cbn_conv_term cf x_type x _UU0393_ nctx =
  let rec cbn_conv_slot d lvl le x1 x2 rs s =
    match d with
    | CbnFO -> CbnCFail CbnWDepth
    | CbnFS k ->
      let d0 = k () in
""",
    after="""\
  | CbnSInl (_, _, _, _) -> false

let bet2428_preforce_observe a1 a2 s =
  (* BET-2428's pre-force census, probe only (bench/PROBE.md, The pre-force census).
     cbn_conv_slot below calls it on its unequal-address arm, when Bet2428_probe.on, and then
     makes its unchanged tail call of cbn_conv_eval.  It reads the two cells with cbn_heap_get,
     compares their code IDs with cbn_same_id, their goff and nvals with reflect_nat, and at most
     Bet2428_probe.preforce_env_limit environment positions with cbn_slot_same, as F's
     cbn_conv_same_code and cbn_same_code_cells do.  It evaluates no term, keeps no value and
     changes no state; an exception it meets is counted as a fault by
     Bet2428_probe.preforce_failed, which raises only a critical one again. *)
  let kind = function
  | Some (CbnCSusp (_, _, _, _)) -> Bet2428_probe.Susp
  | Some (CbnCDone _) -> Bet2428_probe.Done
  | Some CbnCBusy -> Bet2428_probe.Busy
  | Some (CbnCFwd _) -> Bet2428_probe.Fwd
  | None -> Bet2428_probe.Missing
  in
  let rec walk i l1 l2 n =
    match l1 with
    | [] ->
      (match l2 with
       | [] ->
         (match n with
          | O -> Bet2428_probe.Free_same_id
          | S _ -> Bet2428_probe.Invalid_environment)
       | _ :: _ ->
         if Stdlib.(i < Bet2428_probe.preforce_env_limit)
         then Bet2428_probe.Invalid_environment
         else Bet2428_probe.Inspection_limit)
    | x1 :: l3 ->
      if Stdlib.(i >= Bet2428_probe.preforce_env_limit)
      then Bet2428_probe.Inspection_limit
      else (match l2 with
            | [] -> Bet2428_probe.Invalid_environment
            | x2 :: l4 ->
              (match n with
               | O -> Bet2428_probe.Invalid_environment
               | S m ->
                 if cbn_slot_same x1 x2
                 then walk Stdlib.(i + 1) l3 l4 m
                 else Bet2428_probe.Unknown_environment))
  in
  Bet2428_probe.preforce_enter ();
  (match
     let c1 = cbn_heap_get a1 s in
     let c2 = cbn_heap_get a2 s in
     (match c1 with
      | Some (CbnCSusp (vs1, n1, o1, k1)) ->
        (match c2 with
         | Some (CbnCSusp (vs2, n2, o2, k2)) ->
           Bet2428_probe.preforce_susp
             (if (&&) (reflect_nat o1 o2) (reflect_nat n1 n2)
              then (if cbn_same_id k1 k2
                    then walk 0 vs1 vs2 n1
                    else Bet2428_probe.Unknown_code)
              else Bet2428_probe.Shape_mismatch)
         | _ -> Bet2428_probe.preforce_pair Bet2428_probe.Susp (kind c2))
      | _ -> Bet2428_probe.preforce_pair (kind c1) (kind c2))
   with
   | () -> ()
   | exception e -> Bet2428_probe.preforce_failed e)

(** val cbn_conv_term :
    checker_flags -> abstract_env_impl -> __ -> PCUICEnvironment.context ->
    nat -> cbn_fuel -> nat -> conv_pb -> cbn_env -> cbn_code -> cbn_env ->
    cbn_code -> cbn_root list -> cbn_state -> ((bool * cbn_root
    list) * cbn_state) cbn_res **)

let cbn_conv_term cf x_type x _UU0393_ nctx =
  let rec cbn_conv_slot d lvl le x1 x2 rs s =
    match d with
    | CbnFO -> CbnCFail CbnWDepth
    | CbnFS k ->
      let d0 = k () in
""",
)

# The one call of the observer: the unequal-address arm of [cbn_conv_slot] (two address slots). With the probe off
# it costs one test of [Bet2428_probe.on]; on, the observer returns unit before the arm's tail call, which is F's.
# The equal-address arm (alias success) and the arms with an inline slot are F's, unchanged.
_PREFORCE_SLOT = Rewrite(
    file="pCUICCallByNeedEta.ml",
    function="cbn_conv_term",
    name="pre-force census visit",
    before="""\
          | CbnSAddr a2 ->
            if cbn_haddr_eqb a1 a2
            then CbnCOk ((true, rs), s)
            else cbn_conv_eval d0 lvl le x1 x2 rs s
""",
    after="""\
          | CbnSAddr a2 ->
            if cbn_haddr_eqb a1 a2
            then CbnCOk ((true, rs), s)
            else (if Bet2428_probe.on then bet2428_preforce_observe a1 a2 s;
                  cbn_conv_eval d0 lvl le x1 x2 rs s)
""",
)

# The observer's typed signature in the generated interface, for the native census harness (bench/preforce_probe).
_PREFORCE_INTERFACE = Rewrite(
    file="pCUICCallByNeedEta.mli",
    function="bet2428_preforce_observe",
    name="pre-force census observer signature",
    before="""\
val cbn_slot_same : cbn_slot -> cbn_slot -> bool

val cbn_conv_term :
  checker_flags -> abstract_env_impl -> __ -> PCUICEnvironment.context -> nat
  -> cbn_fuel -> nat -> conv_pb -> cbn_env -> cbn_code -> cbn_env -> cbn_code
  -> cbn_root list -> cbn_state -> ((bool * cbn_root list) * cbn_state)
  cbn_res
""",
    after="""\
val cbn_slot_same : cbn_slot -> cbn_slot -> bool

val bet2428_preforce_observe : cbn_haddr -> cbn_haddr -> cbn_state -> unit
(* BET-2428's pre-force census observer, probe only (bench/PROBE.md): cbn_conv_term's
   cbn_conv_slot calls it on its unequal-address arm when Bet2428_probe.on; the native census
   harness (bench/preforce_probe) calls it on states it builds. *)

val cbn_conv_term :
  checker_flags -> abstract_env_impl -> __ -> PCUICEnvironment.context -> nat
  -> cbn_fuel -> nat -> conv_pb -> cbn_env -> cbn_code -> cbn_env -> cbn_code
  -> cbn_root list -> cbn_state -> ((bool * cbn_root list) * cbn_state)
  cbn_res
""",
)

_REDUCER_NO_DENOTATION = Rewrite(
    file="pCUICSafeReduceEta.ml",
    function="_reduce_stack",
    name="stuck reducer: no denotation",
    before="""\
                              | None -> Some ((Coq_tConst (c, u)), _UU03c0_0))
""",
    after="""\
                              | None ->
                                Bet2428_probe.reducer_stuck
                                  Bet2428_probe.Prim_no_denotation c;
                                Some ((Coq_tConst (c, u)), _UU03c0_0))
""",
)

_REDUCER_NOT_LITERAL = Rewrite(
    file="pCUICSafeReduceEta.ml",
    function="_reduce_stack",
    name="stuck reducer: an argument not a literal",
    before="""\
                                 | None ->
                                   Some ((Coq_tConst (c, u)),
""",
    after="""\
                                 | None ->
                                   Bet2428_probe.reducer_stuck
                                     Bet2428_probe.Prim_not_literal c;
                                   Some ((Coq_tConst (c, u)),
""",
)

_REDUCER_PARTIAL = Rewrite(
    file="pCUICSafeReduceEta.ml",
    function="_reduce_stack",
    name="stuck reducer: fewer arguments than the arity",
    before="""\
                     else Some ((Coq_tConst (c, u)), _UU03c0_0)
""",
    after="""\
                     else (Bet2428_probe.reducer_stuck Bet2428_probe.Prim_partial c;
                           Some ((Coq_tConst (c, u)), _UU03c0_0))
""",
)

_REDUCER_AXIOM = Rewrite(
    file="pCUICSafeReduceEta.ml",
    function="_reduce_stack",
    name="stuck reducer: an axiom",
    before="""\
                   | None -> Some ((Coq_tConst (c, u)), _UU03c0_0)))
""",
    after="""\
                   | None ->
                     Bet2428_probe.reducer_stuck Bet2428_probe.Axiom c;
                     Some ((Coq_tConst (c, u)), _UU03c0_0)))
""",
)

REWRITES: tuple[Rewrite, ...] = (
    _PHASES,
    _DECLS,
    _CONVERT,
    _MACHINE,
    _TICK,
    _DELTA_MEMO,
    _DELTA_LOOKUP,
    _PREFORCE_OBSERVER,
    _PREFORCE_SLOT,
    _PREFORCE_INTERFACE,
    _REDUCER_NO_DENOTATION,
    _REDUCER_NOT_LITERAL,
    _REDUCER_PARTIAL,
    _REDUCER_AXIOM,
)

# ---------------------------------------------------------------------------------------------------- the patch


def _plan(text: bytes, rewrites: list[Rewrite]) -> tuple[bytes, list[str]]:
    """The patched text of one file and the state of each rewrite, or :class:`Refused`."""
    states = []
    for rw in rewrites:
        before, after = rw.before.encode(), rw.after.encode()
        if rw.requires:
            n_required = text.count(rw.requires.encode())
            if n_required != 1:
                raise Refused(
                    f"{rw.file}: rewrite {rw.name!r} in {rw.function}: the text it relies on is found {n_required} "
                    f"times (expected 1): {rw.requires.splitlines()[0]!r}"
                )
        n_before, n_after = text.count(before), text.count(after)
        if n_before == 1 and n_after == 0:
            text = text.replace(before, after)
            states.append("made")
        elif n_after == 1 and n_before == after.count(before):
            states.append("already made")
        else:
            raise Refused(
                f"{rw.file}: rewrite {rw.name!r} in {rw.function}: the text to rewrite is found {n_before} times "
                f"and its result {n_after} times (an extraction has 1 and 0; a patched file has the result once and "
                f"the text only inside it)"
            )
    if len(set(states)) > 1:
        made = [rw.name for rw, state in zip(rewrites, states) if state == "already made"]
        raise Refused(f"{rewrites[0].file}: partly patched: only {made} are already made; extract again")
    return text, states


def plan(src: Path, rewrites: tuple[Rewrite, ...] = REWRITES) -> list[tuple[Path, bytes, bytes, list[str]]]:
    """For each file: its path, its text, its patched text and the state of each of its rewrites; nothing written."""
    by_file: dict[str, list[Rewrite]] = {}
    for rw in rewrites:
        by_file.setdefault(rw.file, []).append(rw)
    out = []
    for file, file_rewrites in by_file.items():
        path = src / file
        try:
            text = path.read_bytes()
        except OSError as error:
            raise Refused(f"{path}: does not read: {error}") from None
        patched, states = _plan(text, file_rewrites)
        out.append((path, text, patched, states))
    # Each file's rewrites are all made or all already made (_plan); a tree must not mix the two either, such as a
    # patched pCUICCallByNeedEta.ml beside an unpatched pCUICCallByNeedEta.mli.
    done = sorted(path.name for path, _, _, states in out if states[0] == "already made")
    left = sorted(path.name for path, _, _, states in out if states[0] == "made")
    if done and left:
        raise Refused(f"partly patched: the files {done} are patched and the files {left} are not; extract again")
    return out


def apply(src: Path, rewrites: tuple[Rewrite, ...] = REWRITES) -> list[str]:
    """Patch ``src`` (all files, or none when one refuses) and return one line per rewrite, in their order."""
    planned = plan(src, rewrites)
    states: dict[tuple[str, str], str] = {}
    for path, text, patched, file_states in planned:
        if patched != text:
            tmp = path.with_name(path.name + ".probe-patch-tmp")
            tmp.write_bytes(patched)
            os.chmod(tmp, path.stat().st_mode & 0o7777)
            os.replace(tmp, path)
        for rw, state in zip([rw for rw in rewrites if rw.file == path.name], file_states):
            states[(rw.file, rw.name)] = state
    return [f"probe_patch: {rw.file}: {rw.name}: {states[(rw.file, rw.name)]}" for rw in rewrites]


def main(argv: list[str]) -> int:
    if len(argv) != 2:
        print("usage: probe_patch.py <src dir>", file=sys.stderr)
        return 2
    try:
        lines = apply(Path(argv[1]))
    except Refused as error:
        print(f"probe_patch: refused: {error}", file=sys.stderr)
        return 1
    print("\n".join(lines))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
