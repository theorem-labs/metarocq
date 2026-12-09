#!/usr/bin/env python3
"""BET-2428 P2 format-6 diagnostic hooks in D's extracted OCaml (bet-2428/p2-direct; never merged).

``python3 probe_patch.py <src dir> [--snapshot-clean <dir>]`` installs the hooks of the format-6 writer,
``src/bet2428_probe.ml``, around C's real five-stage ``convert`` (syntactic, short machine, bounded oracle, full
machine, full oracle) and around the real finite fuels of the oracles. The hooks only observe: they substitute no
fuel, cut no oracle and change no answer. With observation off (``Bet2428_probe.on = false``) each solver site
evaluates its original extracted expression with its original arguments: no fuel is wrapped and no key is
computed. The short budget passes through ``Bet2428_probe.short_budget``, which returns the extracted
``cbn_short_steps`` itself unless a native capture sets ``BET2428_CAPTURE=1`` and ``BET2428_CAPTURE_SHORT_STEPS``.
bench/PROBE.md, "Extracted hooks", lists the hooks.

Each rewrite replaces one text by another in one file. Before anything is written, every rewrite of every file is
checked on the files as they are:

- the text to rewrite is found exactly once and its result nowhere: the rewrite is made (an extraction);
- the text to rewrite is found only inside its result, and the result exactly once: the rewrite is already made (a
  later build of a patched tree);
- any other count refuses, and so do a missing file, a file in which some rewrites are made and others are not, and
  a rewrite whose ``requires`` text (a declaration it relies on, such as the constructors it lists) is not found
  exactly once.

A refusal writes nothing, prints ``probe_patch: refused: <reason>`` and exits 1, so the build stops; the probe
build never runs without a hook. Exit 0 prints one line per rewrite, ``made`` or ``already made``. Each file is
replaced through a temporary file in the same directory. With ``--snapshot-clean`` the nine P2 module pairs
(``SNAPSHOT_FILES``, extraction_compare.py's ``P2_BASE_STEMS``) are first saved unpatched, for compare-exact.

Every anchor comes from C's real unpatched extraction (73e5410b24d2, H1 build attempt 8111199729cf), which
``bench/test_probe_patch.py`` reads from BET2428_CANDIDATE_EXTRACTED_SRC; F's extraction (66799c56d6f7) refuses.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import shutil
import sys
import tempfile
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

# Keep the extracted decision tree intact. Hook its entry, its five stages in their actual order and its result,
# rather than copying the scheduler into the patch. Each solver site runs its original extracted expression in the
# [else] branch of a test of [Bet2428_probe.on]; the [then] branch runs that same expression with the stage's hooks.
# Missing new entry points refuse the whole plan.
_CONVERT = Rewrite(
    file="pCUICTypeCheckerEta.ml",
    function="convert",
    name="conversion entry",
    before="let convert cf x_type x cO le _UU0393_ t0 u =\n",
    after="""\
let convert cf x_type x cO le _UU0393_ t0 u =
  match begin
  Bet2428_probe.conv_begin t0 u;
""",
)

# Stage 1. [short_budget] returns the extracted [cbn_short_steps] itself unless a native capture overrides it; it
# is applied with observation off too, for verdict parity (bet2428_probe.mli).
_CONVERT_SHORT = Rewrite(
    file="pCUICTypeCheckerEta.ml",
    function="convert",
    name="short-machine attempt",
    before="cbn_conv_budget cf x_type x cbn_short_steps le _UU0393_ t0 u",
    after="""\
(if Bet2428_probe.on then begin
            let bet2428_budget = Bet2428_probe.short_budget cbn_short_steps in
            Bet2428_probe.conv_to_machine bet2428_budget;
            cbn_conv_budget cf x_type x bet2428_budget le _UU0393_ t0 u
          end
          else
            cbn_conv_budget cf x_type x (Bet2428_probe.short_budget cbn_short_steps)
              le _UU0393_ t0 u)""",
)


def _nested_fuel(indent: str) -> str:
    """[run_oracle]'s [nested_fn]: a fuel site inside a structured error, never a top-level [ConvNotEnoughFuel]."""
    return (f"{indent}(fun bet2428_e ->\n"
            f"{indent}  match bet2428_e with\n"
            f"{indent}  | ConvNotEnoughFuel _ -> false\n"
            f"{indent}  | _ -> (match conv_error_fuel bet2428_e with Some _ -> true | None -> false))")


# Stage 2. The short machine has closed when its call returned false, so the key is computed here, once per
# conversion, before the bounded oracle opens, and only when observation is on. Its [let] spans the whole
# [match], so the full oracle (stage 4) reuses it. The bounds are the extracted N constants behind the two fuels.
_CONVERT_BOUNDED = Rewrite(
    file="pCUICTypeCheckerEta.ml",
    function="convert",
    name="key and bounded-oracle attempt",
    before="""\
(match oracle_conv_bounded cf cO x_type x
                     bounded_oracle_conv_fuel bounded_oracle_red_fuel
                     _UU0393_ le t0 u with
""",
    after=f"""\
(let bet2428_key =
               if Bet2428_probe.on then Bet2428_probe.oracle_key le _UU0393_ t0 u else (-1)
             in
             match
               (if Bet2428_probe.on then
                  Bet2428_probe.run_oracle ~stage:2 ~key:bet2428_key
                    ~conv_bound:(PCUICFuelEta.bet2428_fuel_bound bounded_oracle_conv_fuel_N)
                    ~red_bound:(PCUICFuelEta.bet2428_fuel_bound bounded_oracle_red_fuel_N)
                    (fun () ->
                      oracle_conv_bounded cf cO x_type x
                        bounded_oracle_conv_fuel bounded_oracle_red_fuel
                        _UU0393_ le t0 u)
                    conv_error_fuel
{_nested_fuel(" " * 20)}
                else
                  oracle_conv_bounded cf cO x_type x
                    bounded_oracle_conv_fuel bounded_oracle_red_fuel
                    _UU0393_ le t0 u)
             with
""",
)

# Stage 3. [cbn_conv] runs [cbn_run], whose [cbn_init] state holds the extracted [cbn_steps] (4e9).
_CONVERT_FULL_MACHINE = Rewrite(
    file="pCUICTypeCheckerEta.ml",
    function="convert",
    name="full-machine attempt",
    before="cbn_conv cf x_type x le _UU0393_ t0 u",
    after="""\
(if Bet2428_probe.on then begin
                  Bet2428_probe.conv_to_full_machine PCUICCallByNeedEta.cbn_steps;
                  cbn_conv cf x_type x le _UU0393_ t0 u
                end
                else cbn_conv cf x_type x le _UU0393_ t0 u)""",
)

# Stage 4. The installed oracle's [oracle_conv] is [isconv_term], at [default_fuel = fuel_of_N checker_fuel] (2^62)
# for both fuels. Its original fuel site still reaches the refusal below.
_CONVERT_FULL_ORACLE = Rewrite(
    file="pCUICTypeCheckerEta.ml",
    function="convert",
    name="full-oracle attempt",
    before="oracle_conv cf cO x_type x _UU0393_ le t0 u",
    after=f"""\
(if Bet2428_probe.on then
                        Bet2428_probe.run_oracle ~stage:4 ~key:bet2428_key
                          ~conv_bound:(PCUICFuelEta.bet2428_fuel_bound PCUICFuelEta.checker_fuel)
                          ~red_bound:(PCUICFuelEta.bet2428_fuel_bound PCUICFuelEta.checker_fuel)
                          (fun () -> oracle_conv cf cO x_type x _UU0393_ le t0 u)
                          conv_error_fuel
{_nested_fuel(" " * 26)}
                      else oracle_conv cf cO x_type x _UU0393_ le t0 u)""",
)

# The last line of [convert]: its outer match's [None] arm, after the inner one (the text names both, as the outer
# line alone is also found inside the inner one). The entry rewrite opened [match begin].
_CONVERT_END = Rewrite(
    file="pCUICTypeCheckerEta.ml",
    function="convert",
    name="conversion result and exception backtrace",
    before="""\
                     | None -> Checked_c __)
             | None -> Checked_c __)
""",
    after="""\
                     | None -> Checked_c __)
             | None -> Checked_c __)
  end with
  | Checked_c _ as bet2428_r -> Bet2428_probe.conv_ok (); bet2428_r
  | Refused_c (NotEnoughFuel _) as bet2428_r ->
    Bet2428_probe.conv_refused_fuel t0 u; bet2428_r
  | Refused_c (NotCumulSmaller (_, _, _, _, _, t', u', _)) as bet2428_r ->
    Bet2428_probe.conv_refused t0 u t' u'; bet2428_r
  | bet2428_r -> Bet2428_probe.conv_abort (); bet2428_r
  | exception bet2428_e ->
    let bet2428_bt = Printexc.get_raw_backtrace () in
    Bet2428_probe.conv_abort ();
    Printexc.raise_with_backtrace bet2428_e bet2428_bt
""",
)

_CBN_WHY = ("CbnWDepth", "CbnWSteps", "CbnWDangling", "CbnWBusy", "CbnWShape", "CbnWCtx", "CbnWDelta",
            "CbnWGcDangling", "CbnWGcFuel", "CbnWRoots")
#: The failure arm lists every constructor of [cbn_why] by name. Each machine rewrite requires this exact type, so
#: an extraction with another constructor refuses instead of building a match that can fail at run time.
_CBN_WHY_TYPE = "type cbn_why =\n" + "".join(f"| {why}\n" for why in _CBN_WHY) + "\n"
_ENTRIES = """\
  let (c1, s) = cbn_new_entry cf x_type x t0 [] cbn_init in
  let (c2, s0) = cbn_new_entry cf x_type x u [] s in
"""
_ORIGINAL_ANSWER = """\
   | CbnCOk x0 ->
     let (p, _) = x0 in let (b, _) = p in if b then CbnYes else CbnNoRule
   | CbnCFail w -> CbnFail w)
"""


def _machine_rewrite(function: str, name: str, header: str, state: str, budget: str) -> Rewrite:
    """One machine entry: its starting budget is the steps of the state given to [cbn_conv_term] after both roots
    are built; a success uses that budget minus the steps left, and only [CbnWSteps] among failures knows its steps."""
    call = f"""\
  (match cbn_conv_term cf x_type x _UU0393_ nctx cbn_depth nctx le
           cbn_env_empty c1 cbn_env_empty c2 [] {state} with
"""
    failures = "\n".join(
        f'        | {why} -> Bet2428_probe.machine_fail "{why}" {f"(Some {budget})" if why == "CbnWSteps" else "None"}'
        for why in _CBN_WHY
    )
    return Rewrite(
        file="pCUICCallByNeedEta.ml",
        function=function,
        name=name,
        before=header + _ENTRIES + call + _ORIGINAL_ANSWER,
        after=f"""\
{header}{_ENTRIES}  Bet2428_probe.machine_begin {budget};
{call}   | CbnCOk x0 ->
     let (p, bet2428_s) = x0 in let (b, _) = p in
     Bet2428_probe.machine_ok b {budget} bet2428_s.cbn_st_steps;
     if b then CbnYes else CbnNoRule
   | CbnCFail w ->
     (if Bet2428_probe.on then
        match w with
{failures});
     CbnFail w)
""",
        requires=_CBN_WHY_TYPE,
    )


_MACHINE = _machine_rewrite(
    "cbn_run", "machine answer, reason and steps", "let cbn_run cf x_type x _UU0393_ nctx le t0 u =\n", "s0",
    "s0.cbn_st_steps",
)
_MACHINE_BUDGET = _machine_rewrite(
    "cbn_run_budget", "budgeted machine answer, reason and steps",
    "let cbn_run_budget cf x_type x _UU0393_ nctx steps le t0 u =\n", "(cbn_set_steps steps s0)", "steps",
)

# The live count of the running conversion's machine steps: one test of a boolean and, when the probe is on, one
# increment of an int ref for each step that [cbn_tick] allows (the [Npos] branch), no allocation. [cbn_run]'s
# final steps (the rewrites above) are counted as before.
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

# ------------------------------------------------------------------------------- the oracles' real finite fuels
#
# The extracted fuel stays the supplied value: [bet2428_observe_fuel] returns a fuel with its FuelO/FuelS structure
# and calls each original thunk exactly when the consumer calls the returned one, so no successor is invented, no
# conversion fuel restarts in a child and no answer changes. Every taken FuelS is one unit, recorded with its
# depth (the root is depth one); every request that finds FuelO is one hit at its depth. Siblings call the same
# thunk and so share their predecessor. Recording happens only while [Bet2428_probe.oracle_active ()].
#
# The root is recorded where its consumer takes it: [isconv_full_fuel] takes the conversion root at once, on entry;
# each reducer entry ([reduce_stack_with]) takes the root of the one observed [rfu] again, which is how every entry
# restarts reduction depth at the root (bet2428_probe.mli; probe_read.py rejects reduction work without entries).
_FUEL_OBSERVER = Rewrite(
    file="pCUICFuelEta.ml",
    function="default_fuel",
    name="finite-fuel observer",
    before="""\
let default_fuel =
  fuel_of_N checker_fuel
""",
    after="""\
let default_fuel =
  fuel_of_N checker_fuel

(* BET-2428 P2 diagnostic hooks, added after extraction by safechecker-plugin/probe_patch.py
   (bench/PROBE.md, format 6). They record a supplied fuel only while
   Bet2428_probe.oracle_active (); its structure, its thunk calls and every answer are unchanged. *)

(* [bet2428_fuel_bound n]: the int64 value of [n], the bound of [fuel_of_N n]. *)
let bet2428_fuel_bound n =
  let rec of_positive p =
    match p with
    | Coq_xH -> 1L
    | Coq_xO q -> twice (of_positive q) 0L
    | Coq_xI q -> twice (of_positive q) 1L
  and twice v bit =
    if Stdlib.Int64.compare v 0x3FFFFFFFFFFFFFFFL > 0
    then Stdlib.invalid_arg "bet2428_fuel_bound: above Int64.max_int"
    else Stdlib.Int64.add (Stdlib.Int64.shift_left v 1) bit
  in
  match n with
  | N0 -> 0L
  | Npos p -> of_positive p

(* [bet2428_fuel_at conversion depth f]: [f], taken at [depth]. *)
let rec bet2428_fuel_at conversion depth f =
  match f with
  | FuelO -> Bet2428_probe.fuel_exhausted conversion depth; f
  | FuelS k ->
    Bet2428_probe.fuel_step conversion depth;
    FuelS (fun bet2428_u -> bet2428_fuel_at conversion (depth + 1) (k bet2428_u))

(* [bet2428_fuel_root conversion f]: a consumer takes the root of [f], at depth one. *)
let bet2428_fuel_root conversion f =
  if Bet2428_probe.oracle_active () then begin
    match f with
    | FuelO -> Bet2428_probe.fuel_exhausted conversion 1
    | FuelS _ -> Bet2428_probe.fuel_step conversion 1
  end

(* [bet2428_observe_fuel conversion f]: [f], with the successors of its root taken from depth two. *)
let bet2428_observe_fuel conversion f =
  match f with
  | FuelS k when Bet2428_probe.oracle_active () ->
    FuelS (fun bet2428_u -> bet2428_fuel_at conversion 2 (k bet2428_u))
  | _ -> f
""",
)

# The interface lists the hooks without a comment, as the extracted interfaces do (pCUICFuelEta.ml documents them).
_FUEL_OBSERVER_API = Rewrite(
    file="pCUICFuelEta.mli",
    function="default_fuel",
    name="finite-fuel observer API",
    before="val default_fuel : fuel\n",
    after="""\
val default_fuel : fuel

val bet2428_fuel_bound : coq_N -> int64

val bet2428_fuel_root : bool -> fuel -> unit

val bet2428_observe_fuel : bool -> fuel -> fuel
""",
)

# The one entry of every oracle's conversion: the bounded oracle and the harness's bounded entry through
# [SafeTemplateCheckerEtaConv.eta_oracle_conv_bounded], the full oracle through [isconv_term].
_CONVERSION_FUEL_ENTRY = Rewrite(
    file="pCUICSafeConversionEta.ml",
    function="isconv_term_fuel",
    name="observed finite fuels at the conversion entry",
    before="""\
let isconv_term_fuel cf x_type x cfu rfu _UU0393_ leq t1 t2 =
  isconv_fuel cf x_type x cfu rfu _UU0393_ leq t1 [] t2 []
""",
    after="""\
let isconv_term_fuel cf x_type x cfu rfu _UU0393_ leq t1 t2 =
  if Bet2428_probe.oracle_active () then begin
    PCUICFuelEta.bet2428_fuel_root true cfu;
    isconv_fuel cf x_type x (PCUICFuelEta.bet2428_observe_fuel true cfu)
      (PCUICFuelEta.bet2428_observe_fuel false rfu) _UU0393_ leq t1 [] t2 []
  end
  else isconv_fuel cf x_type x cfu rfu _UU0393_ leq t1 [] t2 []
""",
)

# Every reducer entry of a conversion ([reduce_args_E_with], [reduce_stack_E_with], [reduce_termE]) comes here
# with the conversion's [rfu].
_REDUCER_ENTRY = Rewrite(
    file="pCUICSafeReduceEta.ml",
    function="reduce_stack_with",
    name="reducer entry and its fuel root",
    before="""\
let reduce_stack_with cf flags x_type x _UU0393_ f t0 _UU03c0_ =
  match reduce_stack_fuel cf flags x_type x _UU0393_ f t0 _UU03c0_ with
""",
    after="""\
let reduce_stack_with cf flags x_type x _UU0393_ f t0 _UU03c0_ =
  if Bet2428_probe.oracle_active () then begin
    Bet2428_probe.red_entry ();
    PCUICFuelEta.bet2428_fuel_root false f
  end;
  match reduce_stack_fuel cf flags x_type x _UU0393_ f t0 _UU03c0_ with
""",
)


REWRITES: tuple[Rewrite, ...] = (
    _PHASES, _DECLS, _MACHINE, _TICK, _DELTA_MEMO, _DELTA_LOOKUP,
    _REDUCER_NO_DENOTATION, _REDUCER_NOT_LITERAL, _REDUCER_PARTIAL, _REDUCER_AXIOM, _REDUCER_ENTRY,
    _CONVERT, _CONVERT_SHORT, _CONVERT_BOUNDED, _CONVERT_FULL_MACHINE, _CONVERT_FULL_ORACLE, _CONVERT_END,
    _MACHINE_BUDGET,
    _FUEL_OBSERVER, _FUEL_OBSERVER_API, _CONVERSION_FUEL_ENTRY,
)

# ---------------------------------------------------------------------------------------------------- the patch
#: The clean snapshot: extraction_compare.py's P2_BASE_STEMS, including the modules no rewrite changes.
SNAPSHOT_STEMS = ("pCUICCallByNeedEta", "pCUICSafeCheckerEta", "pCUICSafeReduceEta", "pCUICSafeReduceEtaBridge",
                  "pCUICTypeCheckerEta", "safeTemplateCheckerEta", "safeTemplateCheckerEtaConv",
                  "pCUICSafeConversionEta", "pCUICFuelEta")
SNAPSHOT_FILES = tuple(sorted(stem + suffix for stem in SNAPSHOT_STEMS for suffix in (".ml", ".mli")))



def _in_function(text: bytes, anchor: bytes, rw: Rewrite) -> None:
    """Refuse an anchor outside the one extracted top-level definition it belongs to."""
    # Scope the original extracted anchor even when a rewrite introduces a helper
    # immediately before it. This also validates a second, already-patched invocation.
    if anchor == rw.after.encode():
        text = text.replace(anchor, rw.before.encode(), 1)
        anchor = rw.before.encode()
    starts = list(re.finditer(rb"^(?:let(?: rec)?|and|val) " + re.escape(rw.function.encode()) + rb"\b", text, re.M))
    if len(starts) != 1:
        raise Refused(f"{rw.file}: {rw.function}: found {len(starts)} top-level definitions (expected 1)")
    start = starts[0]
    end = re.search(rb"^(?:let|and|val|type|module|exception|open|include)\b", text[start.end():], re.M)
    stop = start.end() + end.start() if end else len(text)
    offset = text.index(anchor)
    if offset < start.start() or offset + len(anchor) > stop:
        raise Refused(f"{rw.file}: rewrite {rw.name!r}: anchor is outside {rw.function}")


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
            _in_function(text, before, rw)
            text = text.replace(before, after)
            states.append("made")
        elif n_after == 1 and n_before == after.count(before):
            _in_function(text, after, rw)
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
    if len({state for _, _, _, states in out for state in states}) > 1:
        raise Refused("partly patched extraction: clean and patched modules are mixed; extract again")
    return out


def _stage(path: Path, data: bytes) -> Path:
    fd, name = tempfile.mkstemp(prefix=f".{path.name}.probe-", dir=path.parent)
    temporary = Path(name)
    try:
        with os.fdopen(fd, "wb") as stream:
            stream.write(data)
        os.chmod(temporary, path.stat().st_mode & 0o7777)
        return temporary
    except BaseException:
        temporary.unlink(missing_ok=True)
        raise


def _snapshot_plan(src, snapshot, planned, rewrites):
    """Validate complete clean evidence against all current modules without writing anything."""
    source, destination = src.resolve(), snapshot.resolve()
    if source == destination or source in destination.parents or destination in source.parents:
        raise Refused(f"{snapshot}: clean snapshot and source directories must not overlap")
    if snapshot.is_symlink():
        raise Refused(f"{snapshot}: a clean snapshot must not be a symbolic link")
    current = {}
    for name in SNAPSHOT_FILES:
        path = src / name
        if path.is_symlink() or not path.is_file():
            raise Refused(f"{path}: clean snapshot requires a regular module or interface")
        current[name] = path.read_bytes()
    patched = any(state == "already made" for _, _, _, states in planned for state in states)
    if snapshot.exists():
        expected_names = {*SNAPSHOT_FILES, "inventory.json"}
        if not snapshot.is_dir() or {p.name for p in snapshot.iterdir()} != expected_names:
            raise Refused(f"{snapshot}: partial or conflicting clean snapshot inventory")
        for name in expected_names:
            if (snapshot / name).is_symlink() or not (snapshot / name).is_file():
                raise Refused(f"{snapshot / name}: expected regular clean evidence")
        clean = {name: (snapshot / name).read_bytes() for name in SNAPSHOT_FILES}
        try:
            inventory = json.loads((snapshot / "inventory.json").read_bytes())
        except (ValueError, UnicodeError) as error:
            raise Refused(f"{snapshot}: unreadable clean inventory: {error}") from error
        if inventory != {"format": 1, "files": {name: hashlib.sha256(data).hexdigest() for name, data in clean.items()}}:
            raise Refused(f"{snapshot}: conflicting clean snapshot hashes")
        if patched:
            saved_plan = plan(snapshot, rewrites)
            if any(state != "made" for _, _, _, states in saved_plan for state in states):
                raise Refused(f"{snapshot}: saved snapshot is not clean")
            expected = dict(clean)
            expected.update({path.name: after for path, _, after, _ in saved_plan})
        else:
            expected = clean
        if current != expected:
            raise Refused(f"{snapshot}: clean snapshot conflicts with the current extraction")
        return None
    if patched:
        raise Refused(f"{snapshot}: clean snapshot is absent for an already patched extraction")
    return current


def apply(src: Path, rewrites: tuple[Rewrite, ...] = REWRITES, *, snapshot_clean: Path | None = None) -> list[str]:
    """Validate, stage and install modules plus optional first clean evidence; roll back installation failure."""
    planned = plan(src, rewrites)
    try:
        clean = _snapshot_plan(src, snapshot_clean, planned, rewrites) if snapshot_clean is not None else None
    except OSError as error:
        raise Refused(f"clean snapshot does not read: {error}") from error
    staged: list[tuple[Path, Path, bytes]] = []
    installed: list[tuple[Path, bytes]] = []
    staged_snapshot = None
    try:
        if clean is not None:
            snapshot_clean.parent.mkdir(parents=True, exist_ok=True)
            staged_snapshot = Path(tempfile.mkdtemp(prefix=f".{snapshot_clean.name}.probe-", dir=snapshot_clean.parent))
            for name, data in clean.items():
                (staged_snapshot / name).write_bytes(data)
            inventory = {"format": 1, "files": {name: hashlib.sha256(data).hexdigest() for name, data in clean.items()}}
            (staged_snapshot / "inventory.json").write_text(json.dumps(inventory, indent=2, sort_keys=True) + "\n")
        for path, text, patched, _ in planned:
            if patched != text:
                staged.append((path, _stage(path, patched), text))
        for path, temporary, text in staged:
            os.replace(temporary, path)
            installed.append((path, text))
        if staged_snapshot is not None:
            os.replace(staged_snapshot, snapshot_clean)
    except OSError as error:
        rollback_errors = []
        for path, text in reversed(installed):
            temporary = None
            try:
                temporary = _stage(path, text)
                os.replace(temporary, path)
            except OSError as rollback:
                rollback_errors.append(f"{path}: {rollback}")
            finally:
                if temporary is not None:
                    temporary.unlink(missing_ok=True)
        status = f"rollback failed: {'; '.join(rollback_errors)}" if rollback_errors else "originals restored"
        raise Refused(f"patch I/O failure: {error}; {status}") from error
    finally:
        for _, temporary, _ in staged:
            temporary.unlink(missing_ok=True)
        if staged_snapshot is not None and staged_snapshot.exists():
            shutil.rmtree(staged_snapshot)
    states = {
        (rw.file, rw.name): state
        for path, _, _, file_states in planned
        for rw, state in zip((rw for rw in rewrites if rw.file == path.name), file_states)
    }
    return [f"probe_patch: {rw.file}: {rw.name}: {states[(rw.file, rw.name)]}" for rw in rewrites]


def main(argv: list[str]) -> int:
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0], allow_abbrev=False)
    parser.add_argument("src", type=Path)
    parser.add_argument("--snapshot-clean", type=Path)
    args = parser.parse_args(argv[1:])
    try:
        lines = apply(args.src, snapshot_clean=args.snapshot_clean)
    except (Refused, OSError) as error:
        print(f"probe_patch: refused: {error}", file=sys.stderr)
        return 1
    print("\n".join(lines))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
