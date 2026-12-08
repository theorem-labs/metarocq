(* The native rows of the guard profile (bench/README.md, "The guard profile"; plan.md v44, rows G1 to G7
   and G9; G11 is pipeline.sh).  Each process is [guard_profile.exe ROW], run by the Makefile's
   [capture] with the environment of processes.tsv.  A row runs the actual patched machine of this
   tree: the observed guard [PCUICCallByNeedEta.cbn_susp_same], its preserved original
   [cbn_susp_same_reference], and the actual [cbn_conv_term] that calls the guard, on machine states
   built here through the generated interface.  The target declaration is opened and closed by
   Bet2428_probe's real declaration hooks, which activate Guard_profile.

   Nothing here counts a stage or prints a guard line: the writer's BET2428-GUARD lines on standard
   error carry the counts, and bench/test_guard_profile.py checks them against the rows.  Standard
   output has one line for each case, the observed result beside the reference's.  The process exits
   1 when a case's observed result is not the reference's or an injection did not run as the row says,
   and 3 when the target of its environment is not this harness's. *)
open Metarocq_template_plugin
open Metarocq_safechecker_plugin
open Datatypes
open BasicAst
open Universes0
open PCUICAst
open PCUICEnvironment
open PCUICCallByNeedEta

module GP = Metarocq_safechecker_plugin.Guard_profile
module Probe = Metarocq_safechecker_plugin.Bet2428_probe

let coq_string = Caml_bytestring.bytestring_of_caml_string
let caml_string = Caml_bytestring.caml_string_of_bytestring
let cf = Config0.default_checker_flags
let guard_impl = PCUICWfEnvImplEta.real_guard_impl
let na = { binder_name = Coq_nAnon; binder_relevance = Relevant }
let prop = Coq_tSort Sort.Coq_sProp
let rel1 = Coq_tRel (S O)
let pp = Coq_tProd (na, prop, prop)

let rec nat n = if n <= 0 then O else S (nat (n - 1))

(* [n] >= 1 as a [BinNums.positive], the type of heap addresses ([cbn_haddr]). *)
let rec pos n =
  if n <= 1 then BinNums.Coq_xH
  else if n land 1 = 0 then BinNums.Coq_xO (pos (n lsr 1))
  else BinNums.Coq_xI (pos (n lsr 1))

(* [n] >= 1 as a [String2pos.positive], the type of code keys (another type than [BinNums.positive]). *)
let rec key n =
  if n <= 1 then Metarocq_safechecker_plugin.String2pos.Coq_xH
  else if n land 1 = 0 then Metarocq_safechecker_plugin.String2pos.Coq_xO (key (n lsr 1))
  else Metarocq_safechecker_plugin.String2pos.Coq_xI (key (n lsr 1))

(* ------------------------------------------------------------ the checker's environment *)

(* As READER's bench/preforce_probe: the canonical implementation's actual struct, packaged as
   optimized_abstract_env_impl packages it.  Obj.repr carries the erased existential environment
   types, not a typing premise. *)
let implementation : PCUICWfEnvEta.abstract_env_impl =
  let open Specif in
  let erased = Obj.repr () in
  Coq_existT (erased, Coq_existT (erased, Coq_existT
    (Obj.magic (PCUICWfEnvImplEta.canonical_abstract_env_struct cf guard_impl), erased)))

let kn name = (Kernames.MPfile [ coq_string "Bet2428GuardProfile" ], coq_string name)
let constant ty body =
  { cst_type = ty; cst_body = body; cst_universes = Monomorphic_ctx; cst_relevance = Relevant }

let profile_env = {
  universes = (LevelSet.empty, ConstraintSet.empty);
  declarations = [ kn "A", ConstantDecl (constant pp None) ];
  retroknowledge = Environment.Retroknowledge.empty }

let ext =
  let sigma = (profile_env, Monomorphic_ctx) in
  let graph = Specif.projT1 (PCUICWfEnvEta.graph_of_wf_ext cf sigma) in
  Obj.repr {
    PCUICWfEnvImplEta.reference_impl_env_ext = sigma;
    PCUICWfEnvImplEta.reference_impl_ext_graph = graph;
    PCUICWfEnvImplEta.reference_impl_ext_index = UGraph0.Coq_wGraph.index_of graph;
    PCUICWfEnvImplEta.reference_impl_ext_table = UGraph0.Coq_wGraph.pf_table_empty }

let why_name = function
  | CbnWDepth -> "CbnWDepth" | CbnWSteps -> "CbnWSteps" | CbnWDangling -> "CbnWDangling"
  | CbnWBusy -> "CbnWBusy" | CbnWShape -> "CbnWShape" | CbnWCtx -> "CbnWCtx"
  | CbnWDelta -> "CbnWDelta" | CbnWGcDangling -> "CbnWGcDangling" | CbnWGcFuel -> "CbnWGcFuel"
  | CbnWRoots -> "CbnWRoots"

(* ------------------------------------------------------------ the target declaration and the cases *)

(* The target: BET2428_GUARD_DECL names it (processes.tsv); a row that activates the profile checks
   that it is this name. *)
let target_kn = kn "target"
let target_name = caml_string (Kernames.string_of_kername target_kn)

let failures = ref 0
let positions = ref 0

let report name p observed reference ok =
  Printf.printf "%s pos %d observed %s reference %s %s\n%!" name p observed reference
    (if ok then "agree" else "DIFFER");
  if not ok then incr failures

let fail name why =
  Printf.printf "%s FAILED %s\n%!" name why;
  incr failures

(* [in_target f]: [f ()] inside the target declaration at the next position, opened and closed by
   Bet2428_probe's real hooks; an exception of [f] is the result's [Error], after the declaration
   ends. *)
let in_target f =
  let p = !positions in
  incr positions;
  Probe.decl_start target_kn (List.init p (fun _ -> ()));
  ignore (Probe.fresh_done ());
  Probe.decl_step Probe.Make_abstract_env_ext;
  Probe.decl_step Probe.Check_wf_decl;
  let r = match f () with v -> Ok v | exception e -> Error e in
  Probe.decl_step Probe.Check_prim_op_decl;
  Probe.decl_end true;
  (p, r)

let in_target_ok name f =
  match in_target f with
  | p, Ok v -> Some (p, v)
  | _, Error e -> fail name ("raised " ^ Printexc.to_string e); None

(* ------------------------------------------------------------ machine states for the guard *)

let code ?(path = 1) entry term = { cbn_c_entry = key entry; cbn_c_path = key path; cbn_c_term = term }
let susp ?(goff = 0) ~nvals vals c = CbnCSusp (vals, nat nvals, nat goff, c)

(* [n] address slots, [from] + i at position i, as one new list. *)
let addrs ?(from = 1000) n = List.init n (fun i -> CbnSAddr (pos (from + i)))

let inline = CbnSInl ([], O, O, code 9 prop)
let done_cell = CbnCDone (CbnVNeu (CbnNVar O, []))

(* Addresses that no state below allocates. *)
let missing = [| pos (1 lsl 40); pos ((1 lsl 40) + 1) |]

(* [cbn_init] with [c1] then [c2] allocated by [cbn_alloc_now], or, for [None], a missing address: the
   guard's three arguments. *)
let with_cells c1 c2 =
  let place c i s = match c with Some c -> cbn_alloc_now c s | None -> (missing.(i), s) in
  let (a1, s) = place c1 0 cbn_init in
  let (a2, s) = place c2 1 s in
  (a1, a2, s)

let observed (a1, a2, s) = cbn_susp_same a1 a2 s
let reference (a1, a2, s) = cbn_susp_same_reference a1 a2 s

(* The observer's call on [input], as a closure made beforehand: calling it allocates nothing before
   the guard runs, which the injection rows need. *)
let prepared (a1, a2, s) = fun () -> ignore (cbn_susp_same a1 a2 s)

(* Two suspensions of code 7 with [nvals] and the slot lists [l1], [l2]. *)
let same_id ?goff ~nvals l1 l2 =
  with_cells (Some (susp ?goff ~nvals l1 (code 7 prop))) (Some (susp ?goff ~nvals l2 (code 7 prop)))

let matching = same_id ~nvals:0 [] []
let nvals_differ = with_cells (Some (susp ~nvals:1 (addrs 1) (code 7 prop))) (Some (susp ~nvals:2 (addrs 2) (code 7 prop)))
let goff_differs = with_cells (Some (susp ~goff:0 ~nvals:0 [] (code 7 prop))) (Some (susp ~goff:1 ~nvals:0 [] (code 7 prop)))
let code_differs = with_cells (Some (susp ~nvals:0 [] (code 7 prop))) (Some (susp ~nvals:0 [] (code 8 prop)))

(* One activation of [n] visits of the guard on [input], each against the reference's result. *)
let repeat_case name n input =
  let expected = reference input in
  match in_target_ok name (fun () ->
      let differ = ref 0 in
      for _ = 1 to n do if observed input <> expected then incr differ done;
      !differ)
  with
  | Some (p, differ) ->
    report name p (Printf.sprintf "%d of %d visits as the reference" (n - differ) n)
      (string_of_bool expected) (differ = 0)
  | None -> ()

(* One visit of the guard on [input] in an activation of its own, against the reference. *)
let pair_case name input =
  let expected = reference input in
  match in_target_ok name (fun () -> observed input) with
  | Some (p, got) -> report name p (string_of_bool got) (string_of_bool expected) (got = expected)
  | None -> ()

(* ------------------------------------------------------------ the guard's callers *)

let rec fuel d = if d <= 0 then CbnFO else CbnFS (fun () -> fuel (d - 1))

(* The actual [cbn_conv_term] (the entry of the machine's mutual conversion, as [cbn_run] calls it), at
   level 0 in the empty context. *)
let conv_term ?(depth = cbn_depth) (e1, c1, e2, c2, s) =
  cbn_conv_term cf implementation ext [] O depth O Conv e1 c1 e2 c2 [] s

let conv_answer = function
  | CbnCOk ((b, _), _) -> if b then "CbnCOk-true" else "CbnCOk-false"
  | CbnCFail w -> "CbnCFail-" ^ why_name w

(* Two closures of one code of [fun z : Prop => Rel 1], whose body uses environment position 0, with one
   slot each: the machine compares them with cbn_conv_same_code and cbn_same_code_cells, which call
   cbn_conv_slot on the two slots unless cbn_slot_same holds (READER's row P11).  [left] and [right]
   choose the slots: two distinct cells of Prop's suspension, of one code or of two codes, two distinct
   done cells, one cell on both sides (the alias), or Prop as an inline slot. *)
let callers left right =
  let (lam, s) = cbn_new_entry cf implementation ext (Coq_tLambda (na, prop, rel1)) [] cbn_init in
  let (sort, s) = cbn_new_entry cf implementation ext prop [] s in
  let (sort', s) = cbn_new_entry cf implementation ext prop [] s in
  let (a, s) = cbn_alloc_now (CbnCSusp ([], O, O, sort)) s in
  let (b, s) = cbn_alloc_now (CbnCSusp ([], O, O, sort)) s in
  let (b', s) = cbn_alloc_now (CbnCSusp ([], O, O, sort')) s in
  let (d, s) = cbn_alloc_now (CbnCDone (CbnVOpen (cbn_env_empty, sort))) s in
  let (d', s) = cbn_alloc_now (CbnCDone (CbnVOpen (cbn_env_empty, sort))) s in
  let slot = function
    | `Susp -> CbnSAddr a | `Susp_same_code -> CbnSAddr b | `Susp_other_code -> CbnSAddr b'
    | `Done -> CbnSAddr d | `Other_done -> CbnSAddr d' | `Inline -> CbnSInl ([], O, O, sort)
  in
  let env x = { cbn_ev_vals = [ slot x ]; cbn_ev_nvals = S O; cbn_ev_goff = O } in
  (env left, lam, env right, lam, s)

(* The caller on [input] inside the target (the observed guard) against the same call outside it,
   where the observed binding is the reference: answers, roots and states compared whole. *)
let caller_case ?depth name input =
  let expected = conv_term ?depth input in
  match in_target_ok name (fun () -> conv_term ?depth input) with
  | Some (p, got) -> report name p (conv_answer got) (conv_answer expected) (got = expected)
  | None -> ()

(* ------------------------------------------------------------ the rows *)

let kinds =
  [ "susp", Some (susp ~nvals:0 [] (code 7 prop)); "done", Some done_cell; "busy", Some CbnCBusy;
    "fwd", Some (CbnCFwd (pos 1)); "missing", None ]

(* G1: every ordered pair of cell kinds, then the callers: the guard entered on two suspensions of one
   code, of two codes and on two done cells; never entered on the alias, on inline slots, or below the
   depth that reaches cbn_conv_slot. *)
let g1 () =
  List.iter (fun (k1, c1) ->
      List.iter (fun (k2, c2) -> pair_case (Printf.sprintf "G1.pair.%s.%s" k1 k2) (with_cells c1 c2)) kinds)
    kinds;
  caller_case "G1.caller.susp-same-code" (callers `Susp `Susp_same_code);
  caller_case "G1.caller.susp-other-code" (callers `Susp `Susp_other_code);
  caller_case "G1.caller.done-done" (callers `Done `Other_done);
  caller_case "G1.caller.alias" (callers `Susp `Susp);
  caller_case "G1.caller.inline-inline" (callers `Inline `Inline);
  caller_case "G1.caller.address-inline" (callers `Susp `Inline);
  caller_case "G1.caller.inline-address" (callers `Inline `Susp);
  for d = 0 to 12 do
    caller_case ~depth:(fuel d) (Printf.sprintf "G1.caller.depth-%d" d) (callers `Susp `Susp_same_code)
  done

(* G2: an N, an O and an ID mismatch, then a match, 1,200 visits each at q = 2: sampled and unsampled
   visits reach the same stages. *)
let g2 () =
  repeat_case "G2.nvals" 1200 nvals_differ;
  repeat_case "G2.goff" 1200 goff_differs;
  repeat_case "G2.code" 1200 code_differs;
  repeat_case "G2.match" 1200 matching

(* G3: the environment walk, 12 visits each at q = 1. *)
let g3 () =
  let differ_at i n = List.mapi (fun j x -> if j = i then CbnSAddr (pos 5000) else x) (addrs n) in
  List.iter (fun (name, input) -> repeat_case name 12 input) [
    "G3.empty", same_id ~nvals:0 [] [];
    "G3.equal-1", same_id ~nvals:1 (addrs 1) (addrs 1);
    "G3.equal-8", same_id ~nvals:8 (addrs 8) (addrs 8);
    "G3.first-differs", same_id ~nvals:8 (addrs 8) (differ_at 0 8);
    "G3.last-differs", same_id ~nvals:8 (addrs 8) (differ_at 7 8);
    "G3.inline-left", same_id ~nvals:2 (inline :: addrs ~from:1001 1) (addrs 2);
    "G3.inline-right", same_id ~nvals:2 (addrs 2) (inline :: addrs ~from:1001 1);
    "G3.inline-both", same_id ~nvals:1 [ inline ] [ inline ];
    "G3.unequal-lengths", same_id ~nvals:3 (addrs 2) (addrs 3);
    "G3.len-255", same_id ~nvals:255 (addrs 255) (addrs 255);
    "G3.len-256", same_id ~nvals:256 (addrs 256) (addrs 256);
    "G3.len-257", same_id ~nvals:257 (addrs 257) (addrs 257);
    "G3.len-300", same_id ~nvals:300 (addrs 300) (addrs 300);
    "G3.256-257", same_id ~nvals:256 (addrs 256) (addrs 257);
    "G3.S10-nvals-10-len-300", same_id ~nvals:10 (addrs 300) (addrs 300);
    "G3.S10-nvals-300-len-256", same_id ~nvals:300 (addrs 256) (addrs 256);
  ]

(* G4: one workload for every mode, seed and q of processes.tsv: 2,500,000 visits over eight inputs
   (two full batches and a partial one), a zero-work activation, and an activation whose O, ID and E are
   never reached. *)
let g4_inputs = [|
  matching; nvals_differ; goff_differs; code_differs;
  with_cells (Some (susp ~nvals:0 [] (code 7 prop))) (Some done_cell);
  with_cells (Some done_cell) (Some (susp ~nvals:0 [] (code 7 prop)));
  with_cells None (Some (susp ~nvals:0 [] (code 7 prop)));
  same_id ~nvals:64 (addrs 64) (addrs 64);
|]

let g4 () =
  let n = 2_500_000 in
  let expected = Array.map reference g4_inputs in
  let width = Array.length g4_inputs in
  let wanted = ref 0 in
  for i = 0 to n - 1 do if expected.(i mod width) then incr wanted done;
  (match in_target_ok "G4.workload" (fun () ->
       let trues = ref 0 and differ = ref 0 in
       for i = 0 to n - 1 do
         let j = i mod width in
         let got = observed g4_inputs.(j) in
         if got then incr trues;
         if got <> expected.(j) then incr differ
       done;
       (!trues, !differ))
   with
   | Some (p, (trues, differ)) ->
     report "G4.workload" p (Printf.sprintf "%d-true-of-%d" trues n) (Printf.sprintf "%d-true" !wanted)
       (differ = 0 && trues = !wanted)
   | None -> ());
  (match in_target_ok "G4.zero-work" (fun () -> ()) with
   | Some (p, ()) -> report "G4.zero-work" p "no-visit" "no-visit" true
   | None -> ());
  repeat_case "G4.unreached" 1000 nvals_differ

exception Injected

(* The runtime's sampler at q = 1: at each activation a state made from the seed, then one
   [Random.State.int] of 6 at each visit and no gap draw.  The harness draws the same sequence to know
   the stage that the next visit selects. *)
let seed () = int_of_string (Sys.getenv "BET2428_GUARD_SEED")

(* G5, original-operation exceptions (q = 1): an exception injected at the [n]-th allocation of the
   visit whose selected stage is H1 (the closure, then measure's clock box if any, then the lookup's
   own), for n = 1 to 4; and at the first allocation of a visit whose H1 is not sampled (the lookup's
   own).  Each must come out of the guard once; the terminal's counts show where it was raised. *)
let g5_op_exception () =
  let run name want_h1 n =
    match in_target (fun () ->
        let shadow = Random.State.make [| seed () |] in
        let rec next () =
          let k = Random.State.int shadow 6 in
          if (k = 0) = want_h1 then () else begin ignore (observed matching); next () end
        in
        next ();
        let call = prepared matching in
        match Guard_support.at_allocation n call (fun () -> raise Injected) with
        | ran -> if ran then "ran-and-was-swallowed" else "never-ran"
        | exception Injected ->
          let bt = Printexc.get_raw_backtrace () in
          Printf.sprintf "raised-once-backtrace-%d" (Printexc.raw_backtrace_length bt))
    with
    | p, Ok outcome ->
      let ok = String.length outcome > 12 && String.sub outcome 0 12 = "raised-once-" in
      report name p outcome "raised-once" ok
    | _, Error e -> fail name ("raised " ^ Printexc.to_string e)
  in
  for n = 1 to 4 do run (Printf.sprintf "G5.op.sampled-h1-allocation-%d" n) true n done;
  run "G5.op.unsampled-h1-allocation-1" false 1

(* The visits that fill one batch, so that the next one closes it. *)
let fill_batch () = for _ = 1 to GP.batch_visits do ignore (observed matching) done

(* G5, a noncritical observer fault: a Failure at the first allocation of the visit that closes the
   first batch, inside the boundary.  The guard must return its result, and the fault be counted. *)
let g5_fault () =
  match in_target (fun () ->
      fill_batch ();
      let ran = Guard_support.at_allocation 1 (prepared matching) (fun () -> failwith "injected observer fault") in
      for _ = 1 to 10 do ignore (observed matching) done;
      ran)
  with
  | p, Ok true -> report "G5.fault" p "injected-inside-the-observer-and-contained" "contained" true
  | p, Ok false -> report "G5.fault" p "the-injection-never-ran" "contained" false
  | _, Error e -> fail "G5.fault" ("the fault came out of the guard: " ^ Printexc.to_string e)

(* G5, a critical exception: Sys.Break at the same allocation must come out of the guard. *)
let g5_critical () =
  match in_target (fun () ->
      fill_batch ();
      Guard_support.at_allocation 1 (prepared matching) (fun () -> raise Sys.Break))
  with
  | p, Error Sys.Break -> report "G5.critical" p "Sys.Break-came-out" "came-out" true
  | p, Ok _ -> report "G5.critical" p "Sys.Break-was-contained" "came-out" false
  | _, Error e -> fail "G5.critical" ("raised " ^ Printexc.to_string e)

(* G5, overflow: the totals preset one below the counter maximum, then a batch and ten visits. *)
let g5_overflow () =
  let expected = reference matching in
  match in_target_ok "G5.overflow" (fun () ->
      GP.preset_totals (GP.counter_max - 1);
      let differ = ref 0 in
      for _ = 1 to GP.batch_visits + 10 do if observed matching <> expected then incr differ done;
      !differ)
  with
  | Some (p, differ) -> report "G5.overflow" p (Printf.sprintf "%d-differ" differ) "0-differ" (differ = 0)
  | None -> ()

(* Wait on the wall clock: real elapsed time. *)
let rec idle_until t =
  let now = Unix.gettimeofday () in
  if now < t then begin Unix.sleepf (t -. now); idle_until t end

(* G5, GC during serialization: 31 s after the checking phase started, a full major collection at the
   first allocation of the visit that closes a batch, inside its serialization.  Its end runs the
   probe's alarm, whose gc line is written while the guard line is being made: both stay framed. *)
let g5_gc start () =
  match in_target (fun () ->
      fill_batch ();
      Gc.full_major ();
      idle_until (start +. 31.0);
      Guard_support.at_allocation 1 (prepared matching) Gc.full_major)
  with
  | p, Ok true -> report "G5.gc" p "Gc.full_major-inside-the-batch-line" "inside" true
  | p, Ok false -> report "G5.gc" p "the-collection-never-ran" "inside" false
  | _, Error e -> fail "G5.gc" ("raised " ^ Printexc.to_string e)

(* G6: raw readings of the CPU clock, then sub-resolution operations at q = 1. *)
let g6 () =
  let reads = Array.make 10_001 0.0 in
  for i = 0 to 10_000 do reads.(i) <- Sys.time () done;
  for i = 1 to 10_000 do Printf.printf "G6.raw %.17g\n" (reads.(i) -. reads.(i - 1)) done;
  repeat_case "G6.sub-resolution" 200_000 matching

(* G9: the generated guard against the preserved original on 20,000 generated inputs, from the
   harness's own generator. *)
let g9 () =
  let rnd = Random.State.make [| 20261208 |] in
  let pick l = List.nth l (Random.State.int rnd (List.length l)) in
  let slot () = if Random.State.int rnd 5 = 0 then inline else CbnSAddr (pos (1000 + Random.State.int rnd 4)) in
  let cell () =
    match Random.State.int rnd 8 with
    | 0 -> Some done_cell | 1 -> Some CbnCBusy | 2 -> Some (CbnCFwd (pos 1)) | 3 -> None
    | _ ->
      let nvals = Random.State.int rnd 4 in
      let length = max 0 (nvals + pick [ -1; 0; 0; 0; 1 ]) in
      Some (susp ~goff:(Random.State.int rnd 2) ~nvals (List.init length (fun _ -> slot ()))
              (code ~path:(1 + Random.State.int rnd 2) (7 + Random.State.int rnd 2) prop))
  in
  let inputs = Array.init 20_000 (fun _ -> with_cells (cell ()) (cell ())) in
  let expected = Array.map reference inputs in
  match in_target_ok "G9.generated" (fun () ->
      let differ = ref 0 and trues = ref 0 in
      Array.iteri (fun i input ->
          let got = observed input in
          if got then incr trues;
          if got <> expected.(i) then incr differ) inputs;
      (!trues, !differ))
  with
  | Some (p, (trues, differ)) ->
    report "G9.generated" p (Printf.sprintf "%d-true-%d-differ" trues differ) "0-differ" (differ = 0)
  | None -> ()

(* G7: the configuration of the environment is the header's, or the plugin refused it when it was
   loaded, before this runs. *)
let g7 () = Printf.printf "G7 loaded\n%!"

let rows = [
  "G1", g1; "G2", g2; "G3", g3; "G4", g4; "G5-op-exception", g5_op_exception; "G5-fault", g5_fault;
  "G5-critical", g5_critical; "G5-overflow", g5_overflow; "G6", g6; "G9", g9;
]

let () =
  Printexc.record_backtrace true;
  match Array.to_list Sys.argv with
  | [ _; "G7" ] -> g7 ()
  | [ _; row ] ->
    if Sys.getenv_opt "BET2428_GUARD_DECL" <> Some target_name then begin
      Printf.printf "%s: BET2428_GUARD_DECL is not %s\n%!" row target_name;
      exit 3
    end;
    let run =
      if row = "G5-gc" then Some (fun () -> g5_gc (Unix.gettimeofday ()) ())
      else List.assoc_opt row rows
    in
    (match run with
     | Some run -> Probe.phase "checking" run
     | None -> invalid_arg ("unknown row: " ^ row));
    if !failures > 0 then exit 1
  | _ -> invalid_arg "usage: guard_profile.exe ROW"
