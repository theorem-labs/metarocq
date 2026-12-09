(* Probe-only capture of the extracted convert and real bounded/full entries.
   FixtureExport retains eta_cbn_portfolio's individual typing witnesses before
   extraction erases them. No checker, fuel semantics or probe event is copied. *)
open Metarocq_template_plugin
open Metarocq_safechecker_plugin
open Datatypes
open BasicAst
open Universes0
open PCUICAst
open PCUICEnvironment
open PCUICErrorsEta
open PCUICTypeCheckerEta

let coq_string = Caml_bytestring.bytestring_of_caml_string
let cf = Config0.default_checker_flags
let guard = PCUICWfEnvImplEta.real_guard_impl
let na = { binder_name = Coq_nAnon; binder_relevance = Relevant }
let prop = Coq_tSort Sort.Coq_sProp
let rel0 = Coq_tRel O
let rel1 = Coq_tRel (S O)
let pp = Coq_tProd (na, prop, prop)
let false_ty = Coq_tProd (na, prop, rel0)
let id = Coq_tLambda (na, prop, rel0)
let app f x = Coq_tApp (f, x)
let double = Coq_tLambda (na, pp, Coq_tLambda (na, prop, app rel1 (app rel1 rel0)))
let rec iter = function 0 -> id | n -> app double (iter (n - 1))
let slow = app (iter 18) false_ty
let shared_context = [vdef na (app id false_ty) prop]
let slow_kn = (Kernames.MPfile [coq_string "EtaCbnSchedule"], coq_string "slow_const")
let slow_cb = { cst_type = prop; cst_body = Some slow;
                cst_universes = Monomorphic_ctx; cst_relevance = Relevant }

(* The canonical implementation used by schedule_rows is proof-erased by extraction.
   Package its actual struct exactly as optimized_abstract_env_impl packages its struct.
   Obj.repr carries the erased existential environment types, not a typing premise. *)
let implementation : PCUICWfEnvEta.abstract_env_impl =
  let open Specif in
  let erased = Obj.repr () in
  Coq_existT (erased, Coq_existT (erased, Coq_existT
    (Obj.magic (PCUICWfEnvImplEta.canonical_abstract_env_struct cf guard), erased)))

let empty = PCUICWfEnvEta.abstract_env_empty cf implementation
let empty_ext = PCUICWfEnvEta.abstract_env_empty_ext cf implementation empty
(* schedule_slow_env: ContextSet.empty, the pair of empty level and constraint sets. *)
let slow_env = { universes = (LevelSet.empty, ConstraintSet.empty);
                 declarations = [slow_kn, ConstantDecl slow_cb];
                 retroknowledge = Environment.Retroknowledge.empty }
(* The proof-erased fields of schedule_rows' [build_reference_impl_ext], using the same
   extracted graph builder and empty table. No guard or conversion implementation is copied. *)
let slow_sigma = (slow_env, Monomorphic_ctx)
let slow_ext =
  let graph = Specif.projT1 (PCUICWfEnvEta.graph_of_wf_ext cf slow_sigma) in
  Obj.repr {
    PCUICWfEnvImplEta.reference_impl_env_ext = slow_sigma;
    PCUICWfEnvImplEta.reference_impl_ext_graph = graph;
    PCUICWfEnvImplEta.reference_impl_ext_index = UGraph0.Coq_wGraph.index_of graph;
    PCUICWfEnvImplEta.reference_impl_ext_table = UGraph0.Coq_wGraph.pf_table_empty }
(* schedule_prod_t/u: closed products in the empty context, with typing witnesses
   schedule_prod_t_typed/u_typed and schedule_hprod_t/u in test-suite/eta_cbn_schedule.v. *)
let slow_const = Coq_tConst (slow_kn, [])
let prod_t = Coq_tProd (na, slow_const, false_ty)
let prod_u = Coq_tProd (na, slow_const, app id false_ty)
let ordinary = HeadMismatch (Conv, [], false_ty, [], pp)
let direct = ConvNotEnoughFuel (coq_string "schedule-direct-site")
let nested = LambdaNotConvertibleTypes ([], na, prop, rel0, [], na, prop, rel0,
    ConvNotEnoughFuel (coq_string "schedule-original-site"))

let error_only error = FixtureExport.native_error_only_oracle error error
let unreachable row = error_only (ConvNotEnoughFuel (coq_string (row ^ "-unreachable")))
let real_oracle = FixtureExport.native_real_oracle

let case = function
  | "S1" -> empty_ext, unreachable "S1", [], false_ty, false_ty, `Ok
  | "S2" -> empty_ext, unreachable "S2", shared_context, rel0, app id rel0, `Ok
  | "S3" -> slow_ext, real_oracle, [], prod_t, prod_u, `Ok
  | "S4" -> slow_ext, error_only ordinary, [], prod_t, prod_u, `Ok
  | "S5" -> empty_ext, error_only ordinary, [], false_ty, pp, `Ordinary
  | "S6-direct" -> slow_ext, error_only direct, [], prod_t, prod_u, `Ok
  | "S6-nested" -> slow_ext, error_only nested, [], prod_t, prod_u, `Ok
  | "S7-direct" -> empty_ext, error_only direct, [], false_ty, pp, `Fuel "schedule-direct-site"
  | "S7-nested" -> empty_ext, error_only nested, [], false_ty, pp, `Fuel "schedule-original-site"
  | "F1" | "F3" | "F7" -> empty_ext, real_oracle, shared_context, rel0, app id rel0, `Ok
  | "F2" -> empty_ext, error_only ordinary, shared_context, rel0, app id rel0, `Ok
  | "F4" -> slow_ext, real_oracle, [], prod_t, prod_u, `Ok
  | "P2-R1" -> empty_ext, unreachable "P2-R1", [], false_ty, false_ty, `Ok
  | "P2-R2" -> empty_ext, unreachable "P2-R2", shared_context, rel0, app id rel0, `Ok
  | "P2-R3" -> slow_ext, FixtureExport.native_real_bounded_error_full direct, [], prod_t, prod_u, `Ok
  | "P2-R4a" -> slow_ext, FixtureExport.native_bounded_error_real_full ordinary, [], prod_t, prod_u, `Ok
  | "P2-R4b-direct" ->
    slow_ext, FixtureExport.native_bounded_error_real_full FixtureExport.native_bounded_direct_error,
    [], prod_t, prod_u, `Ok
  | "P2-R4b-nested" ->
    slow_ext, FixtureExport.native_bounded_error_real_full FixtureExport.native_bounded_nested_fuel,
    [], prod_t, prod_u, `Ok
  | "P2-R6" ->
    empty_ext, FixtureExport.native_error_only_oracle ordinary FixtureExport.native_full_error,
    [], false_ty, pp, `FinalOrdinary
  | "P2-R7-direct" ->
    empty_ext, FixtureExport.native_error_only_oracle FixtureExport.native_bounded_error FixtureExport.native_full_direct_error,
    [], false_ty, pp, `Fuel "full-direct-site"
  | "P2-R7-nested" ->
    empty_ext, FixtureExport.native_error_only_oracle FixtureExport.native_bounded_error FixtureExport.native_full_nested_fuel,
    [], false_ty, pp, `Fuel "full-nested-site"
  | name -> invalid_arg ("unknown schedule row: " ^ name)

(* One declaration in one checking phase, with the real phase and declaration hooks. [before]
   runs first inside the phase; the schedule rows pass [ignore]. *)
let check row pb ~before (env, oracle, context, lhs, rhs, expected) =
  let name = (Kernames.MPfile [coq_string "Bet2428ScheduleProbe"], coq_string row) in
  Bet2428_probe.phase "checking" (fun () ->
    before ();
    Bet2428_probe.decl_start name [];
    ignore (Bet2428_probe.fresh_done ());
    Bet2428_probe.decl_step Bet2428_probe.Make_abstract_env_ext;
    Bet2428_probe.decl_step Bet2428_probe.Check_wf_decl;
    let result =
      if row = "P2-R5" then FixtureExport.native_r5_result pb
      else if row = "P2-R9" then FixtureExport.native_r9_result pb
      else convert cf implementation env oracle pb context lhs rhs in
    let outcome = match result with
      | Checked_c _ when expected = `Ok -> "Checked"
      | Refused_c (NotCumulSmaller (false, original_env, original_context, t, u, t', u', e))
        when expected = `Ordinary && original_env == env && original_context = context &&
             t = lhs && u = rhs && t' = lhs && u' = rhs && e = ordinary -> "NotCumulSmaller"
      | Refused_c (NotCumulSmaller (false, original_env, original_context, t, u, t', u', e))
        when expected = `FinalOrdinary && original_env == env && original_context = context &&
             t = lhs && u = rhs && t' = lhs && u' = rhs && e = FixtureExport.native_full_error -> "NotCumulSmaller"
      | Refused_c (NotEnoughFuel site) ->
        let site = Caml_bytestring.caml_string_of_bytestring site in
        if expected <> `Fuel site then failwith (row ^ ": unexpected fuel site " ^ site);
        "NotEnoughFuel:" ^ site
      | _ -> failwith (row ^ ": unexpected convert result")
    in
    (* The declaration harness has checked that the expected result was preserved. *)
    Bet2428_probe.decl_step Bet2428_probe.Check_prim_op_decl;
    Bet2428_probe.decl_end true;
    Printf.printf "%s %s %s\n%!" row (if pb = Conv then "Conv" else "Cumul") outcome)

(* GC-only capture modes. They are not schedule rows, and no benchmark figure comes from them:
   their seconds include the idle waits below. The writer prints a gc line at the end of a
   major GC cycle only when 30 s have passed since its last gc line or since the phase started.
   Each mode idles until that is true and then lets its target attempt open. gc-oracle requests
   a full collection inside its oracle; gc-short and gc-full leave the cycle end to the
   machine's own allocation in that attempt. The inputs are S3's (gc-short) or S4's
   (gc-oracle, gc-full): schedule_slow_X, schedule_prod_t/u, the empty context. *)
let gc_due = 31.0 (* seconds after the phase starts: the writer's 30 s and 1 s of margin *)
let gc_hold = 10.0 (* gc-oracle: seconds the oracle stays open after its gc line *)

(* Wait on the writer's wall clock. This adds real elapsed time, not synthetic timestamps. *)
let rec idle_until t =
  let now = Unix.gettimeofday () in
  if now < t then begin Unix.sleepf (t -. now); idle_until t end

(* A gc-* mode's stdout note, its [before] and its inputs, or None for another name.
   [start] is the harness's clock when the phase's function begins. The initial full
   collection precedes the wait; gc-oracle requests another after the alarm is due.
   Gc.major did not produce an oracle-stage alarm in H1 request 25. Request 26
   verified the full-collection variant with capture-gc GC_RUNS=gc-oracle:36.
   The GC-only oracle still returns only S4's ordinary error, never success. *)
let gc_case mode =
  let start = ref Float.nan in
  let mark () = start := Unix.gettimeofday () in
  let pause ~major ~hold () =
    Gc.full_major ();
    idle_until (!start +. gc_due);
    if major then Gc.full_major ();
    idle_until (!start +. gc_due +. hold);
    Some ordinary
  in
  (* The record fields keep extraction's erased typing witnesses: ten arguments here, eight for
     oracle_conv (pCUICTypeCheckerEta.mli's conv_oracle). Each pause starts only once all are given. *)
  let gc_error_oracle ~major ~hold =
    { real_oracle with oracle_conv_bounded = (fun _ _ _ _ _ _ _ _ _ _ -> pause ~major ~hold ()) }
  in
  let slow oracle = slow_ext, oracle, [], prod_t, prod_u, `Ok in
  match mode with
  | "gc-short" ->
    Some (Printf.sprintf "GC-only, S3 inputs and real oracle; Gc.full_major, then idle until %.1f s \
                          after the phase start, before the declaration" gc_due,
          (fun () -> mark (); Gc.full_major (); idle_until (!start +. gc_due)),
          slow real_oracle)
  | "gc-bounded-oracle" ->
    Some (Printf.sprintf "GC-only, S4 inputs; the GC-only error oracle runs Gc.full_major, idles \
                          until %.1f s after the phase start, runs Gc.full_major, idles %.1f s more, then \
                          answers S4's ordinary error" gc_due gc_hold,
          mark, slow (gc_error_oracle ~major:true ~hold:gc_hold))
  | "gc-full-oracle" ->
    let oracle = { (error_only ordinary) with
      oracle_conv = (fun _ _ _ _ _ _ _ _ -> pause ~major:true ~hold:gc_hold ()) } in
    Some ("GC-only, eta pair, real machine attempts and delayed error-only full field",
          mark, (FixtureExport.native_schedule_X, oracle, FixtureExport.native_eta_context,
                 FixtureExport.native_rel0, FixtureExport.native_eta, `Ordinary))
  | "gc-full" ->
    Some (Printf.sprintf "GC-only, S4 inputs; the GC-only error oracle runs Gc.full_major, idles \
                          until %.1f s after the phase start, then answers S4's ordinary error" gc_due,
          mark, slow (gc_error_oracle ~major:false ~hold:0.0))
  | _ -> None


(* Supplemental native identity capture: include unprinted syntactic conversions and
   repeated inputs in one declaration. Expected keys are computed independently of
   the observer, on the exact arguments supplied to the actual extracted convert. *)
let identity_cases pb =
  let name = (Kernames.MPfile [coq_string "Bet2428ScheduleProbe"], coq_string "identity") in
  Bet2428_probe.phase "checking" (fun () ->
    Bet2428_probe.decl_start name [];
    ignore (Bet2428_probe.fresh_done ());
    List.iteri (fun idx (context, lhs, rhs) ->
      (match convert cf implementation empty_ext real_oracle pb context lhs rhs with
       | Checked_c _ -> ()
       | _ -> failwith "identity: actual conversion did not accept");
      Printf.printf "%d %d\n%!" idx (Hashtbl.hash_param 1000 100000 (pb, context, lhs, rhs)))
      [[], false_ty, false_ty;
       shared_context, rel0, app id rel0;
       shared_context, rel0, app id rel0;
       shared_context @ shared_context, rel0, app id rel0;
       [], false_ty, app id false_ty;
       [], prop, prop];
    Bet2428_probe.decl_end true)

(* Only the capture harness has [-g]. Keep this origin out of line so a replacement
   trace cannot pass merely because a later transport or assertion has debug info. *)
let[@inline never] raise_sample_failure error : unit = raise error

let check_sample_backtrace label original transported =
  let expected = Printexc.raw_backtrace_entries original in
  if Array.length expected = 0 then
    failwith (label ^ ": injected sample backtrace is empty");
  (match Printexc.backtrace_slots_of_raw_entry expected.(0) with
   | Some slots when Array.length slots > 0 &&
       Printexc.Slot.is_raise slots.(0) &&
       Printexc.Slot.name slots.(0) = Some "Schedule_probe.raise_sample_failure" -> ()
   | _ -> failwith (label ^ ": injected sample backtrace has the wrong origin"));
  let actual = Printexc.raw_backtrace_entries transported in
  if Array.length actual < Array.length expected then
    failwith (label ^ ": sample failure lost its original backtrace");
  (* Reraises can append frames. Every raw entry captured at the origin must remain
     an identical prefix within this process, not just a nonempty printable trace. *)
  Array.iteri (fun i entry ->
    if entry <> actual.(i) then
      failwith (label ^ ": sample failure replaced its original backtrace")) expected

(* Negative captures use the actual extracted hooks. Each one-shot noncritical sample
   failure must preserve its exception/origin and leave the next conversion usable. *)
let sampling_cases pb =
  let name = (Kernames.MPfile [coq_string "Bet2428ScheduleProbe"], coq_string "sampling") in
  Bet2428_probe.phase "checking" (fun () ->
    Bet2428_probe.decl_start name [];
    List.iter (fun (label, site, context, lhs, rhs) ->
      let failure = Failure ("capture sample: " ^ label) in
      let original = ref None in
      Bet2428_probe.capture_fail_sample site (fun () ->
        try raise_sample_failure failure with e ->
          let bt = Printexc.get_raw_backtrace () in
          original := Some bt;
          Printexc.raise_with_backtrace e bt);
      (match convert cf implementation empty_ext real_oracle pb context lhs rhs with
       | _ -> failwith (label ^ ": noncritical sample failure was swallowed")
       | exception e ->
         let transported = Printexc.get_raw_backtrace () in
         if e != failure then
           failwith (label ^ ": sample failure changed exception identity");
         (match !original with
          | None -> failwith (label ^ ": sample failure did not reach its injected origin")
          | Some bt -> check_sample_backtrace label bt transported));
      (match convert cf implementation empty_ext real_oracle pb context lhs rhs with
       | Checked_c _ -> ()
       | _ -> failwith (label ^ ": conversion did not recover after sample failure"));
      Printf.printf "%s propagated cleaned\n%!" label)
      ["begin", Bet2428_probe.Conversion_start, [], false_ty, false_ty;
       "machine", Bet2428_probe.Machine_end, shared_context, rel0, app id rel0;
       "final", Bet2428_probe.Conversion_end, [], false_ty, false_ty];
    Bet2428_probe.decl_end true)

let rec nat_of_int n = if n = 0 then O else S (nat_of_int (n - 1))
let pb_name pb = if pb = Conv then "Conv" else "Cumul"
let default_bound = 4611686018427387904L
let nested_fuel = function ConvNotEnoughFuel _ -> false | e -> conv_error_fuel e <> None

let direct_entry row pb sample conv_bound red_bound f =
  let result =
    if Bet2428_probe.on then
      Bet2428_probe.capture_bounded_entry ~sample:(row ^ "/" ^ sample) ~pb:(pb_name pb)
        ~conv_bound ~red_bound f conv_error_fuel nested_fuel
    else f () in
  let answer = match result with None -> "accepted" | Some e ->
    if conv_error_fuel e = None then "error" else "fuel" in
  Printf.printf "%s %s %s %s\n%!" row (pb_name pb) sample answer;
  result

let reduction_site row =
  let rec find names sites = match names, sites with
    | name :: names, site :: sites -> if name = row then site else find names sites
    | _ -> invalid_arg ("unknown reduction entry: " ^ row) in
  find ["B01"; "B02"; "B03"; "B04"; "B05"; "B06"; "B07";
        "B08"; "B09"; "B10"; "B11"; "B12"; "B13"; "B14"]
    FixtureExport.native_all_reduction_sites

let entry_case row pb sample k =
  if row = "P2-R5-bounded" then
    ignore (direct_entry row pb "main" 1278L 1760L (fun () -> FixtureExport.native_eta_bounded_result pb))
  else if row = "P2-R8" then
    ignore (direct_entry row pb "main" 32L 5L (fun () -> FixtureExport.native_r8_result pb))
  else begin
    let site = reduction_site row in
    let bounded sample n =
      direct_entry row pb sample 128L (Int64.of_int n)
        (fun () -> FixtureExport.native_entry_result_nat site pb (nat_of_int n)) in
    let search () =
      let rec loop n first =
        if n = 128 then match first with
          | Some k when k > 0 -> Printf.printf "%s %s K %d\n%!" row (pb_name pb) k; k
          | _ -> failwith (row ^ ": no positive native K in 0..127")
        else
          let result = bounded ("search/" ^ string_of_int n) n in
          let first = match first, result with None, None -> Some n | _ -> first in
          loop (n + 1) first in
      loop 0 None in
    let at sample k = match sample with
      | "K-1" -> ignore (bounded sample (k - 1))
      | "K" -> ignore (bounded sample k)
      | "K+1" -> ignore (bounded sample (k + 1))
      | "default" -> ignore (direct_entry row pb sample 128L default_bound
          (fun () -> FixtureExport.native_entry_default_result site pb))
      | "full" -> ignore (direct_entry row pb sample default_bound default_bound
          (fun () -> FixtureExport.native_entry_full_result site pb))
      | _ -> invalid_arg "expected search, K-1, K, K+1, default or full" in
    if sample = "search" then ignore (search ())
    else if sample = "main" then begin
      let k = search () in
      List.iter (fun sample -> at sample k) ["K-1"; "K"; "K+1"; "default"; "full"]
    end else if k > 0 && k < 128 then at sample k
    else invalid_arg "boundary command requires native K in 1..127"
  end

let run row pb sample k =
  if row = "P2-R5" || row = "P2-R9" then
    (* The tuple supplies only the declaration harness; the typed wrapper is called in check. *)
    check row pb ~before:ignore
      (FixtureExport.native_schedule_X, real_oracle, [], false_ty, false_ty, `Ok)
  else if row = "P2-R5-bounded" || row = "P2-R8" ||
          (String.length row = 3 && row.[0] = 'B') then entry_case row pb sample k
  else if row = "identity" then identity_cases pb
  else if row = "sampling-ok" || row = "sampling-fail" then sampling_cases pb
  else match gc_case row with
    | Some (note, before, inputs) ->
      Printf.printf "%s %s: %s\n%!" row (pb_name pb) note;
      check row pb ~before inputs
    | None -> check row pb ~before:ignore (case row)

let () =
  Printexc.record_backtrace true;
  let parse_pb = function "Conv" -> Conv | "Cumul" -> Cumul | _ -> invalid_arg "expected Conv or Cumul" in
  match Array.to_list Sys.argv with
  | [_; row; pb] -> run row (parse_pb pb) "main" 0
  | [_; row; pb; sample] -> run row (parse_pb pb) sample 0
  | [_; row; pb; sample; k] -> run row (parse_pb pb) sample (int_of_string k)
  | _ -> invalid_arg "usage: schedule_probe ROW (Conv|Cumul) [SAMPLE [K]]"
