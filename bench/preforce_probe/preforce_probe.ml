(* The native rows of the pre-force census (bench/PROBE.md, "Native census rows"; plan v31, rows
   P1-P12).  Each row is one process, [preforce_probe.exe ROW]: one or more checking phases with
   the real phase hook, and one declaration with the real declaration hooks for each case.  A
   case runs the actual observer [PCUICCallByNeedEta.bet2428_preforce_observe] on a machine
   state built here through the generated interface, the actual extracted machine ([cbn_run],
   or [cbn_conv_term] on constructed environments) or [convert] on synthetic terms.  Nothing
   here classifies a visit or prints a
   probe line: the writer's lines carry the counts, and bench/test_preforce_read.py checks them
   against the plan's table.  Stdout has one line per case, the same with the probe on or off.
   The harness fails (exits nonzero) when a case does not run as it says: an injected exception
   that did not run inside the observer, or a critical one that did not come out of it. *)
open Metarocq_template_plugin
open Metarocq_safechecker_plugin
open Datatypes
open BasicAst
open Universes0
open PCUICAst
open PCUICEnvironment
open PCUICErrorsEta
open PCUICTypeCheckerEta
open PCUICCallByNeedEta

let coq_string = Caml_bytestring.bytestring_of_caml_string
let cf = Config0.default_checker_flags
let guard = PCUICWfEnvImplEta.real_guard_impl
let na = { binder_name = Coq_nAnon; binder_relevance = Relevant }
let prop = Coq_tSort Sort.Coq_sProp
let rel0 = Coq_tRel O
let rel1 = Coq_tRel (S O)
let pp = Coq_tProd (na, prop, prop)
let id = Coq_tLambda (na, prop, rel0)
let app f x = Coq_tApp (f, x)

let rec nat n = if n <= 0 then O else S (nat (n - 1))

(* [n] >= 1 as a [BinNums.positive], the type of heap addresses ([cbn_haddr]). *)
let rec pos n =
  if n <= 1 then BinNums.Coq_xH
  else if n land 1 = 0 then BinNums.Coq_xO (pos (n lsr 1))
  else BinNums.Coq_xI (pos (n lsr 1))

(* [n] >= 1 as a [String2pos.positive], the type of code keys ([cbn_code]'s [cbn_c_entry] and
   [cbn_c_path], the keys of [cbn_memo_add_entry]).  It is another type than [BinNums.positive]. *)
let rec key n =
  if n <= 1 then Metarocq_safechecker_plugin.String2pos.Coq_xH
  else if n land 1 = 0 then Metarocq_safechecker_plugin.String2pos.Coq_xO (key (n lsr 1))
  else Metarocq_safechecker_plugin.String2pos.Coq_xI (key (n lsr 1))

(* ------------------------------------------------------------ the checker's environment *)

(* As bench/schedule_probe: the canonical implementation's actual struct, packaged as
   optimized_abstract_env_impl packages it.  Obj.repr carries the erased existential
   environment types, not a typing premise. *)
let implementation : PCUICWfEnvEta.abstract_env_impl =
  let open Specif in
  let erased = Obj.repr () in
  Coq_existT (erased, Coq_existT (erased, Coq_existT
    (Obj.magic (PCUICWfEnvImplEta.canonical_abstract_env_struct cf guard), erased)))

let kn name = (Kernames.MPfile [coq_string "Bet2428PreforceProbe"], coq_string name)
let const name = Coq_tConst (kn name, [])
let constant ty body =
  { cst_type = ty; cst_body = body; cst_universes = Monomorphic_ctx; cst_relevance = Relevant }

(* A : Prop -> Prop and A2 : Prop -> Prop -> Prop have no body; H := A (id Prop).  The machine
   unfolds H through its delta memo, so each unfolding of H evaluates the same code. *)
let a = const "A" and a2 = const "A2" and h = const "H"

let census_env = {
  universes = (LevelSet.empty, ConstraintSet.empty);
  declarations = [
    kn "H", ConstantDecl (constant prop (Some (app a (app id prop))));
    kn "A2", ConstantDecl (constant (Coq_tProd (na, prop, pp)) None);
    kn "A", ConstantDecl (constant pp None) ];
  retroknowledge = Environment.Retroknowledge.empty }

(* The proof-erased fields of a reference implementation's extended environment, with the
   extracted graph builder and empty table, as bench/schedule_probe builds them. *)
let ext =
  let sigma = (census_env, Monomorphic_ctx) in
  let graph = Specif.projT1 (PCUICWfEnvEta.graph_of_wf_ext cf sigma) in
  Obj.repr {
    PCUICWfEnvImplEta.reference_impl_env_ext = sigma;
    PCUICWfEnvImplEta.reference_impl_ext_graph = graph;
    PCUICWfEnvImplEta.reference_impl_ext_index = UGraph0.Coq_wGraph.index_of graph;
    PCUICWfEnvImplEta.reference_impl_ext_table = UGraph0.Coq_wGraph.pf_table_empty }

(* Contexts, Rel 0 first: x := Prop (a definition) and f : Prop -> Prop (an assumption). *)
let gamma_xf = [ vdef na prop prop; vass na pp ]
let gamma_f = [ vass na pp ]

let why_name = function
  | CbnWDepth -> "CbnWDepth" | CbnWSteps -> "CbnWSteps" | CbnWDangling -> "CbnWDangling"
  | CbnWBusy -> "CbnWBusy" | CbnWShape -> "CbnWShape" | CbnWCtx -> "CbnWCtx"
  | CbnWDelta -> "CbnWDelta" | CbnWGcDangling -> "CbnWGcDangling" | CbnWGcFuel -> "CbnWGcFuel"
  | CbnWRoots -> "CbnWRoots"

(* The actual machine, [cbn_run], on [t] and [u] in [gamma]: its answer. *)
let machine gamma t u =
  match cbn_run cf implementation ext gamma (nat (List.length gamma)) Conv t u with
  | CbnYes -> "CbnYes"
  | CbnNoRule -> "CbnNoRule"
  | CbnFail w -> "CbnFail " ^ why_name w

let ordinary = HeadMismatch (Conv, [], prop, [], pp)
let error_only : conv_oracle = fun _ _ _ _ _ _ _ _ -> Some ordinary

(* The actual [convert] on [t] and [u] in [gamma] with [oracle]: its result. *)
let converted ?(oracle = error_only) gamma t u =
  match convert cf implementation ext oracle Conv gamma t u with
  | Checked_c _ -> "Checked"
  | Refused_c (NotCumulSmaller _) -> "NotCumulSmaller"
  | Refused_c (NotEnoughFuel _) -> "NotEnoughFuel"
  | Refused_c _ -> "Refused"
  | TypeError_c _ -> "TypeError"

(* Two refused conversions in [gamma_f].  [t1]/[u1]: f (id Prop) and f (id (Prop -> Prop)); the
   machine compares two suspensions of different codes, forces them and answers CbnNoRule.
   [t2]/[u2]: A2 H Prop and A2 (id H) (Prop -> Prop); the machine compares two suspensions of
   different codes, forces them, compares two suspensions of H's own argument, then two values,
   and answers CbnNoRule. *)
let t1 = app rel0 (app id prop) and u1 = app rel0 (app id pp)
let t2 = app (app a2 h) prop and u2 = app (app a2 (app id h)) pp

(* P11's inputs, for the actual [cbn_conv_term] (the entry of F's mutual conversion, as
   [cbn_run] calls it) on constructed environments.  [lam] is one code of
   [fun z : Prop => Rel 1], whose body uses environment position 0; [sort] one code of Prop.
   Both are made by [cbn_new_entry], as [cbn_run] makes its two codes.  [addr] and [addr'] are
   the addresses of two distinct cells, each holding Prop's value, as [cbn_materialize]
   allocates a sort; [inl] is Prop as an inline slot.  The state is [cbn_init] with these
   entries and those two cells. *)
let p11_inputs () =
  let (lam, s) = cbn_new_entry cf implementation ext (Coq_tLambda (na, prop, rel1)) [] cbn_init in
  let (sort, s) = cbn_new_entry cf implementation ext prop [] s in
  let (a, s) = cbn_alloc_now (CbnCDone (CbnVOpen (cbn_env_empty, sort))) s in
  let (a', s) = cbn_alloc_now (CbnCDone (CbnVOpen (cbn_env_empty, sort))) s in
  (lam, sort, CbnSInl ([], O, O, sort), CbnSAddr a, CbnSAddr a', s)

(* [cbn_conv_term] at depth [cbn_depth], level 0, in the empty context: its answer. *)
let conv_term e1 c1 e2 c2 s =
  match cbn_conv_term cf implementation ext [] O cbn_depth O Conv e1 c1 e2 c2 [] s with
  | CbnCOk ((b, _), _) -> if b then "CbnCOk true" else "CbnCOk false"
  | CbnCFail w -> "CbnCFail " ^ why_name w

(* Two closures of [lam] whose environments hold one slot each, [left] and [right]: the
   machine compares them with cbn_conv_same_code and cbn_same_code_cells, which call
   cbn_conv_slot on the two slots of environment position 0.  [`Address] and
   [`Other_address] are the two distinct cells: the control P11.address-address-control
   compares them, so cbn_conv_slot takes its unequal-address arm and calls the observer
   once. *)
let p11_slots left right () =
  let (lam, _, inl, addr, addr', s) = p11_inputs () in
  let slot = function `Inline -> inl | `Address -> addr | `Other_address -> addr' in
  let env x = { cbn_ev_vals = [ slot x ]; cbn_ev_nvals = S O; cbn_ev_goff = O } in
  conv_term (env left) lam (env right) lam s

(* Prop against Prop, two codes of two entries in empty environments: no slot is compared. *)
let p11_direct () =
  let (_, sort, _, _, _, s) = p11_inputs () in
  let (sort', s) = cbn_new_entry cf implementation ext prop [] s in
  conv_term cbn_env_empty sort cbn_env_empty sort' s

(* ------------------------------------------------------------ machine states for the observer *)

let code ?(path = 1) entry term = { cbn_c_entry = key entry; cbn_c_path = key path; cbn_c_term = term }
let susp ?(goff = 0) ~nvals vals c = CbnCSusp (vals, nat nvals, nat goff, c)

(* [n] address slots, 1000 + i at position i, as one new list. *)
let addrs ?(from = 1000) n = List.init n (fun i -> CbnSAddr (pos (from + i)))

let inline = CbnSInl ([], O, O, code 9 prop)
let done_cell = CbnCDone (CbnVNeu (CbnNVar O, []))

(* Addresses that no state below allocates. *)
let missing = [| pos (1 lsl 40); pos ((1 lsl 40) + 1) |]

(* [state] (by default [cbn_init]) with [c1] then [c2] allocated by [cbn_alloc_now], or, for
   [None], a missing address; the two addresses and the state. *)
let with_cells ?(state = cbn_init) c1 c2 =
  let place c i s = match c with Some c -> cbn_alloc_now c s | None -> (missing.(i), s) in
  let (a1, s) = place c1 0 state in
  let (a2, s) = place c2 1 s in
  (a1, a2, s)

(* The observer's call on [c1] and [c2], with their state built now: calling the closure
   allocates nothing before the observer runs, which the fault and pending rows need. *)
let prepared ?state c1 c2 =
  let (a1, a2, s) = with_cells ?state c1 c2 in
  fun () -> bet2428_preforce_observe a1 a2 s

let observe ?state c1 c2 () = prepared ?state c1 c2 ()

(* The P5 pair: one code ID, empty environments, nvals 0. *)
let p5_prepared () =
  prepared (Some (susp ~nvals:0 [] (code 7 prop))) (Some (susp ~nvals:0 [] (code 7 prop)))

let p5 () = p5_prepared () ()

(* Two suspensions of code 7 with [nvals] and the slot lists [l1], [l2]. *)
let same_id ?goff ~nvals l1 l2 =
  observe (Some (susp ?goff ~nvals l1 (code 7 prop))) (Some (susp ?goff ~nvals l2 (code 7 prop)))

(* ------------------------------------------------------------ phases, declarations, cases *)

let checking f = Bet2428_probe.phase "checking" f

let declaration case f =
  let name = (Kernames.MPfile [coq_string "Bet2428PreforceProbe"], coq_string case) in
  Bet2428_probe.decl_start name [];
  ignore (Bet2428_probe.fresh_done ());
  Bet2428_probe.decl_step Bet2428_probe.Make_abstract_env_ext;
  Bet2428_probe.decl_step Bet2428_probe.Check_wf_decl;
  let note = f () in
  Bet2428_probe.decl_step Bet2428_probe.Check_prim_op_decl;
  Bet2428_probe.decl_end true;
  Printf.printf "%s %s\n%!" case note

(* A case of observer calls: [run] makes them. *)
let observed run () = run (); "observed"

(* Outside a declaration, inside the checking phase. *)
let outside case f = Printf.printf "%s %s\n%!" case (f ())

let cases list = checking (fun () -> List.iter (fun (case, f) -> declaration case f) list)

(* Wait on the writer's wall clock: real elapsed time, not a synthetic timestamp. *)
let rec idle_until t =
  let now = Unix.gettimeofday () in
  if now < t then begin Unix.sleepf (t -. now); idle_until t end

(* The writer prints a gc line at the end of a major cycle, 30 s or more after its last gc line
   or the alarm's creation; [gc_due] is that and 1 s of margin. *)
let gc_due = 31.0

(* ------------------------------------------------------------ the rows *)

let kinds =
  [ "susp", Some (susp ~nvals:0 [] (code 7 prop)); "done", Some done_cell; "busy", Some CbnCBusy;
    "fwd", Some (CbnCFwd (pos 1)); "missing", None ]

let max_count = max_int

let rows : (string * (unit -> unit)) list = [
  (* P1: equal addresses.  f x against f x, x a definition of the context: both spines hold
     x's one cell, so cbn_conv_slot takes its alias arm and the observer is not called. *)
  "P1", (fun () -> cases [ "P1", (fun () -> machine gamma_xf (app rel1 rel0) (app rel1 rel0)) ]);

  (* P2: each ordered pair of cell kinds, the first slot's cell first. *)
  "P2", (fun () ->
      cases (List.concat_map (fun (k1, c1) ->
          List.map (fun (k2, c2) -> ("P2." ^ k1 ^ "." ^ k2, observed (observe c1 c2))) kinds) kinds));

  (* P3: goff or nvals differs (also with different code IDs: the shape is compared first). *)
  "P3", (fun () ->
      cases [
        "P3.goff", observed (observe (Some (susp ~goff:0 ~nvals:0 [] (code 7 prop)))
                               (Some (susp ~goff:1 ~nvals:0 [] (code 7 prop))));
        "P3.nvals", observed (observe (Some (susp ~nvals:1 (addrs 1) (code 7 prop)))
                                (Some (susp ~nvals:2 (addrs 2) (code 7 prop))));
        "P3.goff-and-code", observed (observe (Some (susp ~goff:0 ~nvals:0 [] (code 7 prop)))
                                        (Some (susp ~goff:1 ~nvals:0 [] (code 8 prop)))) ]);

  (* P4: same shape, different code IDs: another entry, another path, or different
     environments too (the code ID is compared before the environments). *)
  "P4", (fun () ->
      cases [
        "P4.entry", observed (observe (Some (susp ~nvals:0 [] (code 7 prop)))
                                (Some (susp ~nvals:0 [] (code 8 prop))));
        "P4.path", observed (observe (Some (susp ~nvals:0 [] (code ~path:2 7 prop)))
                               (Some (susp ~nvals:0 [] (code ~path:3 7 prop))));
        "P4.environment-too", observed (observe (Some (susp ~nvals:1 (addrs 1) (code 7 prop)))
                                          (Some (susp ~nvals:1 [ inline ] (code 8 prop)))) ]);

  (* P5: one code ID, two empty environments, nvals 0. *)
  "P5", (fun () -> cases [ "P5", observed p5 ]);

  (* P6: equal addresses at every position, lengths equal to nvals: physically separate lists,
     one shared list, and a nonzero goff. *)
  "P6", (fun () ->
      let shared = addrs 3 in
      cases [
        "P6.1", observed (same_id ~nvals:1 (addrs 1) (addrs 1));
        "P6.8", observed (same_id ~nvals:8 (addrs 8) (addrs 8));
        "P6.256", observed (same_id ~nvals:256 (addrs 256) (addrs 256));
        "P6.shared", observed (same_id ~nvals:3 shared shared);
        "P6.goff", observed (same_id ~goff:2 ~nvals:2 (addrs 2) (addrs 2)) ]);

  (* P7: a differing address or an inline slot at an inspected position. *)
  "P7", (fun () ->
      let differ = List.mapi (fun i x -> if i = 3 then CbnSAddr (pos 5000) else x) (addrs 5) in
      cases [
        "P7.address", observed (same_id ~nvals:5 (addrs 5) differ);
        "P7.inline-left", observed (same_id ~nvals:2 (inline :: addrs ~from:1001 1) (addrs 2));
        "P7.inline-right", observed (same_id ~nvals:2 (addrs 2) (inline :: addrs ~from:1001 1));
        "P7.inline-both", observed (same_id ~nvals:1 [ inline ] [ inline ]) ]);

  (* P8: a length error before position 256, between the sides or against nvals. *)
  "P8", (fun () ->
      cases [
        "P8.left-short", observed (same_id ~nvals:3 (addrs 2) (addrs 3));
        "P8.right-short", observed (same_id ~nvals:3 (addrs 3) (addrs 2));
        "P8.nvals-above", observed (same_id ~nvals:3 (addrs 2) (addrs 2));
        "P8.nvals-below", observed (same_id ~nvals:2 (addrs 3) (addrs 3));
        "P8.255-256", observed (same_id ~nvals:256 (addrs 255) (addrs 256)) ]);

  (* P9: the 256-position limit (plan section 13). *)
  "P9", (fun () ->
      cases [
        "P9.255", observed (same_id ~nvals:255 (addrs 255) (addrs 255));
        "P9.256", observed (same_id ~nvals:256 (addrs 256) (addrs 256));
        "P9.257", observed (same_id ~nvals:257 (addrs 257) (addrs 257));
        "P9.256-257", observed (same_id ~nvals:256 (addrs 256) (addrs 257));
        "P9.257-300", observed (same_id ~nvals:257 (addrs 257) (addrs 300));
        "P9.100-300", observed (same_id ~nvals:300 (addrs 100) (addrs 300));
        "P9.300-nvals-10", observed (same_id ~nvals:10 (addrs 300) (addrs 300));
        "P9.256-nvals-300", observed (same_id ~nvals:300 (addrs 256) (addrs 256)) ]);

  (* P10: different code IDs with equal structure, with different structure, and with entries
     that the state's memo records as not well formed. *)
  "P10", (fun () ->
      let entry m = cbn_memo_add_entry { cbn_ce_term = prop; cbn_ce_inst = []; cbn_ce_wf = false } m in
      let (i1, m) = entry cbn_memo_empty in
      let (i2, m) = entry m in
      let state = { cbn_init with cbn_st_memo = m } in
      let ill c = { cbn_c_entry = c; cbn_c_path = cbn_path_nil; cbn_c_term = prop } in
      cases [
        "P10.equal-structure", observed (observe (Some (susp ~nvals:2 (addrs 2) (code 7 prop)))
                                           (Some (susp ~nvals:2 (addrs 2) (code 8 prop))));
        "P10.different-structure", observed (observe (Some (susp ~nvals:0 [] (code 7 prop)))
                                               (Some (susp ~nvals:0 [] (code 8 pp))));
        "P10.ill-formed", observed (observe ~state (Some (susp ~nvals:0 [] (ill i1)))
                                      (Some (susp ~nvals:0 [] (ill i2)))) ]);

  (* P11: inline/inline, address/inline and inline/address slots, which cbn_conv_slot compares
     without the observer, and a comparison with no slot (the direct cbn_conv_term site).  Each
     case calls cbn_conv_term itself, on p11_inputs' codes and environments.  The positive path
     control, last, builds the same closures with two distinct address slots: its one visit
     shows that this construction reaches cbn_conv_slot on environment position 0. *)
  "P11", (fun () ->
      cases [
        "P11.inline-inline", p11_slots `Inline `Inline;
        "P11.address-inline", p11_slots `Address `Inline;
        "P11.inline-address", p11_slots `Inline `Address;
        "P11.direct", p11_direct;
        "P11.address-address-control", p11_slots `Address `Other_address ]);

  (* P12: a noncritical exception inside the observer (counted as a fault, the observer
     returns), a critical one (counted, raised again), and P5 visits at the counter limit. *)
  "P12-fault", (fun () ->
      cases [ "P12.fault", (fun () ->
          let observer = p5_prepared () in
          if not (Preforce_support.at_first_allocation observer (fun () -> failwith "injected observer fault"))
          then failwith "P12.fault: the injected exception did not run inside the observer";
          "injected Failure; the observer returned") ]);

  "P12-critical", (fun () ->
      cases [ "P12.critical", (fun () ->
          let observer = p5_prepared () in
          match Preforce_support.at_first_allocation observer (fun () -> raise Sys.Break) with
          | _ -> failwith "P12.critical: Sys.Break did not come out of the observer"
          | exception Sys.Break -> "injected Sys.Break; it came out of the observer") ]);

  "P12-overflow", (fun () ->
      cases (List.map (fun (case, p) ->
          (case, (fun () -> Preforce_support.preset p; p5 (); Printf.sprintf "preset %d, observed" p)))
          [ "P12.max-1", max_count - 2; "P12.max", max_count - 1; "P12.max+1", max_count ]));

  (* A snapshot during the observer's update: the first allocation inside the observer runs a
     full major collection, whose end runs the writer's alarm, 31 s after the phase started. *)
  "P12-pending", (fun () ->
      checking (fun () ->
          let start = Unix.gettimeofday () in
          declaration "P12.pending" (fun () ->
              Gc.full_major ();
              idle_until (start +. gc_due);
              let observer = p5_prepared () in
              if not (Preforce_support.at_first_allocation observer Gc.full_major)
              then failwith "P12.pending: the collection did not run inside the observer";
              "Gc.full_major at the observer's first allocation, 31 s after the phase start")));

  (* Scopes, indexes and resets through actual events: an observer call and refused
     conversions outside a declaration, two declarations with refused conversions, then a
     second checking phase. *)
  "PROTO-scopes", (fun () ->
      checking (fun () ->
          outside "PROTO.outside.observe" (observed p5);
          outside "PROTO.outside.convert-1" (fun () -> converted gamma_f t1 u1);
          declaration "PROTO.D1" (fun () ->
              let r1 = converted gamma_f t1 u1 in
              let r2 = converted gamma_f t2 u2 in
              r1 ^ " " ^ r2);
          declaration "PROTO.D2" (fun () -> converted gamma_f t2 u2);
          outside "PROTO.outside.convert-2" (fun () -> converted gamma_f t1 u1));
      checking (fun () ->
          outside "PROTO.second-phase.observe"
            (observed (observe (Some (susp ~goff:0 ~nvals:0 [] (code 7 prop)))
                               (Some (susp ~goff:1 ~nvals:0 [] (code 7 prop)))))));

  (* gc lines: one outside a declaration after an observer call, one inside a refused
     conversion whose oracle runs a full major collection 31 s later. *)
  "PROTO-gc", (fun () ->
      checking (fun () ->
          let start = Unix.gettimeofday () in
          Gc.full_major ();
          outside "PROTO.gc.outside" (fun () ->
              p5 ();
              idle_until (start +. gc_due);
              Gc.full_major ();
              "observed; Gc.full_major 31 s after the phase start");
          let gc_oracle : conv_oracle = fun _ _ _ _ _ _ _ _ ->
            idle_until (start +. (2.0 *. gc_due));
            Gc.full_major ();
            Some ordinary
          in
          declaration "PROTO.gc.conversion" (fun () ->
              converted ~oracle:gc_oracle gamma_f t2 u2 ^ "; the oracle ran Gc.full_major 62 s after the phase start")));
]

let () =
  Printexc.record_backtrace true;
  match Array.to_list Sys.argv with
  | [ _; row ] ->
    (match List.assoc_opt row rows with
     | Some run -> run ()
     | None -> invalid_arg ("unknown row: " ^ row))
  | _ -> invalid_arg "usage: preforce_probe ROW"
