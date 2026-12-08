(* BET-2428's probe (branch bet-2428/probe, never merged; plan.md v20, T2).  It prints one line
   for each event to standard error, in the format of bench/PROBE.md, and only when the variable
   BET2428_PROBE is exactly "1" when the plugin is loaded.  Every function here returns unit or
   its argument, and changes no value of the checker.  When the probe is off, each one tests
   [on] and returns.

   Callers: the glue (g_metarocq_safechecker.mlg) and the hooks that probe_patch.py writes into
   the extracted OCaml (safeTemplateCheckerEta.ml, pCUICSafeCheckerEta.ml,
   pCUICTypeCheckerEta.ml, pCUICCallByNeedEta.ml, pCUICSafeReduceEta.ml). *)

(* [true] when BET2428_PROBE was "1" when this module was loaded. *)
val on : bool

(* [phase name f] returns [f ()].  On, it prints the start and end lines of phase [name]; if
   [f ()] raises, it prints the end line with the exception and raises it again with its
   backtrace.  The first phase that starts creates the GC alarm of the [gc] lines; the last
   one that ends deletes it. *)
val phase : string -> (unit -> 'a) -> 'a

(* The steps of one declaration in [PCUICSafeCheckerEta.check_wf_decls], in their order. *)
type step = Check_fresh | Make_abstract_env_ext | Check_wf_decl | Check_prim_op_decl

(* [decl_start kn decls]: the check of the declaration [kn] starts, [decls] being the older
   declarations; prints [decl-start].  Its first step is [Check_fresh].  On, it first gives the
   declaration's name and position to [Guard_profile.decl_start] (bench/PROBE.md, "BET2428-GUARD"). *)
val decl_start : Kernames.kername -> 'a list -> unit

(* [fresh_done r] returns [r], the result of [check_fresh]; on, it records the time. *)
val fresh_done : 'a -> 'a

(* [decl_step s]: the steps before [s] passed, and [s] runs now. *)
val decl_step : step -> unit

(* [decl_end ok]: the open declaration's check returned, [ok] when it passed every step;
   prints [decl-end], naming the current step when [ok] is false, then gives the declaration to
   [Guard_profile.decl_end]. *)
val decl_end : bool -> unit

(* A conversion of [PCUICTypeCheckerEta.convert]: [conv_begin t u] when it is called on [t] and
   [u] (the syntactic test runs; on, it keeps [t] and [u] until the conversion ends, for the
   heads of the [gc] line), [conv_to_machine] when the syntactic test said no and the machine
   runs, [conv_to_oracle] when the machine said "don't know" and the oracle runs.  It ends with
   one of: [conv_ok] (the current stage decided "convertible"), [conv_refused_fuel t u] (the
   oracle refused for lack of fuel; [t] and [u] were compared), [conv_refused t u t' u'] (the
   oracle refused, [t'] and [u'] being the weak-head normal forms of the message). *)
val conv_begin : PCUICAst.term -> PCUICAst.term -> unit
val conv_to_machine : unit -> unit
val conv_to_oracle : unit -> unit
val conv_ok : unit -> unit
val conv_refused_fuel : PCUICAst.term -> PCUICAst.term -> unit
val conv_refused :
  PCUICAst.term -> PCUICAst.term -> PCUICAst.term -> PCUICAst.term -> unit

(* The answer of one [PCUICCallByNeedEta.cbn_run].  [machine_ok yes budget left]: the machine
   answered [CbnCOk (yes, _, s)], [budget] being [cbn_steps] and [left] [s.cbn_st_steps].
   [machine_fail why steps]: it answered [CbnCFail w], [why] being the name of [w]'s
   constructor and [steps] the steps used when they are known ([Some cbn_steps] for
   [CbnWSteps], [None] otherwise). *)
val machine_ok : bool -> BinNums.coq_N -> BinNums.coq_N -> unit
val machine_fail : string -> BinNums.coq_N option -> unit

(* The machine steps of the running conversion so far.  The hook in
   [PCUICCallByNeedEta.cbn_tick] adds 1 for each step it allows, only when [on]: one test and
   one increment, no allocation.  [conv_begin] sets it to 0. *)
val machine_ticks : int ref

(* [machine_stuck kn]: [cbn_delta] answered that [kn] has no body. *)
val machine_stuck : Kernames.kername -> unit

(* Where [PCUICSafeReduceEta._reduce_stack] stops at a constant with no body. *)
type reducer_stop = Axiom | Prim_partial | Prim_no_denotation | Prim_not_literal

(* [reducer_stuck why kn]: the reducer gave [tConst kn _] as the head, for [why]. *)
val reducer_stuck : reducer_stop -> Kernames.kername -> unit
