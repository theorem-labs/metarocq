(* BET-2428's probe (branch bet-2428/preforce-census, never merged; plan v31, G1 census).  It
   prints one line for each event to standard error, in format 4 of bench/PROBE.md, and only when
   the variable BET2428_PROBE is exactly "1" when the plugin is loaded.  Every function here
   returns unit or its argument, and changes no value of the checker.  When the probe is off,
   each hook tests [on] and returns; the census observer's call site tests [on] before it calls
   the observer, so [preforce_enter], [preforce_pair], [preforce_susp] and [preforce_failed] do
   not test it again.

   Callers: the glue (g_metarocq_safechecker.mlg) and the hooks that probe_patch.py writes into
   F's extracted OCaml (safeTemplateCheckerEta.ml, pCUICSafeCheckerEta.ml,
   pCUICTypeCheckerEta.ml, pCUICCallByNeedEta.ml, pCUICSafeReduceEta.ml); [preforce_set] only by
   the native census harness's support module (bench/preforce_probe/preforce_support.ml). *)

(* [true] when BET2428_PROBE was "1" when this module was loaded. *)
val on : bool

(* [phase name f] returns [f ()].  On, it prints the start and end lines of phase [name]; if
   [f ()] raises, it prints the end line with the exception and raises it again with its
   backtrace.  The first phase that starts creates the GC alarm of the [gc] lines; the last
   one that ends deletes it.  A [checking] phase's start resets the census's outside counts and
   outside conversion index. *)
val phase : string -> (unit -> 'a) -> 'a

(* The steps of one declaration in [PCUICSafeCheckerEta.check_wf_decls], in their order. *)
type step = Check_fresh | Make_abstract_env_ext | Check_wf_decl | Check_prim_op_decl

(* [decl_start kn decls]: the check of the declaration [kn] starts, [decls] being the older
   declarations; prints [decl-start] and resets the census's declaration counts and conversion
   index.  Its first step is [Check_fresh]. *)
val decl_start : Kernames.kername -> 'a list -> unit

(* [fresh_done r] returns [r], the result of [check_fresh]; on, it records the time. *)
val fresh_done : 'a -> 'a

(* [decl_step s]: the steps before [s] passed, and [s] runs now. *)
val decl_step : step -> unit

(* [decl_end ok]: the open declaration's check returned, [ok] when it passed every step;
   prints [decl-end], naming the current step when [ok] is false. *)
val decl_end : bool -> unit

(* A conversion of [PCUICTypeCheckerEta.convert]: [conv_begin t u] when it is called on [t] and
   [u] (the syntactic test runs; on, it keeps [t] and [u] until the conversion ends, for the
   heads of the [gc] line, resets the census's conversion counts and numbers the conversion),
   [conv_to_machine] when the syntactic test said no and the machine runs, [conv_to_oracle] when
   the machine said "don't know" and the oracle runs.  It ends with one of: [conv_ok] (the
   current stage decided "convertible"), [conv_refused_fuel t u] (the oracle refused for lack of
   fuel; [t] and [u] were compared), [conv_refused t u t' u'] (the oracle refused, [t'] and [u']
   being the weak-head normal forms of the message). *)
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

(* The pre-force census (bench/PROBE.md, "The pre-force census").  The observer
   [PCUICCallByNeedEta.bet2428_preforce_observe] classifies one visit of [cbn_conv_slot]'s
   unequal-address arm: [preforce_enter ()] first, then exactly one of [preforce_pair l r] (the
   cells are not both suspensions: [l] is the first slot's cell, [r] the second's),
   [preforce_susp c] (both are suspensions, of class [c]) or [preforce_failed e] (the
   classification raised [e]).  Each visit adds to the running conversion's counts, if a
   conversion runs, and to the open declaration's or, with none open, the outside counts.  A
   count never exceeds [max_int]: one more sets the scope's overflow flag instead.
   [preforce_failed e] counts the visit and a fault, then raises [e] again with its backtrace
   when [e] is critical ([CErrors.noncritical] false); a noncritical [e] stays here, so the
   checker's path is unchanged. *)
type preforce_cell = Susp | Done | Busy | Fwd | Missing

type preforce_class =
  | Shape_mismatch
  | Unknown_code
  | Free_same_id
  | Unknown_environment
  | Invalid_environment
  | Inspection_limit

(* The environment positions the observer inspects at most: 256. *)
val preforce_env_limit : int

val preforce_enter : unit -> unit
val preforce_pair : preforce_cell -> preforce_cell -> unit
val preforce_susp : preforce_class -> unit
val preforce_failed : exn -> unit

(* [preforce_set scope key v] sets the count [key] of [scope] to [v]: [key] is a key of the
   wire counter object ("visits", "faults", a cell pair such as "susp/susp", a class such as
   "free_same_id"); another key raises [Invalid_argument].  Only the native census harness's
   support module calls it, to preset counts before an observer call; no hook calls it. *)
type preforce_scope = Conversion | Declaration | Outside

val preforce_set : preforce_scope -> string -> int -> unit
