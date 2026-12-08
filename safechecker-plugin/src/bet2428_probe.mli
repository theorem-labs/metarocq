(* BET-2428 P1 format-5 diagnostic on m2-shadow; never merged.
   Observation is enabled only by BET2428_PROBE=1 at module initialization.
   Configuration is validated before any checker attempt, even with observation off.
   The shadow result is discarded. A verdict-oracle CPU cut alone forces the existing
   full-machine fallback, via the caller's ConvNotEnoughFuel value.
   Callers: g_metarocq_safechecker.mlg, probe_patch.py's extracted hooks and the native
   bench/schedule_probe harness. Wire fields and units: bench/PROBE.md. *)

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
   declarations; prints [decl-start].  Its first step is [Check_fresh]. *)
val decl_start : Kernames.kername -> 'a list -> unit

(* [fresh_done r] returns [r], the result of [check_fresh]; on, it records the time. *)
val fresh_done : 'a -> 'a

(* [decl_step s]: the steps before [s] passed, and [s] runs now. *)
val decl_step : step -> unit

(* [decl_end ok]: the open declaration's check returned, [ok] when it passed every step;
   prints [decl-end], naming the current step when [ok] is false. *)
val decl_end : bool -> unit

(* The declaration-local index counts ALL conversion entries, starting at zero.
   Only the terms needed for an open GC snapshot are retained. *)
val conv_begin : PCUICAst.term -> PCUICAst.term -> unit
(* Call after the machine closes and before either oracle opens, only for routed calls.
   A bounded hash match is a candidate repeat, never proof of equal inputs. *)
val oracle_key : 'le -> 'gamma -> PCUICAst.term -> PCUICAst.term -> int
(* Capture-only override, also used with observation off for verdict parity. Otherwise
   returns the very same extracted budget. It does not change the full-machine budget. *)
val short_budget : BinNums.coq_N -> BinNums.coq_N
val conv_to_machine : BinNums.coq_N -> unit
val conv_to_full_machine : BinNums.coq_N -> unit
(* True only after a successful short machine whose measured CPU meets the threshold.
   The caller runs a shadow on the same original inputs and discards its result. *)
val shadow_due : unit -> bool
(* Opens/closes the shared counting-fuel scope, preserving checker exceptions/backtraces.
   A cut dominates even a caught-fuel success. On the verdict path the returned error
   forces the ACTUAL full-machine fallback; off, just calls f and returns its value. *)
val run_oracle :
  key:int -> shadow:bool -> (unit -> 'e option) -> ('e -> Bytestring.String.t option) -> 'e -> 'e option
(* Only open oracle scopes replace default_fuel. All other type-checker reductions,
   including observation-off calls, receive the original extracted fuel unchanged. *)
val counting_fuel_active : unit -> bool
(* Called by the two extracted typed fuel factories: true = conversion, false = reducer.
   Root depth is one; inactive calls record nothing and never cut. No PCUICFuelEta
   dependency is permitted in this observer (the mlpack orders it earlier). *)
val fuel_request : bool -> int -> bool
(* Native F5 only: the same counting scope/timer/writer as run_oracle, but no deciding
   conversion or machine aggregates. Requires explicit capture mode and observation. *)
val capture_fuel :
  ?limit:float -> string -> (unit -> 'e option) -> ('e -> Bytestring.String.t option) -> 'e -> unit
(* One-shot noncritical sample failure, native negative captures only. Requires capture
   mode and observation, and cannot be enabled by configuration or benchmark inputs.
   [capture_fail_sample site fail] clears the armed callback before calling [fail ()]
   at [site]. The callback must raise (returning is rejected). Its exception and original
   backtrace must propagate unchanged. The harness supplies a debug-enabled origin. *)
type sample_site = Conversion_start | Machine_end | Conversion_end
val capture_fail_sample : sample_site -> (unit -> unit) -> unit
val conv_abort : unit -> unit
val conv_ok : unit -> unit
val conv_refused_fuel : PCUICAst.term -> PCUICAst.term -> unit
val conv_refused :
  PCUICAst.term -> PCUICAst.term -> PCUICAst.term -> PCUICAst.term -> unit

(* Each actual [cbn_run] or [cbn_run_budget] passes, after building both roots, the steps of
   the state it gives [cbn_conv_term]: its actual N-valued starting budget. [machine_ok yes
   budget left] records [budget - left]. A [CbnWSteps] failure supplies [Some budget]; other
   failures supply [None], as they carry no state. *)
val machine_begin : BinNums.coq_N -> unit
val machine_ok : bool -> BinNums.coq_N -> BinNums.coq_N -> unit
val machine_fail : string -> BinNums.coq_N option -> unit

(* The machine steps of the running conversion so far.  The hook in
   [PCUICCallByNeedEta.cbn_tick] adds 1 for each step it allows, only when [on]: one test and
   one increment, no allocation. [machine_begin] resets it for each pass. *)
val machine_ticks : int ref

(* [machine_stuck kn]: [cbn_delta] answered that [kn] has no body. *)
val machine_stuck : Kernames.kername -> unit

(* Where [PCUICSafeReduceEta._reduce_stack] stops at a constant with no body. *)
type reducer_stop = Axiom | Prim_partial | Prim_no_denotation | Prim_not_literal

(* [reducer_stuck why kn]: the reducer gave [tConst kn _] as the head, for [why]. *)
val reducer_stuck : reducer_stop -> Kernames.kername -> unit
