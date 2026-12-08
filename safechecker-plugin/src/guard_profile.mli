(* BET-2428's guard profile (branch bet-2428/guard-profile only, never merged; plan.md v44, "Current G1
   action: measure the guard's operations without perf").  A sampled CPU timer of the six operations of
   the rejected guard [PCUICCallByNeedEta.cbn_susp_same], written into the extracted machine by
   guard_profile_patch.py, which keeps the original guard as [cbn_susp_same_reference].  It prints the
   lines of bench/PROBE.md, "BET2428-GUARD", version 1, to standard error, and changes no value of the
   checker: the observed guard runs each original operation once, in the original order, with every
   short circuit, and returns the original result.

   Configuration, read once when the plugin is loaded (PROBE.md, "When the guard profile prints"):
   BET2428_GUARD_MODE (off, timed or empty), BET2428_GUARD_SEED (0 to 2^30-1), BET2428_GUARD_DENOMINATOR
   (q, 1 to 2^30) and BET2428_GUARD_DECL (the target declaration's name, required in timed and empty
   mode).  None of the four set: the module is off, prints nothing, and the observed guard calls the
   reference after one test.  Any of them set: all of the first three are required, BET2428_PROBE must be
   1 (the declaration hooks of Bet2428_probe open the target), and an invalid request prints a
   [refused] line and raises [Failure] while the plugin loads: never a silent disabled fallback.

   Callers: the observed guard and the [let ()] that guard_profile_patch.py writes into
   pCUICCallByNeedEta.ml, Bet2428_probe's [decl_start] and [decl_end], and the native harness
   bench/guard_profile/ (the functions marked harness-only). *)

(* The guard's stages, in their order: H1, H2, N, O, ID, E. *)
val stages : string array

(* The visits of one batch: 1,048,576. *)
val batch_visits : int

(* The largest value of every count: 2^53 - 1. *)
val counter_max : int

(* [true] only while the target declaration is open in timed or empty mode.  The observed guard tests
   it first; when it is [false] the guard is [cbn_susp_same_reference]. *)
val counting : bool ref

(* The open batch's counts of the observed guard, written by its code without a call (each count is
   at most [batch_visits] in a batch; the totals are checked when a batch closes):
   - [0] to [5]: the executions of H1, H2, N, O, ID and E (counted before the operation runs);
   - [6] to [10]: H1's completed outcomes susp, done, busy, fwd, missing;
   - [11] to [15]: H2's completed outcomes, in the same order;
   - [16] and [17]: N's true and false; [18], [19]: O's; [20], [21]: ID's; [22], [23]: E's. *)
val counts : int array

(* [visit ()]: the start of one visit of the observed guard while [counting].  It closes the batch when
   it is full, counts the visit, and draws the sampler: the stage (0 to 5) whose operation this visit
   times, or -1.  An unselected visit allocates nothing and writes nothing. *)
val visit : unit -> int

(* [measure k f]: the selected stage [k]'s operation [f ()], once.  Timed mode: the CPU clock is read
   immediately before and after [f ()], and the sample is counted after the end reading; when [f ()]
   raises, the sample is counted as aborted and the exception is raised again with its backtrace, never
   retried.  Empty mode: the two readings bracket a call of a no-op, then [f ()] runs once outside the
   interval. *)
val measure : int -> (unit -> 'a) -> 'a

(* [writer digest]: called once by pCUICCallByNeedEta.ml's initialization, with the writer-source
   digest that guard_profile_patch.py computed from guard_profile.ml and guard_profile.mli.  When the
   profile is configured: the clock calibration runs and the [header] line is printed. *)
val writer : string -> unit

(* [decl_start name pos] and [decl_end name pos ok]: from Bet2428_probe's declaration hooks.  In timed
   and empty mode the target declaration's start opens an activation ([decl-start] line, a fresh
   sampler from the seed, [counting]) and its end closes it (the last batch, then the [decl-end] line);
   [ok] is the declaration's result. *)
val decl_start : string -> int -> unit
val decl_end : string -> int -> bool -> unit

(* Harness-only (bench/guard_profile/): [preset_totals v] sets every total count of the open activation
   to [v], so that the next batch can overflow a count; the plugin never calls it. *)
val preset_totals : int -> unit
