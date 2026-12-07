(* Harness-only support of bench/preforce_probe/preforce_probe.ml (bench/PROBE.md, "Native census
   rows"): census counter presets and noncritical-fault injection.  The plugin never calls this
   module.  Neither adds a flag or a branch to the observer's path: a preset writes the writer's
   counts before an observer call, and an injection runs inside the observer only because
   OCaml's allocation profiler calls it there. *)

(* [preset p] sets the open declaration's census counts [visits], [susp/susp] and
   [free_same_id], the three counts that one P5 visit adds 1 to, to [p], through
   [Bet2428_probe.preforce_set].  The other counts keep their values. *)
val preset : int -> unit

(* [at_first_allocation f g] runs [f ()] while OCaml's allocation profiler ([Gc.Memprof], OCaml
   4.14) samples every allocated word, and runs [g ()] once, from the profiler's callback for the
   first sampled allocation after [f] is called: inside [f], at the point where [f] first
   allocates.  [f] must be a closure made beforehand that allocates nothing before the point to
   reach.  An exception of [g] is raised at that allocation.  The result is whether [g] ran
   before [f] returned.  The profiler stops when [f] returns or raises; [f]'s exception is raised
   again with its backtrace. *)
val at_first_allocation : (unit -> unit) -> (unit -> unit) -> bool
