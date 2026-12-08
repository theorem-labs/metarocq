(* Harness-only support of bench/guard_profile/guard_profile.ml (bench/README.md, "The guard profile"):
   an injection at a chosen allocation.  The plugin never calls this module, and it adds no flag or
   branch to the observed guard: an injection runs inside the guard only because OCaml's allocation
   profiler calls it there.  After READER 94f1c7dd's bench/preforce_probe/preforce_support.ml. *)

(* [at_allocation n f g] runs [f ()] while OCaml's allocation profiler ([Gc.Memprof], OCaml 4.14)
   samples every allocated block, and runs [g ()] once, from the profiler's callback for the [n]-th
   sampled allocation (1 for the first) after [f] is called.  [f] must be a closure made beforehand.
   An exception of [g] is raised at that allocation.  The result is whether [g] ran before [f]
   returned.  The profiler stops when [f] returns or raises; [f]'s exception is raised again with its
   backtrace. *)
val at_allocation : int -> (unit -> unit) -> (unit -> unit) -> bool
