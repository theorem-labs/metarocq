(* See guard_support.mli. *)

(* Everything that allocates (the callback, the tracker, the refs) is made before the profiler starts,
   and the count starts only once it has started: the allocations counted are [f]'s own. *)
let at_allocation n f g =
  let armed = ref false and seen = ref 0 and ran = ref false in
  let sampled _ =
    if !armed then begin
      incr seen;
      if !seen = n then begin armed := false; ran := true; g () end
    end;
    None
  in
  let tracker = { Gc.Memprof.null_tracker with Gc.Memprof.alloc_minor = sampled; alloc_major = sampled } in
  Gc.Memprof.start ~sampling_rate:1.0 ~callstack_size:0 tracker;
  armed := true;
  match f () with
  | () -> armed := false; Gc.Memprof.stop (); !ran
  | exception e ->
    let bt = Printexc.get_raw_backtrace () in
    armed := false;
    Gc.Memprof.stop ();
    Printexc.raise_with_backtrace e bt
