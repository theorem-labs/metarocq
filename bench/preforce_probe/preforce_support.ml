(* See preforce_support.mli. *)
open Metarocq_safechecker_plugin

let preset p =
  List.iter
    (fun key -> Bet2428_probe.preforce_set Bet2428_probe.Declaration key p)
    [ "visits"; "susp/susp"; "free_same_id" ]

(* Everything that allocates (the callback, the tracker) is made before the profiler starts, and
   [g] is armed only after it has started: between arming and [f ()] nothing allocates, so the
   first allocation that runs [g] is [f]'s own. *)
let at_first_allocation f g =
  let armed = ref false and ran = ref false in
  let sampled _ =
    if !armed then begin armed := false; ran := true; g () end;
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
