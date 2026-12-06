(* BET-2428, plan.md v20 T3d and 5.10, preset [stack]: a diagnostic capture, never a comparison run.

   The diagnostic plugin's command [BET2428 Diagnostic Stack Overflow] recurses in OCaml, not in tail position,
   until the runtime raises [Stack_overflow]; Rocq's error reporter prints that exception. Run by
   bench/capture_diagnostics.py under a 1 MiB stack (ulimit -s 1024 before rocq starts), 60 s cap, 1 GiB memory
   cap: rocq compile -native-compiler no -I <plugin>/src -Q <plugin>/theories BET2428.Diagnostic
   diagnostic_stack.v. Not built in the issue pod: unbuilt until the capture Job runs it. *)
From BET2428.Diagnostic Require Import Loader.

BET2428 Diagnostic Stack Overflow.
