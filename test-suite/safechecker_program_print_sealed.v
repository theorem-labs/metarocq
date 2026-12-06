(* SafeCheck's program file for a program with a sealed module
   (dispatch://BET-2429, requirement r8): the renamed copies of row 17 are one
   with a body ([N.h@<M>], reached through [M.g]'s body) and one without
   ([N.ax@<M>]).  [MetaRocq SafeCheck Program] lists each copy once, under its
   original's name and with its original's body flag, and no check
   declaration.  This file writes program_print_sealed_head.txt (in
   test-suite/, where the build runs); check_program_print.sh compares it
   with program_print_sealed.txt.  It is a file of its own so that only its
   compilation writes that file: check_fail_messages.sh runs
   safechecker_implementation.v again in [rocq repl], under another library
   name. *)

From MetaRocq.Template Require Import Loader.
From MetaRocq.SafeCheckerPlugin Require Import Loader.

(* rowShapes: row17-program-print *)
Module Row17ProgramPrint.
  Module Type T.
    Inductive t := c.
    Parameter ax : t -> nat.
    Parameter g : t -> nat.
  End T.
  Module N.
    Inductive t := c.
    Axiom ax : t -> nat.
    Definition h (x : t) : nat := 0.
    Definition g (x : t) : nat := h x + ax x.
  End N.
  Module M : T.
    Include N.
  End M.
  Definition client : nat := M.g M.c + M.ax M.c.
End Row17ProgramPrint.

MetaRocq SafeCheck Row17ProgramPrint.client.
MetaRocq Test SafeCheck Bodyless
  "MetaRocq.TestSuite.safechecker_program_print_sealed.Row17ProgramPrint.N.ax"
  Row17ProgramPrint.client.
MetaRocq Test SafeCheck Program Row17ProgramPrint.client.
MetaRocq Test SafeCheck Declares
  "MetaRocq.TestSuite.safechecker_program_print_sealed.Row17ProgramPrint.M.t,MetaRocq.TestSuite.safechecker_program_print_sealed.Row17ProgramPrint.M.g,MetaRocq.TestSuite.safechecker_program_print_sealed.Row17ProgramPrint.M.g@sig,MetaRocq.TestSuite.safechecker_program_print_sealed.Row17ProgramPrint.M.ax,MetaRocq.TestSuite.safechecker_program_print_sealed.Row17ProgramPrint.M.ax@sig,MetaRocq.TestSuite.safechecker_program_print_sealed.Row17ProgramPrint.N.h@MetaRocq.TestSuite.safechecker_program_print_sealed.Row17ProgramPrint.M,MetaRocq.TestSuite.safechecker_program_print_sealed.Row17ProgramPrint.N.ax@MetaRocq.TestSuite.safechecker_program_print_sealed.Row17ProgramPrint.M"
  "MetaRocq.TestSuite.safechecker_program_print_sealed.Row17ProgramPrint.N.t,MetaRocq.TestSuite.safechecker_program_print_sealed.Row17ProgramPrint.N.h,MetaRocq.TestSuite.safechecker_program_print_sealed.Row17ProgramPrint.N.ax"
  Row17ProgramPrint.client.
MetaRocq SafeCheck Program "program_print_sealed_head.txt" Row17ProgramPrint.client.
