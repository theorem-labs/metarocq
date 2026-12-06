(* SafeCheck's program file (dispatch://BET-2429, requirement r8): for a
   program with no sealed module, [MetaRocq SafeCheck Program] writes the same
   bytes as BET-2430's patch of the SafeCheck plugin wrote at commit 66799c56
   for the same root.  This file writes program_print_head.txt (in
   test-suite/, where the build runs); check_program_print.sh compares it with
   program_print_66799c56.txt. *)

From MetaRocq.Template Require Import Loader.
From MetaRocq.SafeCheckerPlugin Require Import Loader.
From MetaRocq.TestSuite Require safechecker_program_print_lib.

MetaRocq SafeCheck Program "program_print_head.txt" MetaRocq.TestSuite.safechecker_program_print_lib.print_root.
MetaRocq Test SafeCheck Program MetaRocq.TestSuite.safechecker_program_print_lib.print_root.
