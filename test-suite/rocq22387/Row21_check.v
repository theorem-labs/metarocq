(* Row 21's check (README.md): read by check_fail_messages.sh, with Row21.v compiled as
   the library Lib.  The quoter stops with an error that names the inductive, never an
   Anomaly. *)
From MetaRocq.Template Require Import Loader.
From MetaRocq.SafeCheckerPlugin Require Import Loader.
Require Lib.Row21.

(* expect: SafeCheck's quoter finds a match on Lib.Row21.M.T *)
Fail MetaRocq SafeCheck Lib.Row21.client.
