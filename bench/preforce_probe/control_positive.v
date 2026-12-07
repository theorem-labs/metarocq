(* The pre-force census's candidate positive control (bench/PROBE.md, "Native census rows").
   Synthetic.  The declared type compares (bet2428_h, 0) with (bet2428_h, 1 - 1): each side has
   its own cell for bet2428_h, and forcing each one evaluates bet2428_h's one code, so the
   machine compares two suspensions of S's argument with the same code ID and the same empty
   environment. *)
From MetaRocq.SafeCheckerPlugin Require Import Loader.

Definition bet2428_big (n : nat) : nat := n * n.
Definition bet2428_k : nat := 6.
Definition bet2428_h : nat := S (bet2428_big bet2428_k).
Definition bet2428_positive : (bet2428_h, 0) = (bet2428_h, 1 - 1) := eq_refl.

MetaRocq SafeCheck bet2428_positive.
