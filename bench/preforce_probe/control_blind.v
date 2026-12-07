(* The pre-force census's separate-root blind-spot control (bench/PROBE.md, "Native census rows").
   Synthetic.  Each side writes bet2428_big bet2428_k itself, so the two suspensions have the codes
   of two different roots: not assumed to give a free_same_id visit. *)
From MetaRocq.SafeCheckerPlugin Require Import Loader.

Definition bet2428_big (n : nat) : nat := n * n.
Definition bet2428_k : nat := 6.
Definition bet2428_blind : (bet2428_big bet2428_k, 0) = (bet2428_big bet2428_k, 1 - 1) := eq_refl.

MetaRocq SafeCheck bet2428_blind.
