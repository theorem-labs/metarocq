(* Row S19 of BET-2428's same-suspension rule (plan v38, G1): the pre-force census's two controls,
   [MetaRocq SafeCheck] over synthetic declarations. The text is that of
   bench/preforce_probe/control_positive.v and control_blind.v at DIAG 452b8e0b, in one file, with
   [bet2428_big] and [bet2428_k] defined once. It names no symbol of the rule and has no [Timeout]:
   both commands must be accepted with and without the rule. *)
From MetaRocq.SafeCheckerPlugin Require Import Loader.

Definition bet2428_big (n : nat) : nat := n * n.
Definition bet2428_k : nat := 6.

(* The candidate positive control (bench/PROBE.md, "Native census rows"). The declared type
   compares (bet2428_h, 0) with (bet2428_h, 1 - 1): each side has its own cell for bet2428_h, and
   forcing each one evaluates bet2428_h's one code, so the machine compares two suspensions of S's
   argument with the same code ID and the same empty environment. *)
Definition bet2428_h : nat := S (bet2428_big bet2428_k).
Definition bet2428_positive : (bet2428_h, 0) = (bet2428_h, 1 - 1) := eq_refl.

MetaRocq SafeCheck bet2428_positive.

(* The separate-root blind-spot control (bench/PROBE.md, "Native census rows"). Each side writes
   bet2428_big bet2428_k itself, so the two suspensions have the codes of two different roots: not
   assumed to give a free_same_id visit. *)
Definition bet2428_blind : (bet2428_big bet2428_k, 0) = (bet2428_big bet2428_k, 1 - 1) := eq_refl.

MetaRocq SafeCheck bet2428_blind.
