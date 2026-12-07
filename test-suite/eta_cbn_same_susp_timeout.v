(* Row S20 of BET-2428's same-suspension rule (plan v38, G1): R2's case for the rule (k4).

   Synthetic. It scales the pre-force census's positive control (eta_cbn_same_susp_controls.v):
   the body of [same_susp_h] is a constructor over an expensive computation, [same_susp_e 24],
   whose cost doubles with its argument and whose value is 0. The declared type of [same_susp_p]
   compares (same_susp_h, 0) with (same_susp_h, 1 - 1), so the syntactic test fails and the
   machine runs. Each side has its own cells for [same_susp_h]; forcing each one evaluates the
   constant's one code, so the machine compares suspensions of [S]'s argument with the same code
   ID and the same empty environment. Without the rule the machine forces both and compares their
   values; with the rule it answers at that pair without forcing either.

   The limit L = 30 s: without the rule over 90 s (3L); with it under 10 s (L/3). *)
From MetaRocq.SafeCheckerPlugin Require Import Loader.

Fixpoint same_susp_e (n : nat) : nat :=
  match n with
  | 0 => 0
  | S m => same_susp_e m + same_susp_e m
  end.

Definition same_susp_h : nat := S (same_susp_e 24).
Definition same_susp_p : (same_susp_h, 0) = (same_susp_h, 1 - 1) := eq_refl.

Timeout 30 Time MetaRocq SafeCheck same_susp_p.
