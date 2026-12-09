(* Unmeasured Timeout proposal using the schedule_big shared-pair shape.
   Size, timing and the intended machine path require remote calibration. *)
From MetaRocq.Template Require Import Loader.
From MetaRocq.SafeCheckerPlugin Require Import Loader.

Fixpoint schedule_big (n : nat) (f : nat -> nat) (x : nat) : nat :=
  match n with
  | 0 => f x
  | S n => schedule_big n (fun y => f (f y)) x
  end.

Definition schedule_common := schedule_big 40 (fun x => x) 0.
Definition schedule_timeout_pair :
  (schedule_common, 0) = (schedule_common, (fun x : nat => x) 0) := eq_refl.

Timeout 30 Time MetaRocq SafeCheck schedule_timeout_pair.
