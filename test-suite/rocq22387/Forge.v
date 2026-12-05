(* Kernel-bug reproducer of upstream rocq #22387: a closed proof of False. The bug is public
   and fixed upstream, so it is committed as a promotion fixture (runs/images.yaml, beside the rule). *)
Unset Elimination Schemes.
Module Type S.
  Inductive T := c (x : nat) (z : nat := 0).
End S.
Module A.
  Inductive T := c (z : nat := 0) (x : nat).
End A.
Module F (X : S).
  Definition result :
    match (match X.c 1 with X.c x z => z end) with
    | O => True | S _ => False end := I.
End F.
Module Type R. Parameter result : False. End R.
Module Applied : R := F A.
Definition contradiction : False := Applied.result.

Definition bottom : False := contradiction.
