Unset Elimination Schemes.
Module Type S.
  Inductive T := c (x : nat) (z : nat := 0).
  Parameter thm : match c 1 with c x z => z end = 1.
End S.
Module M : S.
  Inductive T := c (z : nat := 0) (x : nat).
  Definition thm : match c 1 with c x z => z end = 1 := eq_refl.
End M.
