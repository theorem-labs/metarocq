(* Row 21 of the quoter's rule table (dispatch://BET-2429): the signature's constructor
   has no let-in, the implementation's has one.  Rocq 9.2+rc2 accepts the module (the
   class of rocq-prover/rocq#22387); a Rocq with rocq-prover/rocq#22394 refuses it. *)
Unset Elimination Schemes.
Module Type S.
  Inductive T := c (x : nat).
  Parameter f : T -> nat.
End S.
Module M : S.
  Inductive T := c (x : nat) (z : nat := 0).
  Definition f (t : T) : nat := match t with c x z => x end.
End M.
Definition client : nat := M.f (M.c 1).
