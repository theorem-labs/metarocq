(* Companion library for [safechecker_implementation.v] (dispatch://BET-2429).
   Holds plain Rocq definitions only — no MetaRocq imports, no SafeCheck, and
   no new test commands — so it compiles with and without the implementation view.

   Row 11 (library): [Qed] inside a sealed implementation, loaded via [Require].
   Row E12: constant of a sealed module in a compiled library, loaded via [Require]. *)

Module LibRow11.
  Module Type T.
    Parameter p : True.
  End T.

  Module M : T.
    Lemma p : True.
    Proof. exact I. Qed.
  End M.
End LibRow11.

Module LibRow11Twin.
  Module Type T.
    Parameter bad : False.
  End T.

  Module M : T.
    #[bypass_check(guard)]
    Fixpoint loop (n : nat) : False := loop n.
    Lemma bad : False.
    Proof. exact (loop 0). Qed.
  End M.
End LibRow11Twin.

Module LibRowE12.
  Module Type T.
    Parameter x : nat.
  End T.

  Module M : T.
    Definition hidden : nat := 12.
    Definition x : nat := hidden.
  End M.
End LibRowE12.

Module LibRowE12Twin.
  Module Type T.
    Parameter bad : False.
  End T.

  Module M : T.
    #[bypass_check(guard)]
    Fixpoint loop (n : nat) : False := loop n.
    Definition bad : False := loop 0.
  End M.
End LibRowE12Twin.
