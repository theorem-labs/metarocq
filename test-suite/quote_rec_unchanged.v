(* Regression test for BET-2429 scope: the implementation view belongs to
   SafeCheck's [quote_safecheck_program] only. [MetaRocq Quote Recursively]
   quotes without the implementation view and returns a sealed module's constant with no body
   (the signature's declaration). *)

From MetaRocq.Utils Require Import bytestring.
From MetaRocq.Template Require Import All.

Module Type T.
  Parameter x : nat.
End T.

Module M : T.
  Definition x : nat := 42.
End M.

Definition root : nat := M.x.

MetaRocq Quote Recursively Definition quoted_root := @root.

Fixpoint bodiless (decls : global_declarations) : list ident :=
  match decls with
  | nil => nil
  | cons (name, ConstantDecl body) rest =>
      match cst_body body with
      | None => cons (string_of_kername name) (bodiless rest)
      | Some _ => bodiless rest
      end
  | cons _ rest => bodiless rest
  end.

Check (eq_refl :
  bodiless (declarations (fst quoted_root)) =
  cons "MetaRocq.TestSuite.quote_rec_unchanged.M.x"%bs nil).
