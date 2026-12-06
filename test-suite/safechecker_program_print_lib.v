(* BET-2429 r8 (v-print): a program with no sealed module.  At commit
   66799c56 with BET-2430's patch of the SafeCheck plugin (sha256
   d902f1a816a3fb2d11df34688a14debcd4388fb114f34945b6de1ca0b9ac0d54),
   [MetaRocq SafeCheck print_root] writes program_print_66799c56.txt; at the
   head, [MetaRocq SafeCheck Program] must write the same bytes for the same
   root (safechecker_program_print.v, check_program_print.sh). *)
From Corelib Require Import PrimInt63.
Axiom print_ax : nat -> nat.
Lemma print_adm : forall n : nat, n = n.
Admitted.
Inductive print_color := print_red | print_green.
Definition print_pick (c : print_color) : nat :=
  match c with print_red => print_ax 0 | print_green => 1 end.
Definition print_root : nat :=
  print_pick print_green
  + (if PrimInt63.eqb (PrimInt63.sub 3%uint63 1%uint63) 2%uint63 then 0 else 1)
  + match print_adm 0 with eq_refl => 0 end.
