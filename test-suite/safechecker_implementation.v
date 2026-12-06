(* Regression suite for BET-2429: SafeCheck's quoter reads each sealed module's
   implementation, substitutes functor applications, checks sealed constants
   against their signatures via [<label>@sig] check declarations, and keeps the
   signature's inductive where a signature states one.

   Covers rows 1-26 of the rule table of dispatch://BET-2429's spec, except
   rows 6, 16 and 21, whose modules only Rocq 9.2+rc2's subtyping bug accepts
   (they live in [test-suite/rocq22387/]), and row 24, which loads Stdlib's
   Reals ([safechecker_row24.v]); and rows E1-E24.  A [rowShapes:] marker
   names a case by its row of that table.

   Ordering rule:
   - The three row-15 cases ([row15-guard], [row15-positivity], [row15-universes])
     come immediately after the imports and their source definitions.
   - [row15-guard]'s [Fail MetaRocq SafeCheck] is the first SafeCheck refusal of
     the file, and every new test command and every other twin comes after the
     three row-15 cases. Without the implementation view (commit 66799c56),
     compiling this file fails at [row15-guard] with [The command has not failed!].

   Formatting rule for [check_fail_messages.sh]:
   - Every [Fail] command starts in column 0 (including [Fail Module],
     [Fail Fixpoint], [Fail Inductive], [Fail Symbol], and [Fail MetaRocq ...]).
   - Every [Fail MetaRocq SafeCheck] is immediately preceded by column-0
     [(* expect: ... *)] comments on consecutive lines, one fragment of its
     failure message each.  No fragment matches [Anomaly]. *)

From MetaRocq.Template Require Import Loader.
From MetaRocq.SafeCheckerPlugin Require Import Loader.
From Corelib Require Import PrimInt63.
From MetaRocq.TestSuite Require safechecker_implementation_lib.

(** * Row 15 — declarations accepted by Rocq only with a check turned off,
      hidden inside a sealed implementation behind [Parameter bad : False]

    Placed first so that without the implementation view this identical file
    fails on [row15-guard] with [The command has not failed!] before reaching
    any new test command or any other refused twin. *)

Module Type Row15Sig.
  Parameter bad : False.
End Row15Sig.

(* row15-guard *)
Module Row15Guard : Row15Sig.
  #[bypass_check(guard)]
  Fixpoint loop (n : nat) : False := loop n.
  Definition bad : False := loop 0.
End Row15Guard.

(* row15-positivity *)
Module Row15Positivity : Row15Sig.
  #[bypass_check(positivity)]
  Inductive neg : Prop := mk : (neg -> False) -> neg.
  Definition apply_neg (x : neg) : False :=
    match x with mk f => f x end.
  Definition bad : False := apply_neg (mk apply_neg).
End Row15Positivity.

(* row15-universes *)
Universe row15_u.
Module Row15Universes : Row15Sig.
  #[bypass_check(universes)]
  Inductive V : Type@{row15_u} :=
  | sup : forall (A : Type@{row15_u}), (A -> V) -> V.

  Definition elem (x y : V) : Prop :=
    match y with sup A f => exists a : A, f a = x end.

  Definition russell : V :=
    sup { x : V | ~ elem x x } (fun s => proj1_sig s).

  Definition russell_out (h : elem russell russell) : False :=
    match h with
    | @ex_intro _ _ (@exist _ _ a na) e =>
        na (match eq_sym e in _ = y return elem y y with eq_refl => h end)
    end.

  Definition russell_in : elem russell russell :=
    @ex_intro { x : V | ~ elem x x }
      (fun s => proj1_sig s = russell)
      (@exist V (fun x => ~ elem x x) russell russell_out)
      eq_refl.

  Definition bad : False := russell_out russell_in.
End Row15Universes.

(* expect: Unguarded fixpoint *)
Fail MetaRocq SafeCheck Row15Guard.bad.

(* expect: Non-positive occurrence. *)
Fail MetaRocq SafeCheck Row15Positivity.bad.

(* expect: Incorrect inductive sort: The constructor arguments universes are not smaller than the declared inductive sort *)
Fail MetaRocq SafeCheck Row15Universes.bad.

(** * Row 1 — constant outside a module, with a body *)

Definition row1_def : nat := 1.

MetaRocq SafeCheck row1_def.
(* rowShapes: row1 *)
MetaRocq Test SafeCheck Bodyless "" row1_def.
MetaRocq Test SafeCheck Program row1_def.
MetaRocq Test SafeCheck Declares
  "MetaRocq.TestSuite.safechecker_implementation.row1_def"
  "MetaRocq.TestSuite.safechecker_implementation.row1_def@sig"
  row1_def.

(** * Row 2 — Axiom and Parameter outside a module *)

Axiom row2_ax : nat.
Parameter row2_param : nat.
Definition row2_use : nat := row2_ax + row2_param.

MetaRocq SafeCheck row2_use.
(* rowShapes: row2 *)
MetaRocq Test SafeCheck Bodyless
  "MetaRocq.TestSuite.safechecker_implementation.row2_ax,MetaRocq.TestSuite.safechecker_implementation.row2_param"
  row2_use.
MetaRocq Test SafeCheck Program row2_use.
MetaRocq Test SafeCheck Declares
  "MetaRocq.TestSuite.safechecker_implementation.row2_ax,MetaRocq.TestSuite.safechecker_implementation.row2_param,MetaRocq.TestSuite.safechecker_implementation.row2_use"
  ""
  row2_use.

(** * Row 13 — Declare Module and functor parameter (Abstract)

    [Row13Param] is the first functor in this file so its parameter [MBId]
    index is deterministic. *)

Module Type Row13Sig.
  Parameter x : nat.
  Definition y : nat := x + 1.
End Row13Sig.

Module Row13Declare.
  Declare Module D : Row13Sig.
  Definition use : nat := D.y.
End Row13Declare.

MetaRocq SafeCheck Row13Declare.use.
(* rowShapes: row13-declare *)
MetaRocq Test SafeCheck Bodyless
  "MetaRocq.TestSuite.safechecker_implementation.Row13Declare.D.x"
  Row13Declare.use.
MetaRocq Test SafeCheck Program Row13Declare.use.
MetaRocq Test SafeCheck Declares
  "MetaRocq.TestSuite.safechecker_implementation.Row13Declare.D.x,MetaRocq.TestSuite.safechecker_implementation.Row13Declare.D.y,MetaRocq.TestSuite.safechecker_implementation.Row13Declare.use"
  "MetaRocq.TestSuite.safechecker_implementation.Row13Declare.D.x@sig"
  Row13Declare.use.

Module Row13Param (X : Row13Sig).
  Definition use : nat := X.y.
  MetaRocq SafeCheck use.
  (* rowShapes: row13-param *)
  MetaRocq Test SafeCheck Bodyless
    "MetaRocq.TestSuite.safechecker_implementation.X.0.x"
    use.
  MetaRocq Test SafeCheck Program use.
End Row13Param.

(** * Row E13 — root inside an open module, and inside an open functor body *)

Module RowE13Open.
  Definition open_def : nat := 13.
  MetaRocq SafeCheck open_def.
  (* rowShapes: rowE13-open (plain) *)
  MetaRocq Test SafeCheck Bodyless "" open_def.
  MetaRocq Test SafeCheck Program open_def.

  Module Type S.
    Parameter x : nat.
  End S.
  Module SealedInOpen : S.
    Definition x : nat := 130.
  End SealedInOpen.
  Definition use_sealed : nat := SealedInOpen.x.
  MetaRocq SafeCheck use_sealed.
  (* rowShapes: rowE13-open (sealed inside open) *)
  MetaRocq Test SafeCheck Bodyless "" use_sealed.
  MetaRocq Test SafeCheck Program use_sealed.
  MetaRocq Test SafeCheck Declares
    "MetaRocq.TestSuite.safechecker_implementation.RowE13Open.SealedInOpen.x,MetaRocq.TestSuite.safechecker_implementation.RowE13Open.SealedInOpen.x@sig"
    ""
    use_sealed.

  Module SealedInOpenTwin : Row15Sig.
    #[bypass_check(guard)]
    Fixpoint loop (n : nat) : False := loop n.
    Definition bad : False := loop 0.
  End SealedInOpenTwin.
(* expect: Unguarded fixpoint *)
Fail MetaRocq SafeCheck SealedInOpenTwin.bad.
End RowE13Open.

Module Type RowE13Sig.
  Parameter p : nat.
End RowE13Sig.

Module RowE13Functor (X : RowE13Sig).
  Definition use_param : nat := X.p + 1.
  MetaRocq SafeCheck use_param.
  (* rowShapes: rowE13-functor *)
  MetaRocq Test SafeCheck Bodyless
    "MetaRocq.TestSuite.safechecker_implementation.X.1.p"
    use_param.
  MetaRocq Test SafeCheck Program use_param.
End RowE13Functor.

(** * Row 3 — unsealed FullStruct, alias [:=], and subtype [<:] *)

Module Row3.
  Module Type T.
    Parameter x : nat.
  End T.

  Module Full.
    Definition x : nat := 3.
  End Full.

  Module Alias := Full.

  Module Sub <: T.
    Definition x : nat := 30.
  End Sub.

  Definition use : nat := Full.x + Alias.x + Sub.x.
End Row3.

MetaRocq SafeCheck Row3.use.
(* rowShapes: row3 *)
MetaRocq Test SafeCheck Bodyless "" Row3.use.
MetaRocq Test SafeCheck Program Row3.use.
MetaRocq Test SafeCheck Declares
  "MetaRocq.TestSuite.safechecker_implementation.Row3.Full.x,MetaRocq.TestSuite.safechecker_implementation.Row3.Sub.x"
  "MetaRocq.TestSuite.safechecker_implementation.Row3.Full.x@sig,MetaRocq.TestSuite.safechecker_implementation.Row3.Alias.x@sig,MetaRocq.TestSuite.safechecker_implementation.Row3.Sub.x@sig"
  Row3.use.

Module Row3Twin.
  Module Type T.
    Parameter bad : False.
  End T.

  Module Full.
    #[bypass_check(guard)]
    Fixpoint loop (n : nat) : False := loop n.
    Definition bad : False := loop 0.
  End Full.

  Module Alias := Full.

  Module Sub <: T.
    #[bypass_check(guard)]
    Fixpoint loop (n : nat) : False := loop n.
    Definition bad : False := loop 0.
  End Sub.
End Row3Twin.

(* Refused with and without the implementation view. *)
(* expect: Unguarded fixpoint *)
Fail MetaRocq SafeCheck Row3Twin.Full.bad.
(* expect: Unguarded fixpoint *)
Fail MetaRocq SafeCheck Row3Twin.Alias.bad.
(* expect: Unguarded fixpoint *)
Fail MetaRocq SafeCheck Row3Twin.Sub.bad.

(** * Row 4 — sealed Struct constant with no body in signature *)

Module Row4.
  Module Type T.
    Parameter x : nat.
  End T.

  Module M : T.
    Definition x : nat := 4.
  End M.
End Row4.

MetaRocq SafeCheck Row4.M.x.
(* rowShapes: row4 *)
MetaRocq Test SafeCheck Bodyless "" Row4.M.x.
MetaRocq Test SafeCheck Program Row4.M.x.
MetaRocq Test SafeCheck Declares
  "MetaRocq.TestSuite.safechecker_implementation.Row4.M.x,MetaRocq.TestSuite.safechecker_implementation.Row4.M.x@sig"
  ""
  Row4.M.x.

(* row4-smaller: signature says [Parameter t : Type], implementation gives
   [Definition t : Set := nat] and hidden [Definition u : Set := prod t t]. *)
Module Row4Smaller.
  Module Type T.
    Parameter t : Type.
    Parameter y : Set.
  End T.

  Module M : T.
    Definition t : Set := nat.
    Definition u : Set := prod t t.
    Definition y : Set := u.
  End M.
End Row4Smaller.

MetaRocq SafeCheck Row4Smaller.M.y.
(* rowShapes: row4-smaller *)
MetaRocq Test SafeCheck Bodyless "" Row4Smaller.M.y.
MetaRocq Test SafeCheck Program Row4Smaller.M.y.
MetaRocq Test SafeCheck Declares
  "MetaRocq.TestSuite.safechecker_implementation.Row4Smaller.M.t,MetaRocq.TestSuite.safechecker_implementation.Row4Smaller.M.t@sig,MetaRocq.TestSuite.safechecker_implementation.Row4Smaller.M.u,MetaRocq.TestSuite.safechecker_implementation.Row4Smaller.M.y,MetaRocq.TestSuite.safechecker_implementation.Row4Smaller.M.y@sig"
  ""
  Row4Smaller.M.y.

Module Row4Twin.
  Module Type T.
    Parameter bad : False.
  End T.

  Module M : T.
    #[bypass_check(guard)]
    Fixpoint loop (n : nat) : False := loop n.
    Definition bad : False := loop 0.
  End M.
End Row4Twin.

(* expect: Unguarded fixpoint *)
Fail MetaRocq SafeCheck Row4Twin.M.bad.

(** * Row 5 — sealed Struct constant with a transparent body in signature *)

Module Row5.
  Module Type T.
    Definition x : nat := 5.
  End T.

  Module M : T.
    Definition x : nat := 2 + 3.
  End M.
End Row5.

MetaRocq SafeCheck Row5.M.x.
(* rowShapes: row5 *)
MetaRocq Test SafeCheck Bodyless "" Row5.M.x.
MetaRocq Test SafeCheck Program Row5.M.x.
MetaRocq Test SafeCheck Declares
  "MetaRocq.TestSuite.safechecker_implementation.Row5.M.x,MetaRocq.TestSuite.safechecker_implementation.Row5.M.x@sig"
  ""
  Row5.M.x.

(* row5-smaller *)
Module Row5Smaller.
  Module Type T.
    Definition t : Type := nat.
    Parameter y : Set.
  End T.

  Module M : T.
    Definition t : Set := nat.
    Definition u : Set := prod t t.
    Definition y : Set := u.
  End M.
End Row5Smaller.

MetaRocq SafeCheck Row5Smaller.M.y.
(* rowShapes: row5-smaller *)
MetaRocq Test SafeCheck Bodyless "" Row5Smaller.M.y.
MetaRocq Test SafeCheck Program Row5Smaller.M.y.
MetaRocq Test SafeCheck Declares
  "MetaRocq.TestSuite.safechecker_implementation.Row5Smaller.M.t,MetaRocq.TestSuite.safechecker_implementation.Row5Smaller.M.t@sig,MetaRocq.TestSuite.safechecker_implementation.Row5Smaller.M.u,MetaRocq.TestSuite.safechecker_implementation.Row5Smaller.M.y,MetaRocq.TestSuite.safechecker_implementation.Row5Smaller.M.y@sig"
  ""
  Row5Smaller.M.y.

(* Refused twin: signature gives transparent body [5]; implementation defines
   [x := loop 0] via an unguarded fixpoint that evaluates to [5] on [0] so
   kernel subtyping accepts [M : T], while SafeCheck refuses [M.x] (without
   the implementation view, SafeCheck saw only the signature's body [5] and
   accepted). *)
Module Row5Twin.
  Module Type T.
    Definition x : nat := 5.
  End T.

  Module M : T.
    #[bypass_check(guard)]
    Fixpoint loop (n : nat) : nat :=
      match n with
      | O => 5
      | S m => loop (S m)
      end.
    Definition x : nat := loop 0.
  End M.
End Row5Twin.

(* expect: Unguarded fixpoint *)
Fail MetaRocq SafeCheck Row5Twin.M.x.

(** * Row 7 — field of [Module M : T := N] *)

Module Row7.
  Module Type T.
    Parameter x : nat.
  End T.

  Module N.
    Definition x : nat := 7.
  End N.

  Module M : T := N.
End Row7.

MetaRocq SafeCheck Row7.M.x.
(* rowShapes: row7 *)
MetaRocq Test SafeCheck Bodyless "" Row7.M.x.
MetaRocq Test SafeCheck Program Row7.M.x.
MetaRocq Test SafeCheck Declares
  "MetaRocq.TestSuite.safechecker_implementation.Row7.M.x,MetaRocq.TestSuite.safechecker_implementation.Row7.M.x@sig"
  "MetaRocq.TestSuite.safechecker_implementation.Row7.N.x"
  Row7.M.x.

Module Row7Twin.
  Module Type T.
    Parameter bad : False.
  End T.

  Module N.
    #[bypass_check(guard)]
    Fixpoint loop (n : nat) : False := loop n.
    Definition bad : False := loop 0.
  End N.

  Module M : T := N.
End Row7Twin.

(* expect: Unguarded fixpoint *)
Fail MetaRocq SafeCheck Row7Twin.M.bad.

(** * Row 8 — hidden constant and hidden inductive reached from an implementation *)

(* row8-const *)
Module Row8Const.
  Module Type T.
    Parameter x : nat.
  End T.

  Module M : T.
    Definition hidden : nat := 8.
    Definition x : nat := hidden + 1.
  End M.
End Row8Const.

MetaRocq SafeCheck Row8Const.M.x.
(* rowShapes: row8-const *)
MetaRocq Test SafeCheck Bodyless "" Row8Const.M.x.
MetaRocq Test SafeCheck Program Row8Const.M.x.
MetaRocq Test SafeCheck Declares
  "MetaRocq.TestSuite.safechecker_implementation.Row8Const.M.hidden,MetaRocq.TestSuite.safechecker_implementation.Row8Const.M.x,MetaRocq.TestSuite.safechecker_implementation.Row8Const.M.x@sig"
  ""
  Row8Const.M.x.

Module Row8ConstTwin.
  Module Type T.
    Parameter bad : False.
  End T.

  Module M : T.
    #[bypass_check(guard)]
    Fixpoint hidden_loop (n : nat) : False := hidden_loop n.
    Definition bad : False := hidden_loop 0.
  End M.
End Row8ConstTwin.

(* expect: Unguarded fixpoint *)
Fail MetaRocq SafeCheck Row8ConstTwin.M.bad.

(* row8-ind *)
Module Row8Ind.
  Module Type T.
    Parameter x : nat.
  End T.

  Module M : T.
    Inductive hidden_ind : Set :=
    | hi_zero : hidden_ind
    | hi_val : nat -> hidden_ind.
    Definition x : nat :=
      match hi_val 8 with
      | hi_zero => 0
      | hi_val n => n
      end.
  End M.
End Row8Ind.

MetaRocq SafeCheck Row8Ind.M.x.
(* rowShapes: row8-ind *)
MetaRocq Test SafeCheck Bodyless "" Row8Ind.M.x.
MetaRocq Test SafeCheck Program Row8Ind.M.x.
MetaRocq Test SafeCheck Declares
  "MetaRocq.TestSuite.safechecker_implementation.Row8Ind.M.hidden_ind,MetaRocq.TestSuite.safechecker_implementation.Row8Ind.M.x,MetaRocq.TestSuite.safechecker_implementation.Row8Ind.M.x@sig"
  ""
  Row8Ind.M.x.

Module Row8IndTwin.
  Module Type T.
    Parameter bad : False.
  End T.

  Module M : T.
    #[bypass_check(positivity)]
    Inductive hidden_neg : Prop := hn_mk : (hidden_neg -> False) -> hidden_neg.
    Definition apply_hn (x : hidden_neg) : False :=
      match x with hn_mk f => f x end.
    Definition bad : False := apply_hn (hn_mk apply_hn).
  End M.
End Row8IndTwin.

(* expect: Non-positive occurrence. *)
Fail MetaRocq SafeCheck Row8IndTwin.M.bad.

(** * Row 9 — submodules inside a sealed module or sealed functor
      (struct, alias, subtype; nesting depths 1, 2, 3) *)

Module Type Row9Leaf.
  Parameter x : nat.
End Row9Leaf.

Module Type Row9LeafBad.
  Parameter bad : False.
End Row9LeafBad.

(* row9-module-struct (depths 1, 2, 3; unsealed submodules under sealed ancestor) *)
Module Row9ModuleStruct.
  Module Type TD3.
    Parameter x3 : nat.
  End TD3.
  Module Type TD2.
    Parameter x2 : nat.
    Declare Module D3 : TD3.
  End TD2.
  Module Type TD1.
    Parameter x1 : nat.
    Declare Module D2 : TD2.
  End TD1.
  Module Type TOuter.
    Declare Module D1 : TD1.
  End TOuter.

  Module M : TOuter.
    Module D1.
      Definition x1 : nat := 91.
      Module D2.
        Definition x2 : nat := x1 + 1.
        Module D3.
          Definition x3 : nat := x2 + 1.
        End D3.
      End D2.
    End D1.
  End M.
End Row9ModuleStruct.

MetaRocq SafeCheck Row9ModuleStruct.M.D1.x1.
MetaRocq SafeCheck Row9ModuleStruct.M.D1.D2.x2.
MetaRocq SafeCheck Row9ModuleStruct.M.D1.D2.D3.x3.
(* rowShapes: row9-module-struct depth 1 *)
MetaRocq Test SafeCheck Bodyless "" Row9ModuleStruct.M.D1.x1.
MetaRocq Test SafeCheck Program Row9ModuleStruct.M.D1.x1.
MetaRocq Test SafeCheck Declares
  "MetaRocq.TestSuite.safechecker_implementation.Row9ModuleStruct.M.D1.x1,MetaRocq.TestSuite.safechecker_implementation.Row9ModuleStruct.M.D1.x1@sig"
  ""
  Row9ModuleStruct.M.D1.x1.
(* rowShapes: row9-module-struct depth 2 *)
MetaRocq Test SafeCheck Bodyless "" Row9ModuleStruct.M.D1.D2.x2.
MetaRocq Test SafeCheck Program Row9ModuleStruct.M.D1.D2.x2.
MetaRocq Test SafeCheck Declares
  "MetaRocq.TestSuite.safechecker_implementation.Row9ModuleStruct.M.D1.D2.x2,MetaRocq.TestSuite.safechecker_implementation.Row9ModuleStruct.M.D1.D2.x2@sig"
  ""
  Row9ModuleStruct.M.D1.D2.x2.
(* rowShapes: row9-module-struct depth 3 *)
MetaRocq Test SafeCheck Bodyless "" Row9ModuleStruct.M.D1.D2.D3.x3.
MetaRocq Test SafeCheck Program Row9ModuleStruct.M.D1.D2.D3.x3.
MetaRocq Test SafeCheck Declares
  "MetaRocq.TestSuite.safechecker_implementation.Row9ModuleStruct.M.D1.D2.D3.x3,MetaRocq.TestSuite.safechecker_implementation.Row9ModuleStruct.M.D1.D2.D3.x3@sig"
  ""
  Row9ModuleStruct.M.D1.D2.D3.x3.

Module Row9ModuleStructTwin.
  Module Type TD2. Declare Module D3 : Row9LeafBad. End TD2.
  Module Type TD1. Declare Module D2 : TD2. End TD1.
  Module Type TOuter. Declare Module D1 : TD1. End TOuter.

  Module M : TOuter.
    Module D1.
      Module D2.
        Module D3.
          #[bypass_check(guard)]
          Fixpoint loop (n : nat) : False := loop n.
          Definition bad : False := loop 0.
        End D3.
      End D2.
    End D1.
  End M.
End Row9ModuleStructTwin.

(* expect: Unguarded fixpoint *)
Fail MetaRocq SafeCheck Row9ModuleStructTwin.M.D1.D2.D3.bad.

(* row9-module-alias *)
Module Row9ModuleAlias.
  Module Type TOuter.
    Declare Module Inner : Row9Leaf.
  End TOuter.

  Module M : TOuter.
    Module K.
      Definition x : nat := 92.
    End K.
    Module Inner := K.
  End M.
End Row9ModuleAlias.

MetaRocq SafeCheck Row9ModuleAlias.M.Inner.x.
(* rowShapes: row9-module-alias *)
MetaRocq Test SafeCheck Bodyless "" Row9ModuleAlias.M.Inner.x.
MetaRocq Test SafeCheck Program Row9ModuleAlias.M.Inner.x.
MetaRocq Test SafeCheck Declares
  "MetaRocq.TestSuite.safechecker_implementation.Row9ModuleAlias.M.Inner.x,MetaRocq.TestSuite.safechecker_implementation.Row9ModuleAlias.M.Inner.x@sig"
  ""
  Row9ModuleAlias.M.Inner.x.

Module Row9ModuleAliasTwin.
  Module Type TOuter.
    Declare Module Inner : Row9LeafBad.
  End TOuter.

  Module M : TOuter.
    Module K.
      #[bypass_check(guard)]
      Fixpoint loop (n : nat) : False := loop n.
      Definition bad : False := loop 0.
    End K.
    Module Inner := K.
  End M.
End Row9ModuleAliasTwin.

(* expect: Unguarded fixpoint *)
Fail MetaRocq SafeCheck Row9ModuleAliasTwin.M.Inner.bad.

(* row9-module-subtype *)
Module Row9ModuleSubtype.
  Module Type TOuter.
    Declare Module Inner : Row9Leaf.
  End TOuter.

  Module M : TOuter.
    Module Inner <: Row9Leaf.
      Definition x : nat := 93.
    End Inner.
  End M.
End Row9ModuleSubtype.

MetaRocq SafeCheck Row9ModuleSubtype.M.Inner.x.
(* rowShapes: row9-module-subtype *)
MetaRocq Test SafeCheck Bodyless "" Row9ModuleSubtype.M.Inner.x.
MetaRocq Test SafeCheck Program Row9ModuleSubtype.M.Inner.x.
MetaRocq Test SafeCheck Declares
  "MetaRocq.TestSuite.safechecker_implementation.Row9ModuleSubtype.M.Inner.x,MetaRocq.TestSuite.safechecker_implementation.Row9ModuleSubtype.M.Inner.x@sig"
  ""
  Row9ModuleSubtype.M.Inner.x.

Module Row9ModuleSubtypeTwin.
  Module Type TOuter.
    Declare Module Inner : Row9LeafBad.
  End TOuter.

  Module M : TOuter.
    Module Inner <: Row9LeafBad.
      #[bypass_check(guard)]
      Fixpoint loop (n : nat) : False := loop n.
      Definition bad : False := loop 0.
    End Inner.
  End M.
End Row9ModuleSubtypeTwin.

(* expect: Unguarded fixpoint *)
Fail MetaRocq SafeCheck Row9ModuleSubtypeTwin.M.Inner.bad.

(* row9-functor-struct *)
Module Row9FunctorStruct.
  Module Type S. Parameter a : nat. End S.
  Module Type TOuter. Declare Module Inner : Row9Leaf. End TOuter.

  Module F (X : S) : TOuter.
    Module Inner.
      Definition x : nat := X.a + 1.
    End Inner.
  End F.

  Module A. Definition a : nat := 94. End A.
  Module M := F A.
End Row9FunctorStruct.

MetaRocq SafeCheck Row9FunctorStruct.M.Inner.x.
(* rowShapes: row9-functor-struct *)
MetaRocq Test SafeCheck Bodyless "" Row9FunctorStruct.M.Inner.x.
MetaRocq Test SafeCheck Program Row9FunctorStruct.M.Inner.x.
MetaRocq Test SafeCheck Declares
  "MetaRocq.TestSuite.safechecker_implementation.Row9FunctorStruct.M.Inner.x,MetaRocq.TestSuite.safechecker_implementation.Row9FunctorStruct.M.Inner.x@sig"
  ""
  Row9FunctorStruct.M.Inner.x.

Module Row9FunctorStructTwin.
  Module Type S. Parameter a : nat. End S.
  Module Type TOuter. Declare Module Inner : Row9LeafBad. End TOuter.

  Module F (X : S) : TOuter.
    Module Inner.
      #[bypass_check(guard)]
      Fixpoint loop (n : nat) : False := loop n.
      Definition bad : False := loop X.a.
    End Inner.
  End F.

  Module A. Definition a : nat := 0. End A.
  Module M := F A.
End Row9FunctorStructTwin.

(* expect: Unguarded fixpoint *)
Fail MetaRocq SafeCheck Row9FunctorStructTwin.M.Inner.bad.

(* row9-functor-alias *)
Module Row9FunctorAlias.
  Module Type S. Parameter a : nat. End S.
  Module Type TOuter. Declare Module Inner : Row9Leaf. End TOuter.

  Module F (X : S) : TOuter.
    Module K.
      Definition x : nat := X.a + 2.
    End K.
    Module Inner := K.
  End F.

  Module A. Definition a : nat := 95. End A.
  Module M := F A.
End Row9FunctorAlias.

MetaRocq SafeCheck Row9FunctorAlias.M.Inner.x.
(* rowShapes: row9-functor-alias *)
MetaRocq Test SafeCheck Bodyless "" Row9FunctorAlias.M.Inner.x.
MetaRocq Test SafeCheck Program Row9FunctorAlias.M.Inner.x.
MetaRocq Test SafeCheck Declares
  "MetaRocq.TestSuite.safechecker_implementation.Row9FunctorAlias.M.Inner.x,MetaRocq.TestSuite.safechecker_implementation.Row9FunctorAlias.M.Inner.x@sig"
  ""
  Row9FunctorAlias.M.Inner.x.

Module Row9FunctorAliasTwin.
  Module Type S. Parameter a : nat. End S.
  Module Type TOuter. Declare Module Inner : Row9LeafBad. End TOuter.

  Module F (X : S) : TOuter.
    Module K.
      #[bypass_check(guard)]
      Fixpoint loop (n : nat) : False := loop n.
      Definition bad : False := loop X.a.
    End K.
    Module Inner := K.
  End F.

  Module A. Definition a : nat := 0. End A.
  Module M := F A.
End Row9FunctorAliasTwin.

(* expect: Unguarded fixpoint *)
Fail MetaRocq SafeCheck Row9FunctorAliasTwin.M.Inner.bad.

(* row9-functor-subtype *)
Module Row9FunctorSubtype.
  Module Type S. Parameter a : nat. End S.
  Module Type TOuter. Declare Module Inner : Row9Leaf. End TOuter.

  Module F (X : S) : TOuter.
    Module Inner <: Row9Leaf.
      Definition x : nat := X.a + 3.
    End Inner.
  End F.

  Module A. Definition a : nat := 96. End A.
  Module M := F A.
End Row9FunctorSubtype.

MetaRocq SafeCheck Row9FunctorSubtype.M.Inner.x.
(* rowShapes: row9-functor-subtype *)
MetaRocq Test SafeCheck Bodyless "" Row9FunctorSubtype.M.Inner.x.
MetaRocq Test SafeCheck Program Row9FunctorSubtype.M.Inner.x.
MetaRocq Test SafeCheck Declares
  "MetaRocq.TestSuite.safechecker_implementation.Row9FunctorSubtype.M.Inner.x,MetaRocq.TestSuite.safechecker_implementation.Row9FunctorSubtype.M.Inner.x@sig"
  ""
  Row9FunctorSubtype.M.Inner.x.

Module Row9FunctorSubtypeTwin.
  Module Type S. Parameter a : nat. End S.
  Module Type TOuter. Declare Module Inner : Row9LeafBad. End TOuter.

  Module F (X : S) : TOuter.
    Module Inner <: Row9LeafBad.
      #[bypass_check(guard)]
      Fixpoint loop (n : nat) : False := loop n.
      Definition bad : False := loop X.a.
    End Inner.
  End F.

  Module A. Definition a : nat := 0. End A.
  Module M := F A.
End Row9FunctorSubtypeTwin.

(* expect: Unguarded fixpoint *)
Fail MetaRocq SafeCheck Row9FunctorSubtypeTwin.M.Inner.bad.

(** * Row 10 — application of a sealed functor *)

Module Row10.
  Module Type S. Parameter a : nat. End S.
  Module Type T. Parameter x : nat. End T.

  Module F (X : S) : T.
    Definition x : nat := X.a + 10.
  End F.

  Module A. Definition a : nat := 1. End A.
  Module M := F A.
End Row10.

MetaRocq SafeCheck Row10.M.x.
(* rowShapes: row10 *)
MetaRocq Test SafeCheck Bodyless "" Row10.M.x.
MetaRocq Test SafeCheck Program Row10.M.x.
MetaRocq Test SafeCheck Declares
  "MetaRocq.TestSuite.safechecker_implementation.Row10.A.a,MetaRocq.TestSuite.safechecker_implementation.Row10.M.x,MetaRocq.TestSuite.safechecker_implementation.Row10.M.x@sig"
  ""
  Row10.M.x.

Module Row10Twin.
  Module Type S. Parameter a : nat. End S.
  Module Type T. Parameter bad : False. End T.

  Module F (X : S) : T.
    #[bypass_check(guard)]
    Fixpoint loop (n : nat) : False := loop n.
    Definition bad : False := loop X.a.
  End F.

  Module A. Definition a : nat := 0. End A.
  Module M := F A.
End Row10Twin.

(* expect: Unguarded fixpoint *)
Fail MetaRocq SafeCheck Row10Twin.M.bad.

(* rowShapes: row10-functor-alias *)
(* row10-functor-alias: an alias of a sealed functor, [Module G := F], is a
   sealed functor too; [G A]'s fields are [F]'s implementation *)
Module Row10FunctorAliasTwin.
  Module Type S. Parameter a : nat. End S.
  Module Type T. Parameter bad : False. End T.

  Module F (X : S) : T.
    #[bypass_check(guard)]
    Fixpoint loop (n : nat) : False := loop n.
    Definition bad : False := loop X.a.
  End F.

  Module G := F.
  Module A. Definition a : nat := 0. End A.
  Module M := G A.
End Row10FunctorAliasTwin.

(* expect: Unguarded fixpoint *)
Fail MetaRocq SafeCheck Row10FunctorAliasTwin.M.bad.

(** * Row 11 — [Qed] inside a sealed implementation (local and from library) *)

Module Row11.
  Module Type T.
    Parameter p : True.
  End T.

  Module M : T.
    Lemma p : True.
    Proof. exact I. Qed.
  End M.
End Row11.

MetaRocq SafeCheck Row11.M.p.
(* rowShapes: row11 *)
MetaRocq Test SafeCheck Bodyless "" Row11.M.p.
MetaRocq Test SafeCheck Program Row11.M.p.
MetaRocq Test SafeCheck Declares
  "MetaRocq.TestSuite.safechecker_implementation.Row11.M.p,MetaRocq.TestSuite.safechecker_implementation.Row11.M.p@sig"
  ""
  Row11.M.p.

Module Row11Twin.
  Module Type T.
    Parameter bad : False.
  End T.

  Module M : T.
    #[bypass_check(guard)]
    Fixpoint loop (n : nat) : False := loop n.
    Lemma bad : False.
    Proof. exact (loop 0). Qed.
  End M.
End Row11Twin.

(* expect: Unguarded fixpoint *)
Fail MetaRocq SafeCheck Row11Twin.M.bad.

(* row11-lib *)
MetaRocq SafeCheck safechecker_implementation_lib.LibRow11.M.p.
(* rowShapes: row11-lib *)
MetaRocq Test SafeCheck Bodyless "" safechecker_implementation_lib.LibRow11.M.p.
MetaRocq Test SafeCheck Program safechecker_implementation_lib.LibRow11.M.p.
MetaRocq Test SafeCheck Declares
  "MetaRocq.TestSuite.safechecker_implementation_lib.LibRow11.M.p,MetaRocq.TestSuite.safechecker_implementation_lib.LibRow11.M.p@sig"
  ""
  safechecker_implementation_lib.LibRow11.M.p.

(* expect: Unguarded fixpoint *)
Fail MetaRocq SafeCheck safechecker_implementation_lib.LibRow11Twin.M.bad.

(** * Row 12 — inductive that a sealed module's signature states *)

Module Row12.
  Module Type T.
    Inductive t : Set :=
    | c0 : t
    | c1 : nat -> t.
    Parameter f : t -> nat.
  End T.

  Module M : T.
    Inductive t : Set :=
    | c0 : t
    | c1 : nat -> t.
    Definition f (x : t) : nat :=
      match x with
      | c0 => 0
      | c1 n => n
      end.
  End M.

  Definition client : nat := M.f (M.c1 12).
End Row12.

MetaRocq SafeCheck Row12.client.
(* rowShapes: row12 *)
MetaRocq Test SafeCheck Bodyless "" Row12.client.
MetaRocq Test SafeCheck Program Row12.client.
MetaRocq Test SafeCheck Declares
  "MetaRocq.TestSuite.safechecker_implementation.Row12.M.t,MetaRocq.TestSuite.safechecker_implementation.Row12.M.f,MetaRocq.TestSuite.safechecker_implementation.Row12.M.f@sig"
  ""
  Row12.client.

Module Row12Twin.
  Module Type T.
    Inductive t : Set := c : t.
    Parameter bad : t -> False.
  End T.

  Module M : T.
    Inductive t : Set := c : t.
    #[bypass_check(guard)]
    Fixpoint loop (x : t) : False := loop x.
    Definition bad (x : t) : False := match x with c => loop x end.
  End M.
End Row12Twin.

(* expect: Unguarded fixpoint *)
Fail MetaRocq SafeCheck (Row12Twin.M.bad Row12Twin.M.c).

(** * Row 14 — field of a module whose implementation cannot be read *)

Module Row14.
  Module Type T.
    Parameter x : nat.
  End T.

  Module M : T.
    Definition x : nat := 14.
  End M.
End Row14.

MetaRocq Test Quoter Implementation Error
  "MetaRocq.TestSuite.safechecker_implementation.Row14.M"
  Row14.M.x.

(* row14-dropped: Rocq drops the implementation of a module of a functor's
   body that names the functor's parameter when the functor's application is
   included (kernel/mod_declarations.ml [clean_mod_expr], Rocq #3746): the
   module keeps its signature with no implementation, and the quoter stops. *)
Module Row14Dropped.
  Module Type S. Parameter x : nat. End S.
  Module Type S'. Parameter x : nat. End S'.
  Module B. Definition x : nat := 0. End B.
  Module F (X : S). Module M : S' := X. End F.
  Module P. Include F B. End P.
  Module G (Y : S). Definition x : nat := Y.x. End G.
  Module F2 (X : S). Module M : S' := G X. End F2.
  Module P2. Include F2 B. End P2.
End Row14Dropped.

(* expect: SafeCheck's quoter cannot read the implementation of *)
Fail MetaRocq SafeCheck Row14Dropped.P.M.x.
(* expect: SafeCheck's quoter cannot read the implementation of *)
Fail MetaRocq SafeCheck Row14Dropped.P2.M.x.

(** * Row 17 — implementation body reaches signature's inductive through an alias
      (equal blocks after renaming: Include, alias implementation, functor Include) *)

Module Type Row17Sig.
  Inductive t : Set := c : nat -> t.
  Parameter f : t -> nat.
End Row17Sig.

Module Type Row17SigBad.
  Inductive t : Set := c : nat -> t.
  Parameter bad : t -> False.
End Row17SigBad.

Module Row17Src.
  Inductive t : Set := c : nat -> t.
  Definition f (x : t) : nat := match x with c n => n end.
End Row17Src.

Module Row17SrcBad.
  Inductive t : Set := c : nat -> t.
  #[bypass_check(guard)]
  Fixpoint loop (n : nat) : False := loop n.
  Definition bad (x : t) : False := match x with c n => loop n end.
End Row17SrcBad.

(* row17-include *)
Module Row17Include.
  Module M : Row17Sig.
    Include Row17Src.
  End M.
  Definition client : nat := M.f (M.c 1).
End Row17Include.

MetaRocq SafeCheck Row17Include.client.
(* rowShapes: row17-include *)
MetaRocq Test SafeCheck Bodyless "" Row17Include.client.
MetaRocq Test SafeCheck Program Row17Include.client.
MetaRocq Test SafeCheck Declares
  "MetaRocq.TestSuite.safechecker_implementation.Row17Include.M.t,MetaRocq.TestSuite.safechecker_implementation.Row17Include.M.f,MetaRocq.TestSuite.safechecker_implementation.Row17Include.M.f@sig"
  "MetaRocq.TestSuite.safechecker_implementation.Row17Src.t"
  Row17Include.client.

Module Row17IncludeTwin.
  Module M : Row17SigBad.
    Include Row17SrcBad.
  End M.
End Row17IncludeTwin.

(* expect: Unguarded fixpoint *)
Fail MetaRocq SafeCheck (Row17IncludeTwin.M.bad (Row17IncludeTwin.M.c 0)).

(* row17-alias *)
Module Row17Alias.
  Module M : Row17Sig := Row17Src.
  Definition client : nat := M.f (M.c 2).
End Row17Alias.

MetaRocq SafeCheck Row17Alias.client.
(* rowShapes: row17-alias *)
MetaRocq Test SafeCheck Bodyless "" Row17Alias.client.
MetaRocq Test SafeCheck Program Row17Alias.client.
MetaRocq Test SafeCheck Declares
  "MetaRocq.TestSuite.safechecker_implementation.Row17Alias.M.t,MetaRocq.TestSuite.safechecker_implementation.Row17Alias.M.f,MetaRocq.TestSuite.safechecker_implementation.Row17Alias.M.f@sig"
  "MetaRocq.TestSuite.safechecker_implementation.Row17Src.t"
  Row17Alias.client.

Module Row17AliasTwin.
  Module M : Row17SigBad := Row17SrcBad.
End Row17AliasTwin.

(* expect: Unguarded fixpoint *)
Fail MetaRocq SafeCheck (Row17AliasTwin.M.bad (Row17AliasTwin.M.c 0)).

(* row17-functor *)
Module Row17Functor.
  Module F (X : Row17Sig) : Row17Sig.
    Include X.
  End F.
  Module M := F Row17Src.
  Definition client : nat := M.f (M.c 3).
End Row17Functor.

MetaRocq SafeCheck Row17Functor.client.
(* rowShapes: row17-functor *)
MetaRocq Test SafeCheck Bodyless "" Row17Functor.client.
MetaRocq Test SafeCheck Program Row17Functor.client.
MetaRocq Test SafeCheck Declares
  "MetaRocq.TestSuite.safechecker_implementation.Row17Functor.M.t,MetaRocq.TestSuite.safechecker_implementation.Row17Functor.M.f,MetaRocq.TestSuite.safechecker_implementation.Row17Functor.M.f@sig"
  "MetaRocq.TestSuite.safechecker_implementation.Row17Src.t"
  Row17Functor.client.

Module Row17FunctorTwin.
  Module F (X : Row17SigBad) : Row17SigBad.
    Include X.
  End F.
  Module M := F Row17SrcBad.
End Row17FunctorTwin.

(* expect: Unguarded fixpoint *)
Fail MetaRocq SafeCheck (Row17FunctorTwin.M.bad (Row17FunctorTwin.M.c 0)).

(** * Row 19 — a declaration that names [N.t] reached both through [M]'s
      implementation and another way: the program keeps [N.t] and the
      declaration, and [M]'s implementation names a renamed copy
      ([<label>@<M's module path>]); two sealed modules that include the
      same [N] each get their own renaming *)

(* row19-both-functor *)
Module Row19BothFunctor.
  Module F (X : Row17Sig) : Row17Sig.
    Include X.
  End F.
  Module M := F Row17Src.
  Definition client : nat := Row17Src.f (Row17Src.c 4) + M.f (M.c 4).
End Row19BothFunctor.

MetaRocq SafeCheck Row19BothFunctor.client.
(* rowShapes: row19-both-functor *)
MetaRocq Test SafeCheck Bodyless "" Row19BothFunctor.client.
MetaRocq Test SafeCheck Program Row19BothFunctor.client.
MetaRocq Test SafeCheck Declares
  "MetaRocq.TestSuite.safechecker_implementation.Row17Src.t,MetaRocq.TestSuite.safechecker_implementation.Row17Src.f,MetaRocq.TestSuite.safechecker_implementation.Row19BothFunctor.M.t,MetaRocq.TestSuite.safechecker_implementation.Row19BothFunctor.M.f,MetaRocq.TestSuite.safechecker_implementation.Row19BothFunctor.M.f@sig,MetaRocq.TestSuite.safechecker_implementation.Row17Src.f@MetaRocq.TestSuite.safechecker_implementation.Row19BothFunctor.M"
  ""
  Row19BothFunctor.client.

(* row19-both-include *)
Module Row19BothInclude.
  Module M : Row17Sig.
    Include Row17Src.
  End M.
  Definition client : nat := Row17Src.f (Row17Src.c 5) + M.f (M.c 5).
End Row19BothInclude.

MetaRocq SafeCheck Row19BothInclude.client.
(* rowShapes: row19-both-include *)
MetaRocq Test SafeCheck Bodyless "" Row19BothInclude.client.
MetaRocq Test SafeCheck Program Row19BothInclude.client.
MetaRocq Test SafeCheck Declares
  "MetaRocq.TestSuite.safechecker_implementation.Row17Src.t,MetaRocq.TestSuite.safechecker_implementation.Row17Src.f,MetaRocq.TestSuite.safechecker_implementation.Row19BothInclude.M.t,MetaRocq.TestSuite.safechecker_implementation.Row19BothInclude.M.f,MetaRocq.TestSuite.safechecker_implementation.Row19BothInclude.M.f@sig"
  ""
  Row19BothInclude.client.

(* row19-two-includes *)
Module Row19TwoIncludes.
  Module M1 : Row17Sig.
    Include Row17Src.
  End M1.
  Module M2 : Row17Sig.
    Include Row17Src.
  End M2.
  Definition client : nat := M1.f (M1.c 6) + M2.f (M2.c 6).
End Row19TwoIncludes.

MetaRocq SafeCheck Row19TwoIncludes.client.
(* rowShapes: row19-two-includes *)
MetaRocq Test SafeCheck Bodyless "" Row19TwoIncludes.client.
MetaRocq Test SafeCheck Program Row19TwoIncludes.client.
MetaRocq Test SafeCheck Declares
  "MetaRocq.TestSuite.safechecker_implementation.Row19TwoIncludes.M1.t,MetaRocq.TestSuite.safechecker_implementation.Row19TwoIncludes.M1.f,MetaRocq.TestSuite.safechecker_implementation.Row19TwoIncludes.M1.f@sig,MetaRocq.TestSuite.safechecker_implementation.Row19TwoIncludes.M2.t,MetaRocq.TestSuite.safechecker_implementation.Row19TwoIncludes.M2.f,MetaRocq.TestSuite.safechecker_implementation.Row19TwoIncludes.M2.f@sig"
  "MetaRocq.TestSuite.safechecker_implementation.Row17Src.t"
  Row19TwoIncludes.client.

(** * Rows 17 and 19 across regions — a renaming holds in the region of the
      nearest sealed module around the stated inductive; a region copies
      another region's constants in their renamed form, and a copy of a
      sealed constant gets its own check declaration ([<label>@<region>@sig]) *)

(* rowShapes: row17-chain *)
(* row17-chain: two sealings in a row, [Q := F N] then [M := F Q] *)
Module Row17Chain.
  Module F (X : Row17Sig) : Row17Sig.
    Include X.
  End F.
  Module Q := F Row17Src.
  Module M := F Q.
  Definition client : nat := M.f (M.c 7).
End Row17Chain.

MetaRocq SafeCheck Row17Chain.client.
MetaRocq Test SafeCheck Bodyless "" Row17Chain.client.
MetaRocq Test SafeCheck Program Row17Chain.client.
MetaRocq Test SafeCheck Declares
  "MetaRocq.TestSuite.safechecker_implementation.Row17Chain.M.t,MetaRocq.TestSuite.safechecker_implementation.Row17Chain.M.f,MetaRocq.TestSuite.safechecker_implementation.Row17Chain.M.f@sig,MetaRocq.TestSuite.safechecker_implementation.Row17Chain.Q.f@MetaRocq.TestSuite.safechecker_implementation.Row17Chain.M,MetaRocq.TestSuite.safechecker_implementation.Row17Chain.Q.f@MetaRocq.TestSuite.safechecker_implementation.Row17Chain.M@sig"
  "MetaRocq.TestSuite.safechecker_implementation.Row17Chain.Q.t,MetaRocq.TestSuite.safechecker_implementation.Row17Src.t"
  Row17Chain.client.

(* rowShapes: row17-include-chain *)
(* row17-include-chain: a sealed module that includes a sealed module that
   includes [N] *)
Module Row17IncludeChain.
  Module Q : Row17Sig.
    Include Row17Src.
  End Q.
  Module M : Row17Sig.
    Include Q.
  End M.
  Definition client : nat := M.f (M.c 8).
End Row17IncludeChain.

MetaRocq SafeCheck Row17IncludeChain.client.
MetaRocq Test SafeCheck Bodyless "" Row17IncludeChain.client.
MetaRocq Test SafeCheck Program Row17IncludeChain.client.
MetaRocq Test SafeCheck Declares
  "MetaRocq.TestSuite.safechecker_implementation.Row17IncludeChain.M.t,MetaRocq.TestSuite.safechecker_implementation.Row17IncludeChain.M.f,MetaRocq.TestSuite.safechecker_implementation.Row17IncludeChain.M.f@sig,MetaRocq.TestSuite.safechecker_implementation.Row17IncludeChain.Q.f@MetaRocq.TestSuite.safechecker_implementation.Row17IncludeChain.M,MetaRocq.TestSuite.safechecker_implementation.Row17IncludeChain.Q.f@MetaRocq.TestSuite.safechecker_implementation.Row17IncludeChain.M@sig"
  "MetaRocq.TestSuite.safechecker_implementation.Row17IncludeChain.Q.t,MetaRocq.TestSuite.safechecker_implementation.Row17Src.t"
  Row17IncludeChain.client.

(* rowShapes: row17-inner-alias *)
(* row17-inner-alias: [Module Inner := N] inside [Module P : PT]; [Inner] is
   not sealed, so the renaming holds in [P]'s region *)
Module Row17InnerAlias.
  Module Type IT.
    Inductive t : Set := c : nat -> t.
  End IT.
  Module Type PT.
    Declare Module Inner : IT.
    Parameter f : Inner.t -> nat.
  End PT.
  Module P : PT.
    Module Inner := Row17Src.
    Definition f (x : Inner.t) : nat := match x with Inner.c n => n end.
  End P.
  Definition client : nat := P.f (P.Inner.c 9).
End Row17InnerAlias.

MetaRocq SafeCheck Row17InnerAlias.client.
MetaRocq Test SafeCheck Bodyless "" Row17InnerAlias.client.
MetaRocq Test SafeCheck Program Row17InnerAlias.client.
MetaRocq Test SafeCheck Declares
  "MetaRocq.TestSuite.safechecker_implementation.Row17InnerAlias.P.Inner.t,MetaRocq.TestSuite.safechecker_implementation.Row17InnerAlias.P.f,MetaRocq.TestSuite.safechecker_implementation.Row17InnerAlias.P.f@sig"
  "MetaRocq.TestSuite.safechecker_implementation.Row17Src.t"
  Row17InnerAlias.client.

(* rowShapes: row17-inner-include *)
(* row17-inner-include: the same with [Module Inner. Include N. End Inner.] *)
Module Row17InnerInclude.
  Module Type IT.
    Inductive t : Set := c : nat -> t.
  End IT.
  Module Type PT.
    Declare Module Inner : IT.
    Parameter f : Inner.t -> nat.
  End PT.
  Module P : PT.
    Module Inner.
      Include Row17Src.
    End Inner.
    Definition f (x : Inner.t) : nat := match x with Inner.c n => n end.
  End P.
  Definition client : nat := P.f (P.Inner.c 10).
End Row17InnerInclude.

MetaRocq SafeCheck Row17InnerInclude.client.
MetaRocq Test SafeCheck Bodyless "" Row17InnerInclude.client.
MetaRocq Test SafeCheck Program Row17InnerInclude.client.
MetaRocq Test SafeCheck Declares
  "MetaRocq.TestSuite.safechecker_implementation.Row17InnerInclude.P.Inner.t,MetaRocq.TestSuite.safechecker_implementation.Row17InnerInclude.P.f,MetaRocq.TestSuite.safechecker_implementation.Row17InnerInclude.P.f@sig"
  "MetaRocq.TestSuite.safechecker_implementation.Row17Src.t"
  Row17InnerInclude.client.

(* rowShapes: row17-included-sealed-submodule *)
(* A strengthened submodule keeps its declared type, but is an alias, not
   another sealing point: [P]'s signature supplies [P.Sub.t]. *)
Module Row17IncludedSealedSubmodule.
  Module Type XT. Inductive t : Set := c : nat -> t. End XT.
  Module N.
    Module Sub : XT. Inductive t : Set := c : nat -> t. End Sub.
  End N.
  Module Type PT.
    Declare Module Sub : XT.
    Parameter g : Sub.t -> nat.
  End PT.
  Module P : PT.
    Include N.
    Definition g (x : Sub.t) : nat := match x with Sub.c n => n end.
  End P.
  Definition client : nat := P.g (P.Sub.c 1).
End Row17IncludedSealedSubmodule.

MetaRocq SafeCheck Row17IncludedSealedSubmodule.client.
MetaRocq Test SafeCheck Bodyless "" Row17IncludedSealedSubmodule.client.
MetaRocq Test SafeCheck Program Row17IncludedSealedSubmodule.client.
MetaRocq Test SafeCheck Declares
  "MetaRocq.TestSuite.safechecker_implementation.Row17IncludedSealedSubmodule.P.Sub.t,MetaRocq.TestSuite.safechecker_implementation.Row17IncludedSealedSubmodule.P.g,MetaRocq.TestSuite.safechecker_implementation.Row17IncludedSealedSubmodule.P.g@sig"
  "MetaRocq.TestSuite.safechecker_implementation.Row17IncludedSealedSubmodule.N.Sub.t"
  Row17IncludedSealedSubmodule.client.

(* rowShapes: row17-unsealed-inner-functor *)
(* Lying below [P] makes [G]'s implementation need reading, but does not
   seal an application of [G] inside [P]. *)
Module Row17UnsealedInnerFunctor.
  Module Type IT. Inductive t : Set := c : nat -> t. End IT.
  Module Type PT.
    Declare Module Inner : IT.
    Parameter f : Inner.t -> nat.
  End PT.
  Module P : PT.
    Module G (X : IT). Include X. End G.
    Module Inner := G Row17Src.
    Definition f (x : Inner.t) : nat := match x with Inner.c n => n end.
  End P.
  Definition client : nat := P.f (P.Inner.c 9).
End Row17UnsealedInnerFunctor.

MetaRocq SafeCheck Row17UnsealedInnerFunctor.client.
MetaRocq Test SafeCheck Bodyless "" Row17UnsealedInnerFunctor.client.
MetaRocq Test SafeCheck Program Row17UnsealedInnerFunctor.client.
MetaRocq Test SafeCheck Declares
  "MetaRocq.TestSuite.safechecker_implementation.Row17UnsealedInnerFunctor.P.Inner.t,MetaRocq.TestSuite.safechecker_implementation.Row17UnsealedInnerFunctor.P.f,MetaRocq.TestSuite.safechecker_implementation.Row17UnsealedInnerFunctor.P.f@sig"
  "MetaRocq.TestSuite.safechecker_implementation.Row17Src.t"
  Row17UnsealedInnerFunctor.client.

(* rowShapes: row17-signed-functor-outside *)
(* [G] has no signature of its own, but an application outside sealed [S]
   uses [S.G]'s declared result type.  Its [t] must stay apart from [N.t].
   The empty block has no generated eliminators, and [f]'s dependency on [t]
   is in its body: this avoids Rocq refusing constructor, eliminator or
   function-type comparisons while sealing [S], before quotation can run. *)
Module Row17SignedFunctorOutside.
  Unset Elimination Schemes.
  Module Type T.
    Inductive t : Set := .
    Parameter f : nat.
  End T.
  Module N.
    Inductive t : Set := .
    Definition h (x : t) : nat := match x with end.
    Definition f : nat := (fun _ : t -> nat => 0) h.
  End N.
  Set Elimination Schemes.
  Module Type ST. Declare Module G (X : T) : T. End ST.
  Module S : ST. Module G (X : T). Include X. End G. End S.
  Module Inner := S.G N.
  Definition client : nat := Inner.f.
End Row17SignedFunctorOutside.

MetaRocq SafeCheck Row17SignedFunctorOutside.client.
MetaRocq Test SafeCheck Bodyless "" Row17SignedFunctorOutside.client.
MetaRocq Test SafeCheck Program Row17SignedFunctorOutside.client.
MetaRocq Test SafeCheck Declares
  "MetaRocq.TestSuite.safechecker_implementation.Row17SignedFunctorOutside.Inner.t,MetaRocq.TestSuite.safechecker_implementation.Row17SignedFunctorOutside.Inner.f,MetaRocq.TestSuite.safechecker_implementation.Row17SignedFunctorOutside.Inner.f@sig"
  "MetaRocq.TestSuite.safechecker_implementation.Row17SignedFunctorOutside.N.t"
  Row17SignedFunctorOutside.client.
MetaRocq Test SafeCheck Renamings
  "region Row17SignedFunctorOutside.Inner renames Row17SignedFunctorOutside.N.t to Row17SignedFunctorOutside.Inner.t"
  Row17SignedFunctorOutside.client.

(* rowShapes: row17-signed-functor-twice *)
(* Two applications of [S.G] inside another sealed [P] are two sealing
   points: each has its own target, so there is no row-26 conflict. *)
Module Row17SignedFunctorTwice.
  Unset Elimination Schemes.
  Module Type T.
    Inductive t : Set := .
    Parameter f : nat.
  End T.
  Module N.
    Inductive t : Set := .
    Definition h (x : t) : nat := match x with end.
    Definition f : nat := (fun _ : t -> nat => 0) h.
  End N.
  Set Elimination Schemes.
  Module Type ST. Declare Module G (X : T) : T. End ST.
  Module S : ST. Module G (X : T). Include X. End G. End S.
  Module Type PT.
    Declare Module Inner1 : T.
    Declare Module Inner2 : T.
  End PT.
  Module P : PT.
    Module Inner1 := S.G N.
    Module Inner2 := S.G N.
  End P.
  Definition client : nat := P.Inner1.f + P.Inner2.f.
End Row17SignedFunctorTwice.

MetaRocq SafeCheck Row17SignedFunctorTwice.client.
MetaRocq Test SafeCheck Bodyless "" Row17SignedFunctorTwice.client.
MetaRocq Test SafeCheck Program Row17SignedFunctorTwice.client.
MetaRocq Test SafeCheck Declares
  "MetaRocq.TestSuite.safechecker_implementation.Row17SignedFunctorTwice.P.Inner1.t,MetaRocq.TestSuite.safechecker_implementation.Row17SignedFunctorTwice.P.Inner1.f,MetaRocq.TestSuite.safechecker_implementation.Row17SignedFunctorTwice.P.Inner1.f@sig,MetaRocq.TestSuite.safechecker_implementation.Row17SignedFunctorTwice.P.Inner2.t,MetaRocq.TestSuite.safechecker_implementation.Row17SignedFunctorTwice.P.Inner2.f,MetaRocq.TestSuite.safechecker_implementation.Row17SignedFunctorTwice.P.Inner2.f@sig"
  "MetaRocq.TestSuite.safechecker_implementation.Row17SignedFunctorTwice.N.t"
  Row17SignedFunctorTwice.client.
MetaRocq Test SafeCheck Renamings
  "region Row17SignedFunctorTwice.P.Inner1 renames Row17SignedFunctorTwice.N.t to Row17SignedFunctorTwice.P.Inner1.t|region Row17SignedFunctorTwice.P.Inner2 renames Row17SignedFunctorTwice.N.t to Row17SignedFunctorTwice.P.Inner2.t"
  Row17SignedFunctorTwice.client.

(** * Row 17 by the user name a reference carries — a reference whose user
      name is a block that a sealed module's signature states, and whose
      canonical name is another block, stands for the stated block wherever
      it is; a sealed module nested in another, or reached through an alias,
      gives its own block *)

(* rowShapes: row17-sealed-alias *)
(* row17-sealed-alias: [Module Inner := S] inside [Module P : PT], with [S]
   sealed; an alias is no sealing point, and [P.f]'s type names [S.t] under
   the user name [P.Inner.t] *)
Module Row17SealedAlias.
  Module Type IT.
    Inductive t : Set := c : nat -> t.
  End IT.
  Module S : IT := Row17Src.
  Module Type PT.
    Declare Module Inner : IT.
    Parameter f : Inner.t -> nat.
  End PT.
  Module P : PT.
    Module Inner := S.
    Definition f (x : Inner.t) : nat := match x with Inner.c n => n end.
  End P.
  Definition client : nat := P.f (P.Inner.c 9).
End Row17SealedAlias.

MetaRocq SafeCheck Row17SealedAlias.client.
MetaRocq Test SafeCheck Bodyless "" Row17SealedAlias.client.
MetaRocq Test SafeCheck Program Row17SealedAlias.client.
MetaRocq Test SafeCheck Declares
  "MetaRocq.TestSuite.safechecker_implementation.Row17SealedAlias.P.Inner.t,MetaRocq.TestSuite.safechecker_implementation.Row17SealedAlias.P.f,MetaRocq.TestSuite.safechecker_implementation.Row17SealedAlias.P.f@sig"
  "MetaRocq.TestSuite.safechecker_implementation.Row17SealedAlias.S.t,MetaRocq.TestSuite.safechecker_implementation.Row17Src.t"
  Row17SealedAlias.client.

(* rowShapes: row17-sealed-alias-functor *)
(* row17-sealed-alias-functor: the same with [Module Inner := Q], where
   [Q := F Row17Src] applies a sealed functor *)
Module Row17SealedAliasFunctor.
  Module Type IT.
    Inductive t : Set := c : nat -> t.
  End IT.
  Module F (X : IT) : IT.
    Include X.
  End F.
  Module Q := F Row17Src.
  Module Type PT.
    Declare Module Inner : IT.
    Parameter f : Inner.t -> nat.
  End PT.
  Module P : PT.
    Module Inner := Q.
    Definition f (x : Inner.t) : nat := match x with Inner.c n => n end.
  End P.
  Definition client : nat := P.f (P.Inner.c 13).
End Row17SealedAliasFunctor.

MetaRocq SafeCheck Row17SealedAliasFunctor.client.
MetaRocq Test SafeCheck Bodyless "" Row17SealedAliasFunctor.client.
MetaRocq Test SafeCheck Program Row17SealedAliasFunctor.client.
MetaRocq Test SafeCheck Declares
  "MetaRocq.TestSuite.safechecker_implementation.Row17SealedAliasFunctor.P.Inner.t,MetaRocq.TestSuite.safechecker_implementation.Row17SealedAliasFunctor.P.f,MetaRocq.TestSuite.safechecker_implementation.Row17SealedAliasFunctor.P.f@sig"
  "MetaRocq.TestSuite.safechecker_implementation.Row17SealedAliasFunctor.Q.t,MetaRocq.TestSuite.safechecker_implementation.Row17Src.t"
  Row17SealedAliasFunctor.client.

(* rowShapes: row17-nested *)
(* row17-nested: a sealed module inside the sealed module that includes it.
   [M.f := M.Q.f] names the hidden block [M.Q.t] under the user name [M.t],
   and [M.Q.f] names [Row17Src.t] under the user name [M.Q.t]; region [M]
   copies [M.Q.f] from its form in region [M.Q] *)
Module Row17Nested.
  Module M : Row17Sig.
    Module Q : Row17Sig := Row17Src.
    Include Q.
  End M.
  Definition client : nat := M.f (M.c 11).
End Row17Nested.

MetaRocq SafeCheck Row17Nested.client.
MetaRocq Test SafeCheck Bodyless "" Row17Nested.client.
MetaRocq Test SafeCheck Program Row17Nested.client.
MetaRocq Test SafeCheck Declares
  "MetaRocq.TestSuite.safechecker_implementation.Row17Nested.M.t,MetaRocq.TestSuite.safechecker_implementation.Row17Nested.M.f,MetaRocq.TestSuite.safechecker_implementation.Row17Nested.M.f@sig,MetaRocq.TestSuite.safechecker_implementation.Row17Nested.M.Q.f@MetaRocq.TestSuite.safechecker_implementation.Row17Nested.M"
  "MetaRocq.TestSuite.safechecker_implementation.Row17Nested.M.Q.t,MetaRocq.TestSuite.safechecker_implementation.Row17Src.t"
  Row17Nested.client.

(* rowShapes: row17-nested-functor *)
(* row17-nested-functor: the same inside a sealed functor's body, with
   [Module Q := G X] for a sealed [G] *)
Module Row17NestedFunctor.
  Module G (Y : Row17Sig) : Row17Sig.
    Include Y.
  End G.
  Module F (X : Row17Sig) : Row17Sig.
    Module Q := G X.
    Include Q.
  End F.
  Module M := F Row17Src.
  Definition client : nat := M.f (M.c 12).
End Row17NestedFunctor.

MetaRocq SafeCheck Row17NestedFunctor.client.
MetaRocq Test SafeCheck Bodyless "" Row17NestedFunctor.client.
MetaRocq Test SafeCheck Program Row17NestedFunctor.client.
MetaRocq Test SafeCheck Declares
  "MetaRocq.TestSuite.safechecker_implementation.Row17NestedFunctor.M.t,MetaRocq.TestSuite.safechecker_implementation.Row17NestedFunctor.M.f,MetaRocq.TestSuite.safechecker_implementation.Row17NestedFunctor.M.f@sig,MetaRocq.TestSuite.safechecker_implementation.Row17NestedFunctor.M.Q.f@MetaRocq.TestSuite.safechecker_implementation.Row17NestedFunctor.M"
  "MetaRocq.TestSuite.safechecker_implementation.Row17NestedFunctor.M.Q.t,MetaRocq.TestSuite.safechecker_implementation.Row17Src.t"
  Row17NestedFunctor.client.

(* rowShapes: row17-two-targets *)
(* row17-two-targets: [M] and its submodule [M.Inner] both include
   [Row17Src]; each reference carries the user name of its own target, [M.t]
   or [M.Inner.t] *)
Module Row17TwoTargets.
  Module Type IT.
    Inductive t : Set := c : nat -> t.
    Parameter h : t -> nat.
  End IT.
  Module Type PT.
    Inductive t : Set := c : nat -> t.
    Parameter f : t -> nat.
    Declare Module Inner : IT.
  End PT.
  Module M : PT.
    Include Row17Src.
    Module Inner.
      Include Row17Src.
      Definition h (x : t) : nat := 0.
    End Inner.
  End M.
  Definition client : nat := M.f (M.c 1) + M.Inner.h (M.Inner.c 2).
End Row17TwoTargets.

MetaRocq SafeCheck Row17TwoTargets.client.
MetaRocq Test SafeCheck Bodyless "" Row17TwoTargets.client.
MetaRocq Test SafeCheck Program Row17TwoTargets.client.
MetaRocq Test SafeCheck Declares
  "MetaRocq.TestSuite.safechecker_implementation.Row17TwoTargets.M.t,MetaRocq.TestSuite.safechecker_implementation.Row17TwoTargets.M.f,MetaRocq.TestSuite.safechecker_implementation.Row17TwoTargets.M.f@sig,MetaRocq.TestSuite.safechecker_implementation.Row17TwoTargets.M.Inner.t,MetaRocq.TestSuite.safechecker_implementation.Row17TwoTargets.M.Inner.h,MetaRocq.TestSuite.safechecker_implementation.Row17TwoTargets.M.Inner.h@sig"
  "MetaRocq.TestSuite.safechecker_implementation.Row17Src.t"
  Row17TwoTargets.client.

(* rowShapes: row17-own-path *)
(* row17-own-path: [P]'s signature names [Row17Src.t] by its own path, and
   [P.Inner] includes [Row17Src]; [client] reaches [P.g] only, so no
   renaming is recorded *)
Module Row17OwnPath.
  Module Type IT.
    Inductive t : Set := c : nat -> t.
    Parameter h : t -> nat.
  End IT.
  Module Type PT.
    Declare Module Inner : IT.
    Parameter g : Row17Src.t -> nat.
  End PT.
  Module P : PT.
    Module Inner.
      Include Row17Src.
      Definition h (x : t) : nat := 0.
    End Inner.
    Definition g (x : Row17Src.t) : nat := 0.
  End P.
  Definition client : nat := P.g (Row17Src.c 2).
  Definition client_both : nat := P.g (Row17Src.c 2) + P.Inner.h (P.Inner.c 3).
End Row17OwnPath.

MetaRocq SafeCheck Row17OwnPath.client.
MetaRocq Test SafeCheck Bodyless "" Row17OwnPath.client.
MetaRocq Test SafeCheck Program Row17OwnPath.client.
MetaRocq Test SafeCheck Declares
  "MetaRocq.TestSuite.safechecker_implementation.Row17Src.t,MetaRocq.TestSuite.safechecker_implementation.Row17OwnPath.P.g,MetaRocq.TestSuite.safechecker_implementation.Row17OwnPath.P.g@sig"
  "MetaRocq.TestSuite.safechecker_implementation.Row17OwnPath.P.Inner.t"
  Row17OwnPath.client.

(** * Row 25 — a region renames every reference by [N.t]'s own path in its
      constants: a constant of the region whose signature names [N.t] by its
      own path gets the region's target, and its check declaration refuses
      (a recorded limit, like row 18) *)

(* rowShapes: row17-own-path-limit *)
(* row17-own-path-limit: [client_both] also reaches [P.Inner.h], so region [P]
   renames [Row17Src.t] to [P.Inner.t], [P.g]'s type included; the check
   declaration [P.g@sig] then refuses, since [P.g]'s signature names
   [Row17Src.t]. *)
MetaRocq Test SafeCheck Declares
  "MetaRocq.TestSuite.safechecker_implementation.Row17OwnPath.P.Inner.t,MetaRocq.TestSuite.safechecker_implementation.Row17OwnPath.P.g,MetaRocq.TestSuite.safechecker_implementation.Row17OwnPath.P.g@sig"
  ""
  Row17OwnPath.client_both.
(* expect: not convertible *)
(* expect: while checking Top.Row17OwnPath.P.g@sig *)
Fail MetaRocq SafeCheck Row17OwnPath.client_both.

(* rowShapes: row17-own-path-direct-limit *)
(* Row 25 also applies when [P] itself includes the source; no submodule
   need be reached to record the renaming. *)
Module Row17OwnPathDirect.
  Module Type PT.
    Inductive t : Set := c : nat -> t.
    Parameter g : Row17Src.t -> nat.
  End PT.
  Module P : PT.
    Include Row17Src.
    Definition g (x : Row17Src.t) : nat := 0.
  End P.
  Definition client : nat := P.g (Row17Src.c 2).
End Row17OwnPathDirect.

(* expect: not convertible *)
(* expect: while checking Top.Row17OwnPathDirect.P.g@sig *)
Fail MetaRocq SafeCheck Row17OwnPathDirect.client.

(** * Row 26 — two submodules of one region that each include [N]: the
      region renames [N.t] to its first target, and its copy of a constant
      outside it that names [N.t] is made for that target; where the copy
      reaches a declaration of the other submodule, the quoter stops (a
      recorded limit; SafeCheck fails closed by that rule) *)

(* rowShapes: row26-two-includes-copy *)
(* row26-two-includes-copy: [P.Inner1] and [P.Inner2] each include [N] and
   reach [use] (outside [P], naming [N.t]) through region [P]'s one copy of
   it.  [MetaRocq Test SafeCheck Renamings] shows region [P]'s two targets
   for [N.t], the copy, and both submodules' [h] reaching it; the quoter
   then refuses to give the copy made for one target to the other. *)
Module Row26.
  Module N.
    Inductive t : Set := c : nat -> t.
    Definition f (x : t) : nat := match x with c n => n end.
  End N.
  Definition use (x : N.t) : nat := N.f x.
  Module Type IT.
    Inductive t : Set := c : nat -> t.
    Parameter h : t -> nat.
  End IT.
  Module Type PT.
    Declare Module Inner1 : IT.
    Declare Module Inner2 : IT.
  End PT.
  Module P : PT.
    Module Inner1.
      Include N.
      Definition h (x : t) : nat := use x.
    End Inner1.
    Module Inner2.
      Include N.
      Definition h (x : t) : nat := use x.
    End Inner2.
  End P.
  Definition client : nat := P.Inner1.h (P.Inner1.c 1) + P.Inner2.h (P.Inner2.c 2).
End Row26.

MetaRocq Test SafeCheck Renamings
  "Row26.P.Inner2.h reaches Row26.use@Row26.P|owner Row26.P.Inner2 for Row26.N.t in Row26.use@Row26.P; deepest target: Row26.P.Inner2.t|copy veto passed for owner Row26.P.Inner2|Row26.P.Inner1.h reaches Row26.use@Row26.P|owner Row26.P.Inner1 for Row26.N.t in Row26.use@Row26.P; deepest target: Row26.P.Inner1.t"
  Row26.client.
(* expect: SafeCheck's quoter would reuse the copy of Top.Row26.use *)
(* expect: made for Top.Row26.P.Inner2.t *)
(* expect: for Top.Row26.P.Inner1.t. *)
Fail MetaRocq SafeCheck Row26.client.

(* rowShapes: row26-inherited-in-place *)
(* [Q] has its own [S.s -> Q.s] region.  Its effective map also inherits
   [N.t -> Inner2.t, Inner1.t] from [P].  The proposal for the match in
   [Q.q] is still [Inner2.t], but its owner lies inside [Inner1]. *)
Module Row26Inherited.
  Module N.
    Inductive t : Set := c : nat -> t.
    Definition f (x : t) : nat := match x with c n => n end.
  End N.
  Module S. Inductive s : Set := sc. End S.
  Module Type QT.
    Inductive s : Set := sc.
    Parameter q : s -> nat.
  End QT.
  Module Type IT.
    Inductive t : Set := c : nat -> t.
    Parameter h : t -> nat.
  End IT.
  Module Type I1.
    Include IT.
    Declare Module Q : QT.
  End I1.
  Module Type PT.
    Declare Module Inner1 : I1.
    Declare Module Inner2 : IT.
  End PT.
  Module P : PT.
    Module Inner1.
      Include N.
      Definition h (x : t) : nat := 0.
      Module Q : QT.
        Include S.
        Definition q (x : s) : nat := match N.c 0 with N.c n => n end.
      End Q.
    End Inner1.
    Module Inner2.
      Include N.
      Definition h (x : t) : nat := 0.
    End Inner2.
  End P.
  Definition client : nat :=
    P.Inner1.Q.q P.Inner1.Q.sc
    + P.Inner1.h (P.Inner1.c 1) + P.Inner2.h (P.Inner2.c 2).
End Row26Inherited.

(* expect: SafeCheck's quoter would rewrite Top.Row26Inherited.P.Inner1.Q.q *)
(* expect: owner Top.Row26Inherited.P.Inner1.Q *)
(* expect: from Top.Row26Inherited.N.t to Top.Row26Inherited.P.Inner2.t *)
(* expect: deepest enclosing target: Top.Row26Inherited.P.Inner1.t. *)
Fail MetaRocq SafeCheck Row26Inherited.client.

(* rowShapes: row17-alias-unsealed *)
(* row17-alias-unsealed: [Module Alias := Row17Src] outside any sealing
   keeps [Row17Src.t] for its clients ([Alias.c] is user [Alias.t],
   canonical [Row17Src.t]); only [M]'s implementation names [M.t] *)
Module Row17AliasUnsealed.
  Module Alias := Row17Src.
  Module M : Row17Sig.
    Include Row17Src.
  End M.
  Definition client : nat := Alias.f (Alias.c 3) + M.f (M.c 3).
End Row17AliasUnsealed.

MetaRocq SafeCheck Row17AliasUnsealed.client.
MetaRocq Test SafeCheck Bodyless "" Row17AliasUnsealed.client.
MetaRocq Test SafeCheck Program Row17AliasUnsealed.client.
MetaRocq Test SafeCheck Declares
  "MetaRocq.TestSuite.safechecker_implementation.Row17Src.t,MetaRocq.TestSuite.safechecker_implementation.Row17Src.f,MetaRocq.TestSuite.safechecker_implementation.Row17AliasUnsealed.M.t,MetaRocq.TestSuite.safechecker_implementation.Row17AliasUnsealed.M.f,MetaRocq.TestSuite.safechecker_implementation.Row17AliasUnsealed.M.f@sig"
  "MetaRocq.TestSuite.safechecker_implementation.Row17Src.f@MetaRocq.TestSuite.safechecker_implementation.Row17AliasUnsealed.M"
  Row17AliasUnsealed.client.

(* rowShapes: row17-with-module *)
(* row17-with-module: [Module M : T with Module X := N] states [M.X] as
   [N], so a client outside [M] names [M.X.t] with the canonical name [N.t]
   ([M.X.c] is user [M.X.t], canonical [N.t]): that reference keeps [N.t]
   ([Implementation.stated_block]), and no block [M.X.t] is in the program *)
Module Row17WithModule.
  Module Type XT.
    Inductive t : Set := c : nat -> t.
    Parameter f : t -> nat.
  End XT.
  Module N.
    Inductive t : Set := c : nat -> t.
    Definition f (x : t) : nat := match x with c n => n end.
  End N.
  Module Type T.
    Declare Module X : XT.
  End T.
  Module M : T with Module X := N.
    Module X := N.
  End M.
  Definition client : nat := M.X.f (M.X.c 4).
End Row17WithModule.

MetaRocq SafeCheck Row17WithModule.client.
MetaRocq Test SafeCheck Bodyless "" Row17WithModule.client.
MetaRocq Test SafeCheck Program Row17WithModule.client.
MetaRocq Test SafeCheck Renamings
  "reference Row17WithModule.M.X.t (canonical Row17WithModule.N.t): the program names Row17WithModule.N.t"
  Row17WithModule.client.
MetaRocq Test SafeCheck Declares
  "MetaRocq.TestSuite.safechecker_implementation.Row17WithModule.N.t"
  "MetaRocq.TestSuite.safechecker_implementation.Row17WithModule.M.X.t"
  Row17WithModule.client.

(* rowShapes: row17-axiom *)
(* row17-axiom: a renamed copy of an axiom has no body; [MetaRocq SafeCheck
   Bodyless] lists it under the axiom's own name *)
Module Row17Axiom.
  Module Type T.
    Inductive t := c.
    Parameter ax : t -> nat.
  End T.
  Module N.
    Inductive t := c.
    Axiom ax : t -> nat.
  End N.
  Module M : T.
    Include N.
  End M.
  Definition client : nat := M.ax M.c.
End Row17Axiom.

MetaRocq SafeCheck Row17Axiom.client.
MetaRocq Test SafeCheck Bodyless
  "MetaRocq.TestSuite.safechecker_implementation.Row17Axiom.N.ax"
  Row17Axiom.client.
MetaRocq Test SafeCheck Program Row17Axiom.client.
MetaRocq Test SafeCheck Declares
  "MetaRocq.TestSuite.safechecker_implementation.Row17Axiom.M.t,MetaRocq.TestSuite.safechecker_implementation.Row17Axiom.M.ax,MetaRocq.TestSuite.safechecker_implementation.Row17Axiom.M.ax@sig,MetaRocq.TestSuite.safechecker_implementation.Row17Axiom.N.ax@MetaRocq.TestSuite.safechecker_implementation.Row17Axiom.M"
  "MetaRocq.TestSuite.safechecker_implementation.Row17Axiom.N.ax,MetaRocq.TestSuite.safechecker_implementation.Row17Axiom.N.t"
  Row17Axiom.client.

(* rowShapes: row19-copy-forged *)
(* row19-copy-forged: a forged body that only a copy reaches ([loopt] names
   [N.t], so the program holds its copy and not [loopt]) *)
Module Row19CopyForged.
  Module Type T.
    Inductive t := c.
    Parameter bad : t -> False.
  End T.
  Module N.
    Inductive t := c.
    #[bypass_check(guard)]
    Fixpoint loopt (x : t) : False := loopt x.
    Definition bad (x : t) : False := loopt x.
  End N.
  Module M : T.
    Include N.
  End M.
End Row19CopyForged.

MetaRocq Test SafeCheck Program (Row19CopyForged.M.bad Row19CopyForged.M.c).
MetaRocq Test SafeCheck Declares
  "MetaRocq.TestSuite.safechecker_implementation.Row19CopyForged.M.bad,MetaRocq.TestSuite.safechecker_implementation.Row19CopyForged.M.bad@sig,MetaRocq.TestSuite.safechecker_implementation.Row19CopyForged.N.loopt@MetaRocq.TestSuite.safechecker_implementation.Row19CopyForged.M"
  "MetaRocq.TestSuite.safechecker_implementation.Row19CopyForged.N.loopt,MetaRocq.TestSuite.safechecker_implementation.Row19CopyForged.N.t"
  (Row19CopyForged.M.bad Row19CopyForged.M.c).

(* expect: Unguarded fixpoint *)
Fail MetaRocq SafeCheck (Row19CopyForged.M.bad Row19CopyForged.M.c).

(** * Row 20 — an inductive of [N] that names [N.t] is never copied: it keeps
      naming [N.t], so a body of [M]'s implementation that gives it an [M.t]
      is refused by SafeCheck's typing (a recorded limit, like row 18) *)

Module Type Row20Sig.
  Inductive t : Set := c : nat -> t.
  Parameter f : t -> nat.
End Row20Sig.

Module Row20Src.
  Inductive t : Set := c : nat -> t.
  Inductive u : Set := mk : t -> u.
  Definition f (x : t) : nat := match mk x with mk (c n) => n end.
End Row20Src.

(* row20-inductive *)
Module Row20Inductive.
  Module M : Row20Sig.
    Include Row20Src.
  End M.
  Definition client : nat := M.f (M.c 5).
End Row20Inductive.

(* expect: Types are not convertible *)
Fail MetaRocq SafeCheck Row20Inductive.client.

(** * Row 17 by the implementation's resolver — a body of [M] names [N.t] by
      [N]'s own path, so no reference carries the user name [M.t]: the
      renaming starts from the resolver of [M]'s implementation *)

(* row17-resolver-include *)
Module Row17ResolverInclude.
  Module N.
    Inductive t := c.
    Definition f (x : t) : nat := 0.
  End N.
  Module Type T.
    Inductive t := c.
    Parameter g : t -> nat.
  End T.
  Module M : T.
    Include N.
    Definition g := N.f.
  End M.
  Definition client : nat := M.g M.c.
End Row17ResolverInclude.

MetaRocq SafeCheck Row17ResolverInclude.client.
(* rowShapes: row17-resolver-include *)
MetaRocq Test SafeCheck Bodyless "" Row17ResolverInclude.client.
MetaRocq Test SafeCheck Program Row17ResolverInclude.client.
MetaRocq Test SafeCheck Declares
  "MetaRocq.TestSuite.safechecker_implementation.Row17ResolverInclude.M.t,MetaRocq.TestSuite.safechecker_implementation.Row17ResolverInclude.M.g,MetaRocq.TestSuite.safechecker_implementation.Row17ResolverInclude.M.g@sig,MetaRocq.TestSuite.safechecker_implementation.Row17ResolverInclude.N.f@MetaRocq.TestSuite.safechecker_implementation.Row17ResolverInclude.M"
  "MetaRocq.TestSuite.safechecker_implementation.Row17ResolverInclude.N.t,MetaRocq.TestSuite.safechecker_implementation.Row17ResolverInclude.N.f"
  Row17ResolverInclude.client.

(* row17-resolver-functor: the parameter's signature [TF] states [f], which
   [T] hides, so [F]'s body can name [X.f]. *)
Module Row17ResolverFunctor.
  Module Type TF.
    Inductive t := c.
    Parameter f : t -> nat.
  End TF.
  Module Type T.
    Inductive t := c.
    Parameter g : t -> nat.
  End T.
  Module N.
    Inductive t := c.
    Definition f (x : t) : nat := 0.
  End N.
  Module F (X : TF) : T.
    Include X.
    Definition g := X.f.
  End F.
  Module M := F N.
  Definition client : nat := M.g M.c.
End Row17ResolverFunctor.

MetaRocq SafeCheck Row17ResolverFunctor.client.
(* rowShapes: row17-resolver-functor *)
MetaRocq Test SafeCheck Bodyless "" Row17ResolverFunctor.client.
MetaRocq Test SafeCheck Program Row17ResolverFunctor.client.
MetaRocq Test SafeCheck Declares
  "MetaRocq.TestSuite.safechecker_implementation.Row17ResolverFunctor.M.t,MetaRocq.TestSuite.safechecker_implementation.Row17ResolverFunctor.M.g,MetaRocq.TestSuite.safechecker_implementation.Row17ResolverFunctor.M.g@sig,MetaRocq.TestSuite.safechecker_implementation.Row17ResolverFunctor.N.f@MetaRocq.TestSuite.safechecker_implementation.Row17ResolverFunctor.M"
  "MetaRocq.TestSuite.safechecker_implementation.Row17ResolverFunctor.N.t,MetaRocq.TestSuite.safechecker_implementation.Row17ResolverFunctor.N.f"
  Row17ResolverFunctor.client.

(* row17-levels (row 17's level rule): the two blocks differ only in the
   level of their constructor's argument, which the sealing [M : T := N]
   makes equal (Rocq compares constructor types by conversion, which adds
   [row17_lvl_T = row17_lvl_N]; an arity is compared by cumulativity, which
   would add only [<=], so both arities use one level).  The renaming relies
   on that equality, so the program keeps both levels and its universe
   constraints hold [row17_lvl_T = row17_lvl_N], which SafeCheck checks with
   the rest of the program's universes. *)
Universes row17_lvl_T row17_lvl_N row17_lvl_box.
Constraint row17_lvl_T < row17_lvl_box.
Constraint row17_lvl_N < row17_lvl_box.
Module Row17Levels.
  Module Type T.
    Inductive box : Type@{row17_lvl_box} := mk : Type@{row17_lvl_T} -> box.
    Parameter f : box -> nat.
  End T.
  Module N.
    Inductive box : Type@{row17_lvl_box} := mk : Type@{row17_lvl_N} -> box.
    Definition f (b : box) : nat := match b with mk _ => 0 end.
  End N.
  Module M : T := N.
  Definition client : nat := M.f (M.mk nat).
End Row17Levels.

MetaRocq SafeCheck Row17Levels.client.
(* rowShapes: row17-levels *)
MetaRocq Test SafeCheck Bodyless "" Row17Levels.client.
MetaRocq Test SafeCheck Program Row17Levels.client.
MetaRocq Test SafeCheck Declares
  "MetaRocq.TestSuite.safechecker_implementation.Row17Levels.M.box,MetaRocq.TestSuite.safechecker_implementation.Row17Levels.M.f,MetaRocq.TestSuite.safechecker_implementation.Row17Levels.M.f@sig"
  "MetaRocq.TestSuite.safechecker_implementation.Row17Levels.N.box"
  Row17Levels.client.
MetaRocq Test SafeCheck Universe Equal "row17_lvl_T" "row17_lvl_N" Row17Levels.client.

(** * Row 22 — a cycle between a signature's inductive and an
      implementation's constant: the signature's [M.t] names [M.x], whose
      implementation names [M.t]; SafeCheck refuses (a recorded limit) *)

Module Row22.
  Module Type T.
    Parameter x : nat.
    Inductive t := c : x = 0 -> t.
  End T.
  Module M : T.
    Inductive t := c : 0 = 0 -> t.
    Definition x : nat := match c eq_refl with c _ => 0 end.
  End M.
End Row22.

(* expect: Undeclared constant *)
Fail MetaRocq SafeCheck Row22.M.x.

(** * Row 23 — a module of a functor's body with no signature of its own,
      [Module M := G X] with [G] sealed, loses its implementation when the
      functor's application is included ([Include F B]): Rocq's
      [clean_mod_expr] leaves the shape of an ordinary module, so [G]'s
      fields are constants with no body, which [MetaRocq SafeCheck
      Bodyless] lists (a recorded limit, like row 18) *)

(* rowShapes: row23-dropped *)
(* row23-dropped *)
Module Row23Dropped.
  Module Type S.
    Parameter x : nat.
  End S.
  Module G (Y : S) : S.
    Definition x : nat := Y.x.
  End G.
  Module B.
    Definition x : nat := 0.
  End B.
  Module F (X : S).
    Module M := G X.
  End F.
  Module P.
    Include F B.
  End P.
  Definition client : nat := P.M.x.
End Row23Dropped.

MetaRocq SafeCheck Row23Dropped.client.
MetaRocq Test SafeCheck Bodyless
  "MetaRocq.TestSuite.safechecker_implementation.Row23Dropped.P.M.x"
  Row23Dropped.client.
MetaRocq Test SafeCheck Program Row23Dropped.client.
Print Assumptions Row23Dropped.client.

(** * Row 18 — implementation inductive with smaller sort or different variance
      than its signature (recorded completeness limit; Rocq accepts both
      modules on the Rocq 9.2+rc2 release and on commit e2bcbced:
      gs://theorem-build-io/results/BET-2429/facts/c-H1/bet2429-probe-h1-2qjc6-vrlc2/summary.tsv) *)

(* row18-sort: direct Struct with hidden [s : Set := t] *)
Universe row18_u.
Constraint Set < row18_u.
Module Row18Sort.
  Module Type T.
    Inductive t : Type@{row18_u} := c.
    Parameter x : Set.
  End T.

  Module M : T.
    Inductive t : Set := c.
    Definition s : Set := t.
    Definition x : Set := s.
  End M.
End Row18Sort.

(* rowShapes: row18-sort *)
MetaRocq Test SafeCheck Declares
  "MetaRocq.TestSuite.safechecker_implementation.Row18Sort.M.t,MetaRocq.TestSuite.safechecker_implementation.Row18Sort.M.s,MetaRocq.TestSuite.safechecker_implementation.Row18Sort.M.x,MetaRocq.TestSuite.safechecker_implementation.Row18Sort.M.x@sig"
  ""
  Row18Sort.M.x.
(* expect: Types are not convertible *)
Fail MetaRocq SafeCheck Row18Sort.M.x.

(* row18-variance: alias form; blocks differ in variance so renaming is not
   applied and both [M.box] and [N.box] appear in the program. *)
Module Row18Variance.
  Module N.
    #[universes(polymorphic, cumulative)]
    Inductive box@{+u} (A : Type@{u}) : Type@{u} := mk : A -> box A.
    #[universes(polymorphic)]
    Definition up@{u v | u <= v} (A : Type@{u}) (x : box@{u} A) : box@{v} A := x.
  End N.

  Module Type T.
    #[universes(polymorphic, cumulative)]
    Inductive box@{=u} (A : Type@{u}) : Type@{u} := mk : A -> box A.
    #[universes(polymorphic)]
    Parameter up@{u v | u <= v} : forall (A : Type@{u}), box@{u} A -> box@{v} A.
  End T.

  Module M : T := N.
End Row18Variance.

(* rowShapes: row18-variance *)
MetaRocq Test SafeCheck Declares
  "MetaRocq.TestSuite.safechecker_implementation.Row18Variance.M.box,MetaRocq.TestSuite.safechecker_implementation.Row18Variance.N.box,MetaRocq.TestSuite.safechecker_implementation.Row18Variance.M.up,MetaRocq.TestSuite.safechecker_implementation.Row18Variance.M.up@sig"
  ""
  (@Row18Variance.M.up nat).
(* expect: Types are not convertible *)
Fail MetaRocq SafeCheck (@Row18Variance.M.up nat).

(** * Row E1 — functor of two parameters applied to both, plus excess-argument boundary *)

Module RowE1.
  Module Type S1. Parameter a : nat. End S1.
  Module Type S2. Parameter b : nat. End S2.
  Module Type T. Parameter x : nat. End T.

  Module F (X : S1) (Y : S2) : T.
    Definition x : nat := X.a + Y.b.
  End F.

  Module A. Definition a : nat := 1. End A.
  Module B. Definition b : nat := 2. End B.
  Module M := F A B.
End RowE1.

MetaRocq SafeCheck RowE1.M.x.
(* rowShapes: rowE1 *)
MetaRocq Test SafeCheck Bodyless "" RowE1.M.x.
MetaRocq Test SafeCheck Program RowE1.M.x.
MetaRocq Test SafeCheck Declares
  "MetaRocq.TestSuite.safechecker_implementation.RowE1.A.a,MetaRocq.TestSuite.safechecker_implementation.RowE1.B.b,MetaRocq.TestSuite.safechecker_implementation.RowE1.M.x,MetaRocq.TestSuite.safechecker_implementation.RowE1.M.x@sig"
  ""
  RowE1.M.x.

(* Boundary: excess functor argument refused by Rocq. *)
Fail Module RowE1Excess := RowE1.F RowE1.A RowE1.B RowE1.A.

Module RowE1Twin.
  Module Type S1. Parameter a : nat. End S1.
  Module Type S2. Parameter b : nat. End S2.
  Module Type T. Parameter bad : False. End T.

  Module F (X : S1) (Y : S2) : T.
    #[bypass_check(guard)]
    Fixpoint loop (n : nat) : False := loop n.
    Definition bad : False := loop (X.a + Y.b).
  End F.

  Module A. Definition a : nat := 0. End A.
  Module B. Definition b : nat := 0. End B.
  Module M := F A B.
End RowE1Twin.

(* expect: Unguarded fixpoint *)
Fail MetaRocq SafeCheck RowE1Twin.M.bad.

(** * Row E2 — two-step functor application and functor whose body is a functor *)

(* rowE2-steps *)
Module RowE2Steps.
  Module Type S1. Parameter a : nat. End S1.
  Module Type S2. Parameter b : nat. End S2.
  Module Type T. Parameter x : nat. End T.

  Module F (X : S1) (Y : S2).
    Definition x : nat := X.a + Y.b.
  End F.

  Module A. Definition a : nat := 20. End A.
  Module B. Definition b : nat := 2. End B.
  Module G := F A.
  Module H : T := G B.
End RowE2Steps.

MetaRocq SafeCheck RowE2Steps.H.x.
(* rowShapes: rowE2-steps *)
MetaRocq Test SafeCheck Bodyless "" RowE2Steps.H.x.
MetaRocq Test SafeCheck Program RowE2Steps.H.x.
MetaRocq Test SafeCheck Declares
  "MetaRocq.TestSuite.safechecker_implementation.RowE2Steps.A.a,MetaRocq.TestSuite.safechecker_implementation.RowE2Steps.B.b,MetaRocq.TestSuite.safechecker_implementation.RowE2Steps.H.x,MetaRocq.TestSuite.safechecker_implementation.RowE2Steps.H.x@sig"
  ""
  RowE2Steps.H.x.

Module RowE2StepsTwin.
  Module Type S1. Parameter a : nat. End S1.
  Module Type S2. Parameter b : nat. End S2.
  Module Type T. Parameter bad : False. End T.

  Module F (X : S1) (Y : S2).
    #[bypass_check(guard)]
    Fixpoint loop (n : nat) : False := loop n.
    Definition bad : False := loop (X.a + Y.b).
  End F.

  Module A. Definition a : nat := 0. End A.
  Module B. Definition b : nat := 0. End B.
  Module G := F A.
  Module H : T := G B.
End RowE2StepsTwin.

(* expect: Unguarded fixpoint *)
Fail MetaRocq SafeCheck RowE2StepsTwin.H.bad.

(* rowE2-nested: functor whose body is a functor *)
Module RowE2Nested.
  Module Type S1. Parameter a : nat. End S1.
  Module Type S2. Parameter b : nat. End S2.
  Module Type T. Parameter x : nat. End T.

  Module FInner (Y : S2) : T.
    Definition x : nat := Y.b + 2.
  End FInner.

  Module FOuter (X : S1) := FInner.
  Module A. Definition a : nat := 1. End A.
  Module B. Definition b : nat := 20. End B.
  Module G := FOuter A.
  Module H : T := G B.
End RowE2Nested.

MetaRocq SafeCheck RowE2Nested.H.x.
(* rowShapes: rowE2-nested *)
MetaRocq Test SafeCheck Bodyless "" RowE2Nested.H.x.
MetaRocq Test SafeCheck Program RowE2Nested.H.x.
MetaRocq Test SafeCheck Declares
  "MetaRocq.TestSuite.safechecker_implementation.RowE2Nested.B.b,MetaRocq.TestSuite.safechecker_implementation.RowE2Nested.H.x,MetaRocq.TestSuite.safechecker_implementation.RowE2Nested.H.x@sig"
  ""
  RowE2Nested.H.x.

Module RowE2NestedTwin.
  Module Type S1. Parameter a : nat. End S1.
  Module Type S2. Parameter b : nat. End S2.
  Module Type T. Parameter bad : False. End T.

  Module FInner (Y : S2) : T.
    #[bypass_check(guard)]
    Fixpoint loop (n : nat) : False := loop n.
    Definition bad : False := loop Y.b.
  End FInner.

  Module FOuter (X : S1) := FInner.
  Module A. Definition a : nat := 0. End A.
  Module B. Definition b : nat := 0. End B.
  Module G := FOuter A.
  Module H : T := G B.
End RowE2NestedTwin.

(* expect: Unguarded fixpoint *)
Fail MetaRocq SafeCheck RowE2NestedTwin.H.bad.

(** * Row E3 — [Module M2 := M] where [M] is sealed *)

Module RowE3.
  Module Type T. Parameter x : nat. End T.
  Module M : T. Definition x : nat := 33. End M.
  Module M2 := M.
End RowE3.

MetaRocq SafeCheck RowE3.M2.x.
(* rowShapes: rowE3 *)
MetaRocq Test SafeCheck Bodyless "" RowE3.M2.x.
MetaRocq Test SafeCheck Program RowE3.M2.x.
MetaRocq Test SafeCheck Declares
  "MetaRocq.TestSuite.safechecker_implementation.RowE3.M.x,MetaRocq.TestSuite.safechecker_implementation.RowE3.M.x@sig"
  ""
  RowE3.M2.x.

Module RowE3Twin.
  Module Type T. Parameter bad : False. End T.
  Module M : T.
    #[bypass_check(guard)]
    Fixpoint loop (n : nat) : False := loop n.
    Definition bad : False := loop 0.
  End M.
  Module M2 := M.
End RowE3Twin.

(* expect: Unguarded fixpoint *)
Fail MetaRocq SafeCheck RowE3Twin.M2.bad.

(** * Row E4 — [Include N] of a constant inside a sealed implementation *)

Module RowE4.
  Module Type T. Parameter x : nat. End T.
  Module N.
    Definition helper : nat := 40.
    Definition x : nat := helper + 4.
  End N.
  Module M : T.
    Include N.
  End M.
End RowE4.

MetaRocq SafeCheck RowE4.M.x.
(* rowShapes: rowE4 *)
MetaRocq Test SafeCheck Bodyless "" RowE4.M.x.
MetaRocq Test SafeCheck Program RowE4.M.x.
MetaRocq Test SafeCheck Declares
  "MetaRocq.TestSuite.safechecker_implementation.RowE4.M.x,MetaRocq.TestSuite.safechecker_implementation.RowE4.M.x@sig"
  ""
  RowE4.M.x.

Module RowE4Twin.
  Module Type T. Parameter bad : False. End T.
  Module N.
    #[bypass_check(guard)]
    Fixpoint loop (n : nat) : False := loop n.
    Definition bad : False := loop 0.
  End N.
  Module M : T.
    Include N.
  End M.
End RowE4Twin.

(* expect: Unguarded fixpoint *)
Fail MetaRocq SafeCheck RowE4Twin.M.bad.

(** * Row E5 — [Include] in a module type, [with Definition], and [with Module] *)

(* rowE5-include *)
Module RowE5Include.
  Module Type Base. Parameter x : nat. End Base.
  Module Type T. Include Base. End T.
  Module M : T. Definition x : nat := 51. End M.
End RowE5Include.

MetaRocq SafeCheck RowE5Include.M.x.
(* rowShapes: rowE5-include *)
MetaRocq Test SafeCheck Bodyless "" RowE5Include.M.x.
MetaRocq Test SafeCheck Program RowE5Include.M.x.
MetaRocq Test SafeCheck Declares
  "MetaRocq.TestSuite.safechecker_implementation.RowE5Include.M.x,MetaRocq.TestSuite.safechecker_implementation.RowE5Include.M.x@sig"
  ""
  RowE5Include.M.x.

Module RowE5IncludeTwin.
  Module Type Base. Parameter bad : False. End Base.
  Module Type T. Include Base. End T.
  Module M : T.
    #[bypass_check(guard)]
    Fixpoint loop (n : nat) : False := loop n.
    Definition bad : False := loop 0.
  End M.
End RowE5IncludeTwin.

(* expect: Unguarded fixpoint *)
Fail MetaRocq SafeCheck RowE5IncludeTwin.M.bad.

(* rowE5-with-def *)
Module RowE5WithDef.
  Module Type T. Parameter x : nat. End T.
  Module M : T with Definition x := 52.
    Definition x : nat := 50 + 2.
  End M.
End RowE5WithDef.

MetaRocq SafeCheck RowE5WithDef.M.x.
(* rowShapes: rowE5-with-def *)
MetaRocq Test SafeCheck Bodyless "" RowE5WithDef.M.x.
MetaRocq Test SafeCheck Program RowE5WithDef.M.x.
MetaRocq Test SafeCheck Declares
  "MetaRocq.TestSuite.safechecker_implementation.RowE5WithDef.M.x,MetaRocq.TestSuite.safechecker_implementation.RowE5WithDef.M.x@sig"
  ""
  RowE5WithDef.M.x.

Module RowE5WithDefTwin.
  Module Type T. Parameter x : nat. End T.
  Module M : T with Definition x := 52.
    #[bypass_check(guard)]
    Fixpoint loop (n : nat) : nat :=
      match n with O => 52 | S m => loop (S m) end.
    Definition x : nat := loop 0.
  End M.
End RowE5WithDefTwin.

(* expect: Unguarded fixpoint *)
Fail MetaRocq SafeCheck RowE5WithDefTwin.M.x.

(* rowE5-with-mod *)
Module RowE5WithMod.
  Module Type S. Parameter a : nat. End S.
  Module K. Definition a : nat := 53. End K.
  Module Type T.
    Declare Module N : S.
    Parameter z : nat.
  End T.
  Module M : T with Module N := K.
    Module N := K.
    Definition z : nat := N.a + 1.
  End M.
End RowE5WithMod.

MetaRocq SafeCheck RowE5WithMod.M.z.
(* rowShapes: rowE5-with-mod *)
MetaRocq Test SafeCheck Bodyless "" RowE5WithMod.M.z.
MetaRocq Test SafeCheck Program RowE5WithMod.M.z.
MetaRocq Test SafeCheck Declares
  "MetaRocq.TestSuite.safechecker_implementation.RowE5WithMod.K.a,MetaRocq.TestSuite.safechecker_implementation.RowE5WithMod.M.z,MetaRocq.TestSuite.safechecker_implementation.RowE5WithMod.M.z@sig"
  ""
  RowE5WithMod.M.z.

Module RowE5WithModTwin.
  Module Type S. Parameter a : nat. End S.
  Module K. Definition a : nat := 0. End K.
  Module Type T.
    Declare Module N : S.
    Parameter bad : False.
  End T.
  Module M : T with Module N := K.
    Module N := K.
    #[bypass_check(guard)]
    Fixpoint loop (n : nat) : False := loop n.
    Definition bad : False := loop N.a.
  End M.
End RowE5WithModTwin.

(* expect: Unguarded fixpoint *)
Fail MetaRocq SafeCheck RowE5WithModTwin.M.bad.

(** * Row E6 — universe-polymorphic constant (Rocq refuses every mismatched
      universe-arity or mono/poly shape on the Rocq 9.2+rc2 release and on
      commit e2bcbced: gs://theorem-build-io/results/BET-2429/facts/c-H1/bet2429-probe-h1-2qjc6-vrlc2/summary.tsv) *)

Module RowE6.
  Module Type T.
    #[universes(polymorphic)]
    Parameter idT@{u} : forall (A : Type@{u}), A -> A.
  End T.

  Module M : T.
    #[universes(polymorphic)]
    Definition idT@{u} (A : Type@{u}) (x : A) : A := x.
  End M.
End RowE6.

MetaRocq SafeCheck (RowE6.M.idT nat 6).
(* rowShapes: rowE6-equal *)
MetaRocq Test SafeCheck Bodyless "" (RowE6.M.idT nat 6).
MetaRocq Test SafeCheck Program (RowE6.M.idT nat 6).
MetaRocq Test SafeCheck Declares
  "MetaRocq.TestSuite.safechecker_implementation.RowE6.M.idT,MetaRocq.TestSuite.safechecker_implementation.RowE6.M.idT@sig"
  ""
  (RowE6.M.idT nat 6).

Module RowE6Twin.
  Module Type T.
    #[universes(polymorphic)]
    Parameter bad@{u} : Type@{u} -> False.
  End T.

  Module M : T.
    #[bypass_check(guard)]
    Fixpoint loop (n : nat) : False := loop n.
    #[universes(polymorphic)]
    Definition bad@{u} (_ : Type@{u}) : False := loop 0.
  End M.
End RowE6Twin.

(* expect: Unguarded fixpoint *)
Fail MetaRocq SafeCheck (RowE6Twin.M.bad nat).

(* Mismatched polymorphic universe arities and mono/poly combinations:
   Rocq refuses all four (see the row's header). *)
Module RowE6Mismatch.
  Module Type T1.
    #[universes(polymorphic)]
    Parameter idT@{u} : forall (A : Type@{u}), A -> A.
  End T1.
  Module Type T2.
    #[universes(polymorphic)]
    Parameter idT@{u v} : forall (A : Type@{u}), A -> A.
  End T2.
  Module Type TMono.
    Parameter idT : forall (A : Type), A -> A.
  End TMono.
  Module N1.
    #[universes(polymorphic)]
    Definition idT@{u} (A : Type@{u}) (x : A) : A := x.
  End N1.
  Module N2.
    #[universes(polymorphic)]
    Definition idT@{u v} (A : Type@{u}) (x : A) : A := x.
  End N2.
  Module NMono.
    Definition idT (A : Type) (x : A) : A := x.
  End NMono.

Fail Module M_impl_more : T1 := N2.
Fail Module M_impl_fewer : T2 := N1.
Fail Module M_sig_mono_impl_poly : TMono := N1.
Fail Module M_sig_poly_impl_mono : T1 := NMono.
End RowE6Mismatch.

(** * Row E7 — implementation adding monomorphic universes and constraints
      not visible in the signature *)

Module RowE7.
  Module Type T.
    Parameter x : nat.
  End T.

  Module M : T.
    Universes u7 v7.
    Constraint u7 < v7.
    Definition hidden_ty : Type@{v7} := Type@{u7}.
    Definition x : nat := (fun _ : Type@{v7} => 7) hidden_ty.
  End M.
End RowE7.

MetaRocq SafeCheck RowE7.M.x.
(* rowShapes: rowE7 *)
MetaRocq Test SafeCheck Bodyless "" RowE7.M.x.
MetaRocq Test SafeCheck Program RowE7.M.x.
MetaRocq Test SafeCheck Declares
  "MetaRocq.TestSuite.safechecker_implementation.RowE7.M.hidden_ty,MetaRocq.TestSuite.safechecker_implementation.RowE7.M.x,MetaRocq.TestSuite.safechecker_implementation.RowE7.M.x@sig"
  ""
  RowE7.M.x.

Module RowE7Twin.
  Module Type T.
    Parameter bad : False.
  End T.

  Module M : T.
    Universes u7t v7t.
    Constraint u7t < v7t.
    #[bypass_check(guard)]
    Fixpoint loop (n : nat) : False := loop n.
    Definition bad : False := (fun _ : Type@{v7t} => loop 0) Type@{u7t}.
  End M.
End RowE7Twin.

(* expect: Unguarded fixpoint *)
Fail MetaRocq SafeCheck RowE7Twin.M.bad.

(** * Row E8 — template-polymorphic inductive stated by a signature *)

Module RowE8.
  Module Type T.
    #[universes(template)]
    Inductive box (A : Type) : Type := mk : A -> box A.
    Parameter f : box nat -> nat.
  End T.

  Module M : T.
    #[universes(template)]
    Inductive box (A : Type) : Type := mk : A -> box A.
    Definition f (b : box nat) : nat := match b with @mk _ n => n end.
  End M.

  Definition client : nat := M.f (M.mk nat 8).
End RowE8.

MetaRocq SafeCheck RowE8.client.
(* rowShapes: rowE8 *)
MetaRocq Test SafeCheck Bodyless "" RowE8.client.
MetaRocq Test SafeCheck Program RowE8.client.
MetaRocq Test SafeCheck Declares
  "MetaRocq.TestSuite.safechecker_implementation.RowE8.M.box,MetaRocq.TestSuite.safechecker_implementation.RowE8.M.f,MetaRocq.TestSuite.safechecker_implementation.RowE8.M.f@sig"
  ""
  RowE8.client.

Module RowE8Twin.
  Module Type T.
    #[universes(template)]
    Inductive box (A : Type) : Type := mk : A -> box A.
    Parameter bad : box nat -> False.
  End T.

  Module M : T.
    #[universes(template)]
    Inductive box (A : Type) : Type := mk : A -> box A.
    #[bypass_check(guard)]
    Fixpoint loop (n : nat) : False := loop n.
    Definition bad (b : box nat) : False := match b with @mk _ n => loop n end.
  End M.
End RowE8Twin.

(* expect: Unguarded fixpoint *)
Fail MetaRocq SafeCheck (RowE8Twin.M.bad (RowE8Twin.M.mk nat 0)).

(** * Row E9 — template-polymorphic inductive only the implementation holds,
      used by a [match] and by a partial application *)

Module RowE9.
  Module Type T.
    Parameter use : nat.
  End T.

  Module M : T.
    #[universes(template)]
    Inductive hbox (A : Type) : Type := hmk : A -> hbox A.
    Definition ap_hbox (F : Type -> Type) (A : Type) : Type := F A.
    Definition hval : ap_hbox hbox nat := hmk nat 9.
    Definition use : nat := match hval with @hmk _ n => n end.
  End M.
End RowE9.

MetaRocq SafeCheck RowE9.M.use.
(* rowShapes: rowE9 *)
MetaRocq Test SafeCheck Bodyless "" RowE9.M.use.
MetaRocq Test SafeCheck Program RowE9.M.use.
MetaRocq Test SafeCheck Declares
  "MetaRocq.TestSuite.safechecker_implementation.RowE9.M.hbox,MetaRocq.TestSuite.safechecker_implementation.RowE9.M.ap_hbox,MetaRocq.TestSuite.safechecker_implementation.RowE9.M.hval,MetaRocq.TestSuite.safechecker_implementation.RowE9.M.use,MetaRocq.TestSuite.safechecker_implementation.RowE9.M.use@sig"
  ""
  RowE9.M.use.

Module RowE9Twin.
  Module Type T.
    Parameter bad : False.
  End T.

  Module M : T.
    #[universes(template)]
    Inductive hbox (A : Type) : Type := hmk : A -> hbox A.
    Definition ap_hbox (F : Type -> Type) (A : Type) : Type := F A.
    Definition hval : ap_hbox hbox nat := hmk nat 0.
    #[bypass_check(guard)]
    Fixpoint loop (n : nat) : False := loop n.
    Definition bad : False := match hval with @hmk _ n => loop n end.
  End M.
End RowE9Twin.

(* expect: Unguarded fixpoint *)
Fail MetaRocq SafeCheck RowE9Twin.M.bad.

(** * Row E10 — field the implementation gives as a [Primitive]
      (Rocq accepts both stated and hidden [Primitive] in sealed modules:
      gs://theorem-build-io/results/BET-2429/facts/c-H1/bet2429-probe-h1-2qjc6-vrlc2/summary.tsv) *)

Module RowE10.
  Module Type T.
    Parameter my_add : int -> int -> int.
  End T.

  Module M : T.
    Primitive my_add := #int63_add.
  End M.
End RowE10.

MetaRocq SafeCheck RowE10.M.my_add.
(* rowShapes: rowE10 *)
MetaRocq Test SafeCheck Bodyless
  "Corelib.Numbers.Cyclic.Int63.PrimInt63.int,MetaRocq.TestSuite.safechecker_implementation.RowE10.M.my_add"
  RowE10.M.my_add.
MetaRocq Test SafeCheck Program RowE10.M.my_add.
MetaRocq Test SafeCheck Declares
  "MetaRocq.TestSuite.safechecker_implementation.RowE10.M.my_add,MetaRocq.TestSuite.safechecker_implementation.RowE10.M.my_add@sig"
  ""
  RowE10.M.my_add.

Module RowE10Hidden.
  Module Type T.
    Parameter double : int -> int.
  End T.

  Module M : T.
    Primitive my_add := #int63_add.
    Definition double (x : int) : int := my_add x x.
  End M.
End RowE10Hidden.

MetaRocq SafeCheck RowE10Hidden.M.double.
(* rowShapes: rowE10-hidden *)
MetaRocq Test SafeCheck Bodyless
  "Corelib.Numbers.Cyclic.Int63.PrimInt63.int,MetaRocq.TestSuite.safechecker_implementation.RowE10Hidden.M.my_add"
  RowE10Hidden.M.double.
MetaRocq Test SafeCheck Program RowE10Hidden.M.double.

(** * Row E11 — field the implementation gives as a [Symbol] and hidden [Symbol]
      (Rocq refuses [Symbol] without [-allow-rewrite-rules], which is off under
      test-suite flags; with the flag both shapes are accepted:
      gs://theorem-build-io/results/BET-2429/facts/c-H1/bet2429-probe-h1-2qjc6-vrlc2/summary.tsv) *)

Module RowE11.
  Module Type T.
    Parameter sym : nat.
  End T.

  Module M.
Fail Symbol sym : nat.
  End M.
End RowE11.

(** * Row E12 — field of a sealed module in a compiled library loaded via [Require] *)

MetaRocq SafeCheck safechecker_implementation_lib.LibRowE12.M.x.
(* rowShapes: rowE12 *)
MetaRocq Test SafeCheck Bodyless "" safechecker_implementation_lib.LibRowE12.M.x.
MetaRocq Test SafeCheck Program safechecker_implementation_lib.LibRowE12.M.x.
MetaRocq Test SafeCheck Declares
  "MetaRocq.TestSuite.safechecker_implementation_lib.LibRowE12.M.hidden,MetaRocq.TestSuite.safechecker_implementation_lib.LibRowE12.M.x,MetaRocq.TestSuite.safechecker_implementation_lib.LibRowE12.M.x@sig"
  ""
  safechecker_implementation_lib.LibRowE12.M.x.

(* expect: Unguarded fixpoint *)
Fail MetaRocq SafeCheck safechecker_implementation_lib.LibRowE12Twin.M.bad.

(** * Row E14 — declaration in neither the environment nor any implementation
      ([RowE14.M.Inner.h] is hidden from the global environment; forcing the
      field-index reader to fail on [RowE14.M.Inner] leaves [h] in neither) *)

Module RowE14.
  Module Type T.
    Parameter x : nat.
  End T.

  Module M : T.
    Module Inner.
      Definition h : nat := 14.
    End Inner.
    Definition x : nat := Inner.h.
  End M.
End RowE14.

MetaRocq Test Quoter Implementation Error
  "MetaRocq.TestSuite.safechecker_implementation.RowE14.M.Inner"
  RowE14.M.x.

(** * Row E15 — field reached twice in one closure *)

Module RowE15.
  Module Type T.
    Parameter x : nat.
  End T.

  Module M : T.
    Definition x : nat := 15.
  End M.
End RowE15.

MetaRocq SafeCheck (RowE15.M.x, RowE15.M.x).
(* rowShapes: rowE15 *)
MetaRocq Test SafeCheck Bodyless "" (RowE15.M.x, RowE15.M.x).
MetaRocq Test SafeCheck Program (RowE15.M.x, RowE15.M.x).
MetaRocq Test SafeCheck Declares
  "MetaRocq.TestSuite.safechecker_implementation.RowE15.M.x,MetaRocq.TestSuite.safechecker_implementation.RowE15.M.x@sig"
  ""
  (RowE15.M.x, RowE15.M.x).

(** * Row E16 — sealed module with a guard-off field that no root reaches *)

Module RowE16.
  Module Type T.
    Parameter bad : False.
  End T.

  Module Unreached : T.
    #[bypass_check(guard)]
    Fixpoint loop (n : nat) : False := loop n.
    Definition bad : False := loop 0.
  End Unreached.

  Definition fine : nat := 16.
End RowE16.

MetaRocq SafeCheck RowE16.fine.
(* rowShapes: rowE16 *)
MetaRocq Test SafeCheck Bodyless "" RowE16.fine.
MetaRocq Test SafeCheck Program RowE16.fine.
MetaRocq Test SafeCheck Declares
  "MetaRocq.TestSuite.safechecker_implementation.RowE16.fine"
  "MetaRocq.TestSuite.safechecker_implementation.RowE16.Unreached.bad,MetaRocq.TestSuite.safechecker_implementation.RowE16.Unreached.loop"
  RowE16.fine.

(** * Row E17 — user names beside reserved ones ([x_sig], a module named [sig]) *)

Module RowE17.
  Module Type T.
    Parameter x : nat.
    Parameter x_sig : nat.
    Declare Module sig : Row9Leaf.
  End T.

  Module M : T.
    Definition x : nat := 17.
    Definition x_sig : nat := x + 1.
    Module sig.
      Definition x : nat := x_sig + 1.
    End sig.
  End M.

  Definition use : nat := M.x + M.x_sig + M.sig.x.
End RowE17.

MetaRocq SafeCheck RowE17.use.
(* rowShapes: rowE17 *)
MetaRocq Test SafeCheck Bodyless "" RowE17.use.
MetaRocq Test SafeCheck Program RowE17.use.
MetaRocq Test SafeCheck Declares
  "MetaRocq.TestSuite.safechecker_implementation.RowE17.M.x,MetaRocq.TestSuite.safechecker_implementation.RowE17.M.x@sig,MetaRocq.TestSuite.safechecker_implementation.RowE17.M.x_sig,MetaRocq.TestSuite.safechecker_implementation.RowE17.M.x_sig@sig,MetaRocq.TestSuite.safechecker_implementation.RowE17.M.sig.x,MetaRocq.TestSuite.safechecker_implementation.RowE17.M.sig.x@sig"
  ""
  RowE17.use.

(** * Row E18 — signature [Parameter T : Type] met by [Inductive T]
      (Rocq refuses it with [DefinitionFieldExpected] on the Rocq 9.2+rc2
      release and on commit e2bcbced:
      gs://theorem-build-io/results/BET-2429/facts/c-H1/bet2429-probe-h1-2qjc6-vrlc2/summary.tsv) *)

Module RowE18.
  Module Type S.
    Parameter T : Type.
  End S.
  Module N.
    Inductive T : Type := c.
  End N.
Fail Module M : S := N.
End RowE18.

(** * Row E19 — shared kernel subterm across public body and implementation body *)

Module RowE19.
  Module Type T.
    Inductive t : Set := c : nat -> t.
    Parameter f : t -> nat.
  End T.

  Module M : T.
    Inductive t : Set := c : nat -> t.
    Definition f (x : t) : nat := match x with c n => n + 1 end.
  End M.

  Definition pub (x : M.t) : nat := match x with M.c n => n + 1 end.
  Definition use : nat := pub (M.c 19) + M.f (M.c 19).
End RowE19.

MetaRocq SafeCheck RowE19.use.
(* rowShapes: rowE19 *)
MetaRocq Test SafeCheck Bodyless "" RowE19.use.
MetaRocq Test SafeCheck Program RowE19.use.
MetaRocq Test SafeCheck Declares
  "MetaRocq.TestSuite.safechecker_implementation.RowE19.M.t,MetaRocq.TestSuite.safechecker_implementation.RowE19.M.f,MetaRocq.TestSuite.safechecker_implementation.RowE19.M.f@sig,MetaRocq.TestSuite.safechecker_implementation.RowE19.pub"
  ""
  RowE19.use.

Module RowE19Twin.
  Module Type T.
    Inductive t : Set := c : nat -> t.
    Parameter f : t -> nat.
    Parameter bad : False.
  End T.

  Module M : T.
    Inductive t : Set := c : nat -> t.
    Definition f (x : t) : nat := match x with c n => n + 1 end.
    #[bypass_check(guard)]
    Fixpoint loop (n : nat) : False := loop n.
    Definition bad : False := loop (f (c 19)).
  End M.

  Definition pub (x : M.t) : nat := match x with M.c n => n + 1 end.
  Definition use : nat * False := (pub (M.c 19), M.bad).
End RowE19Twin.

(* expect: Unguarded fixpoint *)
Fail MetaRocq SafeCheck RowE19Twin.use.

(** * Row E20 — functor applied to an alias ([Module A := B]) or [Include] *)

(* rowE20-alias *)
Module RowE20Alias.
  Module Type S. Parameter v : nat. End S.
  Module B. Definition v : nat := 20. End B.
  Module A := B.
  Module Type T. Parameter x : nat. End T.
  Module F (X : S) : T. Definition x : nat := X.v + 1. End F.
  Module M := F A.
End RowE20Alias.

MetaRocq SafeCheck RowE20Alias.M.x.
(* rowShapes: rowE20-alias *)
MetaRocq Test SafeCheck Bodyless "" RowE20Alias.M.x.
MetaRocq Test SafeCheck Program RowE20Alias.M.x.
MetaRocq Test SafeCheck Declares
  "MetaRocq.TestSuite.safechecker_implementation.RowE20Alias.B.v,MetaRocq.TestSuite.safechecker_implementation.RowE20Alias.M.x,MetaRocq.TestSuite.safechecker_implementation.RowE20Alias.M.x@sig"
  "MetaRocq.TestSuite.safechecker_implementation.RowE20Alias.A.v"
  RowE20Alias.M.x.

Module RowE20AliasTwin.
  Module Type S. Parameter bad_arg : False. End S.
  Module B.
    #[bypass_check(guard)]
    Fixpoint loop (n : nat) : False := loop n.
    Definition bad_arg : False := loop 0.
  End B.
  Module A := B.
  Module Type T. Parameter bad : False. End T.
  Module F (X : S) : T. Definition bad : False := X.bad_arg. End F.
  Module M := F A.
End RowE20AliasTwin.

(* expect: Unguarded fixpoint *)
Fail MetaRocq SafeCheck RowE20AliasTwin.M.bad.

(* rowE20-include *)
Module RowE20Include.
  Module Type S. Parameter v : nat. End S.
  Module B. Definition v : nat := 200. End B.
  Module A. Include B. End A.
  Module Type T. Parameter x : nat. End T.
  Module F (X : S) : T. Definition x : nat := X.v + 1. End F.
  Module M := F A.
End RowE20Include.

MetaRocq SafeCheck RowE20Include.M.x.
(* rowShapes: rowE20-include *)
MetaRocq Test SafeCheck Bodyless "" RowE20Include.M.x.
MetaRocq Test SafeCheck Program RowE20Include.M.x.
MetaRocq Test SafeCheck Declares
  "MetaRocq.TestSuite.safechecker_implementation.RowE20Include.B.v,MetaRocq.TestSuite.safechecker_implementation.RowE20Include.M.x,MetaRocq.TestSuite.safechecker_implementation.RowE20Include.M.x@sig"
  "MetaRocq.TestSuite.safechecker_implementation.RowE20Include.A.v"
  RowE20Include.M.x.

Module RowE20IncludeTwin.
  Module Type S. Parameter bad_arg : False. End S.
  Module B.
    #[bypass_check(guard)]
    Fixpoint loop (n : nat) : False := loop n.
    Definition bad_arg : False := loop 0.
  End B.
  Module A. Include B. End A.
  Module Type T. Parameter bad : False. End T.
  Module F (X : S) : T. Definition bad : False := X.bad_arg. End F.
  Module M := F A.
End RowE20IncludeTwin.

(* expect: Unguarded fixpoint *)
Fail MetaRocq SafeCheck RowE20IncludeTwin.M.bad.

(** * Row E21 — functor whose parameter signature has [Parameter Inline] *)

Module RowE21.
  Module Type S. Parameter Inline v : nat. End S.
  Module Type T. Parameter x : nat. End T.
  Module F (X : S) : T. Definition x : nat := X.v + 1. End F.
  Module A. Definition v : nat := 21. End A.
  Module M := F A.
End RowE21.

MetaRocq SafeCheck RowE21.M.x.
(* rowShapes: rowE21 *)
MetaRocq Test SafeCheck Bodyless "" RowE21.M.x.
MetaRocq Test SafeCheck Program RowE21.M.x.
MetaRocq Test SafeCheck Declares
  "MetaRocq.TestSuite.safechecker_implementation.RowE21.M.x,MetaRocq.TestSuite.safechecker_implementation.RowE21.M.x@sig"
  "MetaRocq.TestSuite.safechecker_implementation.RowE21.A.v"
  RowE21.M.x.

Module RowE21Twin.
  Module Type S. Parameter Inline bad_arg : False. End S.
  Module Type T. Parameter bad : False. End T.
  Module F (X : S) : T. Definition bad : False := X.bad_arg. End F.
  Module A.
    #[bypass_check(guard)]
    Fixpoint loop (n : nat) : False := loop n.
    Definition bad_arg : False := loop 0.
  End A.
  Module M := F A.
End RowE21Twin.

(* expect: Unguarded fixpoint *)
Fail MetaRocq SafeCheck RowE21Twin.M.bad.

(** * Row E22 — [Qed] in a sealed implementation with private polymorphic universes *)

#[universes(polymorphic)]
Lemma rowE22_outside@{u} (A : Type@{u}) : A -> A.
Proof.
  pose (T := Type).
  exact (fun x => x).
Qed.

Module RowE22.
  Module Type T.
    #[universes(polymorphic)]
    Parameter f@{u} : forall (A : Type@{u}), A -> A.
  End T.

  Module M : T.
    #[universes(polymorphic)]
    Lemma f@{u} (A : Type@{u}) : A -> A.
    Proof.
      pose (T := Type).
      exact (fun x => x).
    Qed.
  End M.
End RowE22.

(* expect: Types are not convertible *)
Fail MetaRocq SafeCheck (rowE22_outside nat 0).
(* expect: Types are not convertible *)
Fail MetaRocq SafeCheck (RowE22.M.f nat 0).
(* rowShapes: rowE22 *)
MetaRocq Test SafeCheck Bodyless "" (RowE22.M.f nat 0).
MetaRocq Test SafeCheck Program (RowE22.M.f nat 0).
MetaRocq Test SafeCheck Declares
  "MetaRocq.TestSuite.safechecker_implementation.RowE22.M.f,MetaRocq.TestSuite.safechecker_implementation.RowE22.M.f@sig"
  ""
  (RowE22.M.f nat 0).

(** * Row E23 — empty expected-name lists and deliberately wrong expected sets *)

(* rowE23-empty *)
MetaRocq Test SafeCheck Bodyless "" row1_def.
MetaRocq Test SafeCheck Program row1_def.
MetaRocq Test SafeCheck Declares "" "" row1_def.
Fail MetaRocq Test SafeCheck Bodyless "MetaRocq.TestSuite.safechecker_implementation.row1_def" row1_def.
Fail MetaRocq Test SafeCheck Bodyless "" row2_use.
Fail MetaRocq Test SafeCheck Declares "MetaRocq.TestSuite.safechecker_implementation.no_such_constant" "" row1_def.
Fail MetaRocq Test SafeCheck Declares "" "MetaRocq.TestSuite.safechecker_implementation.row1_def" row1_def.

(** * Row E24 — sealed module whose implementation chain ends at [Abstract] *)

(* rowE24-alias *)
Module RowE24Alias.
  Module Type T. Parameter x : nat. End T.
  Declare Module D : T.
  Module M : T := D.
End RowE24Alias.

MetaRocq SafeCheck RowE24Alias.M.x.
(* rowShapes: rowE24-alias *)
MetaRocq Test SafeCheck Bodyless
  "MetaRocq.TestSuite.safechecker_implementation.RowE24Alias.M.x"
  RowE24Alias.M.x.
MetaRocq Test SafeCheck Program RowE24Alias.M.x.

(* rowE24-functor *)
Module RowE24Functor.
  Module Type S. Parameter a : nat. End S.
  Module Type T. Parameter x : nat. End T.
  Declare Module F (X : S) : T.
  Module A. Definition a : nat := 24. End A.
  Module M : T := F A.
End RowE24Functor.

MetaRocq SafeCheck RowE24Functor.M.x.
(* rowShapes: rowE24-functor *)
MetaRocq Test SafeCheck Bodyless
  "MetaRocq.TestSuite.safechecker_implementation.RowE24Functor.M.x"
  RowE24Functor.M.x.
MetaRocq Test SafeCheck Program RowE24Functor.M.x.
