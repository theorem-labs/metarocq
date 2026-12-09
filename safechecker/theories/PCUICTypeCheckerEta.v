(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config uGraph.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTactics
     PCUICLiftSubst PCUICUnivSubst PCUICTyping PCUICNormal PCUICSR
     PCUICGeneration PCUICReflect PCUICEquality PCUICInversion PCUICValidity
     PCUICWeakeningEnv PCUICWeakeningEnvTyp
     PCUICWeakeningConv PCUICWeakeningTyp
     PCUICPosition PCUICCumulativity PCUICSafeLemmata PCUICSN
     PCUICPretty PCUICArities PCUICConfluence PCUICSize
     PCUICContextConversion PCUICContextConversionTyp
     PCUICConversion PCUICWfUniverses
     PCUICGlobalEnv PCUICSigmaCalculus
     (* Used for support lemmas *)
     PCUICInductives PCUICWfUniverses PCUICFixWitness
     PCUICOnFreeVars PCUICWellScopedCumulativity
     PCUICContexts PCUICSubstitution PCUICSpine PCUICInductiveInversion
     PCUICClosed PCUICClosedTyp
     PCUICUnivSubstitutionConv PCUICUnivSubstitutionTyp.

From MetaRocq.PCUIC Require Import BDTyping BDToPCUIC BDFromPCUIC BDUnique.
(* Base's proof scripts rely on the global hints and instances of the files base reaches through
   [PCUICSafeConversion] (e.g. [Hint Resolve sq : core] of [PCUICConvCumInversion]); load them, without
   importing any name. *)
From MetaRocq.SafeChecker Require PCUICSafeConversion.

From MetaRocq.PCUIC Require Import PCUICCumulativitySpecEta PCUICTypingEta PCUICTypingEtaInd
     PCUICWellScopedCumulativityEta PCUICClosedTypEta PCUICContextConversionEta PCUICWsCumulEtaCtx
     PCUICConversionEtaCongr PCUICEtaI5 PCUICClosedBodies.

From MetaRocq.SafeChecker Require Import PCUICEqualityDec PCUICErrorsEta PCUICWfEnvEta
  PCUICWfReductionEta PCUICSafeReduceEta PCUICSafeReduceEtaBridge
  PCUICTypingEtaDefs PCUICTypingEtaHyps.
(* Fuel for the codomain walk and the bounded conversion portfolio. *)
From MetaRocq.SafeChecker Require Import PCUICFuelEta.
(* The call-by-need entries over the η environment: the full [cbn_conv] keeps integ-all8's
   (1a92b56c) machine; [cbn_conv_budget] is an Eta-specific addition. Their proved E soundness
   lemmas are in [PCUICCallByNeedSoundEta]. *)
From MetaRocq.SafeChecker Require PCUICCallByNeedEta PCUICCallByNeedSoundEta.
(* ETAK ship: the proved instances of the reduction machine's facts and of the η typing facts (ETAK discharge,
   lanes/eta/etak/discharge-transcriptions.md); Required only, made the instances of [Typecheck] below. *)
From MetaRocq.SafeChecker Require PCUICTypingEtaDischarge.

From Equations Require Import Equations.
From Stdlib Require Import ssreflect ssrbool.
From Stdlib Require Import Program.
From Stdlib Require Import Relation_Operators Transitive_Closure.

Local Set Keyed Unification.
Set Equations Transparent.

(** * ETAK (EtaK7): the η copy of [PCUICTypeChecker] (plan row K7)

  BET-64 EtaCheckerLane, worker EtaK7, 2026-10-29; base [frac/eta] @ [0cb773a4]; text of base
  [PCUICTypeChecker.v] with the η substitutions ([typing] → [typingE], the bidirectional judgments →
  [PCUICTypingEtaDefs], [ws_cumul_pb] → [ws_cumul_pbE], [wf]/[wf_ext] → [wfE]/[wf_extE]).

  Record of the interfaces this file codes against:
  - ENV: [PCUICWfEnvEta] (EtaWfEnv, CONTRACTS.md ENV 06:55Z): [abstract_env_ext_wf] gives [∥ wf_extE Σ ∥].
  - REDUCE: [PCUICSafeReduceEta] (EtaReduce, CONTRACTS.md REDUCE 06:58Z) at [wt := welltypedE],
    [wfP := wf_extE]; its facts [ReduceTypedFacts welltypedE wf_extE] are the proved instance
    [PCUICTypingEtaDischarge.reduce_typed_facts_discharged] (ETAK ship; formerly the hypothesis [reduce_factsE]).
  - CONV: the η conversion is a parameter of this file's section [Typecheck], the record
    [conv_oracle] below. Its full entry [oracle_conv] and supplied-fuel entry [oracle_conv_bounded]
    answer [None] on success and [Some e] on error, with success proofs [oracle_conv_sound] and
    [oracle_conv_bounded_sound] in [ws_cumul_pbE]. G7: an error carries no proof.
    [SafeTemplateCheckerEtaConv.eta_conv_oracle] supplies both entries from
    [PCUICSafeConversionEta.isconv_term]/[isconv_term_fuel] and their soundness theorems.
    [PCUICSafeCheckerEta]'s section [CheckEnv] takes that closed instance (ETAK ship), so no root
    binds the parameter. This file builds without the conversion file. The five non-algorithmic helpers that base
    takes from [PCUICSafeConversion] ([abstract_env_compare_global_instance], [iff_reflect],
    [consistent_instance_ext_wf], [compare_global_instance_correct], [cmpb_term_correct]) are copied in
    section [ConvHelpers] below, over the η environment.
  - The η typing facts: [PCUICTypingEtaHyps], one squashed field per plan row, all proved: the instance
    [PCUICTypingEtaDischarge.EtaFacts_discharged] (ETAK ship; formerly the section premise [EtaF]).

  Changes to the checker's behaviour (K7, extended by BET-2428 P2):
  - [convert] tries five stages: syntactic equality, the short budgeted machine, the bounded oracle,
    the full machine, then the full oracle. The fixed bounds are [cbn_short_steps] = 1,000,000,
    [bounded_oracle_conv_fuel_N] = 1,278 and [bounded_oracle_red_fuel_N] = 1,760.
    [cbn_conv_budget] is an Eta-specific addition; the base [PCUICCallByNeed.v] is unchanged.
    Any bounded error falls through. Only the final full oracle's error is reported, as a refusal
    (G7: no completeness). Callers bind [convert] with the refusal bind [x <-? c ;; k], so the base
    failure obligations that needed conversion completeness are deleted.
  - The failures of [reduce_to_sort]/[reduce_to_prod]/[reduce_to_ind] are [Refused_c]: plan row T8 taken
    as [Refused_c] (stream lead 2026-10-29, FRAC-approved). Each such site carries the required comment.
  - Every other failure keeps [TypeError_c] with its base proof, over the η facts. *)

(** Fixed P2 benchmark bounds. Build the immutable finite-fuel roots once, outside [Typecheck]. *)
Definition cbn_short_steps : N := 1000000%N.
Definition bounded_oracle_conv_fuel_N : N := 1278%N.
Definition bounded_oracle_red_fuel_N : N := 1760%N.
Definition bounded_oracle_conv_fuel : fuel := fuel_of_N bounded_oracle_conv_fuel_N.
Definition bounded_oracle_red_fuel : fuel := fuel_of_N bounded_oracle_red_fuel_N.
#[global] Arguments bounded_oracle_conv_fuel : simpl never.
#[global] Arguments bounded_oracle_red_fuel : simpl never.

(* Import MonadNotation. *)

Lemma Forall_nth_def {A : Type} {P : A -> Prop} l d i :
  Forall P l ->
  P d ->
  P (nth i l d).
Proof.
  intros Hl Hd.
  induction i in l, Hl, Hd |- *.
  - destruct l ; cbn in * ; auto.
    now inversion Hl.
  - destruct l ; cbn in * ; auto.
    eapply IHi ; tea.
    now inversion Hl.
Qed.


Lemma subst_global_uctx_invariants {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf_extE Σ} {inst cstrs} {u : Instance.t} :
  global_uctx_invariants (global_ext_uctx (Σ,Polymorphic_ctx (inst, cstrs))) ->
  Forall (fun l => LevelSet.mem l (global_ext_levels Σ)) u ->
  global_uctx_invariants ((global_ext_uctx Σ).1,subst_instance_cstrs u cstrs).
Proof.
  intros [_ Hcs] Hu. split.
  - apply global_ext_levels_InSet.
  - pose proof Σ as [Σ' φ]. pose proof wfΣ as [HΣ' Hφ].
    rewrite /uctx_invariants /= in Hcs |- *.
    intros [[l ct] l'] Hctr.
    rewrite /subst_instance_cstrs /= in Hctr.
    rewrite ConstraintSetProp.fold_spec_right in Hctr.
    set cstrs' := (List.rev (CS.elements cstrs)) in Hctr.
    set Σ'' := (Σ.1,Polymorphic_ctx (inst, cstrs)) in Hcs.
    assert ((exists ct' l'', SetoidList.InA eq (l,ct',l'') cstrs') ->
      declared l (global_ext_levels Σ'')) as Hcs'.
    {
      intros [ct' [l'' in']].
      specialize (Hcs (l,ct',l'')).
      apply Hcs.
      eapply ConstraintSet.union_spec. left.
      now apply ConstraintSetFact.elements_2, SetoidList.InA_rev.
    }
    assert ((exists ct' l'', SetoidList.InA eq (l'',ct',l') cstrs') ->
      declared l' (global_ext_levels Σ'')) as Hcs''.
    {
      intros [ct' [l'' in']].
      specialize (Hcs (l'',ct',l')).
      apply Hcs.
      eapply ConstraintSet.union_spec. left.
      now apply ConstraintSetFact.elements_2, SetoidList.InA_rev.
    }
    clear Hcs.
    induction cstrs' ; cbn in Hctr.
    + now apply ConstraintSetFact.empty_iff in Hctr.
    + apply CS.add_spec in Hctr as [].
      2:{
        apply IHcstrs' ; tea.
        all: intros [? []].
        1: apply Hcs'.
        2: apply Hcs''.
        all: do 2 eexists.
        all: now constructor 2.
      }
      clear IHcstrs'.
      rewrite /subst_instance_cstr in H.
      inversion H ; subst ; clear H.
      destruct a as [[l t] l'] ; cbn -[global_ext_levels] in *.
      rewrite /subst_instance_level.
      split.
      * destruct l.
        -- now eapply wf_ext_global_uctx_invariants.
        -- cbn in Hcs'.
          forward Hcs'.
          do 2 eexists.
          constructor.
          reflexivity.
          eapply In_Level_global_ext_poly in Hcs'.
          red. eapply LevelSet.union_spec. now right.
        -- apply LevelSetFact.mem_2.
          pattern (nth n u Level.lzero).
          apply Forall_nth_def ; tea.
          now eapply LevelSetFact.mem_1, wf_ext_global_uctx_invariants.
      * destruct l'.
        -- now eapply wf_ext_global_uctx_invariants.
        -- forward Hcs''.
          do 2 eexists.
          constructor.
          reflexivity.
          eapply In_Level_global_ext_poly in Hcs''.
          eapply LevelSet.union_spec. now right.
        -- apply LevelSetFact.mem_2.
          pattern (nth n u Level.lzero).
          apply Forall_nth_def ; tea.
          now eapply LevelSetFact.mem_1, wf_ext_global_uctx_invariants.
Qed.

(** It otherwise tries [auto with *], very bad idea. *)
Ltac Corelib.Program.Tactics.program_solve_wf ::=
  match goal with
  | |- @Wf.well_founded _ _ => auto with subterm wf
  | |- ?T => match type of T with
                | Prop => auto
                end
  end.

Implicit Types (cf : checker_flags) (Σ : global_env_ext).

Lemma declared_global_uctx_global_ext_uctx {l} {Σ : global_env} {univs} :
  declared l (global_uctx Σ).1 ->
  declared l (global_ext_uctx (Σ, univs)).1.
Proof.
  intros hd.
  eapply LevelSet.union_spec. now right.
Qed.

Lemma global_uctx_invariants_ext {cf} {Σ : global_env} {wfΣ : wfE Σ} {univs} :
  on_udecl_prop Σ univs ->
  global_uctx_invariants (global_ext_uctx (Σ, univs)).
Proof.
  intros ond.
  pose proof (wf_global_uctx_invariants _ wfΣ) as [Hs Hc].
  split.
  - eapply LevelSet.union_spec. right. apply Hs.
  - intros x hx.
    cbn in hx. unfold global_ext_constraints in hx.
    eapply ConstraintSet.union_spec in hx.
    destruct hx. cbn in H.
    * now apply ond.
    * specialize (Hc x H).
      destruct x as ((l'&d')&r').
      now destruct Hc; split; eapply declared_global_uctx_global_ext_uctx.
Qed.

Lemma spine_subst_smash_inv {cf : checker_flags} {hT0 : T0_facts} {Σ : global_env_ext} {wfΣ : wfE Σ}
  {Γ inst Δ s} :
  wf_localE Σ (Γ ,,, Δ) ->
  spine_substE Σ Γ inst s (smash_context [] Δ) ->
  ∑ s', spine_substE Σ Γ inst s' Δ.
Proof.
  intros wf.
  move/spine_subst_ctx_inst.
  intros c. eapply ctx_inst_smash in c.
  unshelve epose proof (ctx_inst_spine_subst _ c); auto.
  now eexists.
Qed.

Lemma isType_mkApps_Ind_smash {cf Σ} {hT0 : T0_facts} {wfΣ : wfE Σ} {ind mdecl idecl Γ puinst args} :
  declared_inductive Σ ind mdecl idecl ->
  consistent_instance_ext Σ (ind_universes mdecl) puinst ->
  spine_substE Σ Γ args (List.rev args) (smash_context [] (ind_params mdecl ,,, ind_indices idecl)@[puinst]) ->
  Σ ;;; Γ |-E mkApps (tInd ind puinst) args : tSort (subst_instance puinst (ind_sort idecl)).
Proof.
  intros isdecl cu sp.
  eapply spine_subst_smash_inv in sp as [s hs].
  - eapply isType_mkApps_Ind; tea.
  - eapply weaken_wf_local; tea.
    apply sp.
    eapply on_minductive_wf_params_indices_inst; tea.
Qed.

Lemma isType_mkApps_Ind_smash_inv {cf:checker_flags} {hT0 : T0_facts} {Σ Γ ind u args} (wfΣ : wfE Σ.1)
  {mdecl idecl} (declm : declared_inductive Σ.1 ind mdecl idecl) :
  wf_localE Σ Γ ->
  isTypeE Σ Γ (mkApps (tInd ind u) args) ->
  spine_substE Σ Γ args (List.rev args) (smash_context [] (ind_params mdecl ,,, ind_indices idecl)@[u]) ×
  consistent_instance_ext Σ (ind_universes mdecl) u.
Proof.
  move=> wfΓ isTypeE.
  destruct isTypeE as (_ & s & Hs & _).
  eapply invert_type_mkApps_ind in Hs as [tyargs cu]; eauto.
  eapply typing_spine_ind_type_inv in tyargs; tea.
  rewrite !subst_instance_it_mkProd_or_LetIn in tyargs.
  simpl in tyargs.
  eapply arity_typing_spine in tyargs as [argslen leqs [instsubst sp]] => //.
  split; auto.
  now eapply spine_subst_smash in sp.
Qed.

(* Lemma compare_global_instance_sound {cf Σ} (wfΣ : wf_extE Σ) gr napp
  (Hφ : on_udecl Σ.1 Σ.2)
  (G : universes_graph) (HG : is_graph_of_uctx G (global_ext_uctx Σ)) :
  subrelation (compare_global_instance Σ (check_eqb_sort G) (check_leqb_sort G) gr napp)
    (cmp_global_instance Σ (eq_sort Σ) (leq_sort Σ) gr napp).
Proof. eapply reflect_cmp_global_instance. compare_global_instance_impl; tc; intros x y.
  - eapply (check_eqb_sort_spec' _ (global_ext_uctx Σ)) => //.
    now eapply wf_ext_global_uctx_invariants.
    cbn. eapply wfΣ.
  - eapply (check_leqb_sort_spec' _ (global_ext_uctx Σ)) => //.
    now eapply wf_ext_global_uctx_invariants.
    cbn. eapply wfΣ.
Qed. *)

Lemma substitution_wf_local_rel `{checker_flags} {hT0 : T0_facts} {Σ} {wfΣ : wfE Σ} {Γ Γ' s Δ} :
      subsletE Σ Γ s Γ' ->
      wf_local_relE Σ Γ (Γ' ,,, Δ) ->
      wf_local_relE Σ Γ (subst_context s 0 Δ).
    Proof.
      intros Hs Ht.
      (* [Equations.Prop.DepElim.depelim] is written out below on purpose, and in every proof of this
         file that writes it out. In this file a plain [depelim] is Stdlib Program's, because [Program]
         is imported after [Equations]; Program's version discharges the [JMeq] and [existT] equations
         with [simplification_heq] / [simplification_existT2], which use the axiom
         [Eqdep.Eq_rect_eq.eq_rect_eq] (UIP). Equations' version needs no axiom here. The full path
         guards against a FUTURE import, not a present ambiguity: no MetaRocq file loads
         [Equations.Type.DepElim] today (PCUICNormal.v's Require of it is commented out), but it also
         defines a [depelim], so a short [DepElim.depelim] would become order-dependent the day
         someone loads it. At the start of
         a sentence it is in parentheses: a sentence that starts with [Equations.] parses as the
         [Equations] command. Do not shorten it back to [depelim]: that silently puts the axiom back
         into every checker that uses these proofs. A plain [depelim] stays only where Print
         Assumptions shows that it needs no axiom. *)
      induction Δ as [|[? [] ?] Δ] in Γ', Hs, Ht |- * .
      - constructor.
      - cbn.
        rewrite subst_context_snoc.
        rewrite app_context_cons in Ht ; Equations.Prop.DepElim.depelim Ht.
        constructor ; cbn.
        + eapply IHΔ ; tea.
        + rewrite Nat.add_0_r.
          rewrite app_context_assoc in l.
          apply lift_typing_f_impl with (1 := l) => // ?? HT.
          now eapply substitution.
      - cbn.
        rewrite subst_context_snoc.
        rewrite app_context_cons in Ht ; Equations.Prop.DepElim.depelim Ht.
        constructor ; cbn.
        + eapply IHΔ ; tea.
        + rewrite Nat.add_0_r.
          rewrite app_context_assoc in l.
          apply lift_typing_f_impl with (1 := l) => // ?? HT.
          now eapply substitution.
   Qed.

(** A type in weak-head normal form that reduces to a telescope over an applied
    inductive type is a product or an applied inductive type. It lives here, not in
    [PCUICFixWitness], because [PCUICNormal] imports [PCUICFixWitness] through [PCUICSR]. *)
Lemma whnf_red_codomain_ind {cf : checker_flags} {hU : U_facts} {Σ : global_env_ext} {wfΣ : wfE Σ}
  {Γ T ctx i u l} :
  whnf RedFlags.default Σ Γ T ->
  Σ ;;; Γ ⊢ T ⇝ it_mkProd_or_LetIn ctx (mkApps (tInd i u) l) ->
  isProd T || isInd (decompose_app T).1.
Proof.
  intros wh r.
  destruct (red_mkApps_smash_witness r) as [l' r'].
  assert (hass : assumption_context (smash_context [] ctx))
    by (apply smash_context_assumption_context; constructor).
  set (sctx := smash_context [] ctx) in hass, r'.
  clearbody sctx.
  induction sctx using rev_ind.
  - cbn in r'.
    eapply whnf_red_inv in r'; tea.
    apply whnf_red_mkApps_r_inv in r' as (hd & args & -> & whd & _).
    depelim whd.
    apply/orP; right.
    now rewrite decompose_app_mkApps.
  - clear IHsctx.
    apply assumption_context_app in hass as [ha hb].
    destruct x as [na [b|] ty].
    + exfalso; first [now inversion ha|now inversion hb].
    + rewrite it_mkProd_or_LetIn_app /= in r'.
      eapply whnf_red_inv in r'; tea.
      now depelim r'.
Qed.

(** The result of the type checker. [TypeError_c] carries a proof that no
    answer exists (the term is ill-typed). [Refused_c] is a refusal without
    such a proof: the executable guard check is only sound, so its negative
    answer does not prove that a (co)fixpoint is unguarded. *)
Inductive check_result (A : Type) :=
| Checked_c (a : A)
| TypeError_c (t : type_error) (a : A -> False)
| Refused_c (t : type_error).
Global Arguments Checked_c {A} a.
Global Arguments TypeError_c {A} t a.
Global Arguments Refused_c {A} t.

(** Results of the complete procedures ([reduce_to_*]) are checker results. An empty fuel
    ([NotEnoughFuel_comp], [PCUICFuelEta]) is a refusal for lack of fuel. *)
Definition check_of_comp {A} (t : typing_result_comp A) : check_result A :=
  match t with
  | Checked_comp a => Checked_c a
  | TypeError_comp e a => TypeError_c e a
  | NotEnoughFuel_comp s => Refused_c (NotEnoughFuel s)
  end.

(** The results of [reduce_to_*] as refusals: plan row T8 taken as [Refused_c] (stream lead 2026-10-29,
    FRAC-approved). Their [TypeError_comp] proves only that the type does not REDUCE to a Sort/Π/Ind; the
    η checker does not turn that into a proof that the term is ill-typed. Each use site carries the
    required comment. An empty fuel is a refusal for lack of fuel. *)
Definition refuse_of_comp {A} (t : typing_result_comp A) : check_result A :=
  match t with
  | Checked_comp a => Checked_c a
  | TypeError_comp e _ => Refused_c e
  | NotEnoughFuel_comp s => Refused_c (NotEnoughFuel s)
  end.

Coercion check_result_forget {A : Type} (t : check_result A) : typing_result A :=
  match t with
  | Checked_c a => Checked a
  | TypeError_c e _ => TypeError e
  | Refused_c e => TypeError e
  end.

(** Continue with [k] when the sound but incomplete check [b] succeeds; refuse
    otherwise. A [false] answer proves nothing, so no [TypeError_c] arises. *)
Definition refuse_or {A} (b : bool) (e : type_error) (k : is_true b -> check_result A)
  : check_result A :=
  (if b as b' return (b = b' -> check_result A) then fun h => k h else fun _ => Refused_c e) eq_refl.

(** ** The η conversion, as a parameter (K7)

  [oracle_conv] and [oracle_conv_bounded] answer [None] when they accept. Their soundness fields
  conclude the same E judgment from the same individual well-typedness premises; the bounded entry
  accepts arbitrary conversion and reduction fuels. A [Some e] answer carries no proof (G7).
  [convert] discards every bounded error, including direct or nested [ConvNotEnoughFuel], and reports
  only the final full entry's error. [SafeTemplateCheckerEtaConv.eta_conv_oracle] supplies both entries
  from EtaConv's full and supplied-fuel conversions and their proved soundness theorems. *)
Record conv_oracle {cf : checker_flags} {nor : normalizing_flags} := {
  oracle_conv : forall (X_type : abstract_env_impl) (X : X_type.π2.π1)
    (Γ : context) (pb : conv_pb)
    (t : term) (ht : forall Σ, abstract_env_ext_rel X Σ -> welltypedE Σ Γ t)
    (u : term) (hu : forall Σ, abstract_env_ext_rel X Σ -> welltypedE Σ Γ u),
    option ConversionError;
  oracle_conv_sound : forall (X_type : abstract_env_impl) (X : X_type.π2.π1)
    Γ pb t ht u hu,
    oracle_conv X_type X Γ pb t ht u hu = None ->
    forall Σ (wfΣ : abstract_env_ext_rel X Σ), ∥ Σ ;;; Γ ⊢E t ≤[pb] u ∥;
  oracle_conv_bounded : forall (X_type : abstract_env_impl) (X : X_type.π2.π1)
    (cfu rfu : fuel)
    (Γ : context) (pb : conv_pb)
    (t : term) (ht : forall Σ, abstract_env_ext_rel X Σ -> welltypedE Σ Γ t)
    (u : term) (hu : forall Σ, abstract_env_ext_rel X Σ -> welltypedE Σ Γ u),
    option ConversionError;
  oracle_conv_bounded_sound : forall (X_type : abstract_env_impl) (X : X_type.π2.π1)
    cfu rfu Γ pb t ht u hu,
    oracle_conv_bounded X_type X cfu rfu Γ pb t ht u hu = None ->
    forall Σ (wfΣ : abstract_env_ext_rel X Σ), ∥ Σ ;;; Γ ⊢E t ≤[pb] u ∥ }.
Arguments conv_oracle {cf nor}.
Existing Class conv_oracle.

(** ** The non-algorithmic helpers base takes from [PCUICSafeConversion] ([:512], [:524-548], [:1570-1585],
    [:3026-3058]), over the η environment. *)
Section ConvHelpers.
  Context {cf : checker_flags} (X_type : abstract_env_impl) (X : X_type.π2.π1).

  Definition abstract_env_compare_global_instance :=
    compare_global_instance (abstract_env_lookup X) (abstract_env_compare_universe X).

  Lemma iff_reflect (P : Prop) (b : bool) :
    P <-> b -> reflect P b.
  Proof using Type.
    intro H. apply ssrbool.introP.
    - intuition.
    - destruct b; intuition.
  Qed.

  Definition wf_universe_iff  Σ u :
    wf_universeb Σ u <-> wf_universe Σ u.
  Proof using Type.
    symmetry; apply reflect_iff. eapply wf_universe_reflect.
  Qed.

  Definition wf_sort_iff Σ s :
    wf_sortb Σ s <-> wf_sort Σ s.
  Proof using Type.
    symmetry; apply reflect_iff. eapply wf_sort_reflect.
  Qed.

  Definition wf_instance_iff Σ u :
    wf_instanceb Σ u <-> wf_instance Σ u.
  Proof using Type.
    symmetry; apply reflect_iff. eapply wf_instanceP.
  Qed.

  Lemma consistent_instance_ext_wf Σ udecl u :
    consistent_instance_ext Σ udecl u ->
    wf_instance Σ u.
  Proof using Type. exact (PCUICWfUniverses.consistent_instance_ext_wf Σ udecl u). Qed.

  Definition compare_global_instance_correct {Σ}
    (wfΣ : abstract_env_ext_rel X Σ) pb ref n l l' :
      wf_instance Σ l ->
      wf_instance Σ l' ->
      cmp_global_instance Σ (compare_universe Σ) pb ref n l l' <->
      abstract_env_compare_global_instance pb ref n l l'.
  Proof.
    intros hl hl'. apply reflect_iff. eapply reflect_cmp_global_instance; eauto.
    all: try rewrite -> wf_universeb_instance_forall.
    - intros ? ? Hu Hu'; apply iff_reflect; apply (abstract_env_compare_universe_correct _ wfΣ).
      all: now apply wf_universe_iff.
    - intros ? ? Hu Hu'; apply iff_reflect; apply (abstract_env_compare_universe_correct _ wfΣ).
      all: now apply wf_universe_iff.
    - intros; now eapply abstract_env_lookup_correct'.
    - revert hl. apply reflect_iff, wf_instanceP.
    - revert hl'. apply reflect_iff, wf_instanceP.
  Qed.

  Lemma cmpb_term_correct Σ (wfΣ : abstract_env_ext_rel X Σ) pb napp t u :
    wf_universes Σ t ->
    wf_universes Σ u ->
    eqb_term_upto_univ_napp (abstract_env_compare_universe X) (abstract_env_compare_sort X)
      abstract_env_compare_global_instance pb napp t u <~>
    compare_term_napp Σ Σ pb napp t u.
  Proof.
    intros ht hu.
    eassert _ as H.
    2: split; [eapply MRReflect.elimT|eapply MRReflect.introT]; apply H.
    eapply reflect_eq_term_upto_univ; tea.
    1,2: intros ????; apply iff_reflect, abstract_env_compare_universe_correct; tea; now apply wf_universe_iff.
    1,2: intros ????; apply iff_reflect, abstract_env_compare_sort_correct; tea; now apply wf_sort_iff.
    1,2: intros ??????; apply iff_reflect, compare_global_instance_correct; tea.
    all: rewrite -> wf_universeb_instance_forall in *; now eapply wf_instance_iff.
  Qed.
End ConvHelpers.

(** ** Scoping back the canonical case rule's [JoinE] parameters (BD switch, 2026-10-29)

  [BDTypingEta]'s case rule relates the parameters by [JoinE] (unscoped); the checker's [eq_params] is
  [ws_cumul_pbE_terms] (scoped). [JoinE_ws_cumul_pbE] scopes back given a closed context and open terms. *)
Lemma All2_JoinE_ws_cumul_pbE_terms {cf : checker_flags} {Σ : global_env_ext} {Γ : context} {l l' : list term} :
  is_closed_context Γ -> All (is_open_term Γ) l -> All (is_open_term Γ) l' ->
  All2 (JoinE Σ Γ Conv) l l' -> ws_cumul_pbE_terms Σ Γ l l'.
Proof.
  intros hΓ hl hl' h. unfold ws_cumul_pbE_terms.
  induction h in hl, hl' |- *; constructor.
  - inversion hl; inversion hl'; subst. now apply JoinE_ws_cumul_pbE.
  - inversion hl; inversion hl'; subst. now apply IHh.
Qed.

Lemma red_terms_open_right {cf : checker_flags} {Σ : global_env_ext} {cb : ClosedBodies Σ} {Γ : context}
  {l l' : list term} : red_terms Σ Γ l l' -> All (is_open_term Γ) l'.
Proof. induction 1; constructor; auto. eapply closed_red_open_right_cb; eassumption. Qed.

Lemma red_terms_open_left {cf : checker_flags} {Σ : global_env_ext} {Γ : context} {l l' : list term} :
  red_terms Σ Γ l l' -> All (is_open_term Γ) l.
Proof. induction 1; constructor; auto. eapply clrel_src; eassumption. Qed.

Section Typecheck.
  Context {cf : checker_flags} {nor : normalizing_flags}.

  Context (X_type : abstract_env_impl).

  Context (X : X_type.π2.π1).

  (** The η conversion (a parameter, see [conv_oracle]); a class, so callers pass it implicitly. *)
  Context {CO : conv_oracle}.

  (** The reduction machine's facts and the η typing facts are no premises (ETAK ship): the proved instances
      [PCUICTypingEtaDischarge.reduce_typed_facts_discharged] and [PCUICTypingEtaDischarge.EtaFacts_discharged]
      are declared the section's instances here, so typeclass resolution finds them where it found the former
      implicit section premises [reduce_factsE] and [EtaF]; [sq]/[open_eta_facts] open [EtaFacts] from the
      instance ([PCUICTypingEtaHyps.unpack_eta_facts]). *)
  #[local] Existing Instance PCUICTypingEtaDischarge.reduce_typed_facts_discharged.
  #[local] Existing Instance PCUICTypingEtaDischarge.EtaFacts_discharged.

  Local Notation reduce_to_sort := (reduce_to_sort (wt := welltypedE) (wfP := wf_extE) (X_type := X_type) (X := X)).
  Local Notation reduce_to_prod := (reduce_to_prod (wt := welltypedE) (wfP := wf_extE) (X_type := X_type) (X := X)).
  Local Notation reduce_to_ind := (reduce_to_ind (wt := welltypedE) (wfP := wf_extE) (X_type := X_type) (X := X)).

  Local Definition heΣ Σ (wfΣ : abstract_env_ext_rel X Σ) :
    ∥ wf_extE Σ ∥ :=  abstract_env_ext_wf _ wfΣ.

  Local Definition hΣ Σ (wfΣ : abstract_env_ext_rel X Σ) :
    ∥ wfE Σ ∥ := abstract_env_ext_sq_wf _ _ _ wfΣ.

  (* E: also opens the η facts ([open_eta_facts]); [specialize_Σ] runs after the obligation's binders are
     introduced, so the opening never captures the recursive function of an Equations definition. *)
  Ltac specialize_Σ wfΣ :=
    repeat match goal with | h : _ |- _ => specialize (h _ wfΣ) end; open_eta_facts.

  Local Notation ret := Checked_c (only parsing).
  Local Notation raise := (fun e => TypeError_c e _) (only parsing).

  Local Notation "x <- c1 ;; c2" := (
    match c1 with
      | TypeError_c e absurd => raise e
      | Refused_c e => Refused_c e
      | Checked_c x => c2
    end)
    (at level 100, c1 at next level, right associativity).

  Local Notation "e1 ;; e2" := (_ <- e1 ;; e2)
    (at level 100, right associativity).

  (** The bind for a computation whose failures carry no proof: [convert] (G7: the η conversion is not
      complete) and [refuse_of_comp] (plan row T8 taken as [Refused_c]). A [TypeError_c] cannot come from
      them and would be passed on as a refusal, so the caller has no failure obligation. *)
  Local Notation "x <-? c1 ;; c2" := (
    match c1 with
      | TypeError_c e _ => Refused_c e
      | Refused_c e => Refused_c e
      | Checked_c x => c2
    end)
    (at level 100, c1 at next level, right associativity).

  (* We get stack overflow on Qed after Equations definitions when this is transparent *)
  Opaque reduce_stack_full.

  Notation hnf := (hnf (wt := welltypedE) (wfP := wf_extE) (X_type := X_type) (X := X)).
  Local Notation hnf_sound := (hnf_sound (wt := welltypedE) (wfP := wf_extE) (X_type := X_type) (X := X)).
  Local Notation hnf_complete := (hnf_complete (wt := welltypedE) (wfP := wf_extE) (X_type := X_type) (X := X)).

  Definition conv_pb_relb_gen_proper {T} pb equ equ' eqlu eqlu' :
  (forall u u', equ u u' = equ' u u') ->
  (forall u u', eqlu u u' = eqlu' u u') ->
  forall (u u' : T),
    conv_pb_relb_gen equ eqlu pb u u' =
    conv_pb_relb_gen equ' eqlu' pb u u'.
  Proof using Type.
   now destruct pb.
  Qed.

  Obligation Tactic := simpl in *;
    Tactics.program_simplify;
    (* try unsquash_wf_env; *)
    CoreTactics.equations_simpl;
    try Tactics.program_solve_wf.

  Local Strategy opaque [PCUICCallByNeedEta.cbn_conv PCUICCallByNeedEta.cbn_conv_budget].
  Opaque PCUICCallByNeedEta.cbn_conv.
  Opaque PCUICCallByNeedEta.cbn_conv_budget.

  Lemma convert_eqb_sound (le : conv_pb) Γ t u
      (ht : forall Σ (wfΣ : abstract_env_ext_rel X Σ), welltypedE Σ Γ t)
      (hu : forall Σ (wfΣ : abstract_env_ext_rel X Σ), welltypedE Σ Γ u)
      (He : true = eqb_term_upto_univ (abstract_env_compare_universe X) (abstract_env_compare_sort X)
                     (abstract_env_compare_global_instance _ X) le t u) :
    forall Σ (wfΣ : abstract_env_ext_rel X Σ), ∥ Σ ;;; Γ ⊢E t ≤[le] u ∥.
  Proof.
    intros Σ wfΣ.
    unfold eqb_term_upto_univ_napp in He. symmetry in He.
    pose proof (heΣ _ wfΣ) as [heΣ].
    specialize_Σ wfΣ.
    destruct ht as [? ht], hu as [? hu].
    pose proof (wfE_ClosedBodies Σ.1 (wfΣ := wf_extE_wfE Σ heΣ)) as cb.
    sq. apply (into_ws_cumul_pbE_spec (wfΣ := cb)).
    - apply eq_term_upto_univ_cumulSpec.
      eapply cmpb_term_correct; eauto.
      + eapply typing_wf_universes in ht; eauto.
        pose proof ht as [? ?]%andb_and; eassumption.
      + eapply typing_wf_universes in hu; eauto.
        pose proof hu as [? ?]%andb_and; eassumption.
    - exact (wf_local_closed_contextE (wfΣ := wf_extE_wfE Σ heΣ) (typingE_wf_local ht)).
    - exact (subject_is_open_termE (wfΣ := wf_extE_wfE Σ heΣ) ht).
    - exact (subject_is_open_termE (wfΣ := wf_extE_wfE Σ heΣ) hu).
  Qed.

  (* replaces convert and convert_leq *)
  (** Five-stage P2 portfolio: syntactic equality, short machine, bounded oracle, full machine,
      full oracle. The short machine's [true] uses [cbn_conv_budget_soundE]; the full machine's
      [true] uses [cbn_conv_soundE_proved]. Each oracle's [None] uses its own soundness field.
      Every bounded error falls through, without claiming non-convertibility or overriding a
      later success. Only the full oracle's error determines the final refusal and diagnostics.
      The non-oracle reduction calls retain their full default fuel. *)
  Definition convert (le : conv_pb) Γ t u
          (ht : forall Σ (wfΣ : abstract_env_ext_rel X Σ), welltypedE Σ Γ t)
          (hu : forall Σ (wfΣ : abstract_env_ext_rel X Σ), welltypedE Σ Γ u)
    : check_result (forall Σ (wfΣ : abstract_env_ext_rel X Σ), ∥ Σ ;;; Γ ⊢E t ≤[le] u ∥) :=
    match eqb_term_upto_univ (abstract_env_compare_universe X) (abstract_env_compare_sort X)
            (abstract_env_compare_global_instance _ X) le t u as b
      return (b = eqb_term_upto_univ (abstract_env_compare_universe X) (abstract_env_compare_sort X)
                    (abstract_env_compare_global_instance _ X) le t u ->
              check_result (forall Σ (wfΣ : abstract_env_ext_rel X Σ), ∥ Σ ;;; Γ ⊢E t ≤[le] u ∥))
    with
    | true => fun He => ret (convert_eqb_sound le Γ t u ht hu He)
    | false => fun _ =>
      match PCUICCallByNeedEta.cbn_conv_budget X_type X cbn_short_steps le Γ t u as b
        return (b = PCUICCallByNeedEta.cbn_conv_budget X_type X cbn_short_steps le Γ t u ->
                check_result (forall Σ (wfΣ : abstract_env_ext_rel X Σ), ∥ Σ ;;; Γ ⊢E t ≤[le] u ∥))
      with
      | true => fun Hshort =>
        ret (PCUICCallByNeedSoundEta.cbn_conv_budget_soundE X_type X cbn_short_steps le Γ t u ht hu Hshort)
      | false => fun _ =>
        match oracle_conv_bounded CO X_type X bounded_oracle_conv_fuel bounded_oracle_red_fuel Γ le t ht u hu as r
          return (r = oracle_conv_bounded CO X_type X bounded_oracle_conv_fuel bounded_oracle_red_fuel Γ le t ht u hu ->
                  check_result (forall Σ (wfΣ : abstract_env_ext_rel X Σ), ∥ Σ ;;; Γ ⊢E t ≤[le] u ∥))
        with
        | None => fun Hb =>
          ret (oracle_conv_bounded_sound CO X_type X bounded_oracle_conv_fuel bounded_oracle_red_fuel Γ le t ht u hu (eq_sym Hb))
        | Some _ => fun _ =>
          match PCUICCallByNeedEta.cbn_conv X_type X le Γ t u as b
            return (b = PCUICCallByNeedEta.cbn_conv X_type X le Γ t u ->
                    check_result (forall Σ (wfΣ : abstract_env_ext_rel X Σ), ∥ Σ ;;; Γ ⊢E t ≤[le] u ∥))
          with
          | true => fun Hcbn =>
            ret (PCUICCallByNeedSoundEta.cbn_conv_soundE_proved X_type X le Γ t u ht hu Hcbn)
          | false => fun _ =>
            match oracle_conv CO X_type X Γ le t ht u hu as r
              return (r = oracle_conv CO X_type X Γ le t ht u hu ->
                      check_result (forall Σ (wfΣ : abstract_env_ext_rel X Σ), ∥ Σ ;;; Γ ⊢E t ≤[le] u ∥))
            with
            | None => fun Hc =>
              ret (oracle_conv_sound CO X_type X Γ le t ht u hu (eq_sym Hc))
            | Some e => fun _ =>
              match conv_error_fuel e with
              (* The conversion ran out of fuel ([PCUICFuelEta]), possibly inside a sub-comparison: a
                 refusal for lack of fuel. *)
              | Some s => Refused_c (NotEnoughFuel s)
              | None =>
                (* The weak-head normal forms are only printed; an empty fuel prints the term itself. *)
                let t' := match hnf Γ t ht with Some t' => t' | None => t end in
                let u' := match hnf Γ u hu with Some u' => u' | None => u end in
                Refused_c (NotCumulSmaller false X Γ t u t' u' e)
              end
            end eq_refl
          end eq_refl
        end eq_refl
      end eq_refl
    end eq_refl.
  Transparent PCUICCallByNeedEta.cbn_conv.
  Transparent PCUICCallByNeedEta.cbn_conv_budget.

  Definition wt_decl (Σ : global_env_ext) Γ d :=
    match d with
    | {| decl_body := Some b; decl_type := ty |} =>
      welltypedE Σ Γ ty /\ welltypedE Σ Γ b
    | {| decl_body := None; decl_type := ty |} =>
      welltypedE Σ Γ ty
    end.

  Section InferAux.
    Variable (infer : forall Γ (HΓ : forall Σ (wfΣ : abstract_env_ext_rel X Σ), ∥ wf_localE Σ Γ ∥) (t : term),
                 check_result ({ A : term & forall Σ (wfΣ : abstract_env_ext_rel X Σ), ∥ Σ ;;; Γ |-E t ▹ A ∥ })).

    Equations infer_type Γ (HΓ : forall Σ (wfΣ : abstract_env_ext_rel X Σ), ∥ wf_localE Σ Γ ∥) t
      : check_result ({u : sort & forall Σ (wfΣ : abstract_env_ext_rel X Σ), ∥ Σ ;;; Γ |-E t ▹□ u ∥}) :=
      infer_type Γ HΓ t :=
        tx <- infer Γ HΓ t ;;
        (* Refused without a proof that the term is ill-typed (plan row T8 taken as Refused_c, stream lead
           2026-10-29, FRAC-approved). This costs completeness, not soundness, and is acceptable only while
           no r188 object reaches this path; the all-76 run checks each object for it, and if one lands here
           T8 returns as a row. EtaK7 finding (EtaK7-inventory.md): base's failure proof at this site needs
           only bidirectional uniqueness up to [red] ([infering_sort_infering]), not "not ≤ Sort"; a later
           reader can switch back to [TypeError_c] when that fact holds over E (T2b/T6). *)
        s <-? refuse_of_comp (reduce_to_sort Γ tx.π1 _) ;;
        ret (s.π1;_).
    Next Obligation.
      pose (hΣ _ wfΣ). specialize_Σ wfΣ. sq.
      eapply validity_wf ; eauto.
      sq.
      now eapply infering_typing.
    Qed.
    Next Obligation.
      specialize_Σ wfΣ. sq.
      econstructor ; tea.
      now eapply closed_red_red.
    Qed.
    (* base's failure obligation of [reduce_to_sort] ([infering_sort_infering]) is deleted: refusal above *)
    Next Obligation.
      destruct (abstract_env_ext_exists X) as [[Σ wfΣ]].
      specialize_Σ wfΣ. sq.
      eapply absurd.
      destruct X1 as [? T' ? hT' hr].
      exists T'. intros Σ' wfΣ'.
      rewrite (abstract_env_ext_irr _ wfΣ' wfΣ).
      exact (sq hT').
    Qed.

    Equations bdcheck Γ (HΓ : forall Σ (wfΣ : abstract_env_ext_rel X Σ), ∥wf_localE Σ Γ ∥) t A (hA : forall Σ (wfΣ : abstract_env_ext_rel X Σ), ∥ isTypeE Σ Γ A ∥)
      : check_result (forall Σ (wfΣ : abstract_env_ext_rel X Σ), ∥ Σ ;;; Γ |-E t ◃ A ∥) :=
      bdcheck Γ HΓ t A hA :=
        A' <- infer Γ HΓ t ;;
        _ <-? convert Cumul Γ A'.π1 A _ _ ;;
        ret _.
    Next Obligation.
    pose (hΣ _ wfΣ). specialize_Σ wfΣ. sq.
    eapply validity_wf; auto.
    sq. now eapply infering_typing.
    Qed.
    Next Obligation.
      specialize_Σ wfΣ. destruct hA; now apply wat_welltyped. Qed.
    Next Obligation.
      pose (hΣ _ wfΣ). specialize_Σ wfΣ. sq.
      (* canonical [checkE_Cumul] takes [JoinE]: forget the scoping of [convert]'s [ws_cumul_pbE] *)
      eapply checkE_Cumul_ws ; tea.
    Qed.
    (* base's failure obligation of [convert] ([infering_checking] + conversion completeness) is deleted:
       [convert] refuses (G7) *)
    Next Obligation.
      destruct (abstract_env_ext_exists X) as [[Σ wfΣ]].
      pose (hΣ _ wfΣ). specialize_Σ wfΣ. sq.
      apply absurd.
      destruct H.
      eexists. intros. erewrite (abstract_env_ext_irr _ _ wfΣ); eauto.
      Unshelve. eauto.
    Qed.

    (* Program Definition infer_scheme Γ HΓ t :
      check_result (∑ ctx u, ∥ Σ ;;; Γ |-E t : mkAssumArity ctx u ∥) :=
      '(T; p) <- infer Γ HΓ t;;
      match reduce_to_arity HeΣ Γ T _ with
      | inleft car => ret (conv_ar_context car; conv_ar_univ car; _)
      | inright _ => TypeError_c (NotAnArity T)
      end.
    Next Obligation.
      open_eta_facts.
      intros; subst.
      cbn in *.
      eapply validity_wf; eauto.
    Qed.
    Next Obligation.
      destruct car as [? ? [r]]. cbn.
      clear Heq_anonymous. sq.
      eapply type_reduction; eauto. exact r.
    Qed. *)

    Local Notation check_eq_true b e :=
      (if b as b' return (check_result (is_true b')) then ret eq_refl else raise e).

    Equations check_eq {A : Type} {RE : ReflectEq A} (a b : A) (e : type_error) : check_result (a = b) :=
      check_eq a b e :=
        check_eq_true (a == b) e ;;
        ret _.
    Next Obligation.
      now eapply eqb_eq.
    Qed.
    Next Obligation.
      apply absurd.
      apply eqb_refl.
    Qed.

    #[global] Transparent relevance_of_family. (* We need to compute it really now *)

    Equations infer_judgment0 Γ (HΓ : forall Σ (wfΣ : abstract_env_ext_rel X Σ), ∥ wf_localE Σ Γ ∥) tm ty s (Hs : forall Σ (wfΣ : abstract_env_ext_rel X Σ), option_default (fun s => ∥ wf_sort Σ s ∥) s True) rel
    : check_result (∑ s', option_default (fun s => s = s') s True /\ forall Σ (wfΣ : abstract_env_ext_rel X Σ), ∥ lift_typing typingE Σ Γ (Judge tm ty (Some s') rel) ∥) :=
      infer_judgment0 Γ HΓ tm ty s Hs rel :=
        s <-
        match s return (forall Σ _, option_default _ s True) -> check_result (∑ s', option_default (fun s => s = s') s True /\ forall Σ (wfΣ : abstract_env_ext_rel X Σ), ∥ Σ ;;; Γ |-E ty : tSort s' ∥)
        with None => fun Hs => infer_type Γ HΓ ty ;; ret _ | Some s => fun Hs => bdcheck Γ HΓ ty (tSort s) _  ;; ret _ end Hs ;;
        match rel return check_result (option_default (fun r => isSortRel s.π1 r) rel True) with None => ret I | Some rel =>
          check_eq (relevance_of_sort s.π1) rel (Msg "Wrong relevance")
        end ;;
        match tm return check_result (forall Σ (wfΣ : abstract_env_ext_rel X Σ), ∥ option_default (fun tm => Σ ;;; Γ |-E tm : ty) tm unit ∥)
        with None => ret _ | Some t => bdcheck Γ HΓ t ty _  ;; ret _ end ;;
        ret _.
    Next Obligation.
      specialize_Σ wfΣ. sq.
      now eapply isType_Sort.
    Qed.
    Next Obligation.
      exists s. split; auto. intros.
      pose (hΣ _ wfΣ). specialize_Σ wfΣ. sq.
      eapply checking_typing; tea.
      now eapply isType_Sort.
    Defined.
    Next Obligation.
      eapply absurd. intros.
      pose (hΣ _ wfΣ). specialize_Σ wfΣ. sq.
      now eapply typing_checking.
    Qed.
    Next Obligation.
      exists s0. split; auto. intros.
      pose (hΣ _ wfΣ). specialize_Σ wfΣ. sq.
      now eapply infering_sort_typing.
    Defined.
    Next Obligation.
      destruct (abstract_env_ext_exists X) as [[Σ wfΣ]].
      pose (hΣ _ wfΣ). specialize_Σ wfΣ. sq.
      apply absurd.
      eapply typing_infering_sort in H0 as (s' & X1 & _).
      exists s'. intros. unshelve erewrite (abstract_env_ext_irr _ _ wfΣ); eauto.
    Qed.
    Next Obligation.
      specialize_Σ wfΣ. sq.
      now eapply has_sort_isType.
    Qed.
    Next Obligation.
      pose (hΣ _ wfΣ). specialize_Σ wfΣ. sq.
      eapply checking_typing; tea.
      now eapply has_sort_isType.
    Qed.
    Next Obligation.
      eapply absurd. intros.
      pose (hΣ _ wfΣ).
      specialize_Σ wfΣ. sq.
      now apply typing_checking.
    Qed.
    Next Obligation.
      exists s. split; tas. intros.
      pose (hΣ _ wfΣ). specialize_Σ wfΣ. sq.
      repeat (eexists; tea).
    Defined.
    Next Obligation.
      eapply absurd. intros.
      pose (hΣ _ wfΣ).
      specialize_Σ wfΣ. sq.
      now apply H0.
    Qed.
    Next Obligation.
      destruct (abstract_env_ext_exists X) as [[Σ wfΣ]].
      eapply absurd. intros.
      pose (hΣ _ wfΣ). specialize_Σ wfΣ. sq.
      destruct rel as [rel|] => //=.
      apply lift_sorting_forget_body, lift_sorting_forget_univ in H0.
      eapply isTypeRel_unique; tea.
      now eapply has_sort_isTypeRel.
    Qed.
    Next Obligation.
      destruct (abstract_env_ext_exists X) as [[Σ wfΣ]].
      pose (hΣ _ wfΣ). specialize_Σ wfΣ. sq.
      apply absurd.
      destruct H0 as (_ & s' & Hs0 & e' & _). cbn in Hs0, e'. subst X0.
      exists s'. split; tas. intros. unshelve erewrite (abstract_env_ext_irr _ _ wfΣ); eauto.
    Qed.

    Equations infer_judgment Γ (HΓ : forall Σ (wfΣ : abstract_env_ext_rel X Σ), ∥ wf_localE Σ Γ ∥) tm ty rel
    : check_result (forall Σ (wfΣ : abstract_env_ext_rel X Σ), ∥ lift_typing typingE Σ Γ (Judge tm ty None rel) ∥) :=
    infer_judgment Γ HΓ tm ty rel :=
      H <- infer_judgment0 Γ HΓ tm ty None _ rel ;;
      ret _.
    Next Obligation.
      specialize_Σ wfΣ. sq.
      now eapply lift_sorting_forget_univ.
    Qed.
    Next Obligation.
      destruct (abstract_env_ext_exists X) as [[Σ wfΣ]].
      pose (hΣ _ wfΣ). specialize_Σ wfΣ. sq.
      pose proof (lift_sorting_extract H).
      apply absurd.
      eexists; split; auto.
      intros.
      unshelve erewrite (abstract_env_ext_irr _ _ wfΣ); eauto.
    Qed.


    Definition check_decl Γ (HΓ : forall Σ (wfΣ : abstract_env_ext_rel X Σ), ∥ wf_localE Σ Γ ∥) decl
    : check_result (forall Σ (wfΣ : abstract_env_ext_rel X Σ), ∥ lift_typing typingE Σ Γ (j_decl decl) ∥) :=
      infer_judgment Γ HΓ _ _ _.

    Definition infer_isType Γ (HΓ : forall Σ (wfΣ : abstract_env_ext_rel X Σ), ∥ wf_localE Σ Γ ∥) T : check_result (forall Σ (wfΣ : abstract_env_ext_rel X Σ), ∥ isTypeE Σ Γ T ∥) :=
      infer_judgment Γ HΓ _ _ _.

    Definition infer_isTypeRel Γ (HΓ : forall Σ (wfΣ : abstract_env_ext_rel X Σ), ∥ wf_localE Σ Γ ∥) T rel
      : check_result (forall Σ (wfΣ : abstract_env_ext_rel X Σ), ∥ isTypeRelE Σ Γ T rel ∥) :=
      infer_judgment Γ HΓ _ _ _.

    Lemma sq_wfl_nil Σ : ∥ wf_localE Σ [] ∥.
    Proof using Type.
     repeat constructor.
    Qed.

    Equations check_context Γ : check_result (forall Σ (wfΣ : abstract_env_ext_rel X Σ), ∥ wf_localE Σ Γ ∥) :=
      check_context [] := ret _ ;
      check_context (decl :: Γ) :=
        HΓ <- check_context Γ ;;
        Hd <- check_decl Γ HΓ decl ;;
        ret _.
    Next Obligation.
      specialize_Σ wfΣ. sq.
      now apply All_local_env_snoc.
    Qed.
    Next Obligation.
      eapply absurd. intros.
      specialize_Σ wfΣ. sq.
      now apply All_local_env_tip in H as [_ H].
    Qed.
    Next Obligation.
      eapply absurd. intros.
      specialize_Σ wfΣ. sq.
      now apply All_local_env_tip in H as [H _].
    Qed.

    Lemma sq_wf_local_app {Γ Δ} : forall Σ (wfΣ : abstract_env_ext_rel X Σ),
      ∥ wf_localE Σ Γ ∥ -> ∥ wf_local_relE Σ Γ Δ ∥ -> ∥ wf_localE Σ (Γ ,,, Δ) ∥.
    Proof using Type.
      intros. MRSquash.sq. now apply All_local_env_app.
    Qed.

    Equations check_context_rel Γ (wfΓ : forall Σ (wfΣ : abstract_env_ext_rel X Σ), ∥ wf_localE Σ Γ ∥) (Δ : context) :
      check_result (forall Σ (wfΣ : abstract_env_ext_rel X Σ), ∥ wf_local_relE Σ Γ Δ ∥) :=

      check_context_rel Γ wfΓ [] := ret _ ;

      check_context_rel Γ wfΓ (decl :: Δ) :=
        wfΔ <- check_context_rel Γ wfΓ Δ ;;
        wfdecl <- check_decl (Γ ,,, Δ) (fun Σ wfΣ => sq_wf_local_app Σ wfΣ (wfΓ Σ wfΣ) (wfΔ Σ wfΣ)) decl ;;
        ret _.
    Next Obligation.
      sq. now constructor.
    Qed.
    Next Obligation.
      specialize_Σ wfΣ. sq.
      now apply All_local_rel_snoc.
    Qed.
    Next Obligation.
      eapply absurd. intros.
      specialize_Σ wfΣ. sq.
      now apply All_local_rel_tip in H as [_ H].
    Qed.
    Next Obligation.
      eapply absurd. intros.
      specialize_Σ wfΣ. sq.
      now apply All_local_rel_tip in H as [H _].
    Qed.

    Equations check_ws_cumul_pb_decl (le : conv_pb) Γ d d'
      (wtd : forall Σ (wfΣ : abstract_env_ext_rel X Σ), wt_decl Σ Γ d) (wtd' : forall Σ (wfΣ : abstract_env_ext_rel X Σ), wt_decl Σ Γ d')
      : check_result (forall Σ (wfΣ : abstract_env_ext_rel X Σ), ∥ ws_cumul_declsE le Σ Γ d d' ∥) :=
      check_ws_cumul_pb_decl le Γ
        {| decl_name := na; decl_body := Some b; decl_type := ty |}
        {| decl_name := na'; decl_body := Some b'; decl_type := ty' |}
        wtd wtd'
        with inspect (eqb_binder_annot na na') := {
          | exist false eqna := raise (Msg "Binder annotations do not match") ;
          | exist true eqna :=
            cumt <-? convert le Γ ty ty' _ _ ;;
            cumb <-? convert Conv Γ b b' _ _ ;;
            ret _ ;
        } ;
      check_ws_cumul_pb_decl le Γ
        {| decl_name := na; decl_body := None ; decl_type := ty |}
        {| decl_name := na'; decl_body := None ; decl_type := ty' |}
        wtd wtd'
        with inspect (eqb_binder_annot na na') := {
          | exist false eqna := raise (Msg "Binder annotations do not match") ;
          | exist true eqna :=
            cumt <-? convert le Γ ty ty' _ _ ;;
            ret _
        } ;
    check_ws_cumul_pb_decl le Γ _ _ _ _ :=
      raise (Msg "While checking cumulativity of contexts: declarations do not match").
    Solve All Obligations with
      program_simpl; try solve [pose (hΣ _ wfΣ); specialize_Σ wfΣ; sq; intuition].
    Next Obligation.
      pose (hΣ _ wfΣ). specialize_Σ wfΣ. sq.
      destruct le ; cbn in *.
      all: constructor ; pcuics.
      all: now apply eqb_binder_annot_spec.
    Qed.
    (* base's two failure obligations of [convert] (conversion completeness) are deleted: [convert]
       refuses (G7) *)
    Next Obligation.
      destruct (abstract_env_ext_exists X) as [[Σ wfΣ]]. specialize_Σ wfΣ.
      sq. inversion H ; subst.
      apply eqb_annot_spec in eqna0.
      now congruence.
    Qed.
    Next Obligation.
      destruct (abstract_env_ext_exists X) as [[Σ wfΣ]]. specialize_Σ wfΣ.
      sq. now inversion H.
    Qed.
    Next Obligation.
      destruct (abstract_env_ext_exists X) as [[Σ wfΣ]]. specialize_Σ wfΣ.
      sq. now inversion H.
    Qed.
    Next Obligation.
     specialize_Σ wfΣ. sq.
      destruct le ; cbn in *.
      all: constructor; pcuics.
      all: now apply eqb_binder_annot_spec.
    Qed.
    (* base's failure obligation of [convert] is deleted: [convert] refuses (G7) *)
    Next Obligation.
      destruct (abstract_env_ext_exists X) as [[Σ wfΣ]]. specialize_Σ wfΣ. sq.
      inversion H ; subst.
      apply eqb_annot_spec in eqna0.
      now congruence.
    Qed.

    Lemma context_cumulativity_welltyped {Σ'} (wfΣ' : wfE Σ') {le Γ Γ' t} :
      welltypedE Σ' Γ t ->
      ws_cumul_ctx_pbE le Σ' Γ' Γ ->
      wf_localE Σ' Γ' ->
      welltypedE Σ' Γ' t.
    Proof using Type.
      unpack_eta_facts; MRSquash.sq.
      intros [s Hs] cum wfΓ'; exists s; eapply closed_context_cumulativity; eauto.
    Qed.

    Lemma context_cumulativity_wt_decl {Σ'} (wfΣ' : wfE Σ') {le Γ Γ' d} :
      wt_decl Σ' Γ d ->
      ws_cumul_ctx_pbE le Σ' Γ' Γ ->
      wf_localE Σ' Γ' ->
      wt_decl Σ' Γ' d.
    Proof using Type.
      destruct d as [na [b|] ty]; simpl; intuition pcuics.
      all: eapply context_cumulativity_welltyped ; pcuics.
    Qed.

    Lemma cumul_decls_irrel_sec Pcmp Σ Γ Γ' d d' :
      cumul_decls Pcmp Σ Γ Γ d d' ->
      cumul_decls Pcmp Σ Γ Γ' d d'.
    Proof using Type.
      intros cum; depelim cum; intros; constructor; auto.
    Qed.

    Lemma conv_decls_irrel_sec Pcmp Σ Γ Γ' d d' :
      conv_decls Pcmp Σ Γ Γ d d' ->
      conv_decls Pcmp Σ Γ Γ' d d'.
    Proof using Type.
      intros cum; depelim cum; intros; constructor; auto.
    Qed.

    Lemma inv_wf_local Σ Γ d :
      wf_localE Σ (Γ ,, d) ->
      wf_localE Σ Γ * wt_decl Σ Γ d.
    Proof using Type.
      (* Equations' depelim: see the comment in [substitution_wf_local_rel]. *)
      intros wfd; Equations.Prop.DepElim.depelim wfd; split; simpl; pcuic.
      all: destruct l as (Hb & s & Ht & _); cbn in Hb, Ht.
      all: now eexists.
    Qed.

    Lemma cumul_ctx_rel_cons {Pcmp Σ Γ Δ Δ' d d'} (c : cumul_ctx_rel Pcmp Σ Γ Δ Δ')
      (p : cumul_decls Pcmp Σ (Γ,,, Δ) (Γ ,,, Δ') d d') :
      cumul_ctx_rel Pcmp Σ Γ (Δ ,, d) (Δ' ,, d').
    Proof using Type.
      destruct d as [na [b|] ty], d' as [na' [b'|] ty']; try constructor; auto.
    Qed.

    Lemma ws_cumul_ctx_pb_rel_cons {le Σ Γ Δ Δ' d d'} (c : ws_cumul_ctx_pbE_rel le Σ Γ Δ Δ')
      (p : ws_cumul_declsE le Σ (Γ,,, Δ) d d') :
      ws_cumul_ctx_pbE_rel le Σ Γ (Δ ,, d) (Δ' ,, d').
    Proof using Type.
      destruct c. split; auto.
      destruct d as [na [b|] ty], d' as [na' [b'|] ty']; try constructor; auto.
    Qed.

    Equations check_ws_cumul_ctx (le : conv_pb) Γ Δ Δ'
      (wfΔ : forall Σ (wfΣ : abstract_env_ext_rel X Σ), ∥ wf_localE Σ (Γ ,,, Δ) ∥) (wfΔ' : forall Σ (wfΣ : abstract_env_ext_rel X Σ), ∥ wf_localE Σ (Γ ,,, Δ') ∥) :
      check_result (forall Σ (wfΣ : abstract_env_ext_rel X Σ), ∥ ws_cumul_ctx_pbE_rel le Σ Γ Δ Δ' ∥) :=

      check_ws_cumul_ctx le Γ [] [] _ _ := ret _ ;

      check_ws_cumul_ctx le Γ (decl :: Δ) (decl' :: Δ') wfΔ wfΔ' :=
        check_ws_cumul_ctx le Γ Δ Δ' _ _ ;;
        check_ws_cumul_pb_decl le (Γ ,,, Δ) decl decl' _ _ ;;
        ret _ ;

      check_ws_cumul_ctx le Γ _ _ _ _ :=
        raise (Msg "While checking cumulativity of contexts: contexts do not have the same length").

      Next Obligation.
        intros; pose (hΣ _ wfΣ). specialize_Σ wfΣ. sq.
        split.
        * fvs.
        * constructor.
      Qed.
      (* Equations' depelim in the obligations below: see the comment in [substitution_wf_local_rel]. *)
      Next Obligation.
        destruct (abstract_env_ext_exists X) as [[Σ wfΣ]].
        specialize_Σ wfΣ. sq. now Equations.Prop.DepElim.depelim H.
      Qed.
      Next Obligation.
        destruct (abstract_env_ext_exists X) as [[Σ wfΣ]].
        specialize_Σ wfΣ. sq. now Equations.Prop.DepElim.depelim H.
      Qed.
      Next Obligation.
        specialize_Σ wfΣ. sq. now Equations.Prop.DepElim.depelim wfΔ.
      Qed.
      Next Obligation.
        specialize_Σ wfΣ. sq. now Equations.Prop.DepElim.depelim wfΔ'.
      Qed.
      Next Obligation.
        specialize_Σ wfΣ. sq.
        (Equations.Prop.DepElim.depelim wfΔ); simpl.
        all: destruct l as (Hb & s' & Ht & _); cbn in Hb, Ht.
        all: repeat (eexists; eauto).
      Qed.
      Next Obligation.
        pose (hΣ _ wfΣ). specialize_Σ wfΣ. sq.
        eapply inv_wf_local in wfΔ as [wfΔ wfd].
        eapply inv_wf_local in wfΔ' as [wfΔ' wfd'].
        eapply context_cumulativity_wt_decl.
        1: now auto.
        1,3:now pcuics.
        apply ws_cumul_ctx_pb_rel_app.
        eassumption.
      Qed.
      Next Obligation.
        pose (hΣ _ wfΣ). specialize_Σ wfΣ. sq.
        eapply inv_wf_local in wfΔ as [wfΔ wfd].
        eapply inv_wf_local in wfΔ' as [wfΔ' wfd'].
        now apply ws_cumul_ctx_pb_rel_cons.
      Qed.
      Next Obligation.
        apply absurd; intros. pose (hΣ _ wfΣ). specialize_Σ wfΣ. sq.
        eapply ws_cumul_ctx_pb_rel_app in H.
        now Equations.Prop.DepElim.depelim H.
      Qed.
      Next Obligation.
        apply absurd; intros. pose (hΣ _ wfΣ). specialize_Σ wfΣ. sq.
        eapply ws_cumul_ctx_pb_rel_app in H.
        (Equations.Prop.DepElim.depelim H).
        now apply ws_cumul_ctx_pb_rel_app.
      Qed.

    Equations check_alpha_ws_cumul_ctx Δ Δ'
      : check_result (∥ eq_context_upto_names Δ Δ' ∥) :=
      check_alpha_ws_cumul_ctx Δ Δ' with
        inspect (eqb_context_upto_names Δ Δ') :=  {
      | @exist true e := ret _ ;
      | @exist false e' := raise (Msg "While checking alpha-conversion of contexts: contexts differ")
      }.
    Next Obligation.
      move: e.
      elim: reflect_eq_context_upto_names => //.
    Qed.
    Next Obligation.
      sq.
      move: e'.
      elim: reflect_eq_context_upto_names => //.
    Qed.

    (* Equations infer_terms Γ (wfΓ : ∥ wf_localE Σ Γ ∥) ts
      : check_result (∥ All (welltypedE Σ Γ) ts ∥) :=
      match ts with
      | t :: ts =>
        checkt <- infer Γ wfΓ t ;;
        convts <- infer_terms Γ wfΓ ts ;;
        ret _
      | [] => ret (sq All_nil)
      end.
    Next Obligation.
      sq. constructor; auto. now exists checkt.
    Qed. *)

    Lemma assumption_context_subst_telescope s k Γ :
      assumption_context Γ -> assumption_context (subst_telescope s k Γ).
    Proof using Type.
      rewrite /subst_telescope /mapi. intros ass; generalize 0.
      induction ass; cbn; constructor; auto.
    Qed.

    Lemma assumption_context_rev Γ :
      assumption_context Γ -> assumption_context (List.rev Γ).
    Proof using Type.
      intros ass; induction ass; cbn; try constructor; auto.
      eapply assumption_context_app_inv => //. repeat constructor.
    Qed.


    Equations check_inst Γ (wfΓ : forall Σ (wfΣ : abstract_env_ext_rel X Σ), ∥ wf_localE Σ Γ ∥) Δ (wfΔ : forall Σ (wfΣ : abstract_env_ext_rel X Σ), ∥ wf_local_relE Σ Γ (List.rev Δ) ∥) (HΔ : assumption_context Δ) ts :
      check_result (forall Σ (wfΣ : abstract_env_ext_rel X Σ), ∥ ctx_instE Σ Γ ts Δ ∥) by struct ts :=
    check_inst Γ _ [] _ _ [] := ret _ ;
    check_inst Γ wfΓ
      ({|decl_name := na ; decl_body := Some ; decl_type := T|} :: Δ)
      _ _ _ :=
        False_rect _ _ ;
    check_inst Γ wfΓ
      ({|decl_name := na ; decl_body := None ; decl_type := T|} :: Δ)
      wfΔ HΔ (t :: ts) :=
        checkt <- bdcheck Γ _ t T _ ;;
        check_inst Γ wfΓ (subst_telescope [t] 0 Δ) _ _ ts ;;
        ret _ ;
    check_inst _ _ _ _ _ _ := raise (Msg "While checking a substitution: not of the right length").
    Next Obligation.
      sq. constructor.
    Qed.
    Next Obligation.
      destruct (abstract_env_ext_exists X) as [[Σ wfΣ]]; specialize_Σ wfΣ.
      now sq.
    Qed.
    (* Equations' depelim in the obligations below: see the comment in [substitution_wf_local_rel]. *)
    Next Obligation.
      sq.
      (Equations.Prop.DepElim.depelim HΔ).
    Qed.
    Next Obligation.
      destruct (abstract_env_ext_exists X) as [[Σ wfΣ]]; specialize_Σ wfΣ.
      sq; Equations.Prop.DepElim.depelim H.
    Qed.
    Next Obligation.
      specialize_Σ wfΣ; sq. eapply All_local_env_app_inv in wfΔ as [wt _].
      eapply isTypeRel_isType.
      now Equations.Prop.DepElim.depelim wt.
    Qed.
    Next Obligation.
      pose (hΣ _ wfΣ). specialize_Σ wfΣ. sq.
      rewrite -subst_context_rev_subst_telescope.
      eapply substitution_wf_local_rel ; tea.
      constructor.
      1: constructor.
      rewrite subst_empty.
      apply checking_typing ; auto.
      apply All_local_rel_app_inv in wfΔ as [wt _].
      eapply isTypeRel_isType.
      now Equations.Prop.DepElim.depelim wt.
    Qed.
    Next Obligation.
      sq. (Equations.Prop.DepElim.depelim HΔ). now apply assumption_context_subst_telescope.
    Qed.
    Next Obligation.
      pose (hΣ _ wfΣ). specialize_Σ wfΣ. sq.
      constructor ; tea.
      apply checking_typing ; auto.
      eapply All_local_env_app_l in wfΔ.
      eapply isTypeRel_isType.
      now inversion wfΔ ; subst.
    Qed.
    Next Obligation.
      apply absurd. intros; specialize_Σ wfΣ. sq.
      now Equations.Prop.DepElim.depelim H.
    Qed.
    Next Obligation.
      apply absurd. intros; pose (hΣ _ wfΣ); specialize_Σ wfΣ. sq.
      apply typing_checking.
      now Equations.Prop.DepElim.depelim H.
    Qed.

    Equations check_ws_cumul_pb_terms Γ ts ts' (wts : forall Σ (wfΣ : abstract_env_ext_rel X Σ), ∥ All (welltypedE Σ Γ) ts ∥) (wts' : forall Σ (wfΣ : abstract_env_ext_rel X Σ), ∥ All (welltypedE Σ Γ) ts' ∥) :
      check_result (forall Σ (wfΣ : abstract_env_ext_rel X Σ), ∥ ws_cumul_pbE_terms Σ Γ ts ts' ∥) :=
    check_ws_cumul_pb_terms Γ [] [] _ _ := ret _ ;
    check_ws_cumul_pb_terms Γ (t :: ts) (t' :: ts') wts wts' :=
      convt <-? convert Conv Γ t t' _ _ ;;
      convts <- check_ws_cumul_pb_terms Γ ts ts' _ _ ;;
      ret _ ;
    check_ws_cumul_pb_terms Γ _ _ _ _ := raise (Msg "While checking conversion of terms: lists do not have the same length").
    (* E: the [[] []] case is an obligation here ([ws_cumul_pbE_terms] is a Definition, base's
       [ws_cumul_pb_terms] a notation the obligation tactic solves). *)
    Next Obligation.
      intros. sq. unfold ws_cumul_pbE_terms. constructor.
    Qed.
    Next Obligation.
      destruct (abstract_env_ext_exists X) as [[Σ wfΣ]]; specialize_Σ wfΣ.
      sq; unfold ws_cumul_pbE_terms in *;
      match goal with h : All2 _ _ _ |- _ => now depelim h end.
    Qed.
    Next Obligation.
      destruct (abstract_env_ext_exists X) as [[Σ wfΣ]]; specialize_Σ wfΣ.
      sq; unfold ws_cumul_pbE_terms in *;
      match goal with h : All2 _ _ _ |- _ => now depelim h end.
    Qed.
    Next Obligation.
      specialize_Σ wfΣ; sq; now depelim wts.
    Qed.
    Next Obligation.
      specialize_Σ wfΣ; sq; now depelim wts'.
    Qed.
    Next Obligation.
      specialize_Σ wfΣ; sq; now depelim wts.
    Qed.
    Next Obligation.
      specialize_Σ wfΣ; sq; now depelim wts'.
    Qed.
    Next Obligation.
      specialize_Σ wfΣ; sq. unfold ws_cumul_pbE_terms in *. constructor; auto.
    Qed.
    Next Obligation.
      apply absurd. intros; specialize_Σ wfΣ; sq.
      unfold ws_cumul_pbE_terms in *. now depelim H.
    Qed.
    (* base's failure obligation of [convert] is deleted: [convert] refuses (G7) *)

  End InferAux.

  Equations lookup_ind_decl ind
    : check_result
        ({decl & {body & forall Σ (wfΣ : abstract_env_ext_rel X Σ), declared_inductive (fst Σ) ind decl body}}) :=
  lookup_ind_decl ind with
    inspect (abstract_env_lookup X ind.(inductive_mind)) := {
      | @exist (Some (InductiveDecl decl)) _
          with inspect (nth_error decl.(ind_bodies) ind.(inductive_ind)) := {
            | @exist (Some body) _ => ret (decl; (body; _)) ;
            | @exist None _ => raise (UndeclaredInductive ind)
          };
      | @exist _ _ := raise (UndeclaredInductive ind) ;
      }.
  Next Obligation.
    destruct (abstract_env_ext_exists X) as [[Σ wfΣ]]; specialize_Σ wfΣ.
    erewrite <- abstract_env_lookup_correct' in e0; eauto.
    depelim X2. destruct (hΣ _ wfΣ).
    unshelve eapply declared_minductive_to_gen in H; eauto.
    unfold declared_minductive_gen in H.
    erewrite <- e0 in H.
    congruence.
  Qed.
  Next Obligation.
    erewrite <- abstract_env_lookup_correct' in e; eauto.
    eapply declared_inductive_from_gen.
    now split.
  Qed.
  Next Obligation.
    destruct (abstract_env_ext_exists X) as [[Σ wfΣ]]; specialize_Σ wfΣ.
    erewrite <- abstract_env_lookup_correct' in e1; eauto.
    depelim X2.  destruct (hΣ _ wfΣ).
    unshelve eapply declared_minductive_to_gen in H; eauto.
    unfold declared_minductive_gen in H. erewrite <- e1 in H.
    congruence.
  Qed.
  Next Obligation.
    destruct (abstract_env_ext_exists X) as [[Σ wfΣ]]; specialize_Σ wfΣ.
    erewrite <- abstract_env_lookup_correct' in e0; eauto.
    depelim X2. destruct (hΣ _ wfΣ).
    unshelve eapply declared_minductive_to_gen in H; eauto.
    unfold declared_minductive_gen in H. erewrite <- e0 in H.
    congruence.
  Qed.

  Definition abstract_env_level_mem_forallb {Σ} (wfΣ : abstract_env_ext_rel X Σ) u :
    forallb (level_mem Σ) u = forallb (abstract_env_level_mem X) u.
  Proof using Type.
    induction u; eauto; cbn.
    set (b := LevelSet.Raw.mem _ _). set (b' := abstract_env_level_mem _ _).
    assert (Hbb' : b = b').
    { unfold b'. apply eq_true_iff_eq. split; intro.
      eapply (abstract_env_level_mem_correct X wfΣ a); apply (LevelSet.Raw.mem_spec _ a); eauto.
      apply (LevelSet.Raw.mem_spec _ a); eapply (abstract_env_level_mem_correct X wfΣ a); eauto.
    }
    now destruct Hbb'.
  Qed.

  Equations check_consistent_instance  uctx (wfg : forall Σ (wfΣ : abstract_env_ext_rel X Σ), ∥ global_uctx_invariants (global_ext_uctx (Σ.1, uctx)) ∥)
    u
    : check_result (forall Σ (wfΣ : abstract_env_ext_rel X Σ), consistent_instance_ext Σ uctx u) :=
  check_consistent_instance (Monomorphic_ctx) wfg u
    with (Nat.eq_dec #|u| 0) := {
      | left _ := ret _ ;
      | right _ := (raise (Msg "monomorphic instance should be of length 0"))
    };
  check_consistent_instance (Polymorphic_ctx (inst, cstrs)) wfg u
    with inspect (AUContext.repr (inst, cstrs)) := {
    | exist inst' _ with (Nat.eq_dec #|u| #|inst'.1|) := {
      | right e1 := raise (Msg "instance does not have the right length") ;
      | left e1 with inspect (forallb (abstract_env_level_mem X) u) := {
        | exist false e2 := raise (Msg "undeclared level in instance") ;
        | exist true e2 with inspect (abstract_env_check_constraints X (subst_instance_cstrs u cstrs)) := {
          | exist false e3 := raise (Msg "ctrs not satisfiable") ;
          | exist true e3 := ret _
    }}}}.
  Next Obligation.
    destruct (abstract_env_ext_exists X) as [[Σ wfΣ]]; specialize_Σ wfΣ; eauto.
  Qed.
  Next Obligation.
    pose proof (heΣ _ wfΣ) as [[_wfΣ s]]. specialize_Σ wfΣ.
    assert (forallb (fun l : LevelSet.elt => LevelSet.mem l (global_ext_levels Σ)) u).
    { symmetry in e2. rewrite abstract_env_level_mem_forallb; eauto. }
    repeat split; eauto.
    - sq. unshelve eapply (abstract_env_check_constraints_correct X); eauto.
      now apply nor_check_univs. pose proof (abstract_env_ext_wf _ wfΣ) as [HΣ].
      eapply (subst_global_uctx_invariants (u := u)) in wfg; eauto. apply wfg.
      solve_all.
  Qed.
  Next Obligation.
    destruct (abstract_env_ext_exists X) as [[Σ wfΣ]]; specialize_Σ wfΣ;
      pose proof (heΣ _ wfΣ) as [heΣ].
    destruct wfg as [wfg].
    suff: (@abstract_env_check_constraints cf _ _ X_type.π2.π2.π1 X (subst_instance_cstrs u cstrs)).
    - rewrite <- e3. congruence.
    - intros. erewrite <- abstract_env_check_constraints_correct; eauto.
      now clear -H.
      now apply nor_check_univs.
      pose proof (abstract_env_ext_wf _ wfΣ) as [HΣ].
      eapply (subst_global_uctx_invariants (u := u)) in wfg; eauto. apply wfg.
      assert (forallb (fun l : LevelSet.elt => LevelSet.mem l (global_ext_levels Σ)) u).
      { rewrite abstract_env_level_mem_forallb; eauto. }
      solve_all.
  Qed.
  Next Obligation.
    destruct (abstract_env_ext_exists X) as [[Σ wfΣ]]; specialize_Σ wfΣ;
    pose proof (heΣ _ wfΣ) as [heΣ]. sq.
    clear -e2 H heΣ wfΣ.
    erewrite <- abstract_env_level_mem_forallb in e2; eauto.
    now rewrite <- e2 in H.
  Qed.
  Next Obligation.
    now destruct (abstract_env_ext_exists X) as [[Σ wfΣ]]; specialize_Σ wfΣ.
  Qed.

  Equations check_is_allowed_elimination
    (u : sort) (wfu : forall Σ (wfΣ : abstract_env_ext_rel X Σ), wf_sort Σ u)
    (al : allowed_eliminations) :
    check_result (forall Σ (wfΣ : abstract_env_ext_rel X Σ), is_allowed_elimination Σ al u) :=

  check_is_allowed_elimination u wfu IntoSProp
    with inspect (Sort.is_sprop u) := {
      | @exist true e := ret _ ;
      | @exist false _ := raise (Msg "Cannot eliminate over this sort")
    } ;
  check_is_allowed_elimination u wfu IntoPropSProp
    with inspect (Sort.is_propositional u) := {
      | @exist true _ := ret _ ;
      | @exist false _ := raise (Msg "Cannot eliminate over this sort")
    };
  check_is_allowed_elimination u wfu IntoSetPropSProp
    with inspect (Sort.is_propositional u || abstract_env_compare_sort X Conv u Sort.type0) := {
      | @exist true _ := ret _ ;
      | @exist false _ := raise (Msg "Cannot eliminate over this sort")
    } ;
  check_is_allowed_elimination u wfu IntoAny := ret _.
  Next Obligation.
    destruct (abstract_env_ext_exists X) as [[Σ wfΣ]]; specialize_Σ wfΣ.
    now rewrite H in e0.
  Qed.
  Next Obligation.
    destruct (abstract_env_ext_exists X) as [[Σ wfΣ]]; specialize_Σ wfΣ.
    now rewrite H in e0.
  Qed.
  Next Obligation.
    symmetry in e; toProp e; destruct e as [-> | e]; [auto|right].
    specialize_Σ wfΣ; pose proof (heΣ _ wfΣ) as [heΣ].
    eapply abstract_env_compare_sort_correct with (conv_pb := Conv) in e; eauto using wf_sort_type0.
  Qed.
  Next Obligation.
    destruct (abstract_env_ext_exists X) as [[Σ wfΣ]]; specialize_Σ wfΣ;
    pose proof (heΣ _ wfΣ) as [heΣ]. sq.
    move: (heΣ) => /wf_ext_consistent [v Hv].
    symmetry in e0; toProp e0; destruct e0 as [e1 e0].
    destruct H as [H|H]; [rewrite H in e1; discriminate e1 | clear e1].
    apply diff_false_true. rewrite -e0.
    eapply abstract_env_compare_sort_correct with (conv_pb := Conv); eauto using wf_sort_type0.
  Qed.

  Notation wt_brs Γ ci mdecl idecl p ptm ctors brs n :=
    (forall Σ (wfΣ : abstract_env_ext_rel X Σ), ∥ All2i (fun i cdecl br =>
      let brctxty := case_branch_type ci.(ci_ind) mdecl idecl p br ptm i cdecl in
      eq_context_upto_names br.(bcontext) (cstr_branch_context ci mdecl cdecl) ×
      Σ ;;; Γ ,,, brctxty.1 |-E br.(bbody) ◃ brctxty.2)
      n ctors brs ∥).

  Section check_brs.
    Context (infer : forall (Γ : context) (HΓ : forall Σ (wfΣ : abstract_env_ext_rel X Σ), ∥ wf_localE Σ Γ ∥) (t : term), check_result ({ A : term & forall Σ (wfΣ : abstract_env_ext_rel X Σ), ∥ Σ ;;; Γ |-E t ▹ A ∥ }))
     (Γ : context) (wfΓ : forall Σ (wfΣ : abstract_env_ext_rel X Σ), ∥ wf_localE Σ Γ ∥) (ps : sort)
     (ci : case_info) (mdecl : mutual_inductive_body)
     (idecl : one_inductive_body) (p : predicate term) (args : list term).

    Context (isdecl : forall Σ (wfΣ : abstract_env_ext_rel X Σ), declared_inductive Σ ci mdecl idecl).
    Context (hty : forall Σ (wfΣ : abstract_env_ext_rel X Σ), ∥ isTypeE Σ Γ (mkApps (tInd ci (puinst p)) (pparams p ++ args)) ∥).
    Context (wfp : wf_predicate mdecl idecl p).
    Context (predctx := case_predicate_context ci mdecl idecl p).
    Context (wfpret : forall Σ (wfΣ : abstract_env_ext_rel X Σ), ∥ Σ;;; Γ,,, predctx |-E preturn p ▹□ ps ∥).
    Context (ptm := it_mkLambda_or_LetIn predctx (preturn p)).
    Context (hpctx : ∥ eq_context_upto_names (pcontext p)
          (ind_predicate_context ci mdecl idecl) ∥).

    Lemma branch_helper n cdecl ctors br
      (isdecl' : forall Σ (wfΣ : abstract_env_ext_rel X Σ), ∥ Alli (fun i cdecl => declared_constructor Σ (ci, i) mdecl idecl cdecl) n (cdecl :: ctors) ∥) :
      ∥ eq_context_upto_names (bcontext br) (cstr_branch_context ci mdecl cdecl) ∥ ->
      forall Σ (wfΣ : abstract_env_ext_rel X Σ), ∥ wf_branch cdecl br ×
      let brctxty := case_branch_type ci.(ci_ind) mdecl idecl p br ptm n cdecl in
      wf_localE Σ (Γ,,, brctxty.1) × Σ;;; Γ,,, brctxty.1 |-E brctxty.2 ◃ tSort ps ∥.
    Proof using hpctx hty isdecl wfp wfpret wfΓ.
      intros. pose proof (heΣ _ wfΣ) as [heΣ].
      have wfbr : wf_branch cdecl br.
      { sq.  specialize_Σ wfΣ. do 2 red.
        unfold cstr_branch_context, expand_lets_ctx, expand_lets_k_ctx in H.
        move/eq_context_upto_names_binder_annot: H.
        now do 3 move/eq_annots_fold. }
      assert (wfpret' : ∥Σ ;;; Γ ,,, predctx |-E preturn p : tSort ps∥).
        { specialize_Σ wfΣ. sq. eapply infering_sort_typing ; eauto.
          now eapply wf_case_predicate_context. }
      specialize_Σ wfΣ. sq. specialize_Σ wfΣ.
      depelim isdecl'.
      destruct (wf_case_branch_type ps args isdecl hty wfp wfpret' hpctx _ _ _ d wfbr).
      intuition auto.
      now apply typing_checking.
    Qed.

    Obligation Tactic := intros.

    Equations check_branches (n : nat) (ctors : list constructor_body)
      (brs : list (branch term))
      (isdecl : forall Σ (wfΣ : abstract_env_ext_rel X Σ), ∥ Alli (fun i cdecl => declared_constructor Σ (ci, i) mdecl idecl cdecl) n ctors ∥)
      : check_result (wt_brs Γ ci mdecl idecl p ptm ctors brs n) by struct brs :=

      check_branches n [] [] i := ret _ ;

      check_branches n (cdecl :: cdecls) (br :: brs) i :=
        let brctxty := case_branch_type ci.(ci_ind) mdecl idecl p br ptm n cdecl in
        check_eq_bcontext <-
          check_alpha_ws_cumul_ctx br.(bcontext) (cstr_branch_context ci mdecl cdecl) ;;
        bdcheck infer (Γ ,,, brctxty.1) _ br.(bbody) brctxty.2 _ ;;
        check_branches (S n) cdecls brs _ ;;
        ret _ ;

      check_branches n _ _ _ := raise (Msg "wrong number of branches").
    Next Obligation.
      sq.
      now constructor.
    Qed.
    Next Obligation.
      destruct (abstract_env_ext_exists X) as [[Σ wfΣ]]; specialize_Σ wfΣ;
      sq.
      inversion H.
    Qed.
    Next Obligation.
      destruct (abstract_env_ext_exists X) as [[Σ wfΣ]]; specialize_Σ wfΣ;
      sq.
      inversion H.
    Qed.
    Next Obligation.
      eapply branch_helper in i; tea.
      specialize_Σ wfΣ; sq.
      now destruct i as [? []].
    Qed.
    Next Obligation.
      eapply branch_helper in i; tea.
      pose proof (heΣ _ wfΣ) as [heΣ]. specialize_Σ wfΣ; sq.
      destruct i as [? []].
      eapply has_sort_isType.
      apply checking_typing ; eauto.
      eapply isType_Sort ; eauto.
      apply infering_sort_typing, validity, isType_Sort_inv in wfpret ; eauto.
      now eapply wf_case_predicate_context.
    Qed.
    Next Obligation.
      specialize_Σ wfΣ; sq. now depelim i.
    Qed.
    Next Obligation.
      eapply branch_helper in i; tea.
      specialize_Σ wfΣ; sq. constructor ; tea.
      split.
      * assumption.
      * now destruct i as [? []].
    Qed.
    Next Obligation.
      apply absurd. intros; specialize_Σ wfΣ; sq.
      now depelim H.
    Qed.
    Next Obligation.
      apply absurd. intros; specialize_Σ wfΣ; sq.
      now depelim H.
    Qed.
    Next Obligation.
      apply absurd; intros.
      destruct (abstract_env_ext_exists X) as [[Σ wfΣ]]; specialize_Σ wfΣ;
      sq.
      depelim H.
      apply p0.
    Qed.
    End check_brs.

  Lemma eq_context_gen_wf_predicate p ci mdecl idecl :
    #|pparams p| = ind_npars mdecl ->
    eq_context_upto_names (pcontext p) (ind_predicate_context ci mdecl idecl) ->
    wf_predicate mdecl idecl p.
  Proof using Type.
    intros eqp e.
    do 2 red. split => //.
    eapply eq_context_upto_names_binder_annot in e.
    rewrite /ind_predicate_context in e.
    rewrite /idecl_binder.
    (* Equations' depelim: see the comment in [substitution_wf_local_rel]. *)
    destruct (forget_types (pcontext p)); Equations.Prop.DepElim.depelim e; cbn in *.
    constructor. now cbn.
    now do 2 eapply (proj1 (eq_annots_fold _ _ _)) in e.
  Qed.

  Lemma eq_context_gen_wf_branch ci mdecl cdecl br :
    eq_context_upto_names (bcontext br) (cstr_branch_context ci mdecl cdecl) ->
    wf_branch cdecl br.
  Proof using Type.
    intros e.
    do 2 red.
    eapply eq_context_upto_names_binder_annot in e.
    rewrite /cstr_branch_context in e.
    now do 3 eapply (proj1 (eq_annots_fold _ _ _)) in e.
  Qed.

  Section check_mfix.
  Context (infer : forall (Γ : context) (HΓ : forall Σ (wfΣ : abstract_env_ext_rel X Σ), ∥ wf_localE Σ Γ ∥) (t : term), check_result ({ A : term & forall Σ (wfΣ : abstract_env_ext_rel X Σ),  ∥ Σ ;;; Γ |-E t ▹ A ∥ }))
     (Γ : context) (wfΓ : forall Σ (wfΣ : abstract_env_ext_rel X Σ), ∥ wf_localE Σ Γ ∥).

  Equations check_mfix_types (mfix : mfixpoint term)
  : check_result (forall Σ (wfΣ : abstract_env_ext_rel X Σ), ∥ All (on_def_type (lift_typing1 (typingE Σ)) Γ) mfix ∥) :=
    check_mfix_types [] := Checked_c (fun Σ wfΣ => sq All_nil) ;
    (* (* probably not tail recursive but needed so that next line terminates *)
      check_mfix_types mfix ;;
      infer_type infer Γ wfΓ (dtype def) ;;
      ret _. *)
    check_mfix_types (def :: mfix) :=
      s <- infer_isTypeRel infer Γ wfΓ (dtype def) (dname def).(binder_relevance);;
      check_mfix_types mfix ;;
      ret _.
  Next Obligation.
    pose proof (heΣ _ wfΣ) as [heΣ]. specialize_Σ wfΣ; sq.
    constructor ; tea.
  Qed.
  Next Obligation.
    apply absurd. intros; specialize_Σ wfΣ; sq.
    now depelim H.
  Qed.
  Next Obligation.
    destruct (abstract_env_ext_exists X) as [[Σ wfΣ]];
    pose proof (heΣ _ wfΣ) as [heΣ]; specialize_Σ wfΣ. sq.
    depelim H.
    apply absurd.
    intros. unshelve erewrite (abstract_env_ext_irr _ _ wfΣ); eauto.
  Qed.

  Equations check_mfix_bodies
    (mfix : mfixpoint term)
    (wf_types : forall Σ (wfΣ : abstract_env_ext_rel X Σ), ∥ All (on_def_type (lift_typing1 (typingE Σ)) Γ) mfix ∥)
    (Δ : context)
    (wfΔ : forall Σ (wfΣ : abstract_env_ext_rel X Σ), ∥ wf_localE Σ (Γ,,,Δ) ∥)
    : check_result (forall Σ (wfΣ : abstract_env_ext_rel X Σ), ∥ All (on_def_body (lift_typing1 (typingE Σ)) Δ Γ) mfix ∥) :=

    check_mfix_bodies [] _ _ _ := Checked_c (fun _ _ => sq All_nil) ;

    check_mfix_bodies (def :: mfix) wf_types Δ wfΔ :=
      bdcheck infer (Γ ,,, Δ) _ (dbody def) (lift0 #|Δ| (dtype def)) _ ;;
      check_mfix_bodies mfix _ Δ wfΔ ;;
      ret _.

  Next Obligation.
    pose proof (heΣ _ wfΣ) as [heΣ]. specialize_Σ wfΣ; sq.
    apply isType_lift ; eauto.
    - len.
    - rewrite skipn_all_app.
      eapply isTypeRel_isType.
      (* Equations' depelim: see the comment in [substitution_wf_local_rel]. *)
      now Equations.Prop.DepElim.depelim wf_types.
  Qed.
  Next Obligation.
    pose proof (heΣ _ wfΣ) as [heΣ]. specialize_Σ wfΣ; sq.
    now depelim wf_types.
  Qed.
  Next Obligation.
    pose proof (heΣ _ wfΣ) as [heΣ]. specialize_Σ wfΣ; sq.
    constructor ; tea.
    depelim wf_types.
    assert (o' : isTypeRelE Σ (Γ,,, Δ) (lift0 #|Δ| (dtype def)) (dname def).(binder_relevance)).
    - eapply isTypeRel_lift; eauto.
      1: now len.
      rewrite skipn_all_app.
      assumption.
    - apply isTypeRel_isType in o' as o''.
      apply snd in o'.
      split; cbn; tas.
      eapply checking_typing; eauto.
  Qed.
  Next Obligation.
    apply absurd. intros. pose proof (heΣ _ wfΣ) as [heΣ]. specialize_Σ wfΣ; sq.
    now depelim H.
  Qed.
  Next Obligation.
    apply absurd. intros. pose proof (heΣ _ wfΣ) as [heΣ]. specialize_Σ wfΣ; sq.
    depelim H.
    apply lift_typing_lift_sorting in o; eauto.
    apply fst in o. cbn in o.
    apply o.
  Qed.

  End check_mfix.

  Local Notation check_eq_true b e :=
    (if b as b' return (check_result (is_true b')) then ret eq_refl else raise e).

  (** ** Well-formedness of (co)fixpoint blocks *)

  Section wf_mfix_checks.

  (* These checks are complete procedures: a negative answer proves that no
     derivation exists. They stay in [typing_result_comp], with the monad
     notations of that type, and [infer] lifts them with [check_of_comp]. An empty
     fuel ([NotEnoughFuel_comp]) is passed on, without a proof. *)
  Local Notation ret := Checked_comp (only parsing).
  Local Notation raise := (fun e => TypeError_comp e _) (only parsing).

  Local Notation "x <- c1 ;; c2" := (
    match c1 with
      | TypeError_comp e absurd => raise e
      | NotEnoughFuel_comp s => NotEnoughFuel_comp s
      | Checked_comp x => c2
    end)
    (at level 100, c1 at next level, right associativity).

  Local Notation "e1 ;; e2" := (_ <- e1 ;; e2)
    (at level 100, right associativity).

  Local Notation check_eq_true b e :=
    (if b as b' return (typing_result_comp (is_true b')) then ret eq_refl else raise e).

  Local Obligation Tactic := simpl in *;
    Tactics.program_simplify;
    CoreTactics.equations_simpl;
    try Tactics.program_solve_wf.

  Definition abstract_check_recursivity_kind kind a Σ (wfΣ: abstract_env_ext_rel X Σ):
    check_recursivity_kind (abstract_env_lookup X) a kind
    = check_recursivity_kind (lookup_env Σ) a kind.
  Proof using Type.
    unfold check_recursivity_kind.
    erewrite <- abstract_env_lookup_correct'; eauto.
  Qed.

  Local Notation redp_subterm_relE := (redp_subterm_rel (cf := cf) (wt := welltypedE) X_type X).

  (** *** The codomain walk *)

  (** One step of the walk: [C] itself when it is syntactically a product or an
      applied inductive type, its weak-head normal form otherwise; [None] when the fuel of
      the reduction machine ran out. *)
  Definition codomain_whnf (Δ : context) (C : term)
    (hC : forall Σ (wfΣ : abstract_env_ext_rel X Σ), welltypedE Σ Δ C) : option term :=
    if isProd C || isInd (decompose_app C).1 then Some C else hnf Δ C hC.

  Lemma codomain_whnf_red {Δ C hC} Σ (wfΣ : abstract_env_ext_rel X Σ) T :
    codomain_whnf Δ C hC = Some T ->
    ∥ Σ ;;; Δ ⊢ C ⇝ T ∥.
  Proof.
    rewrite /codomain_whnf.
    destruct (isProd C || isInd (decompose_app C).1).
    - intros e; injection e as <-.
      destruct (hC _ wfΣ) as [T hT].
      pose proof (hΣ _ wfΣ) as [wfΣ'].
      sq. now eapply wt_closed_red_refl.
    - intros e. exact (hnf_sound Σ wfΣ T e).
  Qed.

  (** If [C] reduces to a telescope over an applied inductive type, the step of the
      walk is a product or an applied inductive type. *)
  Lemma codomain_whnf_shape {Δ C hC i T} :
    codomain_whnf Δ C hC = Some T ->
    (forall Σ (wfΣ : abstract_env_ext_rel X Σ),
      ∥ ∑ u l ctx, Σ ;;; Δ ⊢ C ⇝ it_mkProd_or_LetIn ctx (mkApps (tInd i u) l) ∥) ->
    isProd T || isInd (decompose_app T).1.
  Proof.
    open_eta_facts.
    intros eT hi. revert eT. rewrite /codomain_whnf.
    destruct (isProd C || isInd (decompose_app C).1) eqn:hsyn.
    { intros e; injection e as <-. exact hsyn. }
    intros eT.
    destruct (abstract_env_ext_exists X) as [[Σ wfΣ]].
    pose proof (hΣ _ wfΣ) as [wfΣ'].
    destruct (hi _ wfΣ) as [[u [l [ctx hred]]]].
    destruct (PCUICSafeReduceEta.hnf_sound (wt := welltypedE) (wfP := wf_extE) (X_type := X_type) (X := X)
                (h := hC) Σ wfΣ T eT) as [hr].
    destruct (PCUICSafeReduceEta.hnf_complete (wt := welltypedE) (wfP := wf_extE) (X_type := X_type) (X := X)
                (h := hC) Σ wfΣ T eT) as [wh].
    destruct (closed_red_confluence hr hred) as [v [rv1 rv2]].
    destruct (red_it_mkProd_or_LetIn_mkApps_Ind rv2) as [ctx' [l' ->]].
    exact (whnf_red_codomain_ind wh rv1).
  Qed.

  (** The step is an applied inductive type: the walk stops. *)
  Lemma codomain_ind_ret {Δ C hC T i u l} :
    Some T = codomain_whnf Δ C hC -> (tInd i u, l) = decompose_app T ->
    forall Σ (wfΣ : abstract_env_ext_rel X Σ),
      ∥ ∑ u' l' ctx, Σ ;;; Δ ⊢ C ⇝ it_mkProd_or_LetIn ctx (mkApps (tInd i u') l') ∥.
  Proof.
    intros eqT eqd Σ wfΣ.
    destruct (codomain_whnf_red (hC := hC) Σ wfΣ T (eq_sym eqT)) as [r].
    assert (e : mkApps (tInd i u) l = T).
    { etransitivity. 2: symmetry; eapply mkApps_decompose_app. now rewrite -eqd. }
    sq; exists u, l, []. rewrite e. exact r.
  Qed.

  (** The step is a product: the walk goes under it. *)
  Lemma codomain_welltyped_step {Δ C hC na A B} :
    Some (tProd na A B) = codomain_whnf Δ C hC ->
    forall Σ (wfΣ : abstract_env_ext_rel X Σ), welltypedE Σ (Δ ,, vass na A) B.
  Proof.
    open_eta_facts.
    intros eqT Σ wfΣ.
    pose proof (hΣ _ wfΣ) as [wfΣ'].
    destruct (hC _ wfΣ) as [T hT].
    destruct (codomain_whnf_red (hC := hC) Σ wfΣ _ (eq_sym eqT)) as [r].
    eapply (welltyped_prod_codomain (wfΣ := wfΣ')).
    eexists; eapply subject_reduction; [exact wfΣ'|exact hT|exact (clrel_rel r)].
  Qed.

  (** The measure of the walk decreases from [C] to the codomain of its product step. *)
  Lemma codomain_step_lt {Δ C hC na A B} hB :
    Some (tProd na A B) = codomain_whnf Δ C hC ->
    clos_trans _ redp_subterm_relE
      ((Δ ,, vass na A ; B ; hB) : ∑ (Γ' : context) (t : term),
          forall Σ (wfΣ : abstract_env_ext_rel X Σ), welltypedE Σ Γ' t)
      (Δ ; C ; hC).
  Proof.
    open_eta_facts.
    intros eqT.
    assert (hprod : forall Σ (wfΣ : abstract_env_ext_rel X Σ), welltypedE Σ Δ (tProd na A B)).
    { intros Σ wfΣ. pose proof (hΣ _ wfΣ) as [wfΣ'].
      destruct (hC _ wfΣ) as [T hT].
      destruct (codomain_whnf_red (hC := hC) Σ wfΣ _ (eq_sym eqT)) as [hpr].
      eexists; eapply subject_reduction; [exact wfΣ'|exact hT|exact (clrel_rel hpr)]. }
    destruct (eqb_spec C (tProd na A B)) as [eqC|neqC].
    - subst C. apply t_step; intros Σ wfΣ; cbn; sq; right.
      unshelve eexists; [repeat constructor|reflexivity].
    - eapply t_trans with (y := (Δ ; tProd na A B ; hprod)).
      + apply t_step; intros Σ wfΣ; cbn; sq; right.
        unshelve eexists; [repeat constructor|reflexivity].
      + apply t_step; intros Σ wfΣ; cbn.
        destruct (codomain_whnf_red (hC := hC) Σ wfΣ _ (eq_sym eqT)) as [hpr].
        assert (hco : cored Σ Δ (tProd na A B) C)
          by (eapply red_neq_cored; [exact (clrel_rel hpr)|exact neqC]).
        apply cored_redp in hco as [hco].
        sq; left; split; [exact hco|reflexivity].
  Qed.

  Lemma codomain_ind_prod {Δ C hC na A B i} :
    Some (tProd na A B) = codomain_whnf Δ C hC ->
    (forall Σ (wfΣ : abstract_env_ext_rel X Σ),
      ∥ ∑ u l ctx, Σ ;;; (Δ ,, vass na A) ⊢ B ⇝ it_mkProd_or_LetIn ctx (mkApps (tInd i u) l) ∥) ->
    forall Σ (wfΣ : abstract_env_ext_rel X Σ),
      ∥ ∑ u l ctx, Σ ;;; Δ ⊢ C ⇝ it_mkProd_or_LetIn ctx (mkApps (tInd i u) l) ∥.
  Proof.
    intros eqT hB Σ wfΣ.
    pose proof (hΣ _ wfΣ) as [wfΣ'].
    destruct (hB _ wfΣ) as [[u [l [ctx hred]]]].
    destruct (codomain_whnf_red (hC := hC) Σ wfΣ _ (eq_sym eqT)) as [hpr].
    sq; exists u, l, (ctx ++ [vass na A]).
    eapply into_closed_red; [|exact (clrel_ctx hpr)|exact (clrel_src hpr)].
    transitivity (tProd na A B); [exact (clrel_rel hpr)|].
    rewrite it_mkProd_or_LetIn_app /=.
    now eapply PCUICReduction.red_prod_r, (clrel_rel hred).
  Qed.

  Lemma codomain_ind_prod_absurd {Δ C hC na A B} :
    Some (tProd na A B) = codomain_whnf Δ C hC ->
    ((∑ i, forall Σ (wfΣ : abstract_env_ext_rel X Σ),
      ∥ ∑ u l ctx, Σ ;;; (Δ ,, vass na A) ⊢ B ⇝ it_mkProd_or_LetIn ctx (mkApps (tInd i u) l) ∥) ->
      False) ->
    (∑ i, forall Σ (wfΣ : abstract_env_ext_rel X Σ),
      ∥ ∑ u l ctx, Σ ;;; Δ ⊢ C ⇝ it_mkProd_or_LetIn ctx (mkApps (tInd i u) l) ∥) -> False.
  Proof.
    open_eta_facts.
    intros eqT absurd [i hi].
    destruct (abstract_env_ext_exists X) as [[Σ wfΣ]].
    pose proof (hΣ _ wfΣ) as [wfΣ'].
    destruct (codomain_whnf_red (hC := hC) Σ wfΣ _ (eq_sym eqT)) as [hpr].
    destruct (hi _ wfΣ) as [[u [l [ctx hred]]]].
    destruct (closed_red_confluence hred hpr) as [v [rv1 rv2]].
    destruct (red_it_mkProd_or_LetIn_mkApps_Ind rv1) as [ctx3 [l3 ->]].
    destruct (invert_red_prod rv2) as [A' [B' [eqv rA rB]]].
    destruct (tProd_eq_it_mkProd_Ind (eq_sym eqv)) as [ctx4 [_ eqB]].
    apply absurd; exists i; intros Σ0 wfΣ0.
    rewrite (abstract_env_ext_irr _ wfΣ0 wfΣ).
    sq; exists u, l3, ctx4; rewrite -eqB; exact rB.
  Qed.

  (** The step is neither a product nor an applied inductive type: no reduct of [C]
      is a telescope over an applied inductive type. *)
  Lemma codomain_ind_refute {Δ C hC T hd l} :
    Some T = codomain_whnf Δ C hC -> ~ isProd T -> (hd, l) = decompose_app T ->
    negb (isInd hd) ->
    (∑ i, forall Σ (wfΣ : abstract_env_ext_rel X Σ),
      ∥ ∑ u l ctx, Σ ;;; Δ ⊢ C ⇝ it_mkProd_or_LetIn ctx (mkApps (tInd i u) l) ∥) -> False.
  Proof.
    intros eqT nprod eqd nind [i hi].
    have shape := codomain_whnf_shape (hC := hC) (eq_sym eqT) hi.
    rewrite -eqd /= in shape.
    move/orP: shape => [hp|hind].
    - exact (nprod hp).
    - rewrite hind in nind. exact (diff_false_true nind).
  Qed.

  (** The result of the walk from [C] in [Δ]: the inductive block [C] reduces to a telescope over. *)
  Local Notation codomain_ind_result Δ C :=
    (∑ i, forall Σ (wfΣ : abstract_env_ext_rel X Σ),
        ∥ ∑ u l ctx, Σ ;;; Δ ⊢ C ⇝ it_mkProd_or_LetIn ctx (mkApps (tInd i u) l) ∥) (only parsing).

  (** One step of the walk; [rec] walks on under the product step. *)
  #[derive(equations=no, eliminator=no)]
  Equations codomain_step (Δ : context) (C : term)
    (hC : forall Σ (wfΣ : abstract_env_ext_rel X Σ), welltypedE Σ Δ C)
    (rec : forall Δ' C' (hC' : forall Σ (wfΣ : abstract_env_ext_rel X Σ), welltypedE Σ Δ' C'),
        typing_result_comp (codomain_ind_result Δ' C'))
    : typing_result_comp (codomain_ind_result Δ C) :=
    codomain_step Δ C hC rec with inspect (codomain_whnf Δ C hC) := {
      | exist None _ := NotEnoughFuel_comp "check_codomain_ind" ;
      | exist (Some T) eqT with view_prodc T := {
        | view_prod_prod na A B :=
          match rec (Δ ,, vass na A) B (codomain_welltyped_step eqT) with
          | TypeError_comp e absurd => TypeError_comp e (codomain_ind_prod_absurd eqT absurd)
          | NotEnoughFuel_comp s => NotEnoughFuel_comp s
          | Checked_comp r => ret (r.π1 ; codomain_ind_prod eqT r.π2)
          end ;
        | view_prod_other T nprod with inspect (decompose_app T) := {
          | exist (hd, l) eqd with view_indc hd := {
            | view_ind_tInd i u := ret (i ; codomain_ind_ret eqT eqd) ;
            | view_ind_other hd nind :=
              TypeError_comp
                (Msg "Ill-formed cofixpoint: not producing values in a mutually coinductive family")
                (codomain_ind_refute eqT nprod eqd nind) } } } }.

  (** Rocq's kernel finds the (co)inductive type a cofixpoint produces by weak-head
      reducing its type and going under every product ([codomain_is_coind]). The walk recurses
      structurally on a fuel ([PCUICFuelEta]); an empty fuel answers [NotEnoughFuel_comp] (a refusal
      for lack of fuel). Each step goes under a product of a reduct of [C]; the decrease of the old
      well-founded order is still proved ([codomain_step_lt]), and no longer needed. *)
  Fixpoint check_codomain_ind_fuel (fu : PCUICFuelEta.fuel) (Δ : context) (C : term)
    (hC : forall Σ (wfΣ : abstract_env_ext_rel X Σ), welltypedE Σ Δ C) {struct fu}
    : typing_result_comp (codomain_ind_result Δ C) :=
    match fu with
    | PCUICFuelEta.FuelO => NotEnoughFuel_comp "check_codomain_ind"
    | PCUICFuelEta.FuelS k => codomain_step Δ C hC (fun Δ' C' hC' => check_codomain_ind_fuel (k tt) Δ' C' hC')
    end.

  (** Every walk starts from the default fuel (2^62 units). *)
  Definition check_codomain_ind (Δ : context) (C : term)
    (hC : forall Σ (wfΣ : abstract_env_ext_rel X Σ), welltypedE Σ Δ C)
    : typing_result_comp (codomain_ind_result Δ C) :=
    check_codomain_ind_fuel PCUICFuelEta.default_fuel Δ C hC.

  Section check_wf_mfix.
  Context (Γ : context).

  (** [reduce_to_ind], reporting the error message of the fixpoint rule. *)
  Definition reduce_to_ind_or (err : type_error) (Δ : context) (t : term)
    (h : forall Σ (wfΣ : abstract_env_ext_rel X Σ), welltypedE Σ Δ t)
    : typing_result_comp (∑ i u l, forall Σ (wfΣ : abstract_env_ext_rel X Σ),
        ∥ Σ ;;; Δ ⊢ t ⇝ mkApps (tInd i u) l ∥) :=
    match reduce_to_ind Δ t h with
    | Checked_comp r => Checked_comp r
    | TypeError_comp _ na => TypeError_comp err na
    | NotEnoughFuel_comp s => NotEnoughFuel_comp s
    end.

  Lemma wf_types_head {d mfix} :
    (forall Σ (wfΣ : abstract_env_ext_rel X Σ),
      ∥ All (on_def_type (lift_typing1 (typingE Σ)) Γ) (d :: mfix) ∥) ->
    forall Σ (wfΣ : abstract_env_ext_rel X Σ), ∥ isTypeE Σ Γ (dtype d) ∥.
  Proof.
    intros h Σ wfΣ. destruct (h _ wfΣ) as [hall]. sq.
    (* Equations' depelim: see the comment in [substitution_wf_local_rel]. *)
    eapply isTypeRel_isType. now Equations.Prop.DepElim.depelim hall.
  Qed.

  Lemma wf_types_tail {d mfix} :
    (forall Σ (wfΣ : abstract_env_ext_rel X Σ),
      ∥ All (on_def_type (lift_typing1 (typingE Σ)) Γ) (d :: mfix) ∥) ->
    forall Σ (wfΣ : abstract_env_ext_rel X Σ),
      ∥ All (on_def_type (lift_typing1 (typingE Σ)) Γ) mfix ∥.
  Proof.
    intros h Σ wfΣ. destruct (h _ wfΣ) as [hall]. sq. now depelim hall.
  Qed.

  (** *** The block of a fixpoint body *)

  Lemma fix_rec_arg_welltyped {d ctx concl c}
    (wf_type : forall Σ (wfΣ : abstract_env_ext_rel X Σ), ∥ isTypeE Σ Γ (dtype d) ∥) :
    (ctx, concl) = decompose_prod_assum [] (dtype d) ->
    Some c = nth_error (List.rev (smash_context [] ctx)) (rarg d) ->
    forall Σ (wfΣ : abstract_env_ext_rel X Σ),
      welltypedE Σ (Γ ,,, skipn (#|smash_context [] ctx| - rarg d) (smash_context [] ctx))
        (decl_type c).
  Proof.
    open_eta_facts.
    intros eqctx eqnth Σ wfΣ.
    pose proof (hΣ _ wfΣ) as [wfΣ'].
    destruct (wf_type _ wfΣ) as [isty].
    exact (isType_rec_arg_welltyped (wfΣ := wfΣ') isty (eq_sym eqctx) (eq_sym eqnth)).
  Qed.

  Lemma fix_body_on_ret {d ctx concl c i u l}
    (wf_type : forall Σ (wfΣ : abstract_env_ext_rel X Σ), ∥ isTypeE Σ Γ (dtype d) ∥) :
    (ctx, concl) = decompose_prod_assum [] (dtype d) ->
    Some c = nth_error (List.rev (smash_context [] ctx)) (rarg d) ->
    (forall Σ (wfΣ : abstract_env_ext_rel X Σ),
      ∥ Σ ;;; Γ ,,, skipn (#|smash_context [] ctx| - rarg d) (smash_context [] ctx) ⊢
          decl_type c ⇝ mkApps (tInd i u) l ∥) ->
    forall Σ (wfΣ : abstract_env_ext_rel X Σ),
      ∥ mfix_body_on check_one_fix (PCUICReduction.red Σ Γ) (inductive_mind i) d ∥.
  Proof.
    open_eta_facts.
    intros eqctx eqnth hr Σ wfΣ.
    pose proof (hΣ _ wfΣ) as [wfΣ'].
    destruct (wf_type _ wfΣ) as [isty].
    destruct (hr _ wfΣ) as [hr'].
    assert (hop : is_open_term Γ (dtype d)) by (now eapply isType_is_open_term).
    destruct (red_rec_arg_check_one_fix Γ d ctx concl c i u l hop (eq_sym eqctx) (eq_sym eqnth) hr')
      as [_ [ty [rty hc]]].
    sq; exists ty; split; [exact hc|exact (clrel_rel rty)].
  Qed.

  Lemma fix_body_on_absurd {d ctx concl c}
    (wf_type : forall Σ (wfΣ : abstract_env_ext_rel X Σ), ∥ isTypeE Σ Γ (dtype d) ∥) :
    (ctx, concl) = decompose_prod_assum [] (dtype d) ->
    Some c = nth_error (List.rev (smash_context [] ctx)) (rarg d) ->
    ((∑ i u l, forall Σ (wfΣ : abstract_env_ext_rel X Σ),
      ∥ Σ ;;; Γ ,,, skipn (#|smash_context [] ctx| - rarg d) (smash_context [] ctx) ⊢
          decl_type c ⇝ mkApps (tInd i u) l ∥) -> False) ->
    (∑ mind, forall Σ (wfΣ : abstract_env_ext_rel X Σ),
      ∥ mfix_body_on check_one_fix (PCUICReduction.red Σ Γ) mind d ∥) -> False.
  Proof.
    open_eta_facts.
    intros eqctx eqnth absurd [mind hm].
    destruct (abstract_env_ext_exists X) as [[Σ wfΣ]].
    pose proof (hΣ _ wfΣ) as [wfΣ'].
    destruct (wf_type _ wfΣ) as [isty].
    destruct (hm _ wfΣ) as [[ty [hc hred]]].
    assert (hop : is_open_term Γ (dtype d)) by (now eapply isType_is_open_term).
    assert (clΓ : is_closed_context Γ)
      by (eapply wf_local_closed_context; now eapply isType_wf_local).
    assert (hcr : Σ ;;; Γ ⊢ dtype d ⇝ ty) by (now eapply into_closed_red).
    assert (eqty : dtype d = it_mkProd_or_LetIn ctx concl).
    { pose proof (decompose_prod_assum_it_mkProd_or_LetIn [] (dtype d) ctx concl (eq_sym eqctx)) as h.
      now cbn in h. }
    rewrite eqty in hcr.
    destruct (red_it_mkProd_or_LetIn_smash Γ ctx concl ty (rarg d) c hcr (eq_sym eqnth))
      as [ctx' [t' [d' [decomp' hnth' r']]]].
    destruct (check_one_fix_inv _ _ _ hc)
      as (ctx2 & t2 & d2 & k & inst & args & decomp2 & hnth2 & dapp).
    rewrite decomp' in decomp2; injection decomp2 as <- <-.
    rewrite hnth' in hnth2; injection hnth2 as <-.
    apply absurd; exists (mkInd mind k), inst, args.
    intros Σ0 wfΣ0; rewrite (abstract_env_ext_irr _ wfΣ0 wfΣ).
    sq; now rewrite -dapp.
  Qed.

  (** The block of a fixpoint body: [reduce_to_ind] on the type of its recursive
      argument. *)
  Equations check_fix_body_on (d : def term)
    (wf_type : forall Σ (wfΣ : abstract_env_ext_rel X Σ), ∥ isTypeE Σ Γ (dtype d) ∥)
    (hrec : has_rec_arg d)
    : typing_result_comp (∑ mind, forall Σ (wfΣ : abstract_env_ext_rel X Σ),
        ∥ mfix_body_on check_one_fix (PCUICReduction.red Σ Γ) mind d ∥) :=
    check_fix_body_on d wf_type hrec with inspect (decompose_prod_assum [] (dtype d)) := {
      | exist (ctx, concl) eqctx
        with inspect (nth_error (List.rev (smash_context [] ctx)) (rarg d)) := {
        | exist None eqnth :=
          TypeError_comp (Msg "Ill-formed fixpoint: not defined on a mutually inductive family")
            (fun _ => has_rec_arg_nth_error hrec eqctx eqnth) ;
        | exist (Some c) eqnth :=
          match reduce_to_ind_or
                  (Msg "Ill-formed fixpoint: not defined on a mutually inductive family")
                  (Γ ,,, skipn (#|smash_context [] ctx| - rarg d) (smash_context [] ctx))
                  (decl_type c) (fix_rec_arg_welltyped wf_type eqctx eqnth) with
          | TypeError_comp e absurd =>
            TypeError_comp e (fix_body_on_absurd wf_type eqctx eqnth absurd)
          | NotEnoughFuel_comp s => NotEnoughFuel_comp s
          | Checked_comp r =>
            ret (inductive_mind r.π1 ; fix_body_on_ret wf_type eqctx eqnth r.π2.π2.π2)
          end } }.

  (** *** The block of a cofixpoint body *)

  Lemma abstract_isType_welltyped {T} :
    (forall Σ (wfΣ : abstract_env_ext_rel X Σ), ∥ isTypeE Σ Γ T ∥) ->
    forall Σ (wfΣ : abstract_env_ext_rel X Σ), welltypedE Σ Γ T.
  Proof.
    intros h Σ wfΣ. destruct (h _ wfΣ) as [isty]. now eapply isType_welltyped.
  Qed.

  Lemma cofix_body_on_ret {d i} :
    (forall Σ (wfΣ : abstract_env_ext_rel X Σ),
      ∥ ∑ u l ctx, Σ ;;; Γ ⊢ dtype d ⇝ it_mkProd_or_LetIn ctx (mkApps (tInd i u) l) ∥) ->
    forall Σ (wfΣ : abstract_env_ext_rel X Σ),
      ∥ mfix_body_on check_one_cofix (PCUICReduction.red Σ Γ) (inductive_mind i) d ∥.
  Proof.
    intros hi Σ wfΣ.
    destruct (hi _ wfΣ) as [[u [l [ctx hred]]]].
    sq; exists (it_mkProd_or_LetIn ctx (mkApps (tInd i u) l)).
    split; [apply check_one_cofix_it_mkProd|exact (clrel_rel hred)].
  Qed.

  Lemma cofix_body_on_absurd {d}
    (wf_type : forall Σ (wfΣ : abstract_env_ext_rel X Σ), ∥ isTypeE Σ Γ (dtype d) ∥) :
    ((∑ i, forall Σ (wfΣ : abstract_env_ext_rel X Σ),
      ∥ ∑ u l ctx, Σ ;;; Γ ⊢ dtype d ⇝ it_mkProd_or_LetIn ctx (mkApps (tInd i u) l) ∥) ->
      False) ->
    (∑ mind, forall Σ (wfΣ : abstract_env_ext_rel X Σ),
      ∥ mfix_body_on check_one_cofix (PCUICReduction.red Σ Γ) mind d ∥) -> False.
  Proof.
    intros absurd [mind hm].
    destruct (abstract_env_ext_exists X) as [[Σ wfΣ]].
    pose proof (hΣ _ wfΣ) as [wfΣ'].
    destruct (wf_type _ wfΣ) as [isty].
    destruct (hm _ wfΣ) as [[ty [hc hred]]].
    assert (hop : is_open_term Γ (dtype d)) by (now eapply isType_is_open_term).
    assert (clΓ : is_closed_context Γ)
      by (eapply wf_local_closed_context; now eapply isType_wf_local).
    assert (hcr : Σ ;;; Γ ⊢ dtype d ⇝ ty) by (now eapply into_closed_red).
    destruct (check_one_cofix_inv _ _ _ hc) as [ctx2 [k [inst [args ->]]]].
    apply absurd; exists (mkInd mind k).
    intros Σ0 wfΣ0; rewrite (abstract_env_ext_irr _ wfΣ0 wfΣ).
    sq; exists inst, args, ctx2; exact hcr.
  Qed.

  (** The block of a cofixpoint body: the codomain walk on its type. *)
  Definition check_cofix_body_on (d : def term)
    (wf_type : forall Σ (wfΣ : abstract_env_ext_rel X Σ), ∥ isTypeE Σ Γ (dtype d) ∥)
    : typing_result_comp (∑ mind, forall Σ (wfΣ : abstract_env_ext_rel X Σ),
        ∥ mfix_body_on check_one_cofix (PCUICReduction.red Σ Γ) mind d ∥) :=
    match check_codomain_ind Γ (dtype d) (abstract_isType_welltyped wf_type) with
    | TypeError_comp e absurd => TypeError_comp e (cofix_body_on_absurd wf_type absurd)
    | NotEnoughFuel_comp s => NotEnoughFuel_comp s
    | Checked_comp r => ret (inductive_mind r.π1 ; cofix_body_on_ret r.π2)
    end.

  (** *** One block check for fixpoints and cofixpoints *)

  (** Over a per-body checker [check_body] that finds the block of one body under the
      precondition [pre]. *)
  Section mfix_inds.
  Context (check : def term -> option kername) {shape : ShapeCheckE check}
    (pre : def term -> Type) (err : type_error) (kind : recursivity_kind)
    (check_body : forall d,
      (forall Σ (wfΣ : abstract_env_ext_rel X Σ), ∥ isTypeE Σ Γ (dtype d) ∥) -> pre d ->
      typing_result_comp (∑ mind, forall Σ (wfΣ : abstract_env_ext_rel X Σ),
        ∥ mfix_body_on check (PCUICReduction.red Σ Γ) mind d ∥)).

  (** Two blocks found for the first body [d] are the same. *)
  Lemma mfix_body_on_same {d mfix m m'} :
    (forall Σ (wfΣ : abstract_env_ext_rel X Σ),
      ∥ All (on_def_type (lift_typing1 (typingE Σ)) Γ) (d :: mfix) ∥) ->
    (forall Σ (wfΣ : abstract_env_ext_rel X Σ),
      ∥ mfix_body_on check (PCUICReduction.red Σ Γ) m d ∥) ->
    forall Σ (wfΣ : abstract_env_ext_rel X Σ),
      mfix_body_on check (PCUICReduction.red Σ Γ) m' d -> m = m'.
  Proof.
    open_eta_facts.
    intros wf_types hm Σ wfΣ hm'.
    pose proof (hΣ _ wfΣ) as [wfΣ'].
    pose proof (@eta_U _ _) as [hU].
    destruct (hm _ wfΣ) as [hd]. destruct (wf_types _ wfΣ) as [htys].
    depelim htys.
    eapply (mfix_body_on_red_unique (check := check) (wfΣ := wfΣ')); eassumption.
  Qed.

  Lemma mfix_inds_ret {mind d mfix m} :
    (forall Σ (wfΣ : abstract_env_ext_rel X Σ),
      ∥ mfix_body_on check (PCUICReduction.red Σ Γ) m d ∥) ->
    eqb m mind ->
    (forall Σ (wfΣ : abstract_env_ext_rel X Σ),
      ∥ All (mfix_body_on check (PCUICReduction.red Σ Γ) mind) mfix ∥) ->
    forall Σ (wfΣ : abstract_env_ext_rel X Σ),
      ∥ All (mfix_body_on check (PCUICReduction.red Σ Γ) mind) (d :: mfix) ∥.
  Proof.
    intros hm eqm hrest Σ wfΣ.
    apply eqb_eq in eqm; subst m.
    destruct (hm _ wfΣ) as [hd]. destruct (hrest _ wfΣ) as [hall].
    sq; now constructor.
  Qed.

  Lemma mfix_inds_head_absurd {mind d mfix} :
    ((∑ m, forall Σ (wfΣ : abstract_env_ext_rel X Σ),
      ∥ mfix_body_on check (PCUICReduction.red Σ Γ) m d ∥) -> False) ->
    (forall Σ (wfΣ : abstract_env_ext_rel X Σ),
      ∥ All (mfix_body_on check (PCUICReduction.red Σ Γ) mind) (d :: mfix) ∥) -> False.
  Proof.
    intros absurd h. apply absurd; exists mind; intros Σ wfΣ.
    destruct (h _ wfΣ) as [hall]. sq. now depelim hall.
  Qed.

  Lemma mfix_inds_mismatch_absurd {mind d mfix m} :
    (forall Σ (wfΣ : abstract_env_ext_rel X Σ),
      ∥ All (on_def_type (lift_typing1 (typingE Σ)) Γ) (d :: mfix) ∥) ->
    (forall Σ (wfΣ : abstract_env_ext_rel X Σ),
      ∥ mfix_body_on check (PCUICReduction.red Σ Γ) m d ∥) ->
    (eqb m mind -> False) ->
    (forall Σ (wfΣ : abstract_env_ext_rel X Σ),
      ∥ All (mfix_body_on check (PCUICReduction.red Σ Γ) mind) (d :: mfix) ∥) -> False.
  Proof.
    intros wf_types hm absurd h.
    destruct (abstract_env_ext_exists X) as [[Σ wfΣ]].
    destruct (h _ wfΣ) as [hall]. depelim hall.
    assert (e : m = mind) by (eapply (mfix_body_on_same wf_types hm Σ wfΣ); eassumption).
    subst m. apply absurd. now rewrite eqb_refl.
  Qed.

  Lemma mfix_inds_tail_absurd {mind d mfix} :
    ((forall Σ (wfΣ : abstract_env_ext_rel X Σ),
      ∥ All (mfix_body_on check (PCUICReduction.red Σ Γ) mind) mfix ∥) -> False) ->
    (forall Σ (wfΣ : abstract_env_ext_rel X Σ),
      ∥ All (mfix_body_on check (PCUICReduction.red Σ Γ) mind) (d :: mfix) ∥) -> False.
  Proof.
    intros absurd h. apply absurd; intros Σ wfΣ.
    destruct (h _ wfΣ) as [hall]. sq. now depelim hall.
  Qed.

  (** Every body of [mfix] is on [mind]. *)
  Equations check_mfix_inds (mind : kername) (mfix : mfixpoint term)
    (wf_types : forall Σ (wfΣ : abstract_env_ext_rel X Σ),
        ∥ All (on_def_type (lift_typing1 (typingE Σ)) Γ) mfix ∥)
    (pres : All pre mfix)
    : typing_result_comp (forall Σ (wfΣ : abstract_env_ext_rel X Σ),
        ∥ All (mfix_body_on check (PCUICReduction.red Σ Γ) mind) mfix ∥) :=
    check_mfix_inds mind [] wf_types _ := ret (fun Σ wfΣ => sq All_nil) ;
    check_mfix_inds mind (d :: mfix) wf_types (All_cons pd pres) :=
      match check_body d (wf_types_head wf_types) pd with
      | TypeError_comp e absurd => TypeError_comp e (mfix_inds_head_absurd absurd)
      | NotEnoughFuel_comp s => NotEnoughFuel_comp s
      | Checked_comp m =>
        match check_eq_true (eqb m.π1 mind) err with
        | TypeError_comp e absurd =>
          TypeError_comp e (mfix_inds_mismatch_absurd wf_types m.π2 absurd)
        | NotEnoughFuel_comp s => NotEnoughFuel_comp s
        | Checked_comp eqind =>
          match check_mfix_inds mind mfix (wf_types_tail wf_types) pres with
          | TypeError_comp e absurd => TypeError_comp e (mfix_inds_tail_absurd absurd)
          | NotEnoughFuel_comp s => NotEnoughFuel_comp s
          | Checked_comp rest => ret (mfix_inds_ret m.π2 eqind rest)
          end
        end
      end.

  Lemma wf_mfix_ret {d mfix m} :
    (forall Σ (wfΣ : abstract_env_ext_rel X Σ),
      ∥ mfix_body_on check (PCUICReduction.red Σ Γ) m d ∥) ->
    (forall Σ (wfΣ : abstract_env_ext_rel X Σ),
      ∥ All (mfix_body_on check (PCUICReduction.red Σ Γ) m) mfix ∥) ->
    check_recursivity_kind (abstract_env_lookup X) m kind ->
    forall Σ (wfΣ : abstract_env_ext_rel X Σ),
      ∥ mfix_on_ind check (PCUICReduction.red Σ Γ)
          (fun mind => check_recursivity_kind (lookup_env Σ) mind kind) (d :: mfix) ∥.
  Proof.
    intros hm hrest wfkind Σ wfΣ.
    destruct (hm _ wfΣ) as [hd]. destruct (hrest _ wfΣ) as [hall].
    rewrite (abstract_check_recursivity_kind _ m Σ wfΣ) in wfkind.
    sq; exists m; split; [discriminate|split; [now constructor|exact wfkind]].
  Qed.

  Lemma wf_mfix_nil_absurd :
    (forall Σ (wfΣ : abstract_env_ext_rel X Σ),
      ∥ mfix_on_ind check (PCUICReduction.red Σ Γ)
          (fun mind => check_recursivity_kind (lookup_env Σ) mind kind) [] ∥) -> False.
  Proof.
    intros h. destruct (abstract_env_ext_exists X) as [[Σ wfΣ]].
    destruct (h _ wfΣ) as [[mind [hne _]]]. now apply hne.
  Qed.

  Lemma wf_mfix_head_absurd {d mfix} :
    ((∑ m, forall Σ (wfΣ : abstract_env_ext_rel X Σ),
      ∥ mfix_body_on check (PCUICReduction.red Σ Γ) m d ∥) -> False) ->
    (forall Σ (wfΣ : abstract_env_ext_rel X Σ),
      ∥ mfix_on_ind check (PCUICReduction.red Σ Γ)
          (fun mind => check_recursivity_kind (lookup_env Σ) mind kind) (d :: mfix) ∥) -> False.
  Proof.
    intros absurd h.
    destruct (abstract_env_ext_exists X) as [[Σ wfΣ]].
    destruct (h _ wfΣ) as [[mind [_ [hall _]]]]. depelim hall.
    apply absurd; exists mind; intros Σ0 wfΣ0.
    rewrite (abstract_env_ext_irr _ wfΣ0 wfΣ). sq; assumption.
  Qed.

  Lemma wf_mfix_tail_absurd {d mfix m} :
    (forall Σ (wfΣ : abstract_env_ext_rel X Σ),
      ∥ All (on_def_type (lift_typing1 (typingE Σ)) Γ) (d :: mfix) ∥) ->
    (forall Σ (wfΣ : abstract_env_ext_rel X Σ),
      ∥ mfix_body_on check (PCUICReduction.red Σ Γ) m d ∥) ->
    ((forall Σ (wfΣ : abstract_env_ext_rel X Σ),
      ∥ All (mfix_body_on check (PCUICReduction.red Σ Γ) m) mfix ∥) -> False) ->
    (forall Σ (wfΣ : abstract_env_ext_rel X Σ),
      ∥ mfix_on_ind check (PCUICReduction.red Σ Γ)
          (fun mind => check_recursivity_kind (lookup_env Σ) mind kind) (d :: mfix) ∥) -> False.
  Proof.
    intros wf_types hm absurd h.
    destruct (abstract_env_ext_exists X) as [[Σ wfΣ]].
    destruct (h _ wfΣ) as [[mind [_ [hall _]]]]. depelim hall.
    assert (e : m = mind) by (eapply (mfix_body_on_same wf_types hm Σ wfΣ); eassumption).
    subst m. apply absurd; intros Σ0 wfΣ0.
    rewrite (abstract_env_ext_irr _ wfΣ0 wfΣ). sq; assumption.
  Qed.

  Lemma wf_mfix_kind_absurd {d mfix m} :
    (forall Σ (wfΣ : abstract_env_ext_rel X Σ),
      ∥ All (on_def_type (lift_typing1 (typingE Σ)) Γ) (d :: mfix) ∥) ->
    (forall Σ (wfΣ : abstract_env_ext_rel X Σ),
      ∥ mfix_body_on check (PCUICReduction.red Σ Γ) m d ∥) ->
    (check_recursivity_kind (abstract_env_lookup X) m kind -> False) ->
    (forall Σ (wfΣ : abstract_env_ext_rel X Σ),
      ∥ mfix_on_ind check (PCUICReduction.red Σ Γ)
          (fun mind => check_recursivity_kind (lookup_env Σ) mind kind) (d :: mfix) ∥) -> False.
  Proof.
    intros wf_types hm absurd h.
    destruct (abstract_env_ext_exists X) as [[Σ wfΣ]].
    destruct (h _ wfΣ) as [[mind [_ [hall hk]]]]. depelim hall.
    assert (e : m = mind) by (eapply (mfix_body_on_same wf_types hm Σ wfΣ); eassumption).
    subst m. apply absurd.
    now rewrite (abstract_check_recursivity_kind _ mind Σ wfΣ).
  Qed.

  (** All bodies are on one block, the block of the first body, of kind [kind]. *)
  Equations check_wf_mfix (mfix : mfixpoint term)
    (wf_types : forall Σ (wfΣ : abstract_env_ext_rel X Σ),
        ∥ All (on_def_type (lift_typing1 (typingE Σ)) Γ) mfix ∥)
    (pres : All pre mfix)
    : typing_result_comp (forall Σ (wfΣ : abstract_env_ext_rel X Σ),
        ∥ mfix_on_ind check (PCUICReduction.red Σ Γ)
            (fun mind => check_recursivity_kind (lookup_env Σ) mind kind) mfix ∥) :=
    check_wf_mfix [] wf_types _ := TypeError_comp err wf_mfix_nil_absurd ;
    check_wf_mfix (d :: mfix) wf_types (All_cons pd pres) :=
      match check_body d (wf_types_head wf_types) pd with
      | TypeError_comp e absurd => TypeError_comp e (wf_mfix_head_absurd absurd)
      | NotEnoughFuel_comp s => NotEnoughFuel_comp s
      | Checked_comp m =>
        match check_mfix_inds m.π1 mfix (wf_types_tail wf_types) pres with
        | TypeError_comp e absurd => TypeError_comp e (wf_mfix_tail_absurd wf_types m.π2 absurd)
        | NotEnoughFuel_comp s => NotEnoughFuel_comp s
        | Checked_comp rest =>
          match check_eq_true (check_recursivity_kind (abstract_env_lookup X) m.π1 kind) err with
          | TypeError_comp e absurd =>
            TypeError_comp e (wf_mfix_kind_absurd wf_types m.π2 absurd)
          | NotEnoughFuel_comp s => NotEnoughFuel_comp s
          | Checked_comp wfkind => ret (wf_mfix_ret m.π2 rest wfkind)
          end
        end
      end.

  End mfix_inds.

  (** *** Fixpoints and cofixpoints *)

  Lemma wf_fixpoint_ret {mfix} :
    forallb (isLambda ∘ dbody) mfix -> forallb has_rec_arg mfix ->
    (forall Σ (wfΣ : abstract_env_ext_rel X Σ),
      ∥ mfix_on_ind check_one_fix (PCUICReduction.red Σ Γ)
          (fun mind => check_recursivity_kind (lookup_env Σ) mind Finite) mfix ∥) ->
    forall Σ (wfΣ : abstract_env_ext_rel X Σ), ∥ wf_fixpoint_red Σ Γ mfix ∥.
  Proof.
    intros wflam wfrec wfind Σ wfΣ. destruct (wfind _ wfΣ) as [hind].
    sq; split; [exact wflam|split; [exact wfrec|exact hind]].
  Qed.

  Lemma wf_fixpoint_lambda_absurd {mfix} :
    (forallb (isLambda ∘ dbody) mfix -> False) ->
    (forall Σ (wfΣ : abstract_env_ext_rel X Σ), ∥ wf_fixpoint_red Σ Γ mfix ∥) -> False.
  Proof.
    intros absurd h. destruct (abstract_env_ext_exists X) as [[Σ wfΣ]].
    destruct (h _ wfΣ) as [[isl _]]. exact (absurd isl).
  Qed.

  Lemma wf_fixpoint_rec_arg_absurd {mfix} :
    (forallb has_rec_arg mfix -> False) ->
    (forall Σ (wfΣ : abstract_env_ext_rel X Σ), ∥ wf_fixpoint_red Σ Γ mfix ∥) -> False.
  Proof.
    intros absurd h. destruct (abstract_env_ext_exists X) as [[Σ wfΣ]].
    destruct (h _ wfΣ) as [[_ [hrec _]]]. exact (absurd hrec).
  Qed.

  Lemma wf_fixpoint_ind_absurd {mfix} :
    ((forall Σ (wfΣ : abstract_env_ext_rel X Σ),
      ∥ mfix_on_ind check_one_fix (PCUICReduction.red Σ Γ)
          (fun mind => check_recursivity_kind (lookup_env Σ) mind Finite) mfix ∥) -> False) ->
    (forall Σ (wfΣ : abstract_env_ext_rel X Σ), ∥ wf_fixpoint_red Σ Γ mfix ∥) -> False.
  Proof.
    intros absurd h. apply absurd; intros Σ wfΣ.
    destruct (h _ wfΣ) as [[_ [_ hind]]]. sq; exact hind.
  Qed.

  (** Fixpoints: every body is a lambda and has its recursive argument in the
      telescope of its declared type, before the block search. *)
  Equations check_wf_fixpoint (mfix : mfixpoint term)
    (wf_types : forall Σ (wfΣ : abstract_env_ext_rel X Σ),
        ∥ All (on_def_type (lift_typing1 (typingE Σ)) Γ) mfix ∥)
    : typing_result_comp (forall Σ (wfΣ : abstract_env_ext_rel X Σ),
        ∥ wf_fixpoint_red Σ Γ mfix ∥) :=
    check_wf_fixpoint mfix wf_types :=
      match check_eq_true (forallb (isLambda ∘ dbody) mfix)
              (Msg "Ill-formed fixpoint: not defined on a mutually inductive family") with
      | TypeError_comp e absurd => TypeError_comp e (wf_fixpoint_lambda_absurd absurd)
      | NotEnoughFuel_comp s => NotEnoughFuel_comp s
      | Checked_comp wflam =>
        match check_eq_true (forallb has_rec_arg mfix)
                (Msg "Ill-formed fixpoint: not defined on a mutually inductive family") with
        | TypeError_comp e absurd => TypeError_comp e (wf_fixpoint_rec_arg_absurd absurd)
        | NotEnoughFuel_comp s => NotEnoughFuel_comp s
        | Checked_comp wfrec =>
          match check_wf_mfix check_one_fix (fun d => is_true (has_rec_arg d))
                  (Msg "Ill-formed fixpoint: not defined on a mutually inductive family")
                  Finite check_fix_body_on mfix wf_types (forallb_All _ _ wfrec) with
          | TypeError_comp e absurd => TypeError_comp e (wf_fixpoint_ind_absurd absurd)
          | NotEnoughFuel_comp s => NotEnoughFuel_comp s
          | Checked_comp wfind => ret (wf_fixpoint_ret wflam wfrec wfind)
          end
        end
      end.

  (** Cofixpoints: no precondition on the bodies. *)
  Definition check_wf_cofixpoint (mfix : mfixpoint term)
    (wf_types : forall Σ (wfΣ : abstract_env_ext_rel X Σ),
        ∥ All (on_def_type (lift_typing1 (typingE Σ)) Γ) mfix ∥)
    : typing_result_comp (forall Σ (wfΣ : abstract_env_ext_rel X Σ),
        ∥ wf_cofixpoint_red Σ Γ mfix ∥) :=
    check_wf_mfix check_one_cofix (fun _ => True)
      (Msg "Ill-formed cofixpoint: not producing values in a mutually coinductive family")
      CoFinite (fun d wt _ => check_cofix_body_on d wt) mfix wf_types (All_True mfix).

  End check_wf_mfix.

  End wf_mfix_checks.

  Equations? check_primitive_invariants (p : prim_tag) (decl : constant_body) : check_result (primitive_invariants p decl) :=
   | primInt | decl :=
      check_eq_true (eqb decl.(cst_body) None) (Msg "primitive type is registered to a defined constant") ;;
      check_eq_true (eqb decl.(cst_universes) Monomorphic_ctx) (Msg "primitive type is registered to a non-monomorphic constant") ;;
      check_eq_true (eqb decl.(cst_type) (tSort Sort.type0)) (Msg "primitive type for integers is registered to an axiom whose type is not the sort Set") ;;
      ret _
   | primFloat | decl :=
      check_eq_true (eqb decl.(cst_body) None) (Msg "primitive type is registered to a defined constant") ;;
      check_eq_true (eqb decl.(cst_universes) Monomorphic_ctx) (Msg "primitive type for floats is registered to non-monomorphic constant") ;;
      check_eq_true (eqb decl.(cst_type) (tSort Sort.type0)) (Msg "primitive type for floats is registered to an axiom whose type is not the sort Set") ;;
      ret _
   | primString | decl :=
      check_eq_true (eqb decl.(cst_body) None) (Msg "primitive type is registered to a defined constant") ;;
      check_eq_true (eqb decl.(cst_universes) Monomorphic_ctx) (Msg "primitive type for strings is registered to non-monomorphic constant") ;;
      check_eq_true (eqb decl.(cst_type) (tSort Sort.type0)) (Msg "primitive type for strings is registered to an axiom whose type is not the sort Set") ;;
      ret _
   | primArray | decl :=
      let s := sType (Universe.make' (Level.lvar 0)) in
      check_eq_true (eqb decl.(cst_body) None) (Msg "primitive type is registered to a defined constant") ;;
      check_eq_true (eqb decl.(cst_universes) (Polymorphic_ctx array_uctx)) (Msg "primitive type is registered to a monomorphic constant") ;;
      check_eq_true (eqb decl.(cst_type) (tImpl (tSort s) (tSort s))) (Msg "primitive type for arrays is registered to an axiom whose type is not of shape Type -> Type") ;;
      ret _.
  Proof.
    all:try eapply eqb_eq in i.
    all:try apply eqb_eq in i0.
    all:try apply eqb_eq in i1 => //.
    all:destruct H as []; apply absurd; rewrite ?H ?H0 ?H1; eauto.
  Qed.

  Section make_All.
    Context {A} {B : A -> Type} (f : forall x : A, check_result (B x)).

    Equations? make_All (l : list A) : check_result (All B l) :=
    | [] := ret (All_nil)
    | hd :: tl :=
      hd' <- f hd ;;
      tl' <- make_All tl ;;
      ret (All_cons hd' tl').
    Proof.
      all:depelim X0; eauto.
    Qed.

  End make_All.

  Section check_primitive.
    Context (infer : forall (Γ : context) (HΓ : forall Σ (wfΣ : abstract_env_ext_rel X Σ), ∥ wf_localE Σ Γ ∥) (t : term), check_result ({ A : term & forall Σ (wfΣ : abstract_env_ext_rel X Σ),  ∥ Σ ;;; Γ |-E t ▹ A ∥ }))
       (Γ : context) (wfΓ : forall Σ (wfΣ : abstract_env_ext_rel X Σ), ∥ wf_localE Σ Γ ∥).

    Local Obligation Tactic := idtac.
    Equations? check_primitive_typing (p : prim_val) : check_result
      (forall Σ (wfΣ : abstract_env_ext_rel X Σ), ∥ primitive_typing_hyps (checkingE Σ) Σ Γ p ∥) :=
      | (primInt; primIntModel i) := ret _
      | (primFloat; primFloatModel f) := ret _
      | (primString; primStringModel f) := ret _
      | (primArray; primArrayModel a) :=
        check_eq_true (abstract_env_ext_wf_universeb X (Universe.make' a.(array_level))) (Msg "primitive array level is not well-formed") ;;
        check_type <- bdcheck infer Γ wfΓ a.(array_type) (tSort (sType (Universe.make' a.(array_level)))) _ ;;
        check_default <- bdcheck infer Γ wfΓ a.(array_default) a.(array_type) _ ;;
        check_values <- make_All (fun x => bdcheck infer Γ wfΓ x a.(array_type) _) a.(array_value) ;;
        ret _.
    Proof.
      open_eta_facts.
      all:intros.
      all:try pose proof (abstract_env_ext_wf _ wfΣ) as [wfΣ'].
      all:try specialize (wfΓ _ wfΣ).
      1-3:do 2 constructor.
      - eauto.
      - sq. erewrite <- abstract_env_ext_wf_universeb_correct in i; tea.
        eapply has_sort_isType; eapply typeE_Sort; eauto.
        now move/@wf_universe_reflect: i.
      - specialize (check_type _ wfΣ) as [].
        sq; eapply checking_typing in X0; eauto. now eapply has_sort_isType.
        erewrite <- abstract_env_ext_wf_universeb_correct in i; tea.
        eapply has_sort_isType; eapply typeE_Sort; eauto.
        now move/@wf_universe_reflect: i.
      - specialize (check_type _ wfΣ) as [].
        sq; eapply checking_typing in X0; eauto. now eapply has_sort_isType.
        erewrite <- abstract_env_ext_wf_universeb_correct in i; tea.
        eapply has_sort_isType; eapply typeE_Sort; eauto.
        now move/@wf_universe_reflect: i.
      - specialize (check_type _ wfΣ) as [].
        specialize (check_default _ wfΣ) as [].
        assert (∥ Σ;;; Γ |-E array_type a : tSort (sType (Universe.make' (array_level a))) ∥) as [].
        { sq. eapply checking_typing in X0; eauto.
          erewrite <- abstract_env_ext_wf_universeb_correct in i; tea.
          eapply has_sort_isType; eapply typeE_Sort; eauto. now move/@wf_universe_reflect: i. }
        assert (∥ All (fun x : term => Σ;;; Γ |-E x ◃ array_type a) (array_value a) ∥).
        { induction check_values.
          - repeat constructor.
          - destruct IHcheck_values. specialize (p _ wfΣ) as [].
            destruct wfΓ as [].
            constructor. constructor; eauto. }
        sq; constructor; eauto.
        erewrite <- abstract_env_ext_wf_universeb_correct in i; tea.
        now move/@wf_universe_reflect: i.
      (* Equations' depelim in the four bullets below: see the comment in [substitution_wf_local_rel]. *)
      - destruct (abstract_env_ext_exists X) as [[Σ hΣ]].
        specialize (H _ hΣ) as [tyh].
        (Equations.Prop.DepElim.depelim tyh). eapply absurd. solve_all.
        pose proof (abstract_env_ext_irr _ wfΣ hΣ). now subst Σ0.
      - destruct (abstract_env_ext_exists X) as [[Σ hΣ]].
        specialize (H _ hΣ) as [tyh].
        specialize (check_type _ hΣ) as [].
        (Equations.Prop.DepElim.depelim tyh). eapply absurd. intros.
        pose proof (abstract_env_ext_irr _ wfΣ hΣ). now subst Σ0.
      - destruct (abstract_env_ext_exists X) as [[Σ hΣ]].
        specialize (H _ hΣ) as [tyh].
        (Equations.Prop.DepElim.depelim tyh). eapply absurd. intros.
        pose proof (abstract_env_ext_irr _ wfΣ hΣ). now subst Σ0.
      - destruct (abstract_env_ext_exists X) as [[Σ hΣ]].
        specialize (H _ hΣ) as [tyh].
        erewrite <- abstract_env_ext_wf_universeb_correct in absurd; tea.
        eapply absurd. (Equations.Prop.DepElim.depelim tyh).
        now move/wf_universe_reflect: wfl.
    Qed.
  End check_primitive.

  Lemma chop_firstn_skipn {A} n (l : list A) : chop n l = (firstn n l, skipn n l).
  Proof using Type.
    induction n in l |- *; destruct l; simpl; auto.
    now rewrite IHn skipn_S.
  Qed.

  Lemma ctx_inst_wt Σ Γ s Δ : ctx_instE Σ Γ s Δ -> All (welltypedE Σ Γ) s.
  Proof using Type.
    induction 1; try constructor; auto.
    now exists t.
  Qed.

  (** A case on a coinductive type whose [ci_cofix_nondep] flag is set, the flag a
      cofixpoint scrutinee unfolds under, is allowed only when its return type does
      not mention the scrutinee, variable 0 of the predicate context.
      (Re-synced from integ-all7's [PCUICTypeChecker], BET-339; integ-all8 1a92b56c has the same file.) *)
  Definition check_nondep_cofinite (ci : case_info) (mdecl : mutual_inductive_body)
    (p : predicate term)
    : typing_result_comp
        (is_true (isCoFinite (ind_finite mdecl) ==>
                  (ci.(ci_cofix_nondep) ==>
                   on_free_vars (strengthenP 0 1 xpredT) p.(preturn)))) :=
    if isCoFinite (ind_finite mdecl) ==>
       (ci.(ci_cofix_nondep) ==> on_free_vars (strengthenP 0 1 xpredT) p.(preturn))
      as b return typing_result_comp (is_true b)
    then Checked_comp eq_refl
    else TypeError_comp (Msg "Dependent case on coinductive") diff_false_true.

  (** On a coinductive [stream], [match s return s = s with ... end] is refused when
      the flag is set and accepted when it is unset; a return type that mentions only
      an outer variable is accepted either way. *)
  Lemma check_nondep_cofinite_stream :
    let stream := mkInd (MPfile [], "stream") 0 in
    let eq_ind := mkInd (MPfile [], "eq") 0 in
    let mdecl := {| ind_finite := CoFinite; ind_npars := 0; ind_params := [];
                    ind_bodies := []; ind_universes := Monomorphic_ctx; ind_variance := None |} in
    let ci (nondep : bool) := {| ci_ind := stream; ci_npar := 0; ci_relevance := Relevant;
                                 ci_cofix_nondep := nondep |} in
    let pred (ret : term) := {| pparams := []; puinst := [];
                       pcontext := [vass (mkBindAnn nAnon Relevant) (tInd stream [])];
                       preturn := ret |} in
    let dep := pred (mkApps (tInd eq_ind []) [tInd stream []; tRel 0; tRel 0]) in
    match check_nondep_cofinite (ci true) mdecl dep with
    | TypeError_comp e _ => e = Msg "Dependent case on coinductive"
    | NotEnoughFuel_comp _ => False
    | Checked_comp _ => False
    end /\
    match check_nondep_cofinite (ci false) mdecl dep with
    | TypeError_comp _ _ => False
    | NotEnoughFuel_comp _ => False
    | Checked_comp _ => True
    end /\
    match check_nondep_cofinite (ci true) mdecl (pred (tRel 1)) with
    | TypeError_comp _ _ => False
    | NotEnoughFuel_comp _ => False
    | Checked_comp _ => True
    end.
  Proof using Type.
    vm_compute. split; [reflexivity | split; exact I].
  Qed.

  Equations infer (Γ : context) (HΓ : forall Σ (wfΣ : abstract_env_ext_rel X Σ), ∥ wf_localE Σ Γ ∥) (t : term)
  : check_result ({ A : term & forall Σ (wfΣ : abstract_env_ext_rel X Σ), ∥ Σ ;;; Γ |-E t ▹ A ∥ }) by struct t :=

  infer Γ HΓ (tRel n)
    with inspect (nth_error Γ n) := {
    | exist (Some c) e => ret ((lift0 (S n)) (decl_type c); _) ;
    | exist None e => raise (UnboundRel n)
    } ;

  infer Γ HΓ (tVar n) := raise (UnboundVar n) ;

  infer Γ HΓ (tEvar ev _) := raise (UnboundEvar ev) ;

  infer Γ HΓ (tSort s) with inspect (@abstract_env_ext_wf_sortb _ _ _ _ X s) := {
    | exist true _ := ret (tSort (Sort.super s);_) ;
    | exist false _ := raise (Msg ("Sort contains an undeclared level " ^ string_of_sort s))
  } ;

  infer Γ HΓ (tProd na A B) :=
    s1 <- infer_type infer Γ HΓ A ;;
    check_eq_true (relevance_of_sort s1.π1 == na.(binder_relevance)) (Msg "Wrong relevance") ;;
    s2 <- infer_type infer (Γ,,vass na A) _ B ;;
    Checked_c (tSort (Sort.sort_of_product s1.π1 s2.π1);_) ;

  infer Γ HΓ (tLambda na A t) :=
    infer_isTypeRel infer Γ HΓ A na.(binder_relevance) ;;
    B <- infer (Γ ,, vass na A) _ t ;;
    ret (tProd na A B.π1; _);

  infer Γ HΓ (tLetIn n b b_ty b') :=
    infer_isTypeRel infer Γ HΓ b_ty n.(binder_relevance) ;;
    bdcheck infer Γ HΓ b b_ty _ ;;
    b'_ty <- infer (Γ ,, vdef n b b_ty) _ b' ;;
    ret (tLetIn n b b_ty b'_ty.π1; _) ;

  infer Γ HΓ (tApp t u) :=
    ty <- infer Γ HΓ t ;;
    (* Refused without a proof that the term is ill-typed (plan row T8 taken as Refused_c, stream lead
       2026-10-29, FRAC-approved). This costs completeness, not soundness, and is acceptable only while no
       r188 object reaches this path; the all-76 run checks each object for it, and if one lands here T8
       returns as a row. EtaK7 finding (EtaK7-inventory.md): base's failure proof at this site needs only
       bidirectional uniqueness up to [red] ([infering_prod_infering]), not "not ≤ Π"; a later reader can
       switch back to [TypeError_c] when that fact holds over E (T2b/T6). *)
    pi <-? refuse_of_comp (reduce_to_prod Γ ty.π1 _) ;;
    bdcheck infer Γ HΓ u pi.π2.π1 _ ;;
    ret (subst10 u pi.π2.π2.π1; _) ;

  infer Γ HΓ (tConst cst u)
    with inspect (abstract_env_lookup X cst) := {
    | exist (Some (ConstantDecl d)) HH =>
        check_consistent_instance d.(cst_universes) _ u ;;
        let ty := subst_instance u d.(cst_type) in
        ret (ty; _)
    | _ => raise (UndeclaredConstant cst)
    } ;

  infer Γ HΓ (tInd ind u) :=
    d <- lookup_ind_decl ind ;;
    check_consistent_instance d.π1.(ind_universes) _ u ;;
    let ty := subst_instance u d.π2.π1.(ind_type) in
    ret (ty; _) ;

  infer Γ HΓ (tConstruct ind k u) with lookup_ind_decl ind := {
    | TypeError_c e absurd := raise e ;
    | Refused_c e := Refused_c e ;
    | Checked_c (mdecl;(idecl;decl))
        with inspect (nth_error idecl.(ind_ctors) k) := {
    | exist (Some cdecl) HH :=
      check_consistent_instance mdecl.(ind_universes) _ u ;;
      ret (type_of_constructor mdecl cdecl (ind, k) u; _)
    | exist None _ := raise (UndeclaredConstructor ind k)
  }};

  infer Γ HΓ (tCase ci p c brs) :=
    cty <- infer Γ HΓ c ;;
    (* Refused without a proof that the term is ill-typed (plan row T8 taken as Refused_c, stream lead
       2026-10-29, FRAC-approved). This costs completeness, not soundness, and is acceptable only while no
       r188 object reaches this path; the all-76 run checks each object for it, and if one lands here T8
       returns as a row. EtaK7 finding (EtaK7-inventory.md): base's failure proof at this site needs only
       bidirectional uniqueness up to [red] ([infering_unique], with [closed_red_confluence] and
       [invert_red_mkApps_tInd]), not "not ≤ Ind"; a later reader can switch back to [TypeError_c] when
       that fact holds over E (T2b/T6). *)
    I <-? refuse_of_comp (reduce_to_ind Γ cty.π1 _) ;;
    (*let (ind';(u;(args;H))) := I in*)
    let ind' := I.π1 in let u := I.π2.π1 in let args := I.π2.π2.π1 in
    check_eq_true (eqb ci.(ci_ind) ind')
                  (* bad case info *)
                  (NotConvertible X Γ (tInd ci u) (tInd ind' u)) ;;
    d <- lookup_ind_decl ci.(ci_ind) ;;
    (*let (mdecl;(idecl;isdecl)):= d in*)
    let mdecl := d.π1 in let idecl := d.π2.π1 in let isdecl := d.π2.π2 in
    check_coind <- check_of_comp (check_nondep_cofinite ci mdecl p) ;;
    check_eq_true (eqb (ind_npars mdecl) ci.(ci_npar))
                  (Msg "not the right number of parameters") ;;
    (* let '(params, indices) := chop ci.(ci_npar) args in *)
    let chop_args := chop ci.(ci_npar) args
    in let params := chop_args.1 in let indices := chop_args.2 in
    cu <- check_consistent_instance (ind_universes mdecl) _ p.(puinst) ;;
    check_eq_true (abstract_env_compare_global_instance _ X Cumul (IndRef ind') #|args| u p.(puinst))
      (Msg "invalid universe annotation on case, not larger than the discriminee's universes") ;;
    wt_params <- check_inst infer Γ HΓ (List.rev (smash_context [] (ind_params mdecl))@[p.(puinst)]) _ _ p.(pparams) ;;
    eq_params <- check_ws_cumul_pb_terms Γ params p.(pparams) _ _ ;;
    let pctx := case_predicate_context ci.(ci_ind) mdecl idecl p in
    check_wfpctx_conv <- check_alpha_ws_cumul_ctx p.(pcontext) (ind_predicate_context ci mdecl idecl) ;;
    let isty : forall Σ (wfΣ : abstract_env_ext_rel X Σ), ∥ isTypeE Σ Γ (mkApps (tInd ci p.(puinst)) (p.(pparams) ++ indices)) ∥ := _ in
    let wfp : ∥ wf_predicate mdecl idecl p ∥ := _ in
    ps <- infer_type infer (Γ ,,, pctx) _ p.(preturn) ;;
    check_is_allowed_elimination ps.π1 _ (ind_kelim idecl);;
    check_eq_true (relevance_of_sort ps.π1 == ci.(ci_relevance)) (Msg "Wrong relevance") ;;
    let ptm := it_mkLambda_or_LetIn pctx p.(preturn) in
    check_brs <- check_branches infer Γ HΓ ps.π1 ci mdecl idecl p indices isdecl isty
      _ _ _ 0 idecl.(ind_ctors) brs _ ;;
      ret (mkApps ptm (indices ++ [c]); _) ;

  infer Γ HΓ (tProj p c) with lookup_ind_decl p.(proj_ind) := {
    | TypeError_c e absurd := raise e ;
    | Refused_c e := Refused_c e ;
    | Checked_c (mdecl;(idecl;decl))
      with inspect (nth_error idecl.(ind_projs) p.(proj_arg)) := {
        | exist None _ := raise (Msg "projection not found") ;
        | exist (Some pdecl) HH =>
            c_ty <- infer Γ HΓ c ;;
            (* Refused without a proof that the term is ill-typed (plan row T8 taken as Refused_c, stream
               lead 2026-10-29, FRAC-approved). This costs completeness, not soundness, and is acceptable
               only while no r188 object reaches this path; the all-76 run checks each object for it, and
               if one lands here T8 returns as a row. EtaK7 finding (EtaK7-inventory.md): base's failure
               proof at this site needs only bidirectional uniqueness up to [red] ([infering_unique], with
               [closed_red_confluence] and [invert_red_mkApps_tInd]), not "not ≤ Ind"; a later reader can
               switch back to [TypeError_c] when that fact holds over E (T2b/T6). *)
            I <-? refuse_of_comp (reduce_to_ind Γ c_ty.π1 _) ;;
            (*let (ind';(u;(args;H))) := I in*)
            let ind' := I.π1 in let u := I.π2.π1 in let args := I.π2.π2.π1 in
            check_eq_true (eqb p.(proj_ind) ind')
                          (NotConvertible X Γ (tInd p.(proj_ind) u) (tInd ind' u)) ;;
            check_eq_true (ind_npars mdecl =? p.(proj_npars))
                          (Msg "not the right number of parameters") ;;
            let ty := pdecl.(proj_type) in
            ret (subst0 (c :: List.rev args) (subst_instance u ty); _)
    }};

  infer Γ HΓ (tFix mfix n)
    with inspect (nth_error mfix n) := {
    | exist None _ := raise (IllFormedFix mfix n) ;
    | exist (Some decl) Hnth :=
      wf_types <- check_mfix_types infer Γ HΓ mfix ;;
      wf_bodies <- check_mfix_bodies infer Γ HΓ mfix _ (fix_context mfix) _ ;;
      refuse_or (abstract_env_fixguard X Γ mfix) (Msg "Unguarded fixpoint") (fun guarded =>
      wffix <- check_of_comp (check_wf_fixpoint Γ mfix wf_types) ;;
      ret (dtype decl; _)) };

  infer Γ HΓ (tCoFix mfix n)
    with inspect (nth_error mfix n) := {
    | exist None _ := raise (IllFormedFix mfix n) ;
    | exist (Some decl) Hnth :=
      wf_types <- check_mfix_types infer Γ HΓ mfix ;;
      wf_bodies <- check_mfix_bodies infer Γ HΓ mfix _ (fix_context mfix) _ ;;
      refuse_or (abstract_env_cofixguard X Γ mfix) (Msg "Unguarded cofixpoint") (fun guarded =>
      wfcofix <- check_of_comp (check_wf_cofixpoint Γ mfix wf_types) ;;
      ret (dtype decl; _))
    };

  infer Γ HΓ (tPrim p) with inspect (abstract_primitive_constant X p.π1) :=
    { | exist None _ := raise (Msg "primitive type is not registered in the environment");
      | exist (Some prim_ty) eqp with inspect (abstract_env_lookup X prim_ty) := {
        | exist (Some (ConstantDecl d)) HH =>
            let ty := d.(cst_type) in
            inv <- check_primitive_invariants (prim_val_tag p) d ;;
            ty <- check_primitive_typing infer Γ HΓ p ;;
            ret (prim_type p prim_ty; _)
        | _ => raise (UndeclaredConstant prim_ty)
        }
    }.

  (* tRel *)
  Next Obligation. intros; sq; now econstructor. Qed.
  Next Obligation. destruct (abstract_env_ext_exists X) as [[Σ wfΣ]].
                   specialize_Σ wfΣ; sq; now inversion X1. Qed.
  (* tVar *)
  Next Obligation. destruct (abstract_env_ext_exists X) as [[Σ wfΣ]].
                   specialize_Σ wfΣ; sq; now inversion X1. Qed.
  (* tEvar *)
  Next Obligation. destruct (abstract_env_ext_exists X) as [[Σ wfΣ]].
                   specialize_Σ wfΣ; sq; now inversion X1. Qed.
  (* tSort *)
  Next Obligation.
    specialize_Σ wfΣ; sq.
    symmetry in e.
    erewrite <- abstract_env_ext_wf_sortb_correct in e; eauto.
    move: e => /wf_sort_reflect e.
    sq; econstructor; tas.
  Qed.
  Next Obligation.
    destruct (abstract_env_ext_exists X) as [[Σ wfΣ]].
    specialize_Σ wfΣ; sq.
    inversion X1 ; subst. erewrite <- abstract_env_ext_wf_sortb_correct in e0; eauto.
    move: H0 e0 => /wf_sort_reflect -> //.
  Qed.
  (* tProd *)
  Next Obligation.
    (* intros Γ HΓ t na A B Heq_t [s ?];  *)
    pose proof (heΣ _ wfΣ) as [heΣ]. specialize_Σ wfΣ.
    sq; econstructor ; tea.
    apply eqb_eq in i as <-.
    now eapply infering_sort_isTypeRel.
  Qed.
  Next Obligation.
    (* intros Γ HΓ t na A B Heq_t [s1 ?] [s2 ?]; *)
    cbn. specialize_Σ wfΣ. sq. econstructor; try eassumption.
    apply eqb_eq in i as <-.
    repeat (eexists; tea).
  Qed.
  Next Obligation.
    destruct (abstract_env_ext_exists X) as [[Σ wfΣ]].
    specialize_Σ wfΣ; sq. inversion X1; subst. apply absurd.
    eexists. intros. sq. erewrite (abstract_env_ext_irr _ _ wfΣ); eauto.
    Unshelve. all: eauto.
  Qed.
  Next Obligation.
    destruct (abstract_env_ext_exists X) as [[Σ wfΣ]].
    pose (hΣ _ wfΣ). specialize_Σ wfΣ; sq.
    inversion X1; subst. apply absurd.
    case: eqb_spec => i //; exfalso; apply i; clear i.
    apply lift_sorting_forget_univ in X3.
    apply lift_sorting_lift_typing in X3; tas.
    eapply isTypeRel_unique; tea.
    now eapply infering_sort_isTypeRel.
  Qed.
  Next Obligation.
    destruct (abstract_env_ext_exists X) as [[Σ wfΣ]].
    specialize_Σ wfΣ; sq. inversion X1; subst. apply absurd.
    eexists. intros. sq. unshelve erewrite (abstract_env_ext_irr _ _ wfΣ); eauto.
    now eapply unlift_TypUniv.
  Qed.
  (* tLambda *)
  Next Obligation.
    (* intros Γ HΓ t0 na A t Heq_t [s ?]; *)
    pose proof (heΣ _ wfΣ) as [heΣ]. specialize_Σ wfΣ.
    sq; econstructor; tea.
  Qed.
  Next Obligation.
    (* intros Γ HΓ t0 na A t Heq_t [s ?] [B ?]; *)
      cbn; pose proof (heΣ _ wfΣ) as [heΣ]. specialize_Σ wfΣ.
      sq; econstructor; tas.
      apply lift_typing_lift_sorting; eauto.
  Qed.
  Next Obligation.
    destruct (abstract_env_ext_exists X) as [[Σ wfΣ]].
    specialize_Σ wfΣ; sq. inversion X1; subst. apply absurd.
    eexists. intros. sq. erewrite (abstract_env_ext_irr _ _ wfΣ); eauto.
    Unshelve. all: eauto.
  Qed.
  Next Obligation.
    destruct (abstract_env_ext_exists X) as [[Σ wfΣ]].
    pose proof (heΣ _ wfΣ) as [heΣ].
    specialize_Σ wfΣ; sq. inversion X1; subst. apply absurd.
    intros. sq. unshelve erewrite (abstract_env_ext_irr _ _ wfΣ); eauto.
    apply lift_sorting_lift_typing; eauto.
  Qed.
  (* tLetIn *)
  Next Obligation.
    specialize_Σ wfΣ.
    sq.
    now eapply isTypeRel_isType.
  Qed.
  Next Obligation.
    (* intros Γ HΓ t n b b_ty b' Heq_t [? ?] H0; *)
    pose proof (heΣ _ wfΣ) as [heΣ]. specialize_Σ wfΣ ; sq.
    econstructor ; tea.
    apply isTypeRel_isType in s as s'.
    destruct s as [_ s].
    split; tas; cbn.
    apply checking_typing ; eauto.
  Qed.
  Next Obligation.
    pose proof (heΣ _ wfΣ) as [heΣ].
    cbn; specialize_Σ wfΣ; sq; econstructor; tas.
    eapply lift_typing_lift_sorting in s as [_ s]; auto.
    split; tas.
  Qed.
  Next Obligation.
    destruct (abstract_env_ext_exists X) as [[Σ wfΣ]].
    specialize_Σ wfΣ; sq. inversion X1; subst. apply absurd.
    eexists. intros. sq. erewrite (abstract_env_ext_irr _ _ wfΣ); eauto.
    Unshelve. all: eauto.
  Qed.
  Next Obligation.
    destruct (abstract_env_ext_exists X) as [[Σ wfΣ]].
    specialize_Σ wfΣ; sq. inversion X1; subst. apply absurd.
    destruct X2 as (X2 & _); cbn in X2.
    intros. sq. unshelve erewrite (abstract_env_ext_irr _ _ wfΣ); eauto.
  Qed.
  Next Obligation.
    destruct (abstract_env_ext_exists X) as [[Σ wfΣ]].
    pose proof (heΣ _ wfΣ) as [heΣ].
    specialize_Σ wfΣ; sq. inversion X1; subst. apply absurd.
    apply lift_sorting_lift_typing in X2; auto.
    apply lift_sorting_forget_body in X2.
    intros. sq. unshelve erewrite (abstract_env_ext_irr _ _ wfΣ); eauto.
  Qed.
  (* tApp *)
  Next Obligation.
    cbn in *. pose proof (heΣ _ wfΣ) as [heΣ].
    specialize_Σ wfΣ ; sq.
    eapply validity_wf ; eauto.
    sq.
    now apply infering_typing.
  Qed.
  Next Obligation.
    cbn in *. pose proof (heΣ _ wfΣ) as [heΣ].
    specialize_Σ wfΣ ; sq.
    eapply infering_typing, type_reduction_closed, validity in X3.
    2-4: eauto.
    apply isType_tProd in X3 as (X3 & _).
    now apply lift_sorting_forget_rel in X3.
  Qed.
  Next Obligation.
    cbn in *; specialize_Σ wfΣ ; sq.
    econstructor ; tea.
    econstructor ; tea.
    now apply closed_red_red.
  Qed.
  Next Obligation.
    cbn in *. apply absurd; intros.
    pose proof (heΣ _ wfΣ) as [heΣ]. specialize_Σ wfΣ ; sq.
    inversion X1 ; subst.
    assert (is_open_term Γ A).
    {
      apply infering_prod_typing, type_is_open_term in X6 ; eauto.
      now move : X6 => /= /andP [].
    }
    eapply infering_prod_prod in X6 as (A'&B'&[]).
    4: econstructor.
    all: eauto.
    2: now eapply closed_red_red.
    inversion X7 ; subst.
    (* CANONICAL SWITCH, consumer site (found by the compile, missed by the name sweep: base used
       [transitivity] on [cumulAlgo] directly): the argument's check [u ◃ A] carries a [JoinE] premise;
       scoped back by [JoinE_ws_cumul_pbE]: the context closed by [HΓ], the argument's inferred type open by
       its typing ([infering_typing], [type_is_open_term]), the domain [A] open by the assertion above. *)
    eapply checkE_Cumul_ws; [eassumption|].
    pose proof (wfE_ClosedBodies Σ.1 (wfΣ := wf_extE_wfE Σ heΣ)) as cbΣ.
    transitivity A.
    + eapply JoinE_ws_cumul_pbE; [ | | eassumption | eassumption].
      * exact (wf_local_closed_contextE HΓ).
      * eapply type_is_open_term; eapply infering_typing; eauto.
    + etransitivity.
      2: now eapply red_ws_cumul_pb_inv.
      now eapply red_ws_cumul_pb.
  Qed.
  (* base's failure obligation of [reduce_to_prod] ([infering_prod_infering]) is deleted: refusal above *)
  Next Obligation.
    destruct (abstract_env_ext_exists X) as [[Σ wfΣ]].
    cbn in *.
    pose proof (heΣ _ wfΣ) as [heΣ]. specialize_Σ wfΣ ; sq.
    inversion X1 ; subst. apply absurd. inversion X2.
    eexists. intros. erewrite (abstract_env_ext_irr _ _ wfΣ); eauto.
    Unshelve. eauto.
  Qed.

  (* tConst *)
  Next Obligation.
    pose proof (heΣ _ wfΣ) as [heΣ]. specialize_Σ wfΣ ; sq.
    eapply global_uctx_invariants_ext.
    symmetry in HH. erewrite <- abstract_env_lookup_correct' in HH; eauto.
    now apply (weaken_lookup_on_global_env' _ _ _ (heΣ : wfE _) HH).
  Qed.
  Next Obligation.
    pose proof (heΣ _ wfΣ) as [heΣ]. specialize_Σ wfΣ ; sq.
    constructor; try assumption.
    symmetry in HH. erewrite <- abstract_env_lookup_correct' in HH; eauto.
    eapply declared_constant_from_gen; eauto.
  Qed.
  Next Obligation.
    apply absurd; intros. pose proof (heΣ _ wfΣ) as [heΣ]. specialize_Σ wfΣ ; sq.
    erewrite <- abstract_env_lookup_correct' in HH; eauto.
    inversion X1. destruct (hΣ _ wfΣ).
    unshelve eapply declared_constant_to_gen in isdecl; eauto.
    unfold declared_constant_gen in isdecl.
    rewrite <- HH in isdecl. inversion isdecl. now subst.
  Qed.
  Next Obligation.
    destruct (abstract_env_ext_exists X) as [[Σ wfΣ]].
    cbn in *.
    pose proof (heΣ _ wfΣ) as [heΣ]. specialize_Σ wfΣ ; sq.
    inversion X1 ; subst. erewrite <- abstract_env_lookup_correct' in e0; eauto.
    destruct (hΣ _ wfΣ). unshelve eapply declared_constant_to_gen in isdecl; eauto.
    rewrite isdecl in e0.
    congruence.
  Qed.
  Next Obligation.
    destruct (abstract_env_ext_exists X) as [[Σ wfΣ]].
    cbn in *.
    pose proof (heΣ _ wfΣ) as [heΣ]. specialize_Σ wfΣ ; sq.
    inversion X1 ; subst. erewrite <- abstract_env_lookup_correct' in e0; eauto.
    destruct (hΣ _ wfΣ). unshelve eapply declared_constant_to_gen in isdecl; eauto.
    rewrite isdecl in e0.
    congruence.
  Qed.

  (* tInd *)
  Next Obligation.
    cbn in *. pose proof (heΣ _ wfΣ) as [heΣ]. specialize_Σ wfΣ ; sq.
    eapply global_uctx_invariants_ext.
    destruct (hΣ _ wfΣ). unshelve eapply declared_inductive_to_gen in X1; eauto.
    eapply (weaken_lookup_on_global_env' _ _ _ (heΣ : wfE _) (proj1 X1)).
  Qed.
  Next Obligation.
    cbn in *; specialize_Σ wfΣ ; sq; econstructor; eassumption.
  Qed.
  Next Obligation.
    apply absurd. intros. cbn in *. specialize_Σ wfΣ ; sq.
    inversion X1 ; subst.
    destruct (hΣ _ wfΣ). unshelve eapply declared_inductive_to_gen in isdecl, X3; eauto.
    epose proof (H := declared_inductive_unique_sig isdecl X3).
    now injection H.
  Qed.
  Next Obligation.
    destruct (abstract_env_ext_exists X) as [[Σ wfΣ]].
    cbn in *. specialize_Σ wfΣ ; sq.
    inversion X1 ; subst. apply absurd.
    do 2 eexists.  intros. erewrite (abstract_env_ext_irr _ _ wfΣ); eauto.
    Unshelve. eauto.
  Qed.

  (* tConstruct *)
  Next Obligation.
    cbn in *. pose proof (heΣ _ wfΣ) as [heΣ]. specialize_Σ wfΣ ; sq.
    eapply global_uctx_invariants_ext.
    destruct (hΣ _ wfΣ). unshelve eapply declared_inductive_to_gen in decl; eauto.
    eapply (weaken_lookup_on_global_env' _ _ _ (heΣ : wfE _) (proj1 decl)).
  Qed.
  Next Obligation.
    cbn in *. pose proof (heΣ _ wfΣ) as [heΣ]. specialize_Σ wfΣ ; sq.
    econstructor; tea. split ; tea.
    now symmetry.
  Qed.
  Next Obligation.
    apply absurd. intros; cbn in *. specialize_Σ wfΣ ; sq.
    inversion X1 ; subst.
    destruct (hΣ _ wfΣ). unshelve eapply declared_inductive_to_gen in decl; eauto.
    unshelve eapply declared_constructor_to_gen in isdecl; eauto.
    epose proof (H := declared_inductive_unique_sig isdecl decl).
    now injection H.
  Qed.
  Next Obligation.
    destruct (abstract_env_ext_exists X) as [[Σ wfΣ]].
    cbn in *. specialize_Σ wfΣ ; sq.
    inversion X1 ; subst.
    destruct (hΣ _ wfΣ). unshelve eapply declared_constructor_to_gen in isdecl; eauto.
    unshelve eapply declared_inductive_to_gen in decl; eauto.
    epose proof (H := declared_inductive_unique_sig isdecl decl).
    injection H.
    intros ; subst.
    destruct isdecl.
    cbn in *.
    congruence.
  Qed.
  Next Obligation.
    destruct (abstract_env_ext_exists X) as [[Σ wfΣ]].
    cbn in *. specialize_Σ wfΣ ; sq.
    inversion X1 ; subst. apply absurd.
    do 2 eexists. intros. erewrite (abstract_env_ext_irr _ _ wfΣ); eauto.
    exact isdecl.
    Unshelve. eauto.
  Qed.

  (* tCase *)
  Next Obligation.
    cbn in *. pose proof (heΣ _ wfΣ) as [heΣ]. specialize_Σ wfΣ ; sq.
    eapply infering_typing, validity in X0 as (_ & ? & ? & _); eauto.
    eexists; eauto using validity_wf.
  Qed.
  Next Obligation.
    cbn in *. pose proof (heΣ _ wfΣ) as [heΣ]. specialize_Σ wfΣ ; sq.
    eapply global_uctx_invariants_ext.
    destruct (hΣ _ wfΣ). unshelve eapply declared_inductive_to_gen in X1; eauto.
    eapply (weaken_lookup_on_global_env' _ _ _ (heΣ : wfE _) (proj1 X1)).
  Qed.
  Next Obligation.
    rewrite List.rev_involutive.
    cbn in *. pose proof (heΣ _ wfΣ) as [heΣ]. specialize_Σ wfΣ ; sq.
    eapply wf_rel_weak ; eauto.
    rewrite subst_instance_smash ; eapply wf_local_smash_context.
    eapply on_minductive_wf_params; eauto.
    now destruct X1.
  Qed.
  Next Obligation.
    eapply assumption_context_rev.
    apply assumption_context_subst_instance, smash_context_assumption_context; constructor.
  Qed.
  Next Obligation.
    cbn in *. pose proof (heΣ _ wfΣ) as [heΣ]. specialize_Σ wfΣ ; sq.
    apply eqb_eq in i. subst I.
    apply eqb_eq in i0.
    rewrite chop_firstn_skipn -i0 /=.
    eapply type_reduction_closed, validity in X4.
    2: now eapply infering_typing.
    eapply isType_mkApps_Ind_inv in X4 as [pars' [args' []]]; eauto.
    eapply spine_subst_wt_terms in s.
    eapply All_impl; tea. intros ? []; auto. now exists x0.
  Qed.

  Next Obligation.
    cbn in *. specialize_Σ wfΣ; sq.
    now eapply ctx_inst_wt.
  Qed.

  Next Obligation.
    (*TODO: factor*)
    cbn in *. pose proof (heΣ _ wfΣ) as [heΣ]. specialize_Σ wfΣ ; sq.
    apply eqb_eq in i. subst I.
    eapply eqb_eq in i0.
    rewrite chop_firstn_skipn -i0 /=.
    eapply type_reduction_closed, validity in X4.
    2: now eapply infering_typing.
    eapply isType_mkApps_Ind_inv in X4 as [pars [argsub []]]; eauto.
    rewrite subst_instance_smash /= in wt_params.
    eapply ctx_inst_smash in wt_params.
    unshelve epose proof (ctx_inst_spine_subst _ wt_params).
    { eapply weaken_wf_local; eauto. eapply on_minductive_wf_params; eauto.
      now destruct X1. }
    eapply has_sort_isType, isType_mkApps_Ind_smash; tea.
    rewrite subst_instance_app List.rev_app_distr smash_context_app_expand.
    have wf_ctx : wf_localE Σ
      (Γ,,, smash_context [] (ind_params d)@[puinst p],,,
      expand_lets_ctx (ind_params d)@[puinst p]
       (smash_context [] (ind_indices X0)@[puinst p])).
    { eapply wf_local_expand_lets. eapply wf_local_smash_end.
      rewrite -app_context_assoc. eapply weaken_wf_local; eauto.
      rewrite -subst_instance_app_ctx.
      now eapply (on_minductive_wf_params_indices_inst X1). }
      match goal with [ H : ind_npars d = _ |- _ ] =>
      rewrite chop_firstn_skipn -H /= in eq_params *
      end.
    eapply spine_subst_app => //.
    * len. rewrite -(All2_length eq_params).
      now rewrite -(declared_minductive_ind_npars X1).
    * len.
      rewrite skipn_all_app_eq //.
      eapply spine_subst_smash in s0.
      pose proof (subslet_length s0). len in H. len.
      now eapply spine_subst_smash.
    * len.
      eapply spine_subst_smash in s0.
      rewrite skipn_all_app_eq.
      pose proof (subslet_length s0). len in H. len.
      rewrite firstn_app.
      rewrite (subslet_length s0). len. rewrite Nat.sub_diag /= app_nil_r.
      pose proof (subslet_length s0). len in H. rewrite -H.
      rewrite firstn_rev Nat.sub_diag skipn_0.
      eapply spine_subst_cumul; tea.
      eapply smash_context_assumption_context; pcuic.
      do 2 eapply assumption_context_subst_context.
      eapply assumption_context_lift_context.
      apply smash_context_assumption_context; pcuic.
      eapply wf_local_smash_end. eapply substitution_wf_local. exact s.
      rewrite -app_context_assoc -subst_instance_app_ctx.
      eapply weaken_wf_local; eauto. eapply on_minductive_wf_params_indices_inst; tea.
      eapply spine_subst_smash in X4. eapply substitution_wf_local. exact X4.
      eapply wf_local_expand_lets, wf_local_smash_end.
      rewrite -app_context_assoc -subst_instance_app_ctx.
      eapply weaken_wf_local; eauto. eapply on_minductive_wf_params_indices_inst; tea.
      rewrite -(subst_context_smash_context _ _ []).
      rewrite -(spine_subst_inst_subst X4).
      rewrite - !smash_context_subst /= !subst_context_nil.
      erewrite <- compare_global_instance_correct in i1; eauto.
      2: { eapply consistent_instance_ext_wf; eauto. }
      2: { eapply consistent_instance_ext_wf; eauto. }
      eapply (inductive_cumulative_indices X1); tea.
  Qed.

  Obligation Tactic := idtac.
  Next Obligation.
    intros. simpl in *. clearbody isty.
    destruct cty as [A cty]. cbn in *.
    subst ind' u args mdecl idecl isdecl.
    destruct I as [ind' [u [args ?]]].
    destruct d as [mdecl [idecl isdecl]].
    cbn in *.
    destruct (abstract_env_ext_exists X) as [[Σ wfΣ]].
    pose proof (heΣ _ wfΣ) as [heΣ].
    cbn in *. specialize_Σ wfΣ ; sq.
    apply eqb_eq in i. subst ind'.
    eapply eqb_eq in i0.
    eapply eq_context_gen_wf_predicate; tea.
    rewrite -(All2_length eq_params).
    subst params chop_args.
    eapply infering_typing, type_reduction_closed, validity,
      isType_mkApps_Ind_inv in cty as [pars [argsub []]]; eauto.
    now rewrite chop_firstn_skipn /=.
  Qed.

  Next Obligation.
    intros.
    pose proof (heΣ _ wfΣ) as [heΣ].
    cbn in *. specialize_Σ wfΣ ; sq.
    now eapply wf_case_predicate_context.
  Qed.

  Next Obligation.
    intros. simpl in *.
    clearbody isty wfp.
    destruct ps as [u' pty] ; cbn.
    pose proof (heΣ _ wfΣ) as [heΣ].
    cbn in *. specialize_Σ wfΣ ; sq.
    eapply isType_Sort_inv, validity, infering_sort_typing.
    3: eapply wf_case_predicate_context.
    all: eauto.
  Qed.

  Next Obligation.
    intros. now sq.
  Qed.

  Next Obligation.
    intros. cbn in *.
    destruct ps ; cbn in *.
    cbn in *. specialize_Σ wfΣ ; now sq.
  Qed.

  Next Obligation.
    intros. cbn in *.
    destruct ps ; cbn in *.
    cbn in *. specialize_Σ wfΣ ; now sq.
  Qed.

  Next Obligation.
    intros. cbn in *.
    assumption.
  Qed.

  Next Obligation.
    intros; cbn in *. clearbody isty wfp.
    pose proof (heΣ _ wfΣ) as [heΣ].
    cbn in *. specialize_Σ wfΣ ; sq.
    eapply forall_nth_error_Alli.
    now auto.
  Qed.

  Next Obligation.
    intros; clearbody isty wfp. cbn.
    destruct cty as [A cty].
    subst ind' u args mdecl idecl isdecl.
    destruct I as [ind' [u [args s]]].
    destruct d as [mdecl [idecl isdecl]].
    destruct ps as [ps ?].
    cbn in *. intros.
    pose proof (heΣ _ wfΣ) as [heΣ].
    cbn in *. specialize_Σ wfΣ ; sq.
    apply eqb_eq in i. subst ind'.
    eapply eqb_eq in i0.
    rewrite /indices /chop_args chop_firstn_skipn /=.
    assert (wf_branches idecl brs).
    {
      red. eapply All2_Forall2.
      clear - check_brs.
      induction check_brs; constructor; auto.
      destruct r0.
      solve_all.
      now eapply eq_context_gen_wf_branch.
    }
    econstructor ; eauto.
    - econstructor ; tea.
      now apply closed_red_red.
    - now eapply wf_local_rel_wf_local_bd, All_local_env_app_inv, wf_case_predicate_context.
    - now eapply eqb_eq.
    - eapply ctx_inst_typing_bd ; eauto.
      eapply ctx_inst_smash.
      now rewrite subst_instance_smash /= in wt_params.
    - erewrite <- compare_global_instance_correct in i1; eauto.
      1: { apply/wf_instanceP.
        rewrite -wf_universeb_instance_forall.
        assert (tyu : isTypeE Σ Γ (mkApps (tInd ci u) args)).
        {
          eapply isType_red.
          2: eapply s.
          now eapply validity, infering_typing.
         }
      eapply isType_wf_universes in tyu ; eauto.
      rewrite wf_universes_mkApps in tyu.
      now move: tyu => /andP []. }
      eapply consistent_instance_ext_wf; eauto.
    - rewrite /params /chop_args chop_firstn_skipn /= in eq_params.
      (* canonical case rule: parameters compared with [JoinE]; forget the scoping *)
      apply All2_ws_cumul_pbE_JoinE; exact eq_params.
    - eapply All2i_impl.
      1: eapply All2i_prod.
      1: eassumption.
      1:{
        eapply wf_case_branches_types' ; tea.
        - apply infering_sort_typing ; eauto.
          now eapply wf_case_predicate_context.
      }
      cbn ; intros ? ? ? [? []] ; intuition auto.
      now eapply wf_local_rel_wf_local_bd, All_local_env_app_inv.
  Qed.

  Next Obligation.
    intros; clearbody isty wfp.
    destruct cty as [A cty].
    subst ind' u args mdecl idecl isdecl.
    destruct I as [ind' [u [args s]]].
    destruct d as [mdecl [idecl isdecl]].
    destruct ps as [ps ?].
    cbn in *. apply absurd. intros.
    pose proof (heΣ _ wfΣ) as [heΣ].
    cbn in *. specialize_Σ wfΣ.
    edestruct X0 as [? [ty]]; clear X0; eauto.
    inversion ty ; subst.
    destruct (hΣ _ wfΣ). unshelve eapply declared_inductive_to_gen in isdecl, H3; eauto.
    eapply declared_inductive_inj in isdecl as []. 2: exact H3.
    subst. sq.
    eapply infering_ind_ind in X0 as [args'' []].
    2-3: now auto.
    2: econstructor ; tea ; now apply closed_red_red.
    eapply All2i_impl ; tea.
    cbn.
    subst.
    intuition.
  Qed.

  Next Obligation.
    intros; clearbody isty wfp.
    destruct cty as [A cty].
    subst ind' u args mdecl idecl isdecl.
    destruct I as [ind' [u [args s']]].
    destruct d as [mdecl [idecl isdecl]].
    destruct (abstract_env_ext_exists X) as [[Σ wfΣ]].
    destruct ps as [ps ?].
    cbn in *. apply absurd.
    case: eqb_spec => _i //; exfalso; apply _i; clear _i.
    pose proof (heΣ _ wfΣ) as [heΣ].
    pose proof (hΣ _ wfΣ) as [hΣ].
    cbn in *. specialize_Σ wfΣ. sq.
    edestruct X0 as [? [ty]]; eauto.
    inversion ty ; subst.
    rewrite -H8. do 2 f_equal.
    eapply infering_sort_sort. 4: tea. all: eauto.
    { apply All_local_env_app, wf_local_bd_rel_typing; eauto. }
    relativize predctx0; tea.
    unfold pctx, predctx0.
    unshelve eapply declared_inductive_to_gen in isdecl, H3; eauto.
    now eapply declared_inductive_inj in isdecl as []; tea.
  Qed.

  Next Obligation.
    intros; clearbody isty wfp.
    destruct cty as [A cty].
    subst ind' u args mdecl idecl isdecl.
    destruct I as [ind' [u [args s']]].
    destruct d as [mdecl [idecl isdecl]].
    destruct ps as [ps ?].
    cbn in *. apply absurd. intros.
    pose proof (heΣ _ wfΣ) as [heΣ].
    cbn in *. specialize_Σ wfΣ.
    edestruct X0 as [? [ty]]; clear X0; eauto.
    inversion ty ; subst.
    destruct (hΣ _ wfΣ). unshelve eapply declared_inductive_to_gen in isdecl, H3; eauto.
    eapply declared_inductive_inj in isdecl as []. 2: exact H3.
    subst. sq.
    eapply infering_sort_sort in s as <- ; eauto.
    eapply wf_case_predicate_context; eauto.
    eapply declared_inductive_from_gen; eauto.
  Qed.

  Next Obligation.
    intros; clearbody isty wfp.
    destruct cty as [A cty].
    subst ind' u args mdecl idecl isdecl.
    destruct I as [ind' [u [args s]]].
    destruct d as [mdecl [idecl isdecl]].
    destruct (abstract_env_ext_exists X) as [[Σ wfΣ]].
    pose proof (heΣ _ wfΣ) as [heΣ].
    cbn in *. specialize_Σ wfΣ ; sq.
    edestruct X0 as [? [ty]]; clear X0; eauto.
    inversion ty ; subst.
    destruct (hΣ _ wfΣ). unshelve eapply declared_inductive_to_gen in isdecl, H3; eauto.
    eapply declared_inductive_inj in isdecl as []. 2: exact H3.
    subst.
    apply absurd.

    eexists. intros. erewrite (abstract_env_ext_irr _ _ wfΣ); eauto.
    Unshelve. all: eauto.
  Qed.

  Next Obligation.
    intros.
    destruct cty as [A cty].
    subst ind' u args mdecl idecl isdecl.
    destruct I as [ind' [u [args s]]].
    destruct d as [mdecl [idecl isdecl]].
    destruct (abstract_env_ext_exists X) as [[Σ wfΣ]].
    pose proof (heΣ _ wfΣ) as [heΣ].
    cbn in *. specialize_Σ wfΣ ; sq.
    edestruct X0 as [? [ty]]; clear X0; eauto.
    inversion ty ; subst.
    destruct (hΣ _ wfΣ). unshelve eapply declared_inductive_to_gen in isdecl, H3; eauto.
    eapply declared_inductive_inj in isdecl as []. 2: exact H3.
    subst.
    apply absurd.
    sq.
    assumption.
  Qed.

  Next Obligation.
    intros.
    destruct cty as [A cty].
    subst ind' u args mdecl idecl isdecl.
    destruct I as [ind' [u [args s]]].
    destruct d as [mdecl [idecl isdecl]].
    cbn in *. apply absurd. intros.
    pose proof (heΣ _ wfΣ) as [heΣ].
    cbn in *. specialize_Σ wfΣ.
    edestruct X0 as [? [ty]]; clear X0; eauto.
    inversion ty ; subst.
    destruct (hΣ _ wfΣ). unshelve eapply declared_inductive_to_gen in isdecl, H3; eauto.
    eapply declared_inductive_inj in isdecl as []. 2: exact H3.
    subst.
    sq.
    rewrite /params /chop_args chop_firstn_skipn /=.
    eapply infering_ind_ind in X0 as [args'' []].
    2-3: now auto.
    2: now econstructor ; tea ; eapply closed_red_red.
    subst.
    etransitivity.
    1: now eapply All2_firstn, red_terms_ws_cumul_pb_terms.
    etransitivity.
    1: now symmetry ; eapply All2_firstn, red_terms_ws_cumul_pb_terms.

    (* CANONICAL SWITCH, consumer site: the canonical case rule gives the parameters under [JoinE]; scoped
       back here by [All2_JoinE_ws_cumul_pbE_terms]: the context is closed by [HΓ], [args''] are open as
       reducts of a closed reduction ([red_terms], [red_terms_open_right]), the parameters are open by
       their typing [wt_params] ([ctx_inst_open_terms]). *)
    pose proof (wfE_ClosedBodies Σ.1 (wfΣ := _)) as cbΣ.
    match goal with hj : All2 (JoinE _ _ Conv) _ _ |- _ =>
      apply (All2_JoinE_ws_cumul_pbE_terms (Σ := Σ) (Γ := Γ)); [ | | | exact hj] end.
    - exact (wf_local_closed_contextE HΓ).
    - match goal with hr : red_terms _ _ ?a _ |- All _ (firstn _ ?a) =>
        eapply red_terms_open_left, All2_firstn, hr end.
    - exact (ctx_inst_open_terms Γ (pparams p) _ wt_params).
  Qed.

  Next Obligation.
    intros.
    destruct cty as [A cty].
    subst ind' u args mdecl idecl isdecl.
    destruct I as [ind' [u [args s]]].
    destruct d as [mdecl [idecl isdecl]].
    cbn in *. apply absurd. intros.
    pose proof (heΣ _ wfΣ) as [heΣ].
    cbn in *. specialize_Σ wfΣ.
    edestruct X0 as [? [ty]]; clear X0; eauto.
    inversion ty ; subst.
    destruct (hΣ _ wfΣ). unshelve eapply declared_inductive_to_gen in isdecl, H3; eauto.
    eapply declared_inductive_inj in isdecl as []. 2: exact H3.
    subst.
    sq.
    apply ctx_inst_bd_typing, ctx_inst_smash in X4 ; eauto.
    2: eapply weaken_wf_local, on_minductive_wf_params ; eauto.
    rewrite subst_instance_smash; eauto.
    eapply declared_minductive_from_gen; eauto.
  Qed.

  Next Obligation.
    intros.
    destruct cty as [A cty].
    subst ind' u args mdecl idecl isdecl.
    destruct I as [ind' [u [args s]]].
    destruct d as [mdecl [idecl isdecl]].
    cbn in *.
    destruct (abstract_env_ext_exists X) as [[Σ wfΣ]].
    pose proof (heΣ _ wfΣ) as [heΣ].
    cbn in *. specialize_Σ wfΣ ; sq.
    edestruct X0 as [? [ty]]; clear X0; eauto.
    inversion ty ; subst.
    destruct (hΣ _ wfΣ). unshelve eapply declared_inductive_to_gen in isdecl, H3; eauto.
    eapply declared_inductive_inj in isdecl as []. 2: exact H3.
    subst.
    apply absurd.
    erewrite <- compare_global_instance_correct; eauto.
    - eapply infering_ind_ind in X0 as [args'' []].
      2-3: now auto.
      2: now econstructor ; tea ; apply closed_red_red.
      subst.
      erewrite All2_length.
      2: eassumption.
      erewrite <- All2_length ; tea.
    - apply/wf_instanceP.
      rewrite -wf_universeb_instance_forall.
      assert (tyu : isTypeE Σ Γ (mkApps (tInd ind' u) args)).
      {
        eapply isType_red.
        2: eapply s.
        now eapply validity, infering_typing.
      }
      eapply isType_wf_universes in tyu ; eauto.
      rewrite wf_universes_mkApps in tyu.
      now move: tyu => /andP [].
    - apply infering_typing, typing_wf_universes in ty ; auto.
      move: ty => /andP [].
      rewrite {1}/wf_universes /= wf_universeb_instance_forall =>
        /andP [] /wf_instanceP; eauto.
  Qed.

  Next Obligation.
    intros.
    destruct cty as [A cty].
    subst ind' u args mdecl idecl isdecl.
    destruct I as [ind' [u [args s]]].
    destruct d as [mdecl [idecl isdecl]].
    cbn in *. apply absurd; intros.
    pose proof (heΣ _ wfΣ) as [heΣ].
    cbn in *. specialize_Σ wfΣ ; sq.
    edestruct X0 as [? [ty]]; clear X0; eauto.
    inversion ty ; subst.
    destruct (hΣ _ wfΣ). unshelve eapply declared_inductive_to_gen in isdecl, H3; eauto.
    eapply declared_inductive_inj in isdecl as []. 2: exact H3.
    now subst.
  Qed.

  Next Obligation.
    intros.
    destruct cty as [A cty].
    subst ind' u args mdecl idecl isdecl.
    destruct I as [ind' [u [args s]]].
    destruct d as [mdecl [idecl isdecl]].
    cbn in *.
    destruct (abstract_env_ext_exists X) as [[Σ wfΣ]].
    pose proof (heΣ _ wfΣ) as [heΣ].
    cbn in *. specialize_Σ wfΣ ; sq.
    edestruct X0 as [? [ty]]; clear X0; eauto.
    inversion ty ; subst.
    destruct (hΣ _ wfΣ). unshelve eapply declared_inductive_to_gen in isdecl, H3; eauto.
    eapply declared_inductive_inj in isdecl as []. 2: exact H3.
    subst.
    apply absurd.
    now apply/eqb_specT.
  Qed.

  Next Obligation.
    intros.
    destruct cty as [A cty].
    subst ind' u args mdecl idecl isdecl.
    destruct I as [ind' [u [args s]]].
    destruct d as [mdecl [idecl isdecl]].
    cbn in *.
    destruct (abstract_env_ext_exists X) as [[Σ wfΣ]].
    pose proof (heΣ _ wfΣ) as [heΣ].
    cbn in *. specialize_Σ wfΣ ; sq.
    edestruct X0 as [? [ty]]; clear X0; eauto.
    inversion ty ; subst.
    destruct (hΣ _ wfΣ). unshelve eapply declared_inductive_to_gen in isdecl, H3; eauto.
    eapply declared_inductive_inj in isdecl as []. 2: exact H3.
    subst.
    apply absurd.
    assumption.
  Qed.

  Next Obligation.
    intros.
    destruct cty as [A cty].
    destruct (abstract_env_ext_exists X) as [[Σ wfΣ]].
    pose proof (heΣ _ wfΣ) as [heΣ].
    cbn in *. specialize_Σ wfΣ ; sq.
    edestruct X0 as [? [ty]]; clear X0; eauto.
    inversion ty ; subst.
    apply absurd.
    do 2 eexists. intros; erewrite (abstract_env_ext_irr _ _ wfΣ); eauto.
    Unshelve. all: eauto.
  Qed.

  Next Obligation.
    intros.
    destruct cty as [A cty].
    subst ind' u args.
    destruct I as [ind' [u [args s]]].
    destruct (abstract_env_ext_exists X) as [[Σ wfΣ]].
    pose proof (heΣ _ wfΣ) as [heΣ].
    cbn in *. specialize_Σ wfΣ ; sq.
    edestruct X0 as [? [ty]]; clear X0; eauto.
    inversion ty ; subst.
    cbn in *.
    apply absurd.
    eapply infering_ind_ind in X0 as [? []].
    2-3: now auto.
    2: now econstructor ; tea ; apply closed_red_red.
    now apply/eqb_specT.
  Qed.

  (* base's failure obligation of [reduce_to_ind] ([infering_unique], [invert_red_mkApps_tInd]) is
     deleted: refusal at the [reduce_to_ind] call of [infer]'s tCase arm *)

  Next Obligation.
    intros.
    destruct (abstract_env_ext_exists X) as [[Σ wfΣ]].
    pose proof (heΣ _ wfΣ) as [heΣ].
    cbn in *. specialize_Σ wfΣ ; sq.
    edestruct X0 as [? [ty]]; clear X0; eauto.
    inversion ty ; subst.
    cbn in *.
    sq.
    apply absurd.
    inversion X0.
    eexists ; sq. intros ; erewrite (abstract_env_ext_irr _ _ wfΣ); eauto.
    Unshelve. all: eauto.
  Qed.

  Obligation Tactic := Program.Tactics.program_simplify ; eauto 2.

  (* tProj *)
  Next Obligation.
    pose proof (heΣ _ wfΣ) as [heΣ].
    cbn in *. specialize_Σ wfΣ ; sq.
    eapply validity_wf ; eauto. sq.
    now eapply infering_typing.
  Qed.
  Next Obligation.
    pose proof (heΣ _ wfΣ) as [heΣ].
    cbn in *. specialize_Σ wfΣ ; sq.
    pose proof (on_declared_inductive decl) as [onmib oni].
    destruct (ind_projs idecl) eqn:eq in |- * .
    { rewrite eq in HH. rewrite nth_error_nil in HH => //. }
    eapply onProjections in oni.
    move: oni (eq_sym HH).
    intros. rewrite eq in oni.
    destruct ind_ctors as [|? []] eqn:hctors => //.
    eapply inferE_Proj with (pdecl := pdecl).
    - split. split. eassumption. cbn. rewrite hctors. reflexivity.
      split. symmetry; eassumption. cbn in *.
      now apply Nat.eqb_eq.
    - cbn. destruct (ssrbool.elimT (eqb_specT p.(proj_ind) I)); [assumption|].
      econstructor ; tea.
      now apply closed_red_red.
    - eapply type_reduction_closed in X2; eauto.
      2: now apply infering_typing.
      eapply validity in X2; eauto.
      destruct (ssrbool.elimT (eqb_specT p.(proj_ind) I)); auto.
      unshelve eapply (isType_mkApps_Ind_inv _ decl _) in X2 as [parsubst [argsubst [sp sp' cu]]]; eauto.
      pose proof (Hl := PCUICContextSubst.context_subst_length2 (inst_ctx_substE sp)).
      pose proof (Hr := PCUICContextSubst.context_subst_length2 (inst_ctx_substE sp')).
      autorewrite with len in Hl, Hr.
      destruct (on_declared_inductive decl) eqn:ond.
      rewrite -o.(onNpars) -Hl.
      pose proof (o0.(onProjections)) as onps.
      assert (H : p0 :: l <> []) by discriminate.
      rewrite eq in onps.
      destruct ind_ctors as [|cs []]; auto.
      unshelve epose proof (onps.(on_projs_noidx _ _ _ _ _ _)).
      destruct (ind_indices idecl) => //.
      simpl in *.
      rewrite List.length_skipn in e.
      rewrite List.length_firstn. lia.
  Qed.
  Next Obligation.
    destruct (abstract_env_ext_exists X) as [[Σ wfΣ]].
    pose proof (heΣ _ wfΣ) as [heΣ].
    cbn in *. specialize_Σ wfΣ ; sq.
    apply absurd.
    inversion X1.
    subst.
    destruct H1 as [[] []].
    cbn in * ; subst.
    destruct (hΣ _ wfΣ). unshelve eapply declared_inductive_to_gen in decl, H; eauto.
    eapply declared_inductive_inj in decl as [-> ->]. 2: exact H.
    now eapply Nat.eqb_eq.
  Qed.
  Next Obligation.
    destruct (abstract_env_ext_exists X) as [[Σ wfΣ]].
    pose proof (heΣ _ wfΣ) as [heΣ].
    cbn in *. specialize_Σ wfΣ ; sq.
    apply absurd.
    apply/eqb_specT.
    cbn in *.
    sq.
    inversion X1.
    subst.
    eapply infering_ind_ind in X6 as [? []].
    2-3: now auto.
    2: now econstructor ; tea ; eapply closed_red_red.
    easy.
  Qed.
  (* base's failure obligation of [reduce_to_ind] ([infering_unique], [invert_red_mkApps_tInd]) is
     deleted: refusal at the [reduce_to_ind] call of [infer]'s tProj arm *)
  Next Obligation.
    destruct (abstract_env_ext_exists X) as [[Σ wfΣ]].
    pose proof (heΣ _ wfΣ) as [heΣ].
    cbn in *. specialize_Σ wfΣ ; sq.
    apply absurd.
    inversion X1 ; subst.
    inversion X2 ; subst.
    do 2 eexists. intros ; erewrite (abstract_env_ext_irr _ _ wfΣ); eauto.
    Unshelve. all: eauto.
  Qed.
  Next Obligation.
    destruct (abstract_env_ext_exists X) as [[Σ wfΣ]].
    pose proof (heΣ _ wfΣ) as [heΣ].
    cbn in *. specialize_Σ wfΣ ; sq.
    inversion X1 ; subst.
    destruct (hΣ _ wfΣ). unshelve eapply declared_inductive_to_gen in decl; eauto.
    unshelve eapply declared_projection_to_gen in H1; eauto.
    eapply declared_inductive_inj in decl as [].
    2: exact H1.p1.
    subst.
    destruct H1 as [[] []] ; cbn in *.
    congruence.
  Qed.
  Next Obligation.
    destruct (abstract_env_ext_exists X) as [[Σ wfΣ]].
    pose proof (heΣ _ wfΣ) as [heΣ].
    cbn in *. specialize_Σ wfΣ ; sq.
    inversion X1 ; subst.
    apply absurd.
    do 2 eexists.
    intros. intros ; erewrite (abstract_env_ext_irr _ _ wfΣ); eauto.
    exact H1.
    Unshelve. eauto.
  Qed.

  (* tFix *)
  Next Obligation.
    pose proof (heΣ _ wfΣ) as [heΣ].
    cbn in *. specialize_Σ wfΣ ; sq.
    now eapply All_mfix_wf. Qed.
  Next Obligation.
    pose proof (heΣ _ wfΣ) as [heΣ].
    cbn in *. specialize_Σ wfΣ ; sq.
    unfold abstract_env_fixguard in guarded.
    eapply (abstract_env_guard_correct X wfΣ) in guarded.
    constructor; auto.
    - eapply All_impl with (1 := wf_types); cbn.
      intros.
      apply lift_typing_lift_sorting; eauto.
    - eapply All_impl with (1 := wf_bodies); cbn.
      intros.
      apply lift_typing_lift_sorting; eauto.
  Qed.
  Next Obligation.
    destruct (abstract_env_ext_exists X) as [[Σ wfΣ]].
    cbn in *. specialize_Σ wfΣ ; sq.
    apply absurd. intros Σ0 wfΣ0. rewrite (abstract_env_ext_irr _ wfΣ0 wfΣ).
    sq. now inversion X1.
  Qed.
  Next Obligation.
    apply absurd; intros.
    pose proof (heΣ _ wfΣ) as [heΣ].
    cbn in *. specialize_Σ wfΣ ; sq.
    inversion X1.
    apply All_impl with (1 := X3) => d Hj.
    eapply lift_sorting_lift_typing; eauto.
    eapply All_mfix_wf; eauto.
  Qed.
  Next Obligation.
    apply absurd; intros.
    pose proof (heΣ _ wfΣ) as [heΣ].
    cbn in *. specialize_Σ wfΣ ; sq.
    inversion X1.
    apply All_impl with (1 := X2) => d Hj.
    eapply lift_sorting_lift_typing; eauto.
  Qed.
  Next Obligation.
    destruct (abstract_env_ext_exists X) as [[Σ wfΣ]].
    cbn in *. specialize_Σ wfΣ ; sq.
    inversion X1 ; subst.
    congruence.
  Qed.

  (* tCoFix *)
  Next Obligation.
    pose proof (heΣ _ wfΣ) as [heΣ].
    cbn in *. specialize_Σ wfΣ ; sq.
    now eapply All_mfix_wf. Qed.
  Next Obligation.
    pose proof (heΣ _ wfΣ) as [heΣ].
    cbn in *. specialize_Σ wfΣ ; sq.
    unfold abstract_env_cofixguard in guarded.
    eapply (abstract_env_guard_correct X wfΣ) in guarded.
    constructor; auto.
    - eapply All_impl with (1 := wf_types); cbn.
      intros.
      apply lift_typing_lift_sorting; eauto.
    - eapply All_impl with (1 := wf_bodies); cbn.
      intros.
      apply lift_typing_lift_sorting; eauto.
  Qed.
  Next Obligation.
    destruct (abstract_env_ext_exists X) as [[Σ wfΣ]].
    cbn in *. specialize_Σ wfΣ ; sq.
    apply absurd. intros Σ0 wfΣ0. rewrite (abstract_env_ext_irr _ wfΣ0 wfΣ).
    sq. now inversion X1.
  Qed.
  Next Obligation.
    apply absurd; intros.
    pose proof (heΣ _ wfΣ) as [heΣ].
    cbn in *. specialize_Σ wfΣ ; sq.
    inversion X1.
    apply All_impl with (1 := X3) => d Hj.
    eapply lift_sorting_lift_typing; eauto.
    eapply All_mfix_wf; eauto.
  Qed.
  Next Obligation.
    apply absurd; intros.
    pose proof (heΣ _ wfΣ) as [heΣ].
    cbn in *. specialize_Σ wfΣ ; sq.
    inversion X1.
    apply All_impl with (1 := X2) => d Hj.
    eapply lift_sorting_lift_typing; eauto.
  Qed.
  Next Obligation.
    destruct (abstract_env_ext_exists X) as [[Σ wfΣ]].
    cbn in *. specialize_Σ wfΣ ; sq.
    inversion X1 ; subst.
    congruence.
  Qed.

  (* Primitives *)
  Next Obligation.
    specialize (ty _ wfΣ) as []. sq. econstructor; eauto.
    erewrite abstract_primitive_constant_correct in eqp; eauto.
    rewrite -(abstract_env_lookup_correct' _ (Σ := Σ)) // in HH.
    apply declared_constant_from_gen.
    unfold declared_constant_gen. now rewrite -HH.
  Qed.
  Next Obligation.
    destruct (abstract_env_ext_exists X) as [[Σ wfΣ]].
    cbn in *. specialize_Σ wfΣ.
    eapply absurd. intros ? h.
    pose proof (abstract_env_ext_irr _ wfΣ h). subst Σ0. sq.
    now depelim X1.
  Qed.
  Next Obligation.
    destruct (abstract_env_ext_exists X) as [[Σ wfΣ]].
    pose proof (heΣ _ wfΣ) as [heΣ].
    cbn in *. specialize_Σ wfΣ. destruct X1 as [].
    depelim X1. eapply absurd; eauto.
    rewrite -(abstract_env_lookup_correct' _ (Σ := Σ)) // in HH.
    erewrite abstract_primitive_constant_correct in eqp; eauto.
    rewrite e1 in eqp. noconf eqp.
    unshelve eapply declared_constant_to_gen in d0; eauto. 3:eapply heΣ0.
    unfold declared_constant_gen in d0. rewrite d0 in HH. now noconf HH.
  Qed.
  Next Obligation.
    destruct (abstract_env_ext_exists X) as [[Σ wfΣ]].
    pose proof (heΣ _ wfΣ) as [heΣ].
    cbn in *. specialize_Σ wfΣ. destruct X1 as [].
    depelim X1.
    rewrite -(abstract_env_lookup_correct' _ (Σ := Σ)) // in e0.
    erewrite abstract_primitive_constant_correct in eqp; eauto.
    rewrite e1 in eqp. noconf eqp.
    unshelve eapply declared_constant_to_gen in d; eauto. 3:eapply heΣ0.
    unfold declared_constant_gen in d. rewrite d in e0. now noconf e0.
  Qed.
  Next Obligation.
    destruct (abstract_env_ext_exists X) as [[Σ wfΣ]].
    pose proof (heΣ _ wfΣ) as [heΣ].
    cbn in *. specialize_Σ wfΣ. destruct X1 as [].
    depelim X1.
    rewrite -(abstract_env_lookup_correct' _ (Σ := Σ)) // in e0.
    erewrite abstract_primitive_constant_correct in eqp; eauto.
    rewrite e1 in eqp. noconf eqp.
    unshelve eapply declared_constant_to_gen in d; eauto. 3:eapply heΣ0.
    unfold declared_constant_gen in d. rewrite d in e0. now noconf e0.
  Qed.
  Next Obligation.
    destruct (abstract_env_ext_exists X) as [[Σ wfΣ]].
    pose proof (heΣ _ wfΣ) as [heΣ].
    cbn in *. specialize_Σ wfΣ. destruct X1 as [].
    depelim X1.
    erewrite abstract_primitive_constant_correct in e0; eauto.
    rewrite e1 in e0. noconf e0.
  Qed.

  Definition check_isType := infer_isType infer.
  Definition check_isTypeRel := infer_isTypeRel infer.

  Equations check Γ (HΓ : forall Σ (wfΣ : abstract_env_ext_rel X Σ), ∥ wf_localE Σ Γ ∥) t A
    : check_result (forall Σ (wfΣ : abstract_env_ext_rel X Σ), ∥ Σ;;; Γ |-E t : A ∥) :=
    check Γ HΓ t A :=
      check_isType Γ HΓ A ;;
      bdcheck infer Γ HΓ t A _ ;;
      ret _.
  Next Obligation.
    pose proof (heΣ _ wfΣ) as [heΣ].
    cbn in *. specialize_Σ wfΣ ; sq.
    now apply checking_typing.
  Qed.
  Next Obligation.
    apply absurd; intros.
    pose proof (heΣ _ wfΣ) as [heΣ].
    cbn in *. specialize_Σ wfΣ ; sq.
    now apply typing_checking.
  Qed.
  Next Obligation.
    apply absurd; intros.
    pose proof (heΣ _ wfΣ) as [heΣ].
    cbn in *. specialize_Σ wfΣ ; sq.
    now eapply validity.
  Qed.

End Typecheck.
