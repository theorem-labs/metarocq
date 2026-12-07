(* The actual eta machine and [convert], on independently typed synthetic inputs. *)
From Stdlib Require Import BinNat.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Kernames Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst PCUICTyping PCUICSN PCUICTypingEta
  PCUICCumulativitySpecEtaClosureInstances PCUICInversionEtaInstances.
From MetaRocq.SafeChecker Require PCUICTypeCheckerEta SafeTemplateCheckerEtaConv
  PCUICCallByNeedEtaSoundLevel PCUICCallByNeedEtaSoundHookProof PCUICCallByNeedSoundEta.
(* The eta environment and errors must follow imports of their base counterparts. *)
From MetaRocq.SafeChecker Require Import PCUICWfEnvEta PCUICWfEnvImplEta PCUICErrorsEta PCUICCallByNeedEta.

#[local] Existing Instance default_checker_flags.
#[local] Existing Instance real_guard_impl.

Definition schedule_X : canonical_abstract_env_impl.π2.π1 :=
  @abstract_env_empty_ext default_checker_flags canonical_abstract_env_impl abstract_env_empty.

Definition schedule_nat : inductive :=
  {| inductive_mind := (MPfile ["Datatypes"; "Init"; "Corelib"], "nat"); inductive_ind := 0 |}.
Definition schedule_O : term := tConstruct schedule_nat 0 [].
Definition schedule_S : term := tConstruct schedule_nat 1 [].
Definition schedule_beta_iota : term :=
  tApp (tLambda si_na (tInd schedule_nat []) (tRel 0))
    (tCase {| ci_ind := schedule_nat; ci_npar := 0; ci_relevance := Relevant; ci_cofix_nondep := true |}
      {| pparams := []; puinst := []; pcontext := [vass si_na (tInd schedule_nat [])];
         preturn := tInd schedule_nat [] |}
      (tApp schedule_S schedule_O)
      [{| bcontext := []; bbody := schedule_O |};
       {| bcontext := [vass si_na (tInd schedule_nat [])]; bbody := tRel 0 |}]).

(* [x := (fun q : Prop => q) False : Prop; f : Prop -> Prop -> Prop]; [f x x] shares [x]. *)
Definition schedule_bin_ty : term := tProd si_na si_P (tProd si_na si_P si_P).
Definition budget_shared_Γ : context :=
  [vdef si_na (tApp iv_id iv_False) si_P; vass si_na schedule_bin_ty].
Definition budget_shared_t : term := tApp (tApp (tRel 1) (tRel 0)) (tRel 0).
Definition budget_shared_u : term := tApp (tApp (tRel 1) iv_False) iv_False.

Fixpoint first_yes (k : nat) (l : list cbn_answer) : N :=
  match l with
  | [] => 0%N
  | CbnYes :: _ => N.of_nat k
  | _ :: l' => first_yes (S k) l'
  end.

Section budget_rows.
  (* Minimum successful tick count K is established by computation. *)
  Definition budget_answers (pb : conv_pb) : list cbn_answer :=
    map (fun n => cbn_run_budget _ schedule_X [] 0 (N.of_nat n) pb schedule_beta_iota schedule_O)
      (seq 0 64).
  Definition budget_K : N := first_yes 0 (budget_answers Conv).
  Eval vm_compute in budget_K.

  Example budget_0 pb :
    cbn_run_budget _ schedule_X [] 0 0 pb schedule_beta_iota schedule_O = CbnFail CbnWSteps.
  Proof. destruct pb; reflexivity. Qed.
  Example budget_K_minus_1 pb :
    cbn_run_budget _ schedule_X [] 0 (N.pred budget_K) pb schedule_beta_iota schedule_O = CbnFail CbnWSteps.
  Proof. destruct pb; vm_compute; reflexivity. Qed.
  Example budget_at_K pb :
    cbn_run_budget _ schedule_X [] 0 budget_K pb schedule_beta_iota schedule_O = CbnYes.
  Proof. destruct pb; vm_compute; reflexivity. Qed.
  Example budget_K_plus_1 pb :
    cbn_run_budget _ schedule_X [] 0 (N.succ budget_K) pb schedule_beta_iota schedule_O = CbnYes.
  Proof. destruct pb; vm_compute; reflexivity. Qed.

  (* [budget_shared_t] uses the local definition [x] twice. The rows below check this input at
     the same budgets as above: 0 and K-1 run out of steps, K and K+1 answer yes, where K is
     the input's smallest successful budget, computed as above. *)
  Definition budget_shared_answers (pb : conv_pb) : list cbn_answer :=
    map (fun n => cbn_run_budget _ schedule_X budget_shared_Γ 2 (N.of_nat n) pb
                    budget_shared_t budget_shared_u)
      (seq 0 64).
  Definition budget_shared_K : N := first_yes 0 (budget_shared_answers Conv).
  Eval vm_compute in budget_shared_K.

  Example budget_shared_0 pb :
    cbn_run_budget _ schedule_X budget_shared_Γ 2 0 pb budget_shared_t budget_shared_u = CbnFail CbnWSteps.
  Proof. destruct pb; reflexivity. Qed.
  Example budget_shared_K_minus_1 pb :
    cbn_run_budget _ schedule_X budget_shared_Γ 2 (N.pred budget_shared_K) pb
      budget_shared_t budget_shared_u = CbnFail CbnWSteps.
  Proof. destruct pb; vm_compute; reflexivity. Qed.
  Example budget_shared_at_K pb :
    cbn_run_budget _ schedule_X budget_shared_Γ 2 budget_shared_K pb
      budget_shared_t budget_shared_u = CbnYes.
  Proof. destruct pb; vm_compute; reflexivity. Qed.
  Example budget_shared_K_plus_1 pb :
    cbn_run_budget _ schedule_X budget_shared_Γ 2 (N.succ budget_shared_K) pb
      budget_shared_t budget_shared_u = CbnYes.
  Proof. destruct pb; vm_compute; reflexivity. Qed.
End budget_rows.

(* Church doubling is compact syntax but forces 2^n identity applications. Its domain is Prop. *)
Definition schedule_double_type : term := tProd si_na iv_PP iv_PP.
Definition schedule_double : term :=
  tLambda si_na iv_PP (tLambda si_na si_P (tApp (tRel 1) (tApp (tRel 1) (tRel 0)))).
Fixpoint schedule_iter (n : nat) : term :=
  match n with 0 => iv_id | S n => tApp schedule_double (schedule_iter n) end.
Definition schedule_slow : term := tApp (schedule_iter 18) iv_False.
Definition schedule_shared_Γ : context := [vdef si_na (tApp iv_id iv_False) si_P].
Definition schedule_shared_beta : term := tApp iv_id (tRel 0).
Definition schedule_eta_Γ : context := [vass si_na iv_PP].
Definition schedule_eta : term := tLambda si_na si_P (tApp (tRel 1) (tRel 0)).

(* One-constant environment [slow_const : Prop := schedule_slow]:
   the machine unfolds [slow_const] and exhausts [cbn_short_steps], while the oracle
   compares matching [tConst] heads under [RedFlags.nodelta] without unfolding. *)
Definition schedule_slow_kn : kername := (MPfile ["EtaCbnSchedule"], "slow_const").
Definition schedule_slow_cb : constant_body :=
  {| cst_type := si_P; cst_body := Some schedule_slow;
     cst_universes := Monomorphic_ctx; cst_relevance := Relevant |}.
Definition schedule_slow_env : global_env :=
  mk_global_env ContextSet.empty [(schedule_slow_kn, ConstantDecl schedule_slow_cb)] Retroknowledge.empty.
Definition schedule_slow_Σ : global_env_ext := (schedule_slow_env, Monomorphic_ctx).

(* [slow_const -> False] vs [slow_const -> (fun x : Prop => x) False]:
   syntactic check is false, short machine unfolds [slow_const] and exhausts [cbn_short_steps],
   real oracle accepts without unfolding [slow_const], and full machine accepts after unfolding. *)
Definition schedule_prod_t : term := tProd si_na (tConst schedule_slow_kn []) iv_False.
Definition schedule_prod_u : term := tProd si_na (tConst schedule_slow_kn []) (tApp iv_id iv_False).

(** Typing witnesses over any environment, without assuming the comparisons. *)
Section fixture_typing.
  Context (Σ : global_env_ext).

  Lemma schedule_double_type_typed Γ (hΓ : wf_localE Σ Γ) :
    Σ ;;; Γ |-E schedule_double_type : tSort (Sort.sort_of_product iv_sPP iv_sPP).
  Proof.
    unfold schedule_double_type. apply typeE_Prod.
    - exact (iv_vass_s Σ Γ si_na iv_PP iv_sPP (iv_PP_typed Σ Γ hΓ) eq_refl).
    - exact (iv_PP_typed Σ _ (iv_wf_vass Σ Γ si_na iv_PP iv_sPP hΓ (iv_PP_typed Σ Γ hΓ) eq_refl)).
  Qed.

  Lemma schedule_double_typed Γ (hΓ : wf_localE Σ Γ) :
    Σ ;;; Γ |-E schedule_double : schedule_double_type.
  Proof.
    pose (hF := iv_wf_vass Σ Γ si_na iv_PP iv_sPP hΓ (iv_PP_typed Σ Γ hΓ) eq_refl).
    pose (hFx := iv_wf_P Σ _ hF).
    pose (hf := typeE_Rel Σ _ 1 (vass si_na iv_PP) hFx eq_refl).
    pose (hx := typeE_Rel Σ _ 0 (vass si_na si_P) hFx eq_refl).
    unfold schedule_double, schedule_double_type. apply typeE_Lambda.
    - exact (iv_vass Σ Γ si_na iv_PP iv_sPP (iv_PP_typed Σ Γ hΓ) eq_refl).
    - unfold iv_PP. apply typeE_Lambda.
      + exact (iv_vass Σ _ si_na si_P _ (iv_P_typed Σ _ hF) eq_refl).
      + exact (typeE_App Σ _ (tRel 1) si_na si_P si_P iv_sPP _
          (iv_PP_typed Σ _ hFx) hf
          (typeE_App Σ _ (tRel 1) si_na si_P si_P iv_sPP _ (iv_PP_typed Σ _ hFx) hf hx)).
  Qed.

  Lemma schedule_iter_typed n Γ (hΓ : wf_localE Σ Γ) : Σ ;;; Γ |-E schedule_iter n : iv_PP.
  Proof.
    induction n; [exact (iv_id_typed Σ Γ hΓ)|].
    exact (typeE_App Σ Γ schedule_double si_na iv_PP iv_PP _ (schedule_iter n)
      (schedule_double_type_typed Γ hΓ) (schedule_double_typed Γ hΓ) IHn).
  Qed.

  Lemma schedule_slow_typed : Σ ;;; [] |-E schedule_slow : si_P.
  Proof.
    exact (typeE_App Σ [] (schedule_iter 18) si_na si_P si_P iv_sPP iv_False
      (iv_PP_typed Σ [] localenv_nil) (schedule_iter_typed 18 [] localenv_nil)
      (iv_False_typed Σ [] localenv_nil)).
  Qed.

  Lemma schedule_shared_wf : wf_localE Σ schedule_shared_Γ.
  Proof.
    apply localenv_cons_def; [constructor|].
    exact (iv_vdef Σ [] si_na (tApp iv_id iv_False) si_P _
      (iv_app_typed Σ [] localenv_nil) (iv_P_typed Σ [] localenv_nil) eq_refl).
  Qed.

  Lemma schedule_shared_typed : Σ ;;; schedule_shared_Γ |-E tRel 0 : si_P.
  Proof. exact (typeE_Rel Σ _ 0 _ schedule_shared_wf eq_refl). Qed.

  Lemma schedule_shared_beta_typed : Σ ;;; schedule_shared_Γ |-E schedule_shared_beta : si_P.
  Proof.
    exact (typeE_App Σ _ iv_id si_na si_P si_P iv_sPP (tRel 0)
      (iv_PP_typed Σ _ schedule_shared_wf) (iv_id_typed Σ _ schedule_shared_wf) schedule_shared_typed).
  Qed.
End fixture_typing.

Lemma schedule_slow_wfE : wfE schedule_slow_env.
Proof.
  destruct si_wfE as [hu [hr _]].
  split; [exact hu|].
  split; [exact hr|].
  apply globenv_decl; [constructor|].
  constructor.
  - constructor.
  - exact si_on_udecl.
  - exact (iv_vdef si_Σ0 [] si_na schedule_slow si_P _
      (schedule_slow_typed si_Σ0) (iv_P_typed si_Σ0 [] localenv_nil) eq_refl).
  - cbn. intros i h; discriminate h.
Qed.

Lemma schedule_slow_wf_extE : wf_extE schedule_slow_Σ.
Proof. split; [exact schedule_slow_wfE|exact si_on_udecl]. Qed.

Definition schedule_slow_X : canonical_abstract_env_impl.π2.π1 :=
  build_reference_impl_ext schedule_slow_Σ (sq schedule_slow_wf_extE).

Lemma schedule_prod_const_typed Γ (hΓ : wf_localE schedule_slow_Σ Γ) :
  schedule_slow_Σ ;;; Γ |-E tConst schedule_slow_kn [] : si_P.
Proof.
  exact (typeE_Const schedule_slow_Σ Γ schedule_slow_kn [] schedule_slow_cb
    hΓ (or_introl eq_refl) eq_refl).
Qed.

Lemma schedule_prod_wf : wf_localE schedule_slow_Σ [vass si_na (tConst schedule_slow_kn [])].
Proof.
  exact (iv_wf_vass schedule_slow_Σ [] si_na _ sProp localenv_nil
    (schedule_prod_const_typed [] localenv_nil) eq_refl).
Qed.

Lemma schedule_prod_t_typed :
  schedule_slow_Σ ;;; [] |-E schedule_prod_t : tSort (Sort.sort_of_product sProp sProp).
Proof.
  apply typeE_Prod.
  - exact (iv_vass_s schedule_slow_Σ [] si_na _ sProp
      (schedule_prod_const_typed [] localenv_nil) eq_refl).
  - exact (iv_False_typed schedule_slow_Σ _ schedule_prod_wf).
Qed.

Lemma schedule_prod_u_typed :
  schedule_slow_Σ ;;; [] |-E schedule_prod_u : tSort (Sort.sort_of_product sProp sProp).
Proof.
  apply typeE_Prod.
  - exact (iv_vass_s schedule_slow_Σ [] si_na _ sProp
      (schedule_prod_const_typed [] localenv_nil) eq_refl).
  - exact (iv_app_typed schedule_slow_Σ _ schedule_prod_wf).
Qed.

Lemma schedule_hprod_t :
  forall Σ, abstract_env_ext_rel schedule_slow_X Σ -> welltypedE Σ [] schedule_prod_t.
Proof. intros Σ ->. exact (iswelltypedE schedule_prod_t_typed). Qed.

Lemma schedule_hprod_u :
  forall Σ, abstract_env_ext_rel schedule_slow_X Σ -> welltypedE Σ [] schedule_prod_u.
Proof. intros Σ ->. exact (iswelltypedE schedule_prod_u_typed). Qed.

Definition schedule_hfalse : forall Σ, abstract_env_ext_rel schedule_X Σ -> welltypedE Σ [] iv_False :=
  fun Σ _ => iswelltypedE (iv_False_typed Σ [] localenv_nil).
Definition schedule_hpp : forall Σ, abstract_env_ext_rel schedule_X Σ -> welltypedE Σ [] iv_PP :=
  fun Σ _ => iswelltypedE (iv_PP_typed Σ [] localenv_nil).
Definition schedule_hshared : forall Σ, abstract_env_ext_rel schedule_X Σ -> welltypedE Σ schedule_shared_Γ (tRel 0) :=
  fun Σ _ => iswelltypedE (schedule_shared_typed Σ).
Definition schedule_hshared_beta : forall Σ, abstract_env_ext_rel schedule_X Σ -> welltypedE Σ schedule_shared_Γ schedule_shared_beta :=
  fun Σ _ => iswelltypedE (schedule_shared_beta_typed Σ).

Definition schedule_ordinary_error : ConversionError := HeadMismatch Conv [] iv_False [] iv_PP.
Definition schedule_nested_fuel : ConversionError :=
  LambdaNotConvertibleTypes [] si_na si_P (tRel 0) [] si_na si_P (tRel 0)
    (ConvNotEnoughFuel "schedule-original-site").

Definition schedule_normal : @normalizing_flags default_checker_flags :=
  {| nor_check_univs := eq_refl |}.
#[local] Existing Instance schedule_normal.

Section schedule_rows.
  Definition error_only_oracle (e : ConversionError) : PCUICTypeCheckerEta.conv_oracle.
  Proof.
    refine {| PCUICTypeCheckerEta.oracle_conv := fun _ _ _ _ _ _ _ _ => Some e |}.
    intros; discriminate.
  Defined.

  Definition schedule_accepts {A : Type} (r : PCUICTypeCheckerEta.check_result A) : bool :=
    match r with PCUICTypeCheckerEta.Checked_c _ => true | _ => false end.

  (* S1 and S2 check only the accepted result. With an error-only oracle, a run that reached the
     oracle would go on to the full machine, so these rows do not show which solver accepted.
     A trace of the extracted checker gives that evidence. *)
  Example S1_syntactic pb :
    schedule_accepts (PCUICTypeCheckerEta.convert _ schedule_X (CO := error_only_oracle
      (ConvNotEnoughFuel "S1-unreachable")) pb [] iv_False iv_False schedule_hfalse schedule_hfalse) = true.
  Proof. destruct pb; vm_compute; reflexivity. Qed.

  Example S2_short_machine_shared_definition pb :
    schedule_accepts (PCUICTypeCheckerEta.convert _ schedule_X (CO := error_only_oracle
      (ConvNotEnoughFuel "S2-unreachable")) pb schedule_shared_Γ (tRel 0) schedule_shared_beta
      schedule_hshared schedule_hshared_beta) = true.
  Proof. destruct pb; vm_compute; reflexivity. Qed.

  Example short_shared_definition_succeeds pb :
    cbn_run_budget _ schedule_X schedule_shared_Γ 1 PCUICTypeCheckerEta.cbn_short_steps
      pb (tRel 0) schedule_shared_beta = CbnYes.
  Proof. destruct pb; vm_compute; reflexivity. Qed.

  Example short_really_exhausts pb :
    cbn_run_budget _ schedule_slow_X [] 0 PCUICTypeCheckerEta.cbn_short_steps
      pb schedule_prod_t schedule_prod_u = CbnFail CbnWSteps.
  Proof. destruct pb; vm_compute; reflexivity. Qed.

  Example full_really_accepts pb :
    cbn_conv _ schedule_slow_X pb [] schedule_prod_t schedule_prod_u = true.
  Proof. destruct pb; vm_compute; reflexivity. Qed.

  Example short_eta_no_rule pb :
    cbn_run_budget _ schedule_X schedule_eta_Γ 1 PCUICTypeCheckerEta.cbn_short_steps
      pb (tRel 0) schedule_eta = CbnNoRule.
  Proof. destruct pb; vm_compute; reflexivity. Qed.

  Example real_oracle_accepts_prod pb :
    SafeTemplateCheckerEtaConv.eta_oracle_conv _ schedule_slow_X [] pb
      schedule_prod_t schedule_hprod_t schedule_prod_u schedule_hprod_u = None.
  Proof. destruct pb; vm_compute; reflexivity. Qed.

  Example S3_oracle_after_exhaustion pb :
    schedule_accepts (PCUICTypeCheckerEta.convert _ schedule_slow_X
      (CO := SafeTemplateCheckerEtaConv.eta_conv_oracle)
      pb [] schedule_prod_t schedule_prod_u schedule_hprod_t schedule_hprod_u) = true.
  Proof. destruct pb; vm_compute; reflexivity. Qed.

  Example S4_full_after_ordinary_error pb :
    schedule_accepts (PCUICTypeCheckerEta.convert _ schedule_slow_X
      (CO := error_only_oracle schedule_ordinary_error)
      pb [] schedule_prod_t schedule_prod_u schedule_hprod_t schedule_hprod_u) = true.
  Proof. destruct pb; vm_compute; reflexivity. Qed.

  Example S5_ordinary_error_preserved pb :
    match PCUICTypeCheckerEta.convert _ schedule_X (CO := error_only_oracle schedule_ordinary_error)
      pb [] iv_False iv_PP schedule_hfalse schedule_hpp with
    | PCUICTypeCheckerEta.Refused_c (@NotCumulSmaller _ le _ Γ t u t' u' e) =>
        (le, Γ, t, u, t', u', e) = (false, [], iv_False, iv_PP, iv_False, iv_PP, schedule_ordinary_error)
    | _ => False
    end.
  Proof. destruct pb; vm_compute; reflexivity. Qed.

  Example real_oracle_negative_is_ordinary_error pb :
    option_map conv_error_fuel (SafeTemplateCheckerEtaConv.eta_oracle_conv _ schedule_X [] pb
      iv_False schedule_hfalse iv_PP schedule_hpp) = Some None.
  Proof. destruct pb; vm_compute; reflexivity. Qed.

  Example S6_full_after_nested_fuel pb :
    schedule_accepts (PCUICTypeCheckerEta.convert _ schedule_slow_X
      (CO := error_only_oracle schedule_nested_fuel)
      pb [] schedule_prod_t schedule_prod_u schedule_hprod_t schedule_hprod_u) = true.
  Proof. destruct pb; vm_compute; reflexivity. Qed.

  Example S6_full_after_direct_fuel pb :
    schedule_accepts (PCUICTypeCheckerEta.convert _ schedule_slow_X
      (CO := error_only_oracle (ConvNotEnoughFuel "schedule-direct-site"))
      pb [] schedule_prod_t schedule_prod_u schedule_hprod_t schedule_hprod_u) = true.
  Proof. destruct pb; vm_compute; reflexivity. Qed.

  Example S7_nested_fuel_site_preserved pb :
    match PCUICTypeCheckerEta.convert _ schedule_X (CO := error_only_oracle schedule_nested_fuel)
      pb [] iv_False iv_PP schedule_hfalse schedule_hpp with
    | PCUICTypeCheckerEta.Refused_c e => e = NotEnoughFuel "schedule-original-site"
    | _ => False
    end.
  Proof. destruct pb; vm_compute; reflexivity. Qed.

  Example S7_direct_fuel_site_preserved pb :
    match PCUICTypeCheckerEta.convert _ schedule_X
      (CO := error_only_oracle (ConvNotEnoughFuel "schedule-direct-site"))
      pb [] iv_False iv_PP schedule_hfalse schedule_hpp with
    | PCUICTypeCheckerEta.Refused_c e => e = NotEnoughFuel "schedule-direct-site"
    | _ => False
    end.
  Proof. destruct pb; vm_compute; reflexivity. Qed.

  Example changing_budget_does_not_accept_negative pb :
    map (fun steps => cbn_conv_budget _ schedule_X steps pb [] iv_False iv_PP)
      [0%N; 1%N; PCUICTypeCheckerEta.cbn_short_steps; PCUICCallByNeedEta.cbn_steps]
    = [false; false; false; false].
  Proof. destruct pb; vm_compute; reflexivity. Qed.
End schedule_rows.

Section schedule_failure_inventory.
  (* Exhaustive: a new failure constructor requires a new inventory row. *)
  Definition failure_name (w : cbn_why) : string :=
    match w with
    | CbnWDepth => "CbnWDepth"
    | CbnWSteps => "CbnWSteps"
    | CbnWDangling => "CbnWDangling"
    | CbnWBusy => "CbnWBusy"
    | CbnWShape => "CbnWShape"
    | CbnWCtx => "CbnWCtx"
    | CbnWDelta => "CbnWDelta"
    | CbnWGcDangling => "CbnWGcDangling"
    | CbnWGcFuel => "CbnWGcFuel"
    | CbnWRoots => "CbnWRoots"
    end.
  Example failure_is_not_acceptance {cf : checker_flags} (X_type : abstract_env_impl)
      (X : X_type.π2.π1) steps pb Γ t u w :
    cbn_run_budget X_type X Γ #|Γ| steps pb t u = CbnFail w ->
    cbn_conv_budget X_type X steps pb Γ t u = false.
  Proof. intro h. unfold cbn_conv_budget. rewrite h. reflexivity. Qed.
  Example no_rule_is_not_acceptance {cf : checker_flags} (X_type : abstract_env_impl)
      (X : X_type.π2.π1) steps pb Γ t u :
    cbn_run_budget X_type X Γ #|Γ| steps pb t u = CbnNoRule ->
    cbn_conv_budget X_type X steps pb Γ t u = false.
  Proof. intro h. unfold cbn_conv_budget. now rewrite h. Qed.
End schedule_failure_inventory.

(* These prints write the assumptions of each named constant to the build log for review. They are
   not a check: a new axiom changes the output but does not fail the build. *)
Print Assumptions schedule_slow_wfE.
Print Assumptions schedule_prod_t_typed.
Print Assumptions S3_oracle_after_exhaustion.
Print Assumptions S4_full_after_ordinary_error.
Print Assumptions S5_ordinary_error_preserved.
Print Assumptions PCUICCallByNeedEtaSoundLevel.cbn_minv_set_steps.
Print Assumptions PCUICCallByNeedEtaSoundHookProof.cbn_conv_budget_unfold.
Print Assumptions PCUICCallByNeedEtaSoundHookProof.cbn_run_budget_eq.
Print Assumptions PCUICCallByNeedEtaSoundHookProof.cbn_run_budget_full_eq.
Print Assumptions PCUICCallByNeedEtaSoundHookProof.cbn_conv_budget_sound.
Print Assumptions PCUICCallByNeedEtaSoundHookProof.convert_cbn_budget_sound.
Print Assumptions PCUICCallByNeedSoundEta.cbn_conv_budget_soundE.
Print Assumptions PCUICTypeCheckerEta.convert_eqb_sound.
Print Assumptions PCUICTypeCheckerEta.convert.
