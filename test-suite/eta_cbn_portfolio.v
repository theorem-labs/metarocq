(* BET-2428 P2.3/P2.4: the real five-stage portfolio and its two independent fuels.
   Every oracle input has its own typing derivation. Error-only fields never accept.
   These computational assertions and assumption prints are checked on the H1 workbench. *)
From Stdlib Require Import BinNat List PrimInt63.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Kernames Environment EnvironmentTyping
  Primitive PrimitiveOps.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst PCUICTyping PCUICSN
  PCUICTypingEta PCUICCases PCUICGuardClosure PCUICWfUniverses PCUICCumulativitySpecEta
  PCUICEtaPrimOpInstance
  PCUICCumulativitySpecEtaClosureInstances PCUICInversionEtaInstances PCUICFirstorderEtaInstances.
From MetaRocq.SafeChecker Require PCUICTypeCheckerEta SafeTemplateCheckerEtaConv
  PCUICCallByNeedEtaSoundLevel PCUICCallByNeedEtaSoundHookProof PCUICCallByNeedSoundEta
  PCUICSafeReduceEta PCUICSafeReduceEtaBridge PCUICSafeConversionEta.
(* Keep the E environment and errors after imports of their base counterparts. *)
From MetaRocq.SafeChecker Require Import PCUICFuelEta PCUICWfEnvEta PCUICWfEnvImplEta
  PCUICErrorsEta PCUICCallByNeedEta.

#[local] Existing Instance default_checker_flags.
#[local] Existing Instance real_guard_impl.
Definition schedule_normal : @normalizing_flags default_checker_flags :=
  {| nor_check_univs := eq_refl |}.
#[local] Existing Instance schedule_normal.

Definition schedule_X : canonical_abstract_env_impl.π2.π1 :=
  @abstract_env_empty_ext default_checker_flags canonical_abstract_env_impl abstract_env_empty.

(* These machine-only beta/iota rows retain the historical small syntax fixture. *)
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
  Definition budget_answers pb :=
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
  Definition budget_shared_answers pb :=
    map (fun n => cbn_run_budget _ schedule_X budget_shared_Γ 2 (N.of_nat n) pb budget_shared_t budget_shared_u)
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
    cbn_run_budget _ schedule_X budget_shared_Γ 2 budget_shared_K pb budget_shared_t budget_shared_u = CbnYes.
  Proof. destruct pb; vm_compute; reflexivity. Qed.
  Example budget_shared_K_plus_1 pb :
    cbn_run_budget _ schedule_X budget_shared_Γ 2 (N.succ budget_shared_K) pb budget_shared_t budget_shared_u = CbnYes.
  Proof. destruct pb; vm_compute; reflexivity. Qed.
End budget_rows.

(* Closed typing helpers copied from the historical schedule, not an import of that test. *)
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
Definition schedule_slow_kn : kername := (MPfile ["EtaCbnSchedule"], "slow_const").
Definition schedule_slow_cb : constant_body :=
  {| cst_type := si_P; cst_body := Some schedule_slow;
     cst_universes := Monomorphic_ctx; cst_relevance := Relevant |}.
Definition schedule_slow_env : global_env :=
  mk_global_env ContextSet.empty [(schedule_slow_kn, ConstantDecl schedule_slow_cb)] Retroknowledge.empty.
Definition schedule_slow_Σ : global_env_ext := (schedule_slow_env, Monomorphic_ctx).
Definition schedule_prod_t : term := tProd si_na (tConst schedule_slow_kn []) iv_False.
Definition schedule_prod_u : term := tProd si_na (tConst schedule_slow_kn []) (tApp iv_id iv_False).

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
      + exact (typeE_App Σ _ (tRel 1) si_na si_P si_P iv_sPP _ (iv_PP_typed Σ _ hFx) hf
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
  Lemma schedule_eta_wf : wf_localE Σ schedule_eta_Γ.
  Proof.
    exact (iv_wf_vass Σ [] si_na iv_PP iv_sPP localenv_nil (iv_PP_typed Σ [] localenv_nil) eq_refl).
  Qed.
  Lemma schedule_eta_l_typed : Σ ;;; schedule_eta_Γ |-E tRel 0 : iv_PP.
  Proof. exact (typeE_Rel Σ _ 0 (vass si_na iv_PP) schedule_eta_wf eq_refl). Qed.
  Lemma schedule_eta_r_typed : Σ ;;; schedule_eta_Γ |-E schedule_eta : iv_PP.
  Proof.
    pose (w := iv_wf_P Σ _ schedule_eta_wf).
    unfold schedule_eta, iv_PP. apply typeE_Lambda.
    - exact (iv_vass Σ _ si_na si_P _ (iv_P_typed Σ _ schedule_eta_wf) eq_refl).
    - exact (typeE_App Σ _ (tRel 1) si_na si_P si_P iv_sPP (tRel 0)
        (iv_PP_typed Σ _ w) (typeE_Rel Σ _ 1 (vass si_na iv_PP) w eq_refl)
        (typeE_Rel Σ _ 0 (vass si_na si_P) w eq_refl)).
  Qed.
End fixture_typing.

Lemma schedule_slow_wfE : wfE schedule_slow_env.
Proof.
  destruct si_wfE as [hu [hr _]]. split; [exact hu|]. split; [exact hr|].
  apply globenv_decl; [constructor|]. constructor.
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
  exact (typeE_Const schedule_slow_Σ Γ schedule_slow_kn [] schedule_slow_cb hΓ (or_introl eq_refl) eq_refl).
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
  - exact (iv_vass_s schedule_slow_Σ [] si_na _ sProp (schedule_prod_const_typed [] localenv_nil) eq_refl).
  - exact (iv_False_typed schedule_slow_Σ _ schedule_prod_wf).
Qed.
Lemma schedule_prod_u_typed :
  schedule_slow_Σ ;;; [] |-E schedule_prod_u : tSort (Sort.sort_of_product sProp sProp).
Proof.
  apply typeE_Prod.
  - exact (iv_vass_s schedule_slow_Σ [] si_na _ sProp (schedule_prod_const_typed [] localenv_nil) eq_refl).
  - exact (iv_app_typed schedule_slow_Σ _ schedule_prod_wf).
Qed.
Lemma schedule_hprod_t : forall Σ, abstract_env_ext_rel schedule_slow_X Σ -> welltypedE Σ [] schedule_prod_t.
Proof. intros Σ ->. exact (iswelltypedE schedule_prod_t_typed). Qed.
Lemma schedule_hprod_u : forall Σ, abstract_env_ext_rel schedule_slow_X Σ -> welltypedE Σ [] schedule_prod_u.
Proof. intros Σ ->. exact (iswelltypedE schedule_prod_u_typed). Qed.
Definition schedule_hfalse : forall Σ, abstract_env_ext_rel schedule_X Σ -> welltypedE Σ [] iv_False :=
  fun Σ _ => iswelltypedE (iv_False_typed Σ [] localenv_nil).
Definition schedule_hpp : forall Σ, abstract_env_ext_rel schedule_X Σ -> welltypedE Σ [] iv_PP :=
  fun Σ _ => iswelltypedE (iv_PP_typed Σ [] localenv_nil).
Definition schedule_hshared : forall Σ, abstract_env_ext_rel schedule_X Σ -> welltypedE Σ schedule_shared_Γ (tRel 0) :=
  fun Σ _ => iswelltypedE (schedule_shared_typed Σ).
Definition schedule_hshared_beta : forall Σ, abstract_env_ext_rel schedule_X Σ -> welltypedE Σ schedule_shared_Γ schedule_shared_beta :=
  fun Σ _ => iswelltypedE (schedule_shared_beta_typed Σ).
Definition schedule_heta_l : forall Σ, abstract_env_ext_rel schedule_X Σ -> welltypedE Σ schedule_eta_Γ (tRel 0) :=
  fun Σ _ => iswelltypedE (schedule_eta_l_typed Σ).
Definition schedule_heta_r : forall Σ, abstract_env_ext_rel schedule_X Σ -> welltypedE Σ schedule_eta_Γ schedule_eta :=
  fun Σ _ => iswelltypedE (schedule_eta_r_typed Σ).

(* R5's conversion witness, at [Conv] and [Cumul]: [schedule_eta] is the eta expansion of
   [tRel 0] ([PCUICEtaDefs.eta_red]), and the scoping of the context and both terms is computed.
   It holds in every environment, so no oracle runs. *)
Lemma schedule_eta_convertible (Σ : global_env_ext) pb :
  squash (PCUICWellScopedCumulativityEta.ws_cumul_pbE pb Σ schedule_eta_Γ (tRel 0) schedule_eta).
Proof.
  apply sq. constructor.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - exact (PCUICWellScopedCumulativityEta.JoinE_eta1_r Σ schedule_eta_Γ pb (tRel 0) schedule_eta
      (PCUICEtaDefs.eta_red si_na (tRel 0) si_P)).
Qed.
Lemma schedule_eta_witness pb :
  forall Σ (wfΣ : abstract_env_ext_rel schedule_X Σ),
    squash (PCUICWellScopedCumulativityEta.ws_cumul_pbE pb Σ schedule_eta_Γ (tRel 0) schedule_eta).
Proof. intros Σ _. exact (schedule_eta_convertible Σ pb). Qed.

(* Identities at a closed type, also used below at N, the record, and int. *)
Fixpoint iter_at (A : term) (n : nat) (t : term) : term :=
  match n with 0 => t | S n => tApp (tLambda si_na A (tRel 0)) (iter_at A n t) end.
Definition iter_id := iter_at si_P.
Lemma iter_at_typed (Σ : global_env_ext) A s
    (hA : forall Γ, wf_localE Σ Γ -> Σ ;;; Γ |-E A : tSort s)
    (hs : isSortRel s Relevant)
    (hlift : lift0 1 A = A) (hsubst : forall u, A{0 := u} = A)
    n Γ (hΓ : wf_localE Σ Γ) t (ht : Σ ;;; Γ |-E t : A) :
  Σ ;;; Γ |-E iter_at A n t : A.
Proof.
  induction n; [exact ht|].
  pose (w := iv_wf_vass Σ Γ si_na A s hΓ (hA Γ hΓ) hs).
  assert (hp : Σ ;;; Γ |-E tProd si_na A A : tSort (Sort.sort_of_product s s)).
  { apply typeE_Prod; [exact (iv_vass_s Σ Γ si_na A s (hA Γ hΓ) hs)|exact (hA _ w)]. }
  assert (hi : Σ ;;; Γ |-E tLambda si_na A (tRel 0) : tProd si_na A A).
  { apply typeE_Lambda; [exact (iv_vass Σ Γ si_na A s (hA Γ hΓ) hs)|].
    pose proof (typeE_Rel Σ _ 0 (vass si_na A) w eq_refl) as hr.
    change (Σ ;;; Γ ,, vass si_na A |-E tRel 0 : lift0 1 A) in hr. now rewrite hlift in hr. }
  pose proof (typeE_App Σ Γ _ si_na A A _ _ hp hi IHn) as ha.
  now rewrite hsubst in ha.
Qed.
Lemma iter_id_typed (Σ : global_env_ext) n Γ (hΓ : wf_localE Σ Γ) t (ht : Σ ;;; Γ |-E t : si_P) :
  Σ ;;; Γ |-E iter_id n t : si_P.
Proof. exact (iter_at_typed Σ si_P _ (iv_P_typed Σ) eq_refl eq_refl (fun _ => eq_refl) n Γ hΓ t ht). Qed.

Definition iv_True : term := tProd si_na si_P (tProd si_na (tRel 0) (tRel 1)).
Lemma iv_True_typed (Σ : global_env_ext) Γ (hΓ : wf_localE Σ Γ) : Σ ;;; Γ |-E iv_True : si_P.
Proof.
  pose (wP := iv_wf_P Σ Γ hΓ).
  pose (hP := typeE_Rel Σ _ 0 (vass si_na si_P) wP eq_refl).
  pose (wPx := iv_wf_vass Σ _ si_na (tRel 0) sProp wP hP eq_refl).
  unfold iv_True.
  exact (typeE_Prod Σ Γ si_na si_P (tProd si_na (tRel 0) (tRel 1)) (Sort.super sProp) sProp
    (iv_vass_s Σ Γ si_na si_P _ (iv_P_typed Σ Γ hΓ) eq_refl)
    (typeE_Prod Σ (Γ ,, vass si_na si_P) si_na (tRel 0) (tRel 1) sProp sProp
      (iv_vass_s Σ (Γ ,, vass si_na si_P) si_na (tRel 0) sProp hP eq_refl)
      (typeE_Rel Σ ((Γ ,, vass si_na si_P) ,, vass si_na (tRel 0)) 1 (vass si_na si_P) wPx eq_refl))).
Qed.

Definition ignore_prop_kn : kername := (MPfile ["EtaCbnPortfolio"], "ignore_prop").
Definition ignore_prop_body : term := tLambda si_na si_P iv_False.
Definition ignore_cb : constant_body :=
  {| cst_type := iv_PP; cst_body := Some ignore_prop_body;
     cst_universes := Monomorphic_ctx; cst_relevance := Relevant |}.
Definition ignore_env : global_env :=
  mk_global_env ContextSet.empty [(ignore_prop_kn, ConstantDecl ignore_cb)] Retroknowledge.empty.
Definition ignore_Σ : global_env_ext := (ignore_env, Monomorphic_ctx).
Lemma ignore_prop_typed (Σ : global_env_ext) : Σ ;;; [] |-E ignore_prop_body : iv_PP.
Proof.
  apply typeE_Lambda.
  - exact (iv_vass Σ [] si_na si_P _ (iv_P_typed Σ [] localenv_nil) eq_refl).
  - exact (iv_False_typed Σ _ (iv_wf_P Σ [] localenv_nil)).
Qed.
Lemma ignore_wfE : wfE ignore_env.
Proof.
  destruct si_wfE as [hu [hr _]]. split; [exact hu|]. split; [exact hr|].
  apply globenv_decl; [constructor|]. constructor.
  - constructor.
  - exact si_on_udecl.
  - exact (iv_vdef si_Σ0 [] si_na ignore_prop_body iv_PP _
      (ignore_prop_typed si_Σ0) (iv_PP_typed si_Σ0 [] localenv_nil) eq_refl).
  - cbn. intros op h; discriminate h.
Qed.
Lemma ignore_wf_extE : wf_extE ignore_Σ.
Proof. split; [exact ignore_wfE|exact si_on_udecl]. Qed.
Definition ignore_X : canonical_abstract_env_impl.π2.π1 :=
  build_reference_impl_ext ignore_Σ (sq ignore_wf_extE).
Definition r8_arg_l : term := iter_id 6 iv_False.
Definition r8_arg_r : term := iv_True.
Definition r8_t : term := tApp (tConst ignore_prop_kn []) r8_arg_l.
Definition r8_u : term := tApp (tConst ignore_prop_kn []) r8_arg_r.
Lemma r8_arg_l_typed : ignore_Σ ;;; [] |-E r8_arg_l : si_P.
Proof. exact (iter_id_typed ignore_Σ 6 [] localenv_nil iv_False (iv_False_typed ignore_Σ [] localenv_nil)). Qed.
Lemma r8_arg_r_typed : ignore_Σ ;;; [] |-E r8_arg_r : si_P.
Proof. exact (iv_True_typed ignore_Σ [] localenv_nil). Qed.
Lemma ignore_const_typed : ignore_Σ ;;; [] |-E tConst ignore_prop_kn [] : iv_PP.
Proof. exact (typeE_Const ignore_Σ [] ignore_prop_kn [] ignore_cb localenv_nil (or_introl eq_refl) eq_refl). Qed.
Lemma r8_t_typed : ignore_Σ ;;; [] |-E r8_t : si_P.
Proof. exact (typeE_App _ _ _ si_na si_P si_P _ _ (iv_PP_typed _ [] localenv_nil) ignore_const_typed r8_arg_l_typed). Qed.
Lemma r8_u_typed : ignore_Σ ;;; [] |-E r8_u : si_P.
Proof. exact (typeE_App _ _ _ si_na si_P si_P _ _ (iv_PP_typed _ [] localenv_nil) ignore_const_typed r8_arg_r_typed). Qed.
Lemma r8_harg_l : forall Σ, abstract_env_ext_rel ignore_X Σ -> welltypedE Σ [] r8_arg_l.
Proof. intros Σ ->. exact (iswelltypedE r8_arg_l_typed). Qed.
Lemma r8_harg_r : forall Σ, abstract_env_ext_rel ignore_X Σ -> welltypedE Σ [] r8_arg_r.
Proof. intros Σ ->. exact (iswelltypedE r8_arg_r_typed). Qed.
Lemma r8_ht : forall Σ, abstract_env_ext_rel ignore_X Σ -> welltypedE Σ [] r8_t.
Proof. intros Σ ->. exact (iswelltypedE r8_t_typed). Qed.
Lemma r8_hu : forall Σ, abstract_env_ext_rel ignore_X Σ -> welltypedE Σ [] r8_u.
Proof. intros Σ ->. exact (iswelltypedE r8_u_typed). Qed.
Definition r8_cfu := fuel_of_N 32%N.
Definition r8_rfu := fuel_of_N 5%N.

(* Each conversion step hands its sub-comparisons the predecessor of its own fuel
   ([PCUICSafeConversionEta.isconv_full_fuel]); the reduction fuel is passed unchanged
   to every reducer call. These lemmas name the predecessors of [fuel_of_N n]. *)
Definition fuel_pred (f : fuel) : fuel := match f with FuelO => FuelO | FuelS k => k tt end.
Fixpoint fuel_pred_iter (d : nat) (f : fuel) : fuel :=
  match d with 0 => f | S d => fuel_pred_iter d (fuel_pred f) end.
Lemma fuel_of_pos_shift p : forall f,
  fuel_of_pos p (fun _ => FuelS (fun _ => f)) = FuelS (fun _ => fuel_of_pos p (fun _ => f)).
Proof.
  induction p as [p IH|p IH|]; intros f; [| |reflexivity].
  - change (FuelS (fun _ => fuel_of_pos p (fun _ => fuel_of_pos p (fun _ => FuelS (fun _ => f)))) =
            FuelS (fun _ => FuelS (fun _ => fuel_of_pos p (fun _ => fuel_of_pos p (fun _ => f))))).
    rewrite IH, IH. reflexivity.
  - change (fuel_of_pos p (fun _ => fuel_of_pos p (fun _ => FuelS (fun _ => f))) =
            FuelS (fun _ => fuel_of_pos p (fun _ => fuel_of_pos p (fun _ => f)))).
    rewrite IH, IH. reflexivity.
Qed.
Lemma fuel_of_pos_succ p : forall f,
  fuel_of_pos (Pos.succ p) (fun _ => f) = FuelS (fun _ => fuel_of_pos p (fun _ => f)).
Proof.
  induction p as [p IH|p IH|]; intros f; [|reflexivity|reflexivity].
  change (fuel_of_pos (Pos.succ p) (fun _ => fuel_of_pos (Pos.succ p) (fun _ => f)) =
          FuelS (fun _ => FuelS (fun _ => fuel_of_pos p (fun _ => fuel_of_pos p (fun _ => f))))).
  rewrite IH, IH, fuel_of_pos_shift. reflexivity.
Qed.
Lemma fuel_of_N_pred n : fuel_pred (fuel_of_N (N.succ n)) = fuel_of_N n.
Proof.
  destruct n as [|p]; [reflexivity|].
  change (fuel_pred (fuel_of_pos (Pos.succ p) (fun _ => FuelO)) = fuel_of_pos p (fun _ => FuelO)).
  rewrite fuel_of_pos_succ. reflexivity.
Qed.
Lemma fuel_pred_iter_of_N d m :
  fuel_pred_iter d (fuel_of_N (N.of_nat (d + m))) = fuel_of_N (N.of_nat m).
Proof.
  induction d as [|d IH]; [reflexivity|].
  change (fuel_pred_iter d (fuel_pred (fuel_of_N (N.of_nat (S (d + m))))) = fuel_of_N (N.of_nat m)).
  assert (hs : N.of_nat (S (d + m)) = N.succ (N.of_nat (d + m))) by (destruct (d + m); reflexivity).
  rewrite hs, fuel_of_N_pred. exact IH.
Qed.
(* The d-th conversion step under the R8 root runs at [fuel_of_N (32 - d)]. *)
Lemma r8_cfu_predecessor d m : (d + m = 32)%nat ->
  fuel_pred_iter d r8_cfu = fuel_of_N (N.of_nat m).
Proof.
  intros h. unfold r8_cfu. rewrite <- (fuel_pred_iter_of_N d m), h. reflexivity.
Qed.
(* The same for the shipping bounded conversion fuel, 1278. *)
Lemma r9_cfu_predecessor d m : (d + m = 1278)%nat ->
  fuel_pred_iter d PCUICTypeCheckerEta.bounded_oracle_conv_fuel = fuel_of_N (N.of_nat m).
Proof.
  intros h. unfold PCUICTypeCheckerEta.bounded_oracle_conv_fuel, PCUICTypeCheckerEta.bounded_oracle_conv_fuel_N.
  rewrite <- (fuel_pred_iter_of_N d m), h. reflexivity.
Qed.

(* R9: a bodiless constant [r9_axiom : Prop -> Prop] applied to a 2^20-step identity chain.
   Its argument needs more reduction fuel than the bounded 1760 units and more steps than
   the short machine's 10^6. After the argument comparison runs out of fuel, the Const
   view finds no body and [unfold_prims_args] finds no primitive step, so the answer is the
   ordinary [NotFoundConstant], although the two applications are convertible. *)
Definition r9_ax_kn : kername := (MPfile ["EtaCbnPortfolio"], "r9_axiom").
Definition r9_ax_cb : constant_body :=
  {| cst_type := iv_PP; cst_body := None;
     cst_universes := Monomorphic_ctx; cst_relevance := Relevant |}.
Definition r9_env : global_env :=
  mk_global_env ContextSet.empty [(r9_ax_kn, ConstantDecl r9_ax_cb)] Retroknowledge.empty.
Definition r9_Σ : global_env_ext := (r9_env, Monomorphic_ctx).
Lemma r9_wfE : wfE r9_env.
Proof.
  destruct si_wfE as [hu [hr _]]. split; [exact hu|]. split; [exact hr|].
  apply globenv_decl; [constructor|]. constructor.
  - constructor.
  - exact si_on_udecl.
  - exact (iv_vass si_Σ0 [] si_na iv_PP iv_sPP (iv_PP_typed si_Σ0 [] localenv_nil) eq_refl).
  - cbn. intros op h; discriminate h.
Qed.
Lemma r9_wf_extE : wf_extE r9_Σ.
Proof. split; [exact r9_wfE|exact si_on_udecl]. Qed.
Definition r9_X : canonical_abstract_env_impl.π2.π1 :=
  build_reference_impl_ext r9_Σ (sq r9_wf_extE).
Definition r9_arg_l : term := tApp (schedule_iter 20) iv_False.
Definition r9_t : term := tApp (tConst r9_ax_kn []) r9_arg_l.
Definition r9_u : term := tApp (tConst r9_ax_kn []) iv_False.
Lemma r9_arg_l_typed : r9_Σ ;;; [] |-E r9_arg_l : si_P.
Proof.
  exact (typeE_App r9_Σ [] (schedule_iter 20) si_na si_P si_P iv_sPP iv_False
    (iv_PP_typed r9_Σ [] localenv_nil) (schedule_iter_typed r9_Σ 20 [] localenv_nil)
    (iv_False_typed r9_Σ [] localenv_nil)).
Qed.
Lemma r9_ax_typed : r9_Σ ;;; [] |-E tConst r9_ax_kn [] : iv_PP.
Proof. exact (typeE_Const r9_Σ [] r9_ax_kn [] r9_ax_cb localenv_nil (or_introl eq_refl) eq_refl). Qed.
Lemma r9_t_typed : r9_Σ ;;; [] |-E r9_t : si_P.
Proof. exact (typeE_App _ _ _ si_na si_P si_P _ _ (iv_PP_typed _ [] localenv_nil) r9_ax_typed r9_arg_l_typed). Qed.
Lemma r9_u_typed : r9_Σ ;;; [] |-E r9_u : si_P.
Proof.
  exact (typeE_App _ _ _ si_na si_P si_P _ _ (iv_PP_typed _ [] localenv_nil) r9_ax_typed
    (iv_False_typed r9_Σ [] localenv_nil)).
Qed.
Lemma r9_harg_l : forall Σ, abstract_env_ext_rel r9_X Σ -> welltypedE Σ [] r9_arg_l.
Proof. intros Σ ->. exact (iswelltypedE r9_arg_l_typed). Qed.
Lemma r9_ht : forall Σ, abstract_env_ext_rel r9_X Σ -> welltypedE Σ [] r9_t.
Proof. intros Σ ->. exact (iswelltypedE r9_t_typed). Qed.
Lemma r9_hu : forall Σ, abstract_env_ext_rel r9_X Σ -> welltypedE Σ [] r9_u.
Proof. intros Σ ->. exact (iswelltypedE r9_u_typed). Qed.
Definition r9_hfalse : forall Σ, abstract_env_ext_rel r9_X Σ -> welltypedE Σ [] iv_False :=
  fun Σ _ => iswelltypedE (iv_False_typed Σ [] localenv_nil).

Definition schedule_ordinary_error : ConversionError := HeadMismatch Conv [] iv_False [] iv_PP.
Definition schedule_full_error : ConversionError := HeadMismatch Cumul [] iv_PP [] iv_False.
Definition schedule_bounded_nested_fuel : ConversionError :=
  LambdaNotConvertibleTypes [] si_na si_P (tRel 0) [] si_na si_P (tRel 0)
    (ConvNotEnoughFuel "bounded-nested-site").
Definition schedule_full_nested_fuel : ConversionError :=
  ProdNotConvertibleDomains [] si_na si_P iv_False [] si_na si_P iv_PP
    (ConvNotEnoughFuel "full-nested-site").

Section schedule_rows.
  (* [make_oracle] takes the four fields, in the record's declared order. *)
  Definition make_oracle := @PCUICTypeCheckerEta.Build_conv_oracle default_checker_flags schedule_normal.
  Definition error_only_oracle (eb ef : ConversionError) : PCUICTypeCheckerEta.conv_oracle.
  Proof.
    refine (make_oracle (fun _ _ _ _ _ _ _ _ => Some ef) _
      (fun _ _ _ _ _ _ _ _ _ _ => Some eb) _); intros; discriminate.
  Defined.
  Definition bounded_error_real_full (eb : ConversionError) : PCUICTypeCheckerEta.conv_oracle.
  Proof.
    refine (make_oracle SafeTemplateCheckerEtaConv.eta_oracle_conv
      SafeTemplateCheckerEtaConv.eta_oracle_conv_sound
      (fun _ _ _ _ _ _ _ _ _ _ => Some eb) _); intros; discriminate.
  Defined.
  Definition real_bounded_error_full (ef : ConversionError) : PCUICTypeCheckerEta.conv_oracle.
  Proof.
    refine (make_oracle (fun _ _ _ _ _ _ _ _ => Some ef) _
      SafeTemplateCheckerEtaConv.eta_oracle_conv_bounded
      SafeTemplateCheckerEtaConv.eta_oracle_conv_bounded_sound); intros; discriminate.
  Defined.
  (* R5's oracle: the bounded field is error-only, and the full field accepts exactly the eta
     pair [tRel 0], [schedule_eta] in [schedule_eta_Γ], by the syntactic test [eta_pair_test].
     Its soundness is [schedule_eta_convertible]; no real oracle runs. *)
  Definition eta_pair_test (Γ : context) (t u : term) : bool :=
    ReflectEq.eqb Γ schedule_eta_Γ && ReflectEq.eqb t (tRel 0) && ReflectEq.eqb u schedule_eta.
  Lemma eta_pair_test_sound Γ t u :
    eta_pair_test Γ t u = true -> Γ = schedule_eta_Γ /\ t = tRel 0 /\ u = schedule_eta.
  Proof.
    unfold eta_pair_test. intros h.
    apply andb_prop in h as [hΓt hu]. apply andb_prop in hΓt as [hΓ ht].
    exact (conj (ReflectEq.eqb_eq _ _ hΓ) (conj (ReflectEq.eqb_eq _ _ ht) (ReflectEq.eqb_eq _ _ hu))).
  Qed.
  Definition eta_witness_full (eb : ConversionError) : PCUICTypeCheckerEta.conv_oracle.
  Proof.
    refine (make_oracle
      (fun _ _ Γ _ t _ u _ =>
        if eta_pair_test Γ t u then None else Some (ConvNotEnoughFuel "eta-witness-other-pair"))
      _ (fun _ _ _ _ _ _ _ _ _ _ => Some eb) _).
    - intros X_type X Γ pb t ht u hu. cbv beta.
      destruct (eta_pair_test Γ t u) eqn:e; intros h Σ wfΣ; [|discriminate h].
      destruct (eta_pair_test_sound Γ t u e) as [-> [-> ->]].
      exact (schedule_eta_convertible Σ pb).
    - intros; discriminate.
  Defined.
  Definition schedule_accepts {A : Type} (r : PCUICTypeCheckerEta.check_result A) : bool :=
    match r with PCUICTypeCheckerEta.Checked_c _ => true | PCUICTypeCheckerEta.TypeError_c _ _ => false | PCUICTypeCheckerEta.Refused_c _ => false end.

  Example portfolio_bounds :
    PCUICTypeCheckerEta.cbn_short_steps = 1000000%N /\
    PCUICTypeCheckerEta.bounded_oracle_conv_fuel_N = 1278%N /\
    PCUICTypeCheckerEta.bounded_oracle_red_fuel_N = 1760%N.
  Proof. repeat split; reflexivity. Qed.
  (* R1-R3's whole-convert rows do not show which stage accepted. Attribution comes from
     [R1_syntactic_test_true], [R2_syntactic_test_false], [short_shared_definition_succeeds],
     [short_really_exhausts] and [real_bounded_oracle_accepts_prod]. *)
  Example R1_syntactic pb :
    schedule_accepts (PCUICTypeCheckerEta.convert _ schedule_X
      (CO := error_only_oracle (ConvNotEnoughFuel "R1-bounded-unreachable") (ConvNotEnoughFuel "R1-full-unreachable"))
      pb [] iv_False iv_False schedule_hfalse schedule_hfalse) = true.
  Proof. destruct pb; vm_compute; reflexivity. Qed.
  Example R2_short_machine pb :
    schedule_accepts (PCUICTypeCheckerEta.convert _ schedule_X
      (CO := error_only_oracle (ConvNotEnoughFuel "R2-bounded-unreachable") (ConvNotEnoughFuel "R2-full-unreachable"))
      pb schedule_shared_Γ (tRel 0) schedule_shared_beta schedule_hshared schedule_hshared_beta) = true.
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
    cbn_run _ schedule_slow_X [] 0 pb schedule_prod_t schedule_prod_u = CbnYes.
  Proof. destruct pb; vm_compute; reflexivity. Qed.
  Example real_bounded_oracle_accepts_prod pb :
    SafeTemplateCheckerEtaConv.eta_oracle_conv_bounded _ schedule_slow_X
      PCUICTypeCheckerEta.bounded_oracle_conv_fuel PCUICTypeCheckerEta.bounded_oracle_red_fuel
      [] pb schedule_prod_t schedule_hprod_t schedule_prod_u schedule_hprod_u = None.
  Proof. destruct pb; vm_compute; reflexivity. Qed.
  Example R3_bounded_oracle_accepts pb :
    schedule_accepts (PCUICTypeCheckerEta.convert _ schedule_slow_X
      (CO := SafeTemplateCheckerEtaConv.eta_conv_oracle)
      pb [] schedule_prod_t schedule_prod_u schedule_hprod_t schedule_hprod_u) = true.
  Proof. destruct pb; vm_compute; reflexivity. Qed.
  (* Stage attribution comes from [short_really_exhausts] and [real_bounded_oracle_accepts_prod]. *)
  Example R3_prod_accepts_with_error_only_full_oracle pb :
    schedule_accepts (PCUICTypeCheckerEta.convert _ schedule_slow_X
      (CO := real_bounded_error_full (ConvNotEnoughFuel "R3-full-unreachable"))
      pb [] schedule_prod_t schedule_prod_u schedule_hprod_t schedule_hprod_u) = true.
  Proof. destruct pb; vm_compute; reflexivity. Qed.
  Example R4a_bounded_ordinary_full_machine pb :
    schedule_accepts (PCUICTypeCheckerEta.convert _ schedule_slow_X
      (CO := bounded_error_real_full schedule_ordinary_error)
      pb [] schedule_prod_t schedule_prod_u schedule_hprod_t schedule_hprod_u) = true.
  Proof. destruct pb; vm_compute; reflexivity. Qed.
  Example R4b_bounded_direct_full_machine pb :
    schedule_accepts (PCUICTypeCheckerEta.convert _ schedule_slow_X
      (CO := bounded_error_real_full (ConvNotEnoughFuel "bounded-direct-site"))
      pb [] schedule_prod_t schedule_prod_u schedule_hprod_t schedule_hprod_u) = true.
  Proof. destruct pb; vm_compute; reflexivity. Qed.
  Example R4b_bounded_nested_full_machine pb :
    schedule_accepts (PCUICTypeCheckerEta.convert _ schedule_slow_X
      (CO := bounded_error_real_full schedule_bounded_nested_fuel)
      pb [] schedule_prod_t schedule_prod_u schedule_hprod_t schedule_hprod_u) = true.
  Proof. destruct pb; vm_compute; reflexivity. Qed.
  (* A full error field cannot be reached when the full machine accepts. *)
  Example R4_full_machine_without_full_oracle pb :
    schedule_accepts (PCUICTypeCheckerEta.convert _ schedule_slow_X
      (CO := error_only_oracle schedule_ordinary_error (ConvNotEnoughFuel "R4-full-unreachable"))
      pb [] schedule_prod_t schedule_prod_u schedule_hprod_t schedule_hprod_u) = true.
  Proof. destruct pb; vm_compute; reflexivity. Qed.
  Example short_eta_no_rule pb :
    cbn_run_budget _ schedule_X schedule_eta_Γ 1 PCUICTypeCheckerEta.cbn_short_steps pb (tRel 0) schedule_eta = CbnNoRule.
  Proof. destruct pb; vm_compute; reflexivity. Qed.
  Example full_eta_no_rule pb :
    cbn_run _ schedule_X schedule_eta_Γ 1 pb (tRel 0) schedule_eta = CbnNoRule.
  Proof. destruct pb; vm_compute; reflexivity. Qed.
  (* R5: the syntax test fails, both machines answer [CbnNoRule] ([short_eta_no_rule],
     [full_eta_no_rule]), the bounded field errs, and the witness full field accepts.
     The real oracles' answers on this pair come from D's native capture [P2-R5], not a Rocq
     computation (plan decision dispatch://BET-2428/comment/f8e58345-ea2e-4453-8a32-4f7ff5b2ae19). *)
  Example R5_full_oracle_rescue pb :
    schedule_accepts (PCUICTypeCheckerEta.convert _ schedule_X
      (CO := eta_witness_full schedule_ordinary_error)
      pb schedule_eta_Γ (tRel 0) schedule_eta schedule_heta_l schedule_heta_r) = true.
  Proof. destruct pb; vm_compute; reflexivity. Qed.
  Example R5_full_oracle_rescue_after_fuel pb :
    schedule_accepts (PCUICTypeCheckerEta.convert _ schedule_X
      (CO := eta_witness_full (ConvNotEnoughFuel "bounded-site"))
      pb schedule_eta_Γ (tRel 0) schedule_eta schedule_heta_l schedule_heta_r) = true.
  Proof. destruct pb; vm_compute; reflexivity. Qed.
  Example R6_errors_distinct : schedule_ordinary_error <> schedule_full_error.
  Proof. discriminate. Qed.
  (* The refusal is matched field by field, as aa5310a1's S5 did. The equation with the whole refusal, which holds
     [schedule_X], did not finish under vm_compute or lazy (workbench b572756b8215, requests 14 and 17), while the
     error and [t'] alone computed in under 0.01 s (request 16); normalising the environment is the inferred cost. *)
  Example R6_full_error_preserved pb :
    match PCUICTypeCheckerEta.convert _ schedule_X
      (CO := error_only_oracle schedule_ordinary_error schedule_full_error)
      pb [] iv_False iv_PP schedule_hfalse schedule_hpp with
    | PCUICTypeCheckerEta.Refused_c (NotCumulSmaller _ le _ Γ t u t' u' e) =>
        (le, Γ, t, u, t', u', e) = (false, [], iv_False, iv_PP, iv_False, iv_PP, schedule_full_error)
    | _ => False
    end.
  Proof. destruct pb; vm_compute; reflexivity. Qed.
  Example R7_full_direct_site pb :
    PCUICTypeCheckerEta.convert _ schedule_X
      (CO := error_only_oracle (ConvNotEnoughFuel "bounded-site") (ConvNotEnoughFuel "full-direct-site"))
      pb [] iv_False iv_PP schedule_hfalse schedule_hpp =
    PCUICTypeCheckerEta.Refused_c (NotEnoughFuel "full-direct-site").
  Proof. destruct pb; vm_compute; reflexivity. Qed.
  Example R7_full_nested_site pb :
    PCUICTypeCheckerEta.convert _ schedule_X
      (CO := error_only_oracle (ConvNotEnoughFuel "bounded-site") schedule_full_nested_fuel)
      pb [] iv_False iv_PP schedule_hfalse schedule_hpp =
    PCUICTypeCheckerEta.Refused_c (NotEnoughFuel "full-nested-site").
  Proof. destruct pb; vm_compute; reflexivity. Qed.
  Example R8_arg_exhausts_fuel pb :
    option_map conv_error_fuel (SafeTemplateCheckerEtaConv.eta_oracle_conv_bounded _ ignore_X
      r8_cfu r8_rfu [] pb r8_arg_l r8_harg_l r8_arg_r r8_harg_r) = Some (Some "isconv_red 1").
  Proof. destruct pb; vm_compute; reflexivity. Qed.
  Example R4a_prod_ordinary_error_then_full_machine pb :
    schedule_accepts (PCUICTypeCheckerEta.convert _ schedule_slow_X
      (CO := bounded_error_real_full schedule_ordinary_error)
      pb [] schedule_prod_t schedule_prod_u schedule_hprod_t schedule_hprod_u) = true.
  Proof. exact (R4a_bounded_ordinary_full_machine pb). Qed.
  Example R5_eta_ordinary_error_then_full_oracle pb :
    schedule_accepts (PCUICTypeCheckerEta.convert _ schedule_X
      (CO := eta_witness_full schedule_ordinary_error)
      pb schedule_eta_Γ (tRel 0) schedule_eta schedule_heta_l schedule_heta_r) = true.
  Proof. exact (R5_full_oracle_rescue pb). Qed.
  Example R6_negative_machines_refuse pb :
    map (fun steps => cbn_conv_budget _ schedule_X steps pb [] iv_False iv_PP)
      [0%N; 1%N; PCUICTypeCheckerEta.cbn_short_steps; PCUICCallByNeedEta.cbn_steps]
    = [false; false; false; false].
  Proof. destruct pb; vm_compute; reflexivity. Qed.
  Example R6_real_oracle_negative_is_ordinary pb :
    option_map conv_error_fuel (SafeTemplateCheckerEtaConv.eta_oracle_conv _ schedule_X [] pb
      iv_False schedule_hfalse iv_PP schedule_hpp) = Some None.
  Proof. destruct pb; vm_compute; reflexivity. Qed.

  (* The exact first test of [PCUICTypeCheckerEta.convert]. *)
  Definition syntactic_test (X_type : abstract_env_impl) (X : X_type.π2.π1) pb t u : bool :=
    PCUICEqualityDec.eqb_term_upto_univ_napp (PCUICWfEnvEta.abstract_env_compare_universe X)
      (PCUICWfEnvEta.abstract_env_compare_sort X)
      (PCUICTypeCheckerEta.abstract_env_compare_global_instance X_type X) pb 0 t u.
  Example R1_syntactic_test_true pb : syntactic_test _ schedule_X pb iv_False iv_False = true.
  Proof. destruct pb; vm_compute; reflexivity. Qed.
  Example R2_syntactic_test_false pb :
    syntactic_test _ schedule_X pb (tRel 0) schedule_shared_beta = false.
  Proof. destruct pb; vm_compute; reflexivity. Qed.
  Example R3_R4_syntactic_test_false pb :
    syntactic_test _ schedule_slow_X pb schedule_prod_t schedule_prod_u = false.
  Proof. destruct pb; vm_compute; reflexivity. Qed.
  Example R5_syntactic_test_false pb :
    syntactic_test _ schedule_X pb (tRel 0) schedule_eta = false.
  Proof. destruct pb; vm_compute; reflexivity. Qed.

  (* R4b isolated: both oracle fields are error-only and the short machine exhausts,
     so only the full machine can accept. *)
  Example R4b_direct_full_machine_only pb :
    schedule_accepts (PCUICTypeCheckerEta.convert _ schedule_slow_X
      (CO := error_only_oracle (ConvNotEnoughFuel "bounded-direct-site") (ConvNotEnoughFuel "R4b-full-unreachable"))
      pb [] schedule_prod_t schedule_prod_u schedule_hprod_t schedule_hprod_u) = true.
  Proof. destruct pb; vm_compute; reflexivity. Qed.
  Example R4b_nested_full_machine_only pb :
    schedule_accepts (PCUICTypeCheckerEta.convert _ schedule_slow_X
      (CO := error_only_oracle schedule_bounded_nested_fuel (ConvNotEnoughFuel "R4b-full-unreachable"))
      pb [] schedule_prod_t schedule_prod_u schedule_hprod_t schedule_hprod_u) = true.
  Proof. destruct pb; vm_compute; reflexivity. Qed.

  (* R8: the application comparison reaches the argument comparison after three steps
     (Reduction, Term, Args), so it compares the arguments at Conv, at conversion fuel
     [fuel_of_N 29] ([r8_cfu_predecessor] with d = 3), with a fresh reduction fuel 5. Its
     first step reduces [r8_arg_l] in the empty focus context, as the bare comparison does.
     The bare comparison runs out of reduction fuel at every conversion fuel 1..32;
     at 0 the conversion fuel itself is empty. The real bounded oracle's success on the
     applications after that exhaustion comes from D's native capture [P2-R8], not a Rocq
     computation: in Rocq it did not finish within 60 s even at conversion fuel 6 (plan decision
     dispatch://BET-2428/comment/5ecf8b83-62a8-401d-b216-ccfc65a0b146). *)
  Definition r8_arg_answers pb :=
    map (fun n => option_map conv_error_fuel (SafeTemplateCheckerEtaConv.eta_oracle_conv_bounded _ ignore_X
        (fuel_of_N (N.of_nat n)) r8_rfu [] pb r8_arg_l r8_harg_l r8_arg_r r8_harg_r)) (seq 0 33).
  Example R8_arg_exhausts_at_every_cfu pb :
    r8_arg_answers pb = Some (Some "isconv_full") :: map (fun _ => Some (Some "isconv_red 1")) (seq 1 32).
  Proof. destruct pb; vm_compute; reflexivity. Qed.
  Example R8_arguments_not_convertible pb :
    option_map conv_error_fuel (SafeTemplateCheckerEtaConv.eta_oracle_conv _ ignore_X [] pb
      r8_arg_l r8_harg_l r8_arg_r r8_harg_r) = Some None.
  Proof. destruct pb; vm_compute; reflexivity. Qed.
  (* R8's applications are convertible, with no oracle computation: each side unfolds
     [ignore_prop_kn] ([PCUICReduction.red_delta] under [PCUICReduction.app_red_l]) and
     beta-reduces ([PCUICReduction.red_beta]) to [iv_False]. [iv_False] is closed, so the
     substitution drops the argument, and both reductions end at [iv_False]. *)
  Lemma R8_applications_convertible pb :
    forall Σ (wfΣ : abstract_env_ext_rel ignore_X Σ),
      squash (PCUICWellScopedCumulativityEta.ws_cumul_pbE pb Σ [] r8_t r8_u).
  Proof.
    intros Σ ->.
    assert (hred : forall arg,
      PCUICReduction.red ignore_Σ [] (tApp (tConst ignore_prop_kn []) arg) iv_False).
    { intros arg.
      exact (PCUICReduction.red_trans ignore_Σ [] (tApp (tConst ignore_prop_kn []) arg)
        (tApp ignore_prop_body arg) iv_False
        (PCUICReduction.red1_red ignore_Σ [] (tApp (tConst ignore_prop_kn []) arg)
          (tApp ignore_prop_body arg)
          (PCUICReduction.app_red_l ignore_Σ [] (tConst ignore_prop_kn []) ignore_prop_body arg
            (PCUICReduction.red_delta ignore_Σ [] ignore_prop_kn ignore_cb ignore_prop_body
              (or_introl eq_refl) [] eq_refl)))
        (PCUICReduction.red1_red ignore_Σ [] (tApp ignore_prop_body arg) iv_False
          (PCUICReduction.red_beta ignore_Σ [] si_na si_P iv_False arg))). }
    apply sq. constructor.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - exact (PCUICEtaI5A2.BE_JoinE ignore_Σ [] pb r8_t r8_u iv_False iv_False
        (PCUICWellScopedCumulativityEta.BE_red ignore_Σ [] r8_t iv_False (hred r8_arg_l))
        (PCUICWellScopedCumulativityEta.BE_red ignore_Σ [] r8_u iv_False (hred r8_arg_r))
        (PCUICEtaI5A2.RF_refl ignore_Σ pb 0 _)).
  Qed.

  (* R9 after inner exhaustion: the argument comparison runs at [fuel_of_N 1275]
     ([r9_cfu_predecessor] with d = 3) and runs out of reduction fuel there. The real bounded
     oracle's ordinary error on this convertible pair at the shipping fuels comes from D's native
     capture [P2-R9], not a Rocq computation (plan decision
     dispatch://BET-2428/comment/5ecf8b83-62a8-401d-b216-ccfc65a0b146). *)
  Definition r9_arg_answers pb :=
    map (fun n => option_map conv_error_fuel (SafeTemplateCheckerEtaConv.eta_oracle_conv_bounded _ r9_X
        (fuel_of_N (N.of_nat n)) PCUICTypeCheckerEta.bounded_oracle_red_fuel [] pb
        r9_arg_l r9_harg_l iv_False r9_hfalse)) (seq 1270 9).
  Example R9_arg_exhausts_near_root pb :
    r9_arg_answers pb = map (fun _ => Some (Some "isconv_red 1")) (seq 1270 9).
  Proof. destruct pb; vm_compute; reflexivity. Qed.
  Example R9_short_machine_exhausts pb :
    cbn_run_budget _ r9_X [] 0 PCUICTypeCheckerEta.cbn_short_steps pb r9_t r9_u = CbnFail CbnWSteps.
  Proof. destruct pb; vm_compute; reflexivity. Qed.
  Example R9_full_machine_accepts pb :
    cbn_run _ r9_X [] 0 pb r9_t r9_u = CbnYes.
  Proof. destruct pb; vm_compute; reflexivity. Qed.
  (* R9's fall-through, as R4 does: the bounded field answers an ordinary error and the full field
     is error-only, so only the full machine can accept. *)
  Example R9_ordinary_error_then_r9_full_machine pb :
    schedule_accepts (PCUICTypeCheckerEta.convert _ r9_X
      (CO := error_only_oracle (NotFoundConstant r9_ax_kn) (ConvNotEnoughFuel "R9-full-unreachable"))
      pb [] r9_t r9_u r9_ht r9_hu) = true.
  Proof. destruct pb; vm_compute; reflexivity. Qed.
End schedule_rows.

Fixpoint first_none (k : nat) (l : list (option ConversionError)) : N :=
  match l with [] => 0%N | None :: _ => N.of_nat k | Some _ :: l' => first_none (S k) l' end.

Section fuel_rows.
  Fixpoint nest_prod (n : nat) (t : term) : term :=
    match n with 0 => t | S n => tProd si_na si_P (nest_prod n t) end.
  Lemma nest_prod_typed (Σ : global_env_ext) t
      (ht : forall Γ, wf_localE Σ Γ -> Σ ;;; Γ |-E t : si_P) n Γ (hΓ : wf_localE Σ Γ) :
    Σ ;;; Γ |-E nest_prod n t : si_P.
  Proof.
    induction n in Γ, hΓ |- *; [exact (ht Γ hΓ)|].
    exact (typeE_Prod Σ Γ si_na si_P (nest_prod n t) (Sort.super sProp) sProp
      (iv_vass_s Σ Γ si_na si_P _ (iv_P_typed Σ Γ hΓ) eq_refl) (IHn _ (iv_wf_P Σ Γ hΓ))).
  Qed.
  (* Conversion fuel: a beta redex under four products, against its reduct. *)
  Definition cfu_t := nest_prod 4 (tApp iv_id iv_False).
  Definition cfu_u := nest_prod 4 iv_False.
  Definition cfu_ht : forall Σ, abstract_env_ext_rel schedule_X Σ -> welltypedE Σ [] cfu_t :=
    fun Σ _ => iswelltypedE (nest_prod_typed Σ _ (iv_app_typed Σ) 4 [] localenv_nil).
  Definition cfu_hu : forall Σ, abstract_env_ext_rel schedule_X Σ -> welltypedE Σ [] cfu_u :=
    fun Σ _ => iswelltypedE (nest_prod_typed Σ _ (iv_False_typed Σ) 4 [] localenv_nil).
  (* Reduction fuel: a five-step beta chain against its reduct. *)
  Definition rfu_t := iter_id 5 iv_False.
  Definition rfu_ht : forall Σ, abstract_env_ext_rel schedule_X Σ -> welltypedE Σ [] rfu_t :=
    fun Σ _ => iswelltypedE (iter_id_typed Σ 5 [] localenv_nil iv_False (iv_False_typed Σ [] localenv_nil)).
  Definition cfu_result pb f := SafeTemplateCheckerEtaConv.eta_oracle_conv_bounded _ schedule_X
    f (fuel_of_N 64%N) [] pb cfu_t cfu_ht cfu_u cfu_hu.
  Definition rfu_result pb f := SafeTemplateCheckerEtaConv.eta_oracle_conv_bounded _ schedule_X
    (fuel_of_N 64%N) f [] pb rfu_t rfu_ht iv_False schedule_hfalse.
  Definition cfu_K := first_none 0 (map (fun n => cfu_result Conv (fuel_of_N (N.of_nat n))) (seq 0 64)).
  Definition rfu_K := first_none 0 (map (fun n => rfu_result Conv (fuel_of_N (N.of_nat n))) (seq 0 64)).
  Eval vm_compute in (cfu_K, rfu_K).
  (* Hand traces. Conversion: two steps (Reduction, Term) per product, then Reduction, Term,
     Fallback and Args on the innermost [Prop] and [tRel 0] pairs: 4 * 2 + 6 = 14.
     Reduction: one machine unit per step on [iter_id 5 iv_False]: 2 * 5 + 1 = 11. *)
  Example cfu_K_value : cfu_K = 14%N.
  Proof. vm_compute. reflexivity. Qed.
  Example rfu_K_value : rfu_K = 11%N.
  Proof. vm_compute. reflexivity. Qed.
  Example fuel_K_at_least_2 : (2 <=? cfu_K)%N = true /\ (2 <=? rfu_K)%N = true.
  Proof. split; vm_compute; reflexivity. Qed.
  (* Below K, the error names the tested fuel's own site, possibly nested. *)
  Example cfu_0 pb :
    option_map conv_error_fuel (cfu_result pb (fuel_of_N 0%N)) = Some (Some "isconv_full").
  Proof. destruct pb; vm_compute; reflexivity. Qed.
  Example cfu_K_minus_1 pb :
    option_map conv_error_fuel (cfu_result pb (fuel_of_N (N.pred cfu_K))) = Some (Some "isconv_full").
  Proof. destruct pb; vm_compute; reflexivity. Qed.
  Example cfu_at_K pb : cfu_result pb (fuel_of_N cfu_K) = None.
  Proof. destruct pb; vm_compute; reflexivity. Qed.
  Example cfu_K_plus_1 pb : cfu_result pb (fuel_of_N (N.succ cfu_K)) = None.
  Proof. destruct pb; vm_compute; reflexivity. Qed.
  Example cfu_default pb : cfu_result pb default_fuel = None.
  Proof. destruct pb; vm_compute; reflexivity. Qed.
  Example cfu_full_default pb :
    SafeTemplateCheckerEtaConv.eta_oracle_conv _ schedule_X [] pb cfu_t cfu_ht cfu_u cfu_hu = None.
  Proof. destruct pb; vm_compute; reflexivity. Qed.
  Example rfu_0 pb :
    option_map conv_error_fuel (rfu_result pb (fuel_of_N 0%N)) = Some (Some "isconv_red 1").
  Proof. destruct pb; vm_compute; reflexivity. Qed.
  Example rfu_K_minus_1 pb :
    option_map conv_error_fuel (rfu_result pb (fuel_of_N (N.pred rfu_K))) = Some (Some "isconv_red 1").
  Proof. destruct pb; vm_compute; reflexivity. Qed.
  Example rfu_at_K pb : rfu_result pb (fuel_of_N rfu_K) = None.
  Proof. destruct pb; vm_compute; reflexivity. Qed.
  Example rfu_K_plus_1 pb : rfu_result pb (fuel_of_N (N.succ rfu_K)) = None.
  Proof. destruct pb; vm_compute; reflexivity. Qed.
  Example rfu_default pb : rfu_result pb default_fuel = None.
  Proof. destruct pb; vm_compute; reflexivity. Qed.
  Example rfu_full_default pb :
    SafeTemplateCheckerEtaConv.eta_oracle_conv _ schedule_X [] pb rfu_t rfu_ht iv_False schedule_hfalse = None.
  Proof. destruct pb; vm_compute; reflexivity. Qed.
End fuel_rows.

Section failure_inventory.
  Definition cbn_why_name (w : cbn_why) : string :=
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
  Lemma failure_is_not_acceptance {cf : checker_flags} (X_type : abstract_env_impl)
      (X : X_type.π2.π1) steps pb Γ t u w :
    cbn_run_budget X_type X Γ #|Γ| steps pb t u = CbnFail w ->
    cbn_conv_budget X_type X steps pb Γ t u = false.
  Proof. intro h. unfold cbn_conv_budget. now rewrite h. Qed.
  Lemma no_rule_is_not_acceptance {cf : checker_flags} (X_type : abstract_env_impl)
      (X : X_type.π2.π1) steps pb Γ t u :
    cbn_run_budget X_type X Γ #|Γ| steps pb t u = CbnNoRule ->
    cbn_conv_budget X_type X steps pb Γ t u = false.
  Proof. intro h. unfold cbn_conv_budget. now rewrite h. Qed.
  Lemma no_rule_is_not_failure w : CbnNoRule <> CbnFail w.
  Proof. discriminate. Qed.
  (* Named arguments, including ignored payloads: no catch-all constructor arm. *)
  Definition conversion_error_name (e : ConversionError) : string :=
    match e with
    | NotFoundConstants c1 c2 => "NotFoundConstants"
    | NotFoundConstant c => "NotFoundConstant"
    | LambdaNotConvertibleTypes g1 na a1 t1 g2 nb a2 t2 inner => "LambdaNotConvertibleTypes"
    | LambdaNotConvertibleAnn g1 na a1 t1 g2 nb a2 t2 => "LambdaNotConvertibleAnn"
    | ProdNotConvertibleDomains g1 na a1 b1 g2 nb a2 b2 inner => "ProdNotConvertibleDomains"
    | ProdNotConvertibleAnn g1 na a1 b1 g2 nb a2 b2 => "ProdNotConvertibleAnn"
    | ContextNotConvertibleAnn g1 d1 g2 d2 => "ContextNotConvertibleAnn"
    | ContextNotConvertibleType g1 d1 g2 d2 => "ContextNotConvertibleType"
    | ContextNotConvertibleBody g1 d1 g2 d2 => "ContextNotConvertibleBody"
    | ContextNotConvertibleLength => "ContextNotConvertibleLength"
    | CaseOnDifferentInd g1 ci p c brs g2 cj q d brs2 => "CaseOnDifferentInd"
    | CasePredParamsUnequalLength g1 ci p c brs g2 cj q d brs2 => "CasePredParamsUnequalLength"
    | CasePredUnequalUniverseInstances g1 ci p c brs g2 cj q d brs2 => "CasePredUnequalUniverseInstances"
    | DistinctStuckProj g1 p c g2 q d => "DistinctStuckProj"
    | CannotUnfoldFix g1 mf i g2 mg j => "CannotUnfoldFix"
    | FixRargMismatch i g1 d mf1 mf2 g2 e mg1 mg2 => "FixRargMismatch"
    | FixMfixMismatch i g1 mf g2 mg => "FixMfixMismatch"
    | DistinctCoFix g1 mf i g2 mg j => "DistinctCoFix"
    | CoFixRargMismatch i g1 d mf1 mf2 g2 e mg1 mg2 => "CoFixRargMismatch"
    | CoFixMfixMismatch i g1 mf g2 mg => "CoFixMfixMismatch"
    | DistinctPrimTags g1 p g2 q => "DistinctPrimTags"
    | DistinctPrimValues g1 p g2 q => "DistinctPrimValues"
    | ArrayNotConvertibleLevels g1 a g2 b => "ArrayNotConvertibleLevels"
    | ArrayValuesNotSameLength g1 a g2 b => "ArrayValuesNotSameLength"
    | ArrayNotConvertibleValues g1 a g2 b inner => "ArrayNotConvertibleValues"
    | ArrayNotConvertibleDefault g1 a g2 b inner => "ArrayNotConvertibleDefault"
    | ArrayNotConvertibleTypes g1 a g2 b inner => "ArrayNotConvertibleTypes"
    | StackHeadError pb g1 t1 args1 u1 l1 g2 t2 u2 l2 inner => "StackHeadError"
    | StackTailError pb g1 t1 args1 u1 l1 g2 t2 u2 l2 inner => "StackTailError"
    | StackMismatch g1 t1 args1 l1 g2 t2 l2 => "StackMismatch"
    | HeadMismatch pb g1 t1 g2 t2 => "HeadMismatch"
    | EtaStackRefusal g1 t1 g2 t2 => "EtaStackRefusal"
    | ConvNotEnoughFuel site => "ConvNotEnoughFuel"
    end.
  Lemma oracle_error_is_not_acceptance (e : ConversionError) : Some e <> None.
  Proof. discriminate. Qed.
End failure_inventory.

(* A closed constant extension. The declaration is checked in the old environment;
   its body proof is never obtained from the comparison that will use it. *)
Definition portfolio_cb (A b : term) : constant_body :=
  {| cst_type := A; cst_body := Some b;
     cst_universes := Monomorphic_ctx; cst_relevance := Relevant |}.
Definition portfolio_add (Σ : global_env) kn A b : global_env :=
  mk_global_env Σ.(universes) ((kn, ConstantDecl (portfolio_cb A b)) :: Σ.(declarations)) Σ.(retroknowledge).
Lemma portfolio_add_wfE (Σ : global_env) kn A b s
    (hw : wfE Σ) (hf : fresh_global kn Σ.(declarations))
    (hu : on_udecl Σ.(universes) Monomorphic_ctx)
    (hb : (Σ, Monomorphic_ctx) ;;; [] |-E b : A)
    (hA : (Σ, Monomorphic_ctx) ;;; [] |-E A : tSort s)
    (hs : isSortRel s Relevant)
    (hp : prim_op_of Σ kn = None) :
  wfE (portfolio_add Σ kn A b).
Proof.
  destruct Σ as [univs decls retro].
  destruct hw as [hu0 [hr hd]]. split; [exact hu0|]. split; [exact hr|].
  apply globenv_decl; [exact hd|]. constructor.
  - exact hf.
  - exact hu.
  - exact (iv_vdef _ [] si_na b A s hb hA hs).
  - intros op hop. unfold prim_op_of in *. cbn in *. congruence.
Qed.

(* Delta gates are essential here. [nodelta] still performs beta/iota/fix;
   a beta-only discriminant would exhaust B01/B02, not a later entry. *)
Definition nat_gate_kn : kername := (MPfile ["EtaCbnPortfolio"], "nat_gate").
Definition nat_gate_ty : term := tProd si_na fo_N fo_N.
Definition nat_gate_body : term := tLambda si_na fo_N (iter_at fo_N 5 (tRel 0)).
Definition nat_gate (t : term) := tApp (tConst nat_gate_kn []) t.
Definition nat_z : term := tConstruct fo_ind 0 [].
Definition nat_s : term := tConstruct fo_ind 1 [].
Definition nat_ci : case_info :=
  {| ci_ind := fo_ind; ci_npar := 0; ci_relevance := Relevant; ci_cofix_nondep := true |}.
Definition nat_zna : aname := mkBindAnn (nNamed "N") Relevant.
Definition nat_pred : predicate term :=
  {| pparams := []; puinst := []; pcontext := ind_predicate_context fo_ind fo_mdecl fo_idecl;
     preturn := si_P |}.
Definition nat_bz : branch term := {| bcontext := []; bbody := iv_False |}.
Definition nat_bs : branch term :=
  {| bcontext := cstr_branch_context fo_ind fo_mdecl fo_cs; bbody := iv_False |}.
Definition nat_case c := tCase nat_ci nat_pred c [nat_bz; nat_bs].
Definition nat_case_type c := tApp (tLambda nat_zna fo_N si_P) c.
Definition nat_result_ty := tProd si_na fo_N si_P.
Definition nat_G_block : mfixpoint term :=
  [{| dname := si_na; dtype := nat_result_ty; dbody := tLambda si_na fo_N iv_False; rarg := 0 |}].
Definition nat_G := tFix nat_G_block 0.

Section nat_typing.
  Context (Σ : global_env_ext) (hd : declared_inductive Σ fo_ind fo_mdecl fo_idecl).
  Lemma nat_type_typed Γ (hΓ : wf_localE Σ Γ) : Σ ;;; Γ |-E fo_N : tSort Sort.type1.
  Proof. exact (typeE_Ind Σ Γ fo_ind [] fo_mdecl fo_idecl hΓ hd eq_refl). Qed.
  Lemma nat_zero_typed Γ (hΓ : wf_localE Σ Γ) : Σ ;;; Γ |-E nat_z : fo_N.
  Proof. exact (typeE_Construct Σ Γ fo_ind 0 [] fo_mdecl fo_idecl fo_cz hΓ (conj hd eq_refl) eq_refl). Qed.
  Lemma nat_succ_head_typed Γ (hΓ : wf_localE Σ Γ) :
    Σ ;;; Γ |-E nat_s : tProd si_na fo_N fo_N.
  Proof. exact (typeE_Construct Σ Γ fo_ind 1 [] fo_mdecl fo_idecl fo_cs hΓ (conj hd eq_refl) eq_refl). Qed.
  Lemma nat_wf_push Γ (hΓ : wf_localE Σ Γ) : wf_localE Σ (Γ ,, vass si_na fo_N).
  Proof. exact (iv_wf_vass Σ Γ si_na fo_N Sort.type1 hΓ (nat_type_typed Γ hΓ) eq_refl). Qed.
  Lemma nat_gate_type_typed Γ (hΓ : wf_localE Σ Γ) :
    Σ ;;; Γ |-E nat_gate_ty : tSort (Sort.sort_of_product Sort.type1 Sort.type1).
  Proof.
    apply typeE_Prod.
    - exact (iv_vass_s Σ Γ si_na fo_N Sort.type1 (nat_type_typed Γ hΓ) eq_refl).
    - exact (nat_type_typed _ (nat_wf_push Γ hΓ)).
  Qed.
  Lemma nat_iter_typed n Γ (hΓ : wf_localE Σ Γ) t (ht : Σ ;;; Γ |-E t : fo_N) :
    Σ ;;; Γ |-E iter_at fo_N n t : fo_N.
  Proof.
    exact (iter_at_typed Σ fo_N Sort.type1 nat_type_typed eq_refl eq_refl (fun _ => eq_refl) n Γ hΓ t ht).
  Qed.
  Lemma nat_gate_body_typed : Σ ;;; [] |-E nat_gate_body : nat_gate_ty.
  Proof.
    apply typeE_Lambda.
    - exact (iv_vass Σ [] si_na fo_N Sort.type1 (nat_type_typed [] localenv_nil) eq_refl).
    - exact (nat_iter_typed 5 _ (nat_wf_push [] localenv_nil) _
        (typeE_Rel Σ _ 0 (vass si_na fo_N) (nat_wf_push [] localenv_nil) eq_refl)).
  Qed.
  Lemma nat_succ_typed Γ (hΓ : wf_localE Σ Γ) t (ht : Σ ;;; Γ |-E t : fo_N) :
    Σ ;;; Γ |-E tApp nat_s t : fo_N.
  Proof. exact (typeE_App Σ Γ nat_s si_na fo_N fo_N _ t
    (nat_gate_type_typed Γ hΓ) (nat_succ_head_typed Γ hΓ) ht). Qed.
  Lemma nat_result_type_typed Γ (hΓ : wf_localE Σ Γ) :
    Σ ;;; Γ |-E nat_result_ty : tSort (Sort.sort_of_product Sort.type1 (Sort.super sProp)).
  Proof.
    apply typeE_Prod.
    - exact (iv_vass_s Σ Γ si_na fo_N Sort.type1 (nat_type_typed Γ hΓ) eq_refl).
    - exact (iv_P_typed Σ _ (nat_wf_push Γ hΓ)).
  Qed.
  Lemma nat_case_type_typed Γ (hΓ : wf_localE Σ Γ) c (hc : Σ ;;; Γ |-E c : fo_N) :
    Σ ;;; Γ |-E nat_case_type c : tSort (Sort.super sProp).
  Proof.
    pose (w := iv_wf_vass Σ Γ nat_zna fo_N Sort.type1 hΓ (nat_type_typed Γ hΓ) eq_refl).
    refine (typeE_App Σ Γ (tLambda nat_zna fo_N si_P) nat_zna fo_N (tSort (Sort.super sProp)) _ c _ _ hc).
    - apply typeE_Prod.
      + exact (iv_vass_s Σ Γ nat_zna fo_N Sort.type1 (nat_type_typed Γ hΓ) eq_refl).
      + apply typeE_Sort; [exact w|apply wf_sort_type1].
    - apply typeE_Lambda.
      + exact (iv_vass Σ Γ nat_zna fo_N Sort.type1 (nat_type_typed Γ hΓ) eq_refl).
      + exact (iv_P_typed Σ _ w).
  Qed.
  Lemma nat_false_at_case_type Γ (hΓ : wf_localE Σ Γ) c (hc : Σ ;;; Γ |-E c : fo_N) :
    Σ ;;; Γ |-E iv_False : nat_case_type c.
  Proof.
    refine (typeE_Cumul Σ Γ iv_False si_P (nat_case_type c) (Sort.super sProp)
      (iv_False_typed Σ Γ hΓ) (nat_case_type_typed Γ hΓ c hc) _).
    apply cumulE_Sym. exact (cumulE_beta Σ Γ Conv nat_zna fo_N si_P c).
  Qed.
  Lemma nat_case_side Γ (hΓ : wf_localE Σ Γ) :
    case_side_conditions (fun Γ => wf_localE Σ Γ) (typingE Σ) Σ Γ nat_ci nat_pred (Sort.super sProp)
      fo_mdecl fo_idecl [] (case_predicate_context fo_ind fo_mdecl fo_idecl nat_pred).
  Proof.
    constructor.
    - reflexivity.
    - split; [reflexivity|]. constructor; [reflexivity|constructor].
    - reflexivity.
    - exact (iv_wf_vass Σ Γ nat_zna fo_N Sort.type1 hΓ (nat_type_typed Γ hΓ) eq_refl).
    - exact (MetaRocq.PCUIC.PCUICEquality.alpha_eq_reflexive (pcontext nat_pred)).
    - reflexivity.
    - reflexivity.
    - constructor.
    - reflexivity.
  Qed.
  Lemma nat_case_branches Γ (hΓ : wf_localE Σ Γ) :
    case_branch_typing (fun Γ => wf_localE Σ Γ) (typingE Σ) Γ nat_ci nat_pred (Sort.super sProp)
      fo_mdecl fo_idecl (tLambda nat_zna fo_N si_P) [nat_bz; nat_bs].
  Proof.
    pose (wn := nat_wf_push Γ hΓ).
    pose (hn := typeE_Rel Σ _ 0 (vass si_na fo_N) wn eq_refl).
    pose (hsn := nat_succ_typed _ wn (tRel 0) hn).
    constructor.
    - constructor; [constructor|].
      constructor; [constructor; [reflexivity|constructor]|constructor].
    - constructor.
      + split; [constructor|]. cbv zeta. split; [exact hΓ|]. split.
        * exact (nat_false_at_case_type Γ hΓ nat_z (nat_zero_typed Γ hΓ)).
        * exact (nat_case_type_typed Γ hΓ nat_z (nat_zero_typed Γ hΓ)).
      + constructor; [|constructor].
        split; [constructor; [reflexivity|constructor]|]. cbv zeta. split; [exact wn|]. split.
        * exact (nat_false_at_case_type _ wn (tApp nat_s (tRel 0)) hsn).
        * exact (nat_case_type_typed _ wn (tApp nat_s (tRel 0)) hsn).
  Qed.
  Lemma nat_case_typed Γ (hΓ : wf_localE Σ Γ) c (hc : Σ ;;; Γ |-E c : fo_N) :
    Σ ;;; Γ |-E nat_case c : nat_case_type c.
  Proof.
    eapply (typeE_Case Σ Γ nat_ci nat_pred c [nat_bz; nat_bs] [] (Sort.super sProp) fo_mdecl fo_idecl).
    - exact hd.
    - exact (iv_P_typed Σ _ (iv_wf_vass Σ Γ nat_zna fo_N Sort.type1 hΓ (nat_type_typed Γ hΓ) eq_refl)).
    - exact hc.
    - exact (nat_case_side Γ hΓ).
    - exact (nat_case_branches Γ hΓ).
  Qed.
End nat_typing.

Definition nat_entry_env := portfolio_add fo_env nat_gate_kn nat_gate_ty nat_gate_body.
Definition nat_entry_Σ : global_env_ext := (nat_entry_env, Monomorphic_ctx).
Lemma nat_entry_wfE : wfE nat_entry_env.
Proof.
  eapply portfolio_add_wfE.
  - exact fo_wfE.
  - constructor; [discriminate|constructor].
  - exact si_on_udecl.
  - exact (nat_gate_body_typed fo_Σ fo_declared).
  - exact (nat_gate_type_typed fo_Σ fo_declared [] localenv_nil).
  - reflexivity.
  - reflexivity.
Qed.
Lemma nat_entry_wf_extE : wf_extE nat_entry_Σ.
Proof. split; [exact nat_entry_wfE|exact si_on_udecl]. Qed.
Definition nat_entry_X : canonical_abstract_env_impl.π2.π1 :=
  build_reference_impl_ext nat_entry_Σ (sq nat_entry_wf_extE).
Lemma nat_entry_declared : declared_inductive nat_entry_Σ fo_ind fo_mdecl fo_idecl.
Proof. split; [right; left; reflexivity|reflexivity]. Qed.
Lemma nat_gate_typed Γ (hΓ : wf_localE nat_entry_Σ Γ) c (hc : nat_entry_Σ ;;; Γ |-E c : fo_N) :
  nat_entry_Σ ;;; Γ |-E nat_gate c : fo_N.
Proof.
  exact (typeE_App _ _ _ si_na fo_N fo_N _ c
    (nat_gate_type_typed _ nat_entry_declared Γ hΓ)
    (typeE_Const nat_entry_Σ Γ nat_gate_kn [] (portfolio_cb nat_gate_ty nat_gate_body) hΓ (or_introl eq_refl) eq_refl) hc).
Qed.
Definition nat_entry_Γ : context := [vass si_na fo_N].
Lemma nat_entry_wf_Γ : wf_localE nat_entry_Σ nat_entry_Γ.
Proof. exact (nat_wf_push _ nat_entry_declared [] localenv_nil). Qed.
Lemma nat_entry_var_typed : nat_entry_Σ ;;; nat_entry_Γ |-E tRel 0 : fo_N.
Proof. exact (typeE_Rel _ _ 0 (vass si_na fo_N) nat_entry_wf_Γ eq_refl). Qed.
Lemma nat_G_typed Γ (hΓ : wf_localE nat_entry_Σ Γ) :
  nat_entry_Σ ;;; Γ |-E nat_G : nat_result_ty.
Proof.
  pose (ht := nat_result_type_typed _ nat_entry_declared Γ hΓ).
  pose (wf := iv_wf_vass nat_entry_Σ Γ si_na nat_result_ty _ hΓ ht eq_refl).
  assert (hg : fix_guard nat_entry_Σ Γ nat_G_block).
  { change (guard_cl Fix nat_entry_Σ Γ nat_G_block). apply gc_check.
    split; [vm_compute; reflexivity|]. exists 256. vm_compute; reflexivity. }
  assert (hw : wf_fixpointE nat_entry_Σ Γ nat_G_block).
  { split; [reflexivity|]. split; [reflexivity|].
    exists fo_kn. split; [discriminate|]. split; [|reflexivity].
    constructor; [|constructor]. exists nat_result_ty.
    split; [reflexivity|]. split; [reflexivity|apply cumulE_Refl]. }
  refine (typeE_Fix _ _ nat_G_block 0 _ hΓ hg eq_refl _ _ hw).
  - constructor; [|constructor]. exact (iv_vass _ Γ si_na nat_result_ty _ ht eq_refl).
  - constructor; [|constructor].
    eapply (iv_vdef _ _ si_na _ (lift0 1 nat_result_ty) _).
    + apply typeE_Lambda.
      * exact (iv_vass _ _ si_na fo_N Sort.type1 (nat_type_typed _ nat_entry_declared _ wf) eq_refl).
      * exact (iv_False_typed _ _ (nat_wf_push _ nat_entry_declared _ wf)).
    + exact (nat_result_type_typed _ nat_entry_declared _ wf).
    + reflexivity.
Qed.
Lemma nat_G_app_typed Γ (hΓ : wf_localE nat_entry_Σ Γ) c (hc : nat_entry_Σ ;;; Γ |-E c : fo_N) :
  nat_entry_Σ ;;; Γ |-E tApp nat_G c : si_P.
Proof.
  exact (typeE_App _ _ nat_G si_na fo_N si_P _ c
    (nat_result_type_typed _ nat_entry_declared Γ hΓ) (nat_G_typed Γ hΓ) hc).
Qed.

(* F's argument gate is shallower than F's unfolded body. B03 succeeds before
   the 12-deep beta chain exhausts B09/B10. The result is the stuck [G n]. *)
Definition nat_F_body := tLambda si_na fo_N (iter_id 12 (tApp nat_G (tRel 2))).
Definition nat_F_block : mfixpoint term :=
  [{| dname := si_na; dtype := nat_result_ty; dbody := nat_F_body; rarg := 0 |}].
Definition nat_F := tFix nat_F_block 0.
Lemma nat_F_typed : nat_entry_Σ ;;; nat_entry_Γ |-E nat_F : nat_result_ty.
Proof.
  pose (ht := nat_result_type_typed _ nat_entry_declared nat_entry_Γ nat_entry_wf_Γ).
  pose (wf := iv_wf_vass nat_entry_Σ nat_entry_Γ si_na nat_result_ty _ nat_entry_wf_Γ ht eq_refl).
  pose (wfx := nat_wf_push _ nat_entry_declared _ wf).
  assert (hg : fix_guard nat_entry_Σ nat_entry_Γ nat_F_block).
  { change (guard_cl Fix nat_entry_Σ nat_entry_Γ nat_F_block). apply gc_check.
    split; [vm_compute; reflexivity|]. exists 256. vm_compute; reflexivity. }
  assert (hw : wf_fixpointE nat_entry_Σ nat_entry_Γ nat_F_block).
  { split; [reflexivity|]. split; [reflexivity|].
    exists fo_kn. split; [discriminate|]. split; [|reflexivity].
    constructor; [|constructor]. exists nat_result_ty.
    split; [reflexivity|]. split; [reflexivity|apply cumulE_Refl]. }
  refine (typeE_Fix _ _ nat_F_block 0 _ nat_entry_wf_Γ hg eq_refl _ _ hw).
  - constructor; [|constructor]. exact (iv_vass _ _ si_na nat_result_ty _ ht eq_refl).
  - constructor; [|constructor]. eapply (iv_vdef _ _ si_na nat_F_body (lift0 1 nat_result_ty) _).
    + apply typeE_Lambda.
      * exact (iv_vass _ _ si_na fo_N Sort.type1 (nat_type_typed _ nat_entry_declared _ wf) eq_refl).
      * apply (iter_id_typed _ 12 _ wfx).
        exact (nat_G_app_typed _ wfx (tRel 2) (typeE_Rel _ _ 2 (vass si_na fo_N) wfx eq_refl)).
    + exact (nat_result_type_typed _ nat_entry_declared _ wf).
    + reflexivity.
Qed.
Definition nat_fix_unfolded := tApp nat_F (nat_gate nat_z).
Definition nat_fix_stuck := tApp nat_G (tRel 0).
Lemma nat_fix_unfolded_typed : nat_entry_Σ ;;; nat_entry_Γ |-E nat_fix_unfolded : si_P.
Proof.
  exact (typeE_App _ _ nat_F si_na fo_N si_P _ _
    (nat_result_type_typed _ nat_entry_declared _ nat_entry_wf_Γ) nat_F_typed
    (nat_gate_typed _ nat_entry_wf_Γ nat_z (nat_zero_typed _ nat_entry_declared _ nat_entry_wf_Γ))).
Qed.
Lemma nat_fix_stuck_typed : nat_entry_Σ ;;; nat_entry_Γ |-E nat_fix_stuck : si_P.
Proof. exact (nat_G_app_typed _ nat_entry_wf_Γ (tRel 0) nat_entry_var_typed). Qed.

(* The existing one-field record [R] is instantiated at Church True. Unlike a
   record at False, this instance has a closed constructor value for B12. *)
Definition iv_true_intro := tLambda si_na si_P (tLambda si_na (tRel 0) (tRel 0)).
Lemma iv_true_intro_typed (Σ : global_env_ext) Γ (hΓ : wf_localE Σ Γ) :
  Σ ;;; Γ |-E iv_true_intro : iv_True.
Proof.
  pose (wP := iv_wf_P Σ Γ hΓ).
  pose (hP := typeE_Rel Σ _ 0 (vass si_na si_P) wP eq_refl).
  pose (wPx := iv_wf_vass Σ _ si_na (tRel 0) sProp wP hP eq_refl).
  apply typeE_Lambda.
  - exact (iv_vass Σ Γ si_na si_P _ (iv_P_typed Σ Γ hΓ) eq_refl).
  - apply typeE_Lambda.
    + exact (iv_vass Σ _ si_na (tRel 0) sProp hP eq_refl).
    + exact (typeE_Rel Σ _ 0 (vass si_na (tRel 0)) wPx eq_refl).
Qed.
Definition box_type : term := iv_R iv_True.
Definition box_intro : term := tApp (tApp (tConstruct iv_ind 0 []) iv_True) iv_true_intro.
Definition box_gate_kn : kername := (MPfile ["EtaCbnPortfolio"], "box_gate").
Definition box_gate_ty : term := tProd si_na box_type box_type.
Definition box_gate_body := tLambda si_na box_type (iter_at box_type 5 (tRel 0)).
Definition box_gate c := tApp (tConst box_gate_kn []) c.
Definition box_proj c := tProj iv_proj c.

Section record_typing.
  Context (Σ : global_env_ext) (hd : declared_inductive Σ iv_ind iv_mdecl iv_idecl).
  Lemma record_head_typed Γ (hΓ : wf_localE Σ Γ) :
    Σ ;;; Γ |-E tInd iv_ind [] : si_arity.
  Proof. exact (typeE_Ind Σ Γ iv_ind [] iv_mdecl iv_idecl hΓ hd eq_refl). Qed.
  Lemma record_app_typed Γ (hΓ : wf_localE Σ Γ) t (ht : Σ ;;; Γ |-E t : si_P) :
    Σ ;;; Γ |-E iv_R t : si_P.
  Proof. exact (typeE_App Σ Γ _ si_na si_P si_P _ t
    (iv_PP_typed Σ Γ hΓ) (record_head_typed Γ hΓ) ht). Qed.
  Lemma box_type_typed Γ (hΓ : wf_localE Σ Γ) : Σ ;;; Γ |-E box_type : si_P.
  Proof. exact (record_app_typed Γ hΓ iv_True (iv_True_typed Σ Γ hΓ)). Qed.
  Lemma box_wf_push Γ (hΓ : wf_localE Σ Γ) : wf_localE Σ (Γ ,, vass si_na box_type).
  Proof. exact (iv_wf_vass Σ Γ si_na box_type sProp hΓ (box_type_typed Γ hΓ) eq_refl). Qed.
  Lemma box_gate_type_typed Γ (hΓ : wf_localE Σ Γ) :
    Σ ;;; Γ |-E box_gate_ty : si_P.
  Proof.
    exact (typeE_Prod Σ Γ si_na box_type box_type sProp sProp
      (iv_vass_s Σ Γ si_na box_type sProp (box_type_typed Γ hΓ) eq_refl)
      (box_type_typed _ (box_wf_push Γ hΓ))).
  Qed.
  Lemma box_iter_typed n Γ (hΓ : wf_localE Σ Γ) t (ht : Σ ;;; Γ |-E t : box_type) :
    Σ ;;; Γ |-E iter_at box_type n t : box_type.
  Proof.
    exact (iter_at_typed Σ box_type sProp box_type_typed eq_refl eq_refl (fun _ => eq_refl) n Γ hΓ t ht).
  Qed.
  Lemma box_gate_body_typed : Σ ;;; [] |-E box_gate_body : box_gate_ty.
  Proof.
    apply typeE_Lambda.
    - exact (iv_vass Σ [] si_na box_type sProp (box_type_typed [] localenv_nil) eq_refl).
    - exact (box_iter_typed 5 _ (box_wf_push [] localenv_nil) _
        (typeE_Rel Σ _ 0 (vass si_na box_type) (box_wf_push [] localenv_nil) eq_refl)).
  Qed.
  Lemma record_constructor_typed Γ (hΓ : wf_localE Σ Γ) :
    Σ ;;; Γ |-E tConstruct iv_ind 0 [] :
      tProd si_na si_P (tProd iv_fna (tRel 0) (iv_R (tRel 1))).
  Proof. exact (typeE_Construct Σ Γ iv_ind 0 [] iv_mdecl iv_idecl iv_cdecl hΓ (conj hd eq_refl) eq_refl). Qed.
  Lemma record_constructor_type_typed Γ (hΓ : wf_localE Σ Γ) :
    Σ ;;; Γ |-E tProd si_na si_P (tProd iv_fna (tRel 0) (iv_R (tRel 1))) :
      tSort (Sort.sort_of_product (Sort.super sProp) (Sort.sort_of_product sProp sProp)).
  Proof.
    pose (w1 := iv_wf_P Σ Γ hΓ).
    pose (hP := typeE_Rel Σ _ 0 (vass si_na si_P) w1 eq_refl).
    pose (w2 := iv_wf_vass Σ _ iv_fna (tRel 0) sProp w1 hP eq_refl).
    apply typeE_Prod; [exact (iv_vass_s Σ Γ si_na si_P _ (iv_P_typed Σ Γ hΓ) eq_refl)|].
    apply typeE_Prod; [exact (iv_vass_s Σ _ iv_fna (tRel 0) sProp hP eq_refl)|].
    exact (record_app_typed _ w2 (tRel 1) (typeE_Rel Σ _ 1 (vass si_na si_P) w2 eq_refl)).
  Qed.
  Lemma box_intro_typed Γ (hΓ : wf_localE Σ Γ) : Σ ;;; Γ |-E box_intro : box_type.
  Proof.
    pose (hpartial := typeE_App Σ Γ (tConstruct iv_ind 0 []) si_na si_P
      (tProd iv_fna (tRel 0) (iv_R (tRel 1))) _ iv_True
      (record_constructor_type_typed Γ hΓ) (record_constructor_typed Γ hΓ) (iv_True_typed Σ Γ hΓ)).
    pose (w := iv_wf_vass Σ Γ iv_fna iv_True sProp hΓ (iv_True_typed Σ Γ hΓ) eq_refl).
    refine (typeE_App Σ Γ _ iv_fna iv_True box_type sProp iv_true_intro _ hpartial
      (iv_true_intro_typed Σ Γ hΓ)).
    exact (typeE_Prod Σ Γ iv_fna iv_True box_type sProp sProp
      (iv_vass_s Σ Γ iv_fna iv_True sProp (iv_True_typed Σ Γ hΓ) eq_refl) (box_type_typed _ w)).
  Qed.
  Lemma box_projection_typed Γ c (hc : Σ ;;; Γ |-E c : box_type) :
    Σ ;;; Γ |-E box_proj c : iv_True.
  Proof.
    refine (typeE_Proj Σ Γ iv_proj c [] iv_mdecl iv_idecl iv_cdecl iv_pdecl [iv_True] _ hc eq_refl).
    split; [exact (conj hd eq_refl)|split; reflexivity].
  Qed.
End record_typing.

Definition box_entry_env := portfolio_add iv_env box_gate_kn box_gate_ty box_gate_body.
Definition box_entry_Σ : global_env_ext := (box_entry_env, Monomorphic_ctx).
Lemma box_entry_wfE : wfE box_entry_env.
Proof.
  eapply portfolio_add_wfE.
  - exact iv_wfE.
  - constructor; [discriminate|constructor].
  - exact si_on_udecl.
  - exact (box_gate_body_typed iv_Σ iv_declared_inductive).
  - exact (box_gate_type_typed iv_Σ iv_declared_inductive [] localenv_nil).
  - reflexivity.
  - reflexivity.
Qed.
Lemma box_entry_wf_extE : wf_extE box_entry_Σ.
Proof. split; [exact box_entry_wfE|exact si_on_udecl]. Qed.
Definition box_entry_X : canonical_abstract_env_impl.π2.π1 :=
  build_reference_impl_ext box_entry_Σ (sq box_entry_wf_extE).
Lemma box_entry_declared : declared_inductive box_entry_Σ iv_ind iv_mdecl iv_idecl.
Proof. split; [right; left; reflexivity|reflexivity]. Qed.
Lemma box_gate_typed Γ (hΓ : wf_localE box_entry_Σ Γ) c (hc : box_entry_Σ ;;; Γ |-E c : box_type) :
  box_entry_Σ ;;; Γ |-E box_gate c : box_type.
Proof.
  exact (typeE_App _ _ _ si_na box_type box_type sProp c
    (box_gate_type_typed _ box_entry_declared Γ hΓ)
    (typeE_Const box_entry_Σ Γ box_gate_kn [] (portfolio_cb box_gate_ty box_gate_body) hΓ (or_introl eq_refl) eq_refl) hc).
Qed.
Definition box_entry_Γ : context := [vass si_na box_type].
Lemma box_entry_wf_Γ : wf_localE box_entry_Σ box_entry_Γ.
Proof. exact (box_wf_push _ box_entry_declared [] localenv_nil). Qed.
Lemma box_entry_var_typed : box_entry_Σ ;;; box_entry_Γ |-E tRel 0 : box_type.
Proof. exact (typeE_Rel _ _ 0 (vass si_na box_type) box_entry_wf_Γ eq_refl). Qed.

(* B04 reuses the closed, registered Int63land environment. It needs only the
   int retroknowledge, not a bool declaration or any new primitive semantics. *)
Lemma primitive_entry_wf_extE : wf_extE Σ_po.
Proof. split; [exact iv_po_wfE|exact po_udecl_ok]. Qed.
Definition primitive_entry_X : canonical_abstract_env_impl.π2.π1 :=
  build_reference_impl_ext Σ_po (sq primitive_entry_wf_extE).
Definition entry_int := tConst po_int_kn [].
Definition entry_lit (i : PrimInt63.int) := tPrim (prim_int i).
Definition primitive_entry_l :=
  tApp (tApp (tConst po_land_kn []) (iter_at entry_int 5 (entry_lit 1%uint63))) (entry_lit 3%uint63).
Definition primitive_entry_r := entry_lit 1%uint63.
Lemma entry_lit_typed i : Σ_po ;;; [] |-E entry_lit i : entry_int.
Proof.
  refine (typeE_Prim Σ_po [] (prim_int i) po_int_kn po_int_body localenv_nil eq_refl iv_po_declared_int _ _).
  - split; reflexivity.
  - constructor.
Qed.
Lemma primitive_entry_l_typed : Σ_po ;;; [] |-E primitive_entry_l : entry_int.
Proof.
  pose (w := iv_wf_vass Σ_po [] si_na entry_int Sort.type0 localenv_nil (iv_int_typed [] localenv_nil) eq_refl).
  assert (hp : Σ_po ;;; [] |-E tProd si_na entry_int entry_int :
      tSort (Sort.sort_of_product Sort.type0 Sort.type0)).
  { apply typeE_Prod.
    - exact (iv_vass_s Σ_po [] si_na entry_int Sort.type0 (iv_int_typed [] localenv_nil) eq_refl).
    - exact (iv_int_typed _ w). }
  pose (ha := iter_at_typed Σ_po entry_int Sort.type0 iv_int_typed eq_refl eq_refl
    (fun _ => eq_refl) 5 [] localenv_nil (entry_lit 1%uint63) (entry_lit_typed 1%uint63)).
  pose (hf := typeE_App Σ_po [] (tConst po_land_kn []) si_na entry_int (tProd si_na entry_int entry_int) _
    (iter_at entry_int 5 (entry_lit 1%uint63)) iv_land_ty_typed iv_land_typed ha).
  exact (typeE_App Σ_po [] _ si_na entry_int entry_int _ (entry_lit 3%uint63) hp hf (entry_lit_typed 3%uint63)).
Qed.

Definition fallback_kn : kername := (MPfile ["EtaCbnPortfolio"], "fallback_prop").
Definition fallback_body := iter_id 5 iv_False.
Definition fallback_env := portfolio_add si_Σ0.1 fallback_kn si_P fallback_body.
Definition fallback_Σ : global_env_ext := (fallback_env, Monomorphic_ctx).
Lemma fallback_wfE : wfE fallback_env.
Proof.
  assert (h0 : wfE si_Σ0.1).
  { destruct si_wfE as [hu [hr hd]]. split; [exact hu|]. split; [exact hr|constructor]. }
  eapply portfolio_add_wfE.
  - exact h0.
  - constructor.
  - exact si_on_udecl.
  - exact (iter_id_typed si_Σ0 5 [] localenv_nil iv_False (iv_False_typed si_Σ0 [] localenv_nil)).
  - exact (iv_P_typed si_Σ0 [] localenv_nil).
  - reflexivity.
  - reflexivity.
Qed.
Lemma fallback_wf_extE : wf_extE fallback_Σ.
Proof. split; [exact fallback_wfE|exact si_on_udecl]. Qed.
Definition fallback_X : canonical_abstract_env_impl.π2.π1 :=
  build_reference_impl_ext fallback_Σ (sq fallback_wf_extE).
Lemma fallback_const_typed : fallback_Σ ;;; [] |-E tConst fallback_kn [] : si_P.
Proof. exact (typeE_Const fallback_Σ [] fallback_kn [] (portfolio_cb si_P fallback_body) localenv_nil (or_introl eq_refl) eq_refl). Qed.

Section reduction_entry_rows.
  Inductive reduction_site :=
  | B01 | B02 | B03 | B04 | B05 | B06 | B07
  | B08 | B09 | B10 | B11 | B12 | B13 | B14.
  Definition all_reduction_sites : list reduction_site :=
    [B01; B02; B03; B04; B05; B06; B07; B08; B09; B10; B11; B12; B13; B14].
  Example all_reduction_sites_complete s : In s all_reduction_sites.
  Proof. destruct s; simpl; tauto. Qed.
  Example all_reduction_sites_unique : NoDup all_reduction_sites.
  Proof. repeat constructor; simpl; intuition discriminate. Qed.

  Record reduction_fixture := {
    entry_X : canonical_abstract_env_impl.π2.π1;
    entry_Γ : context;
    entry_t : term;
    entry_u : term;
    entry_ht : forall Σ, abstract_env_ext_rel entry_X Σ -> welltypedE Σ entry_Γ entry_t;
    entry_hu : forall Σ, abstract_env_ext_rel entry_X Σ -> welltypedE Σ entry_Γ entry_u
  }.
  Definition typed_fixture (Σ : global_env_ext) (hw : wf_extE Σ) Γ t u
      (ht : welltypedE Σ Γ t) (hu : welltypedE Σ Γ u) : reduction_fixture.
  Proof.
    refine {| entry_X := build_reference_impl_ext Σ (sq hw);
              entry_Γ := Γ; entry_t := t; entry_u := u |}; intros Σ' ->; assumption.
  Defined.
  Definition flip_fixture (f : reduction_fixture) : reduction_fixture :=
    {| entry_X := entry_X f; entry_Γ := entry_Γ f; entry_t := entry_u f; entry_u := entry_t f;
       entry_ht := entry_hu f; entry_hu := entry_ht f |}.

  (* B01/B02: the beta chain itself is reduced at the root's nodelta entry. *)
  Definition fixture_B01 : reduction_fixture :=
    {| entry_X := schedule_X; entry_Γ := []; entry_t := rfu_t; entry_u := iv_False;
       entry_ht := rfu_ht; entry_hu := schedule_hfalse |}.
  Definition fixture_B02 := flip_fixture fixture_B01.
  (* B03: only [unfold_one_fix]'s DEFAULT reduction can pass the delta gate.
     The outer heads differ, so its StepNoFuel is reported by [reducible_head]. *)
  Definition fixture_B03 : reduction_fixture :=
    typed_fixture nat_entry_Σ nat_entry_wf_extE [] (tApp nat_G (nat_gate nat_z)) iv_False
      (iswelltypedE (nat_G_app_typed [] localenv_nil _
        (nat_gate_typed [] localenv_nil nat_z (nat_zero_typed _ nat_entry_declared [] localenv_nil))))
      (iswelltypedE (iv_False_typed nat_entry_Σ [] localenv_nil)).
  (* B04: a registered bodiless primitive stays opaque to nodelta; its default
     helper evaluates the reducible literal argument before Int63land fires. *)
  Definition fixture_B04 : reduction_fixture :=
    typed_fixture Σ_po primitive_entry_wf_extE [] primitive_entry_l primitive_entry_r
      (iswelltypedE primitive_entry_l_typed) (iswelltypedE (entry_lit_typed 1%uint63)).
  (* B05/B06: both matches remain stuck under nodelta. The default discriminant
     entry unfolds nat_gate on the selected side, eventually producing [n]. *)
  Definition fixture_B05 : reduction_fixture :=
    typed_fixture nat_entry_Σ nat_entry_wf_extE nat_entry_Γ
      (nat_case (nat_gate (tRel 0))) (nat_case (tRel 0))
      (iswelltypedE (nat_case_typed _ nat_entry_declared _ nat_entry_wf_Γ _
        (nat_gate_typed _ nat_entry_wf_Γ _ nat_entry_var_typed)))
      (iswelltypedE (nat_case_typed _ nat_entry_declared _ nat_entry_wf_Γ _ nat_entry_var_typed)).
  Definition fixture_B06 := flip_fixture fixture_B05.
  (* B07/B08: the same separation for the record's primitive projection. *)
  Definition fixture_B07 : reduction_fixture :=
    typed_fixture box_entry_Σ box_entry_wf_extE box_entry_Γ
      (box_proj (box_gate (tRel 0))) (box_proj (tRel 0))
      (iswelltypedE (box_projection_typed _ box_entry_declared _ _
        (box_gate_typed _ box_entry_wf_Γ _ box_entry_var_typed)))
      (iswelltypedE (box_projection_typed _ box_entry_declared _ _ box_entry_var_typed)).
  Definition fixture_B08 := flip_fixture fixture_B07.
  (* B09/B10: the argument helper has enough fuel, but the unfolded side's
     deeper beta chain does not. Both final terms are [G n], not unrelated fixes. *)
  Definition fixture_B09 : reduction_fixture :=
    typed_fixture nat_entry_Σ nat_entry_wf_extE nat_entry_Γ nat_fix_unfolded nat_fix_stuck
      (iswelltypedE nat_fix_unfolded_typed) (iswelltypedE nat_fix_stuck_typed).
  Definition fixture_B10 := flip_fixture fixture_B09.
  (* B11: a match against a product enters fallback, not prog_view_Case.
     [unfold_one_case] encounters the delta-gated closed constructor. *)
  Definition fixture_B11 : reduction_fixture :=
    typed_fixture nat_entry_Σ nat_entry_wf_extE [] (nat_case (nat_gate nat_z)) iv_False
      (iswelltypedE (nat_case_typed _ nat_entry_declared [] localenv_nil _
        (nat_gate_typed [] localenv_nil nat_z (nat_zero_typed _ nat_entry_declared [] localenv_nil))))
      (iswelltypedE (iv_False_typed nat_entry_Σ [] localenv_nil)).
  (* B12: a projection against a lambda similarly enters [unfold_one_proj]. *)
  Definition fixture_B12 : reduction_fixture :=
    typed_fixture box_entry_Σ box_entry_wf_extE [] (box_proj (box_gate box_intro)) iv_true_intro
      (iswelltypedE (box_projection_typed _ box_entry_declared [] _
        (box_gate_typed [] localenv_nil _ (box_intro_typed _ box_entry_declared [] localenv_nil))))
      (iswelltypedE (iv_true_intro_typed box_entry_Σ [] localenv_nil)).
  (* B13/B14: [reducible_head] unfolds the constant without reducing its body;
     the following nodelta entry is the boundary under test. *)
  Definition fixture_B13 : reduction_fixture :=
    typed_fixture fallback_Σ fallback_wf_extE [] (tConst fallback_kn []) iv_False
      (iswelltypedE fallback_const_typed) (iswelltypedE (iv_False_typed fallback_Σ [] localenv_nil)).
  Definition fixture_B14 := flip_fixture fixture_B13.

  Definition reduction_fixture_at s : reduction_fixture :=
    match s with
    | B01 => fixture_B01 | B02 => fixture_B02 | B03 => fixture_B03 | B04 => fixture_B04
    | B05 => fixture_B05 | B06 => fixture_B06 | B07 => fixture_B07 | B08 => fixture_B08
    | B09 => fixture_B09 | B10 => fixture_B10 | B11 => fixture_B11 | B12 => fixture_B12
    | B13 => fixture_B13 | B14 => fixture_B14
    end.
  Definition reduction_site_name s : string :=
    match s with
    | B01 => "isconv_red 1"
    | B02 => "isconv_red 2"
    | B03 => "reducible_head 1"
    | B04 => "reducible_head 1"
    | B05 => "isconv_prog Case 1"
    | B06 => "isconv_prog Case 2"
    | B07 => "isconv_prog Proj 1"
    | B08 => "isconv_prog Proj 2"
    | B09 => "isconv_prog Fix 1"
    | B10 => "isconv_prog Fix 2"
    | B11 => "reducible_head 1"
    | B12 => "reducible_head 1"
    | B13 => "isconv_fallback 1"
    | B14 => "isconv_fallback 2"
    end.
  Definition entry_result s pb rfu :=
    let f := reduction_fixture_at s in
    SafeTemplateCheckerEtaConv.eta_oracle_conv_bounded _ (entry_X f) (fuel_of_N 128%N) rfu
      (entry_Γ f) pb (entry_t f) (entry_ht f) (entry_u f) (entry_hu f).
  Definition entry_K s : N :=
    first_none 0 (map (fun n => entry_result s Conv (fuel_of_N (N.of_nat n))) (seq 0 128)).
  (* B09's and B10's real-oracle answers come from D's native entry captures, not a Rocq computation: in Rocq
     their bounded and full oracle goals did not finish within 20 s (workbench b572756b8215, request 23; plan
     decision dispatch://BET-2428/comment/82a9f1e9-10d6-4f44-b4f9-234be0d102ad). Their typed fixtures and
     their places in the site inventory stay. *)
  Definition rocq_computed_site (s : reduction_site) : bool :=
    match s with B09 | B10 => false | _ => true end.
  Definition rocq_computed_sites := filter rocq_computed_site all_reduction_sites.
  Eval vm_compute in map (fun s => (reduction_site_name s, entry_K s)) rocq_computed_sites.
  Definition entry_boundary s pb : Prop :=
    (0 <? entry_K s)%N = true /\
    entry_result s pb (fuel_of_N (N.pred (entry_K s))) =
      Some (ConvNotEnoughFuel (reduction_site_name s)) /\
    entry_result s pb (fuel_of_N (entry_K s)) = None /\
    entry_result s pb (fuel_of_N (N.succ (entry_K s))) = None /\
    entry_result s pb default_fuel = None.
  (* These are fixture boundaries, not a monotonicity claim about arbitrary terms.
     Each lower-bound answer names the site that reports the exhaustion. B03, B04, B11 and B12 all
     answer ["reducible_head 1"]: [_isconv_fallback] reports a left [StepNoFuel] of [reducible_head]
     under that one name, whichever of [unfold_one_fix], [unfold_one_prim], [unfold_one_case] or
     [unfold_one_proj] ran out. For these four the physical site follows from the fixture's head
     shape (B03 tFix, B04 tConst, B11 tCase, B12 tProj). *)
  Theorem reduction_entry_boundary s pb : rocq_computed_site s = true -> entry_boundary s pb.
  Proof. intros h; destruct s; try discriminate h; destruct pb; vm_compute; repeat split; reflexivity. Qed.
  Example B01_boundary pb : entry_boundary B01 pb.
  Proof. exact (reduction_entry_boundary B01 pb eq_refl). Qed.
  Example B02_boundary pb : entry_boundary B02 pb.
  Proof. exact (reduction_entry_boundary B02 pb eq_refl). Qed.
  Example B03_boundary pb : entry_boundary B03 pb.
  Proof. exact (reduction_entry_boundary B03 pb eq_refl). Qed.
  Example B04_boundary pb : entry_boundary B04 pb.
  Proof. exact (reduction_entry_boundary B04 pb eq_refl). Qed.
  Example B05_boundary pb : entry_boundary B05 pb.
  Proof. exact (reduction_entry_boundary B05 pb eq_refl). Qed.
  Example B06_boundary pb : entry_boundary B06 pb.
  Proof. exact (reduction_entry_boundary B06 pb eq_refl). Qed.
  Example B07_boundary pb : entry_boundary B07 pb.
  Proof. exact (reduction_entry_boundary B07 pb eq_refl). Qed.
  Example B08_boundary pb : entry_boundary B08 pb.
  Proof. exact (reduction_entry_boundary B08 pb eq_refl). Qed.
  Example B11_boundary pb : entry_boundary B11 pb.
  Proof. exact (reduction_entry_boundary B11 pb eq_refl). Qed.
  Example B12_boundary pb : entry_boundary B12 pb.
  Proof. exact (reduction_entry_boundary B12 pb eq_refl). Qed.
  Example B13_boundary pb : entry_boundary B13 pb.
  Proof. exact (reduction_entry_boundary B13 pb eq_refl). Qed.
  Example B14_boundary pb : entry_boundary B14 pb.
  Proof. exact (reduction_entry_boundary B14 pb eq_refl). Qed.
  Theorem reduction_entry_default_changes_boundary s pb (h : rocq_computed_site s = true) :
    entry_result s pb (fuel_of_N (N.pred (entry_K s))) <> entry_result s pb default_fuel.
  Proof.
    destruct (reduction_entry_boundary s pb h) as [hK [hlo [hat [hnext hfull]]]].
    rewrite hlo, hfull. discriminate.
  Qed.
  Theorem reduction_entry_full_oracle s pb : rocq_computed_site s = true ->
    let f := reduction_fixture_at s in
    SafeTemplateCheckerEtaConv.eta_oracle_conv _ (entry_X f) (entry_Γ f) pb
      (entry_t f) (entry_ht f) (entry_u f) (entry_hu f) = None.
  Proof. intros h; destruct s; try discriminate h; destruct pb; vm_compute; reflexivity. Qed.
End reduction_entry_rows.

Section default_specialization_rows.
  (* Check the equations themselves, not aliases of their left-hand sides. *)
  Check PCUICSafeReduceEta.reduce_stack_default_eq.
  Check PCUICSafeReduceEta.reduce_term_default_eq.
  Check PCUICSafeReduceEtaBridge.reduce_stack_E_default_eq.
  Check PCUICSafeReduceEtaBridge.reduce_args_E_default_eq.
  Check PCUICSafeConversionEta.isconv_full_default_eq.
  Check PCUICSafeConversionEta.isconv_default_eq.
  Check PCUICSafeConversionEta.isconv_term_default_eq.
  Check SafeTemplateCheckerEtaConv.eta_oracle_conv_default_eq.
  Example oracle_default_specialization pb :
    SafeTemplateCheckerEtaConv.eta_oracle_conv _ ignore_X [] pb r8_t r8_ht r8_u r8_hu =
    SafeTemplateCheckerEtaConv.eta_oracle_conv_bounded _ ignore_X
      default_fuel default_fuel [] pb r8_t r8_ht r8_u r8_hu.
  Proof. apply SafeTemplateCheckerEtaConv.eta_oracle_conv_default_eq. Qed.
End default_specialization_rows.

(* Assumption output is retained by the remote build. Printing is not itself
   an allowlist check: the parent also audits the printed types and premises. *)
Print Assumptions schedule_slow_wfE.
Print Assumptions schedule_prod_t_typed.
Print Assumptions schedule_prod_u_typed.
Print Assumptions schedule_eta_wf.
Print Assumptions schedule_heta_l.
Print Assumptions schedule_heta_r.
Print Assumptions ignore_wfE.
Print Assumptions r8_harg_l.
Print Assumptions r8_harg_r.
Print Assumptions r8_ht.
Print Assumptions r8_hu.
Print Assumptions nat_entry_wfE.
Print Assumptions nat_G_typed.
Print Assumptions nat_F_typed.
Print Assumptions box_entry_wfE.
Print Assumptions primitive_entry_wf_extE.
Print Assumptions fallback_wfE.
Print Assumptions budget_0.
Print Assumptions budget_K_minus_1.
Print Assumptions budget_at_K.
Print Assumptions budget_K_plus_1.
Print Assumptions budget_shared_0.
Print Assumptions budget_shared_K_minus_1.
Print Assumptions budget_shared_at_K.
Print Assumptions budget_shared_K_plus_1.
Print Assumptions R1_syntactic.
Print Assumptions R2_short_machine.
Print Assumptions short_shared_definition_succeeds.
Print Assumptions short_really_exhausts.
Print Assumptions full_really_accepts.
Print Assumptions real_bounded_oracle_accepts_prod.
Print Assumptions R3_bounded_oracle_accepts.
Print Assumptions R3_prod_accepts_with_error_only_full_oracle.
Print Assumptions R4a_bounded_ordinary_full_machine.
Print Assumptions R4b_bounded_direct_full_machine.
Print Assumptions R4b_bounded_nested_full_machine.
Print Assumptions R4_full_machine_without_full_oracle.
Print Assumptions short_eta_no_rule.
Print Assumptions full_eta_no_rule.
Print Assumptions schedule_eta_convertible.
Print Assumptions schedule_eta_witness.
Print Assumptions eta_pair_test_sound.
Print Assumptions eta_witness_full.
Print Assumptions R5_full_oracle_rescue.
Print Assumptions R5_full_oracle_rescue_after_fuel.
Print Assumptions R6_full_error_preserved.
Print Assumptions R7_full_direct_site.
Print Assumptions R7_full_nested_site.
Print Assumptions R8_arg_exhausts_fuel.
Print Assumptions R4a_prod_ordinary_error_then_full_machine.
Print Assumptions R5_eta_ordinary_error_then_full_oracle.
Print Assumptions R6_negative_machines_refuse.
Print Assumptions R6_real_oracle_negative_is_ordinary.
Print Assumptions cfu_0.
Print Assumptions cfu_K_minus_1.
Print Assumptions cfu_at_K.
Print Assumptions cfu_K_plus_1.
Print Assumptions cfu_default.
Print Assumptions cfu_full_default.
Print Assumptions rfu_0.
Print Assumptions rfu_K_minus_1.
Print Assumptions rfu_at_K.
Print Assumptions rfu_K_plus_1.
Print Assumptions rfu_default.
Print Assumptions rfu_full_default.
Print Assumptions reduction_entry_boundary.
Print Assumptions B01_boundary.
Print Assumptions B02_boundary.
Print Assumptions B03_boundary.
Print Assumptions B04_boundary.
Print Assumptions B05_boundary.
Print Assumptions B06_boundary.
Print Assumptions B07_boundary.
Print Assumptions B08_boundary.
Print Assumptions B11_boundary.
Print Assumptions B12_boundary.
Print Assumptions B13_boundary.
Print Assumptions B14_boundary.
Print Assumptions reduction_entry_default_changes_boundary.
Print Assumptions reduction_entry_full_oracle.
Print Assumptions oracle_default_specialization.
Print Assumptions PCUICSafeReduceEta.reduce_stack_with_sound.
Print Assumptions PCUICSafeReduceEta.reduce_term_with_sound.
Print Assumptions PCUICSafeReduceEtaBridge.reduce_stack_E_with_sound.
Print Assumptions PCUICSafeReduceEtaBridge.reduce_args_E_with_sound.
Print Assumptions PCUICSafeConversionEta.isconv_fuel_sound.
Print Assumptions PCUICSafeConversionEta.isconv_term_fuel_sound.
Print Assumptions SafeTemplateCheckerEtaConv.eta_oracle_conv_bounded_sound.
Print Assumptions PCUICCallByNeedSoundEta.cbn_conv_budget_soundE.
Print Assumptions PCUICTypeCheckerEta.convert_eqb_sound.
Print Assumptions PCUICTypeCheckerEta.convert.
Print Assumptions SafeTemplateCheckerEtaConv.eta_conv_oracle.
Print Assumptions portfolio_bounds.
Print Assumptions R6_errors_distinct.
Print Assumptions failure_is_not_acceptance.
Print Assumptions no_rule_is_not_acceptance.
Print Assumptions no_rule_is_not_failure.
Print Assumptions oracle_error_is_not_acceptance.
Print Assumptions all_reduction_sites_complete.
Print Assumptions all_reduction_sites_unique.
Print Assumptions PCUICSafeReduceEta.reduce_stack_default_eq.
Print Assumptions PCUICSafeReduceEta.reduce_term_default_eq.
Print Assumptions PCUICSafeReduceEtaBridge.reduce_stack_E_default_eq.
Print Assumptions PCUICSafeReduceEtaBridge.reduce_args_E_default_eq.
Print Assumptions PCUICSafeConversionEta.isconv_full_default_eq.
Print Assumptions PCUICSafeConversionEta.isconv_default_eq.
Print Assumptions PCUICSafeConversionEta.isconv_term_default_eq.
Print Assumptions SafeTemplateCheckerEtaConv.eta_oracle_conv_default_eq.
Print Assumptions fuel_of_pos_shift.
Print Assumptions fuel_of_pos_succ.
Print Assumptions fuel_of_N_pred.
Print Assumptions fuel_pred_iter_of_N.
Print Assumptions r8_cfu_predecessor.
Print Assumptions r9_cfu_predecessor.
Print Assumptions r9_wfE.
Print Assumptions r9_harg_l.
Print Assumptions r9_ht.
Print Assumptions r9_hu.
Print Assumptions R1_syntactic_test_true.
Print Assumptions R2_syntactic_test_false.
Print Assumptions R3_R4_syntactic_test_false.
Print Assumptions R5_syntactic_test_false.
Print Assumptions R4b_direct_full_machine_only.
Print Assumptions R4b_nested_full_machine_only.
Print Assumptions R8_arg_exhausts_at_every_cfu.
Print Assumptions R8_arguments_not_convertible.
Print Assumptions R8_applications_convertible.
Print Assumptions R9_arg_exhausts_near_root.
Print Assumptions R9_short_machine_exhausts.
Print Assumptions R9_full_machine_accepts.
Print Assumptions R9_ordinary_error_then_r9_full_machine.
Print Assumptions cfu_K_value.
Print Assumptions rfu_K_value.
Print Assumptions fuel_K_at_least_2.
