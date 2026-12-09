(* Distributed under the terms of the MIT license. *)
(** ETA-COPY (wip/etak-cbne-2026-10-30) of integ-all8's [PCUICCallByNeedSoundHookProof] (1a92b56c) over the η environment
    ([PCUICWfEnvEta], [PCUICCallByNeedEta]); what differs from base is listed below. *)
From Stdlib Require Import BinPos BinNat Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Utils Require CanonicalTries.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst PCUICTyping
  PCUICOnFreeVars PCUICClosed PCUICClosedTyp
  PCUICTypingEta PCUICTypingEtaInd PCUICClosedTypEta.
From MetaRocq.SafeChecker Require Import PCUICWfEnvEta PCUICCallByNeedEta PCUICCallByNeedEtaSound
  PCUICCallByNeedEtaSoundGC PCUICCallByNeedEtaSoundCtx PCUICCallByNeedEtaSoundMemo
  PCUICCallByNeedEtaSoundHook PCUICCallByNeedEtaSoundEval PCUICCallByNeedEtaSoundLevel
  PCUICCallByNeedEtaSoundReadBack PCUICCallByNeedEtaSoundConv PCUICCallByNeedEtaSoundHookFrame.
From MetaRocq.PCUIC Require Import PCUICWellScopedCumulativity PCUICWellScopedCumulativityEta.

(** * The call-by-need fast path is sound at the hook of the η checker

  [cbn_conv X_type X le Γ t u] is the full entry of [PCUICCallByNeedEta], the η environment's
  copy of the machine; its [true] means "convertible". This file proves that answer sound:
  [cbn_conv_sound] gives [∥ Σ ;;; Γ ⊢E t ≤[le] u ∥] from [wfE Σ], [abstract_env_ext_rel X Σ]
  and the E well-typedness of [t] and [u] in [Γ]. [convert_cbn_sound] gives the same conversion
  for every [Σ] with [abstract_env_ext_rel X Σ], from the E well-typedness of [t] and [u] at
  each such [Σ] and the answer [true]; [wfE Σ] comes from [abstract_env_ext_sq_wf]. That is the
  statement of [PCUICCallByNeedSoundEta.CbnConvSoundE]; its instance [cbn_conv_soundE_proved] is
  there, and [PCUICTypeCheckerEta.convert] uses it.

  The budgeted entry [cbn_conv_budget X_type X steps le Γ t u] has the same guarantee at every
  budget [steps]: [cbn_conv_budget_sound] and [convert_cbn_budget_sound], exposed as
  [PCUICCallByNeedSoundEta.cbn_conv_budget_soundE]. Its proof uses the same root codes and
  readings, and moves the start invariant to the budgeted start state with
  [cbn_minv_set_steps]. At the original budget [cbn_steps], [cbn_run_budget_full_eq] shows that
  [cbn_run_budget] gives exactly the answer of [cbn_run].

  The proof follows [cbn_run]'s first call. [cbn_run_eq] exposes it: [cbn_conv_term] at fuel
  [cbn_depth] and level [#|Γ|] on the two root codes [cbn_run_c1], [cbn_run_c2], in the start state
  [cbn_run_s2], with no roots. [cbn_run_gok_frame] gives the start state's [cbn_gok] (at
  [Δ = []], level [#|Γ|]), the two codes in the ghost's table and their readings [t] and
  [u]; with the empty heap ([cbn_run_s2_heap]) this is [cbn_minv] at [L = Q = #|Γ|]
  ([cbn_minv_start]). [cbn_spec_term] at [cbn_depth] then turns the answer [true] into
  [cbn_lift_conv L L le t u]. With [Q - L = 0] the lift is the identity, [t] and [u] are scoped at
  [#|Γ|] ([subject_closedE]), and [Δ = []] gives the conversion in [Γ] itself.

  The comparison theorem [forall d, cbn_spec_all d] is
  [PCUICCallByNeedEtaSoundConv.cbn_spec_all_holds]. Its read-back premise [cbn_rb_sound] is
  [PCUICCallByNeedEtaSoundReadBack.cbn_rb_sound_holds]. Every other premise of [cbn_spec_term]'s call
  is discharged here, so [convert_cbn_sound] and [convert_cbn_budget_sound] take only the two
  well-typedness premises and the machine's answer [true].

  ** What the η copies [PCUICCallByNeedEtaSound*] change in base's proof

  The thirteen files [PCUICCallByNeedEtaSound*.v] are base's [PCUICCallByNeedSound*.v] (integ-all8
  1a92b56c) with the module names renamed (PCUICCallByNeedSound* to PCUICCallByNeedEtaSound*,
  PCUICCallByNeed to PCUICCallByNeedEta, PCUICWfEnv to PCUICWfEnvEta), these premises threaded,
  and the budget lemmas of the last item added; no base file is changed, no step needs new
  metatheory, and none uses subject reduction, validity or inversion.
  - The syntactic comparison's soundness [PCUICSafeConversion.cmpb_term_correct] is a local copy
    ([PCUICCallByNeedEtaSoundConv.cbn_cmpb_term_correct]) over the η environment, so that
    [PCUICTypeCheckerEta] still builds without the conversion file.
  - The environment premise [wf Σ] is [wfE Σ] ([abstract_env_ext_sq_wf] of [PCUICWfEnvEta] gives it).
    Where base reads [wf Σ] only for closed constant bodies (reduction lemmas), the [ClosedBodies]
    twins take [ClosedBodies Σ] from [wfE_ClosedBodies]: [red_on_free_vars_cb], [red_rename_cb],
    [weakening_red_0_cb], [red_red_cb], [declared_constant_closed_bodyE].
  - The conclusion is [ws_cumul_pbE] ([⊢E]) in place of [ws_cumul_pb] ([⊢]): the congruences of
    [PCUICCallByNeedEtaSoundCong] are restated over [ws_cumul_pbE] from the E twins
    ([PCUICWellScopedCumulativityEta], [PCUICConversionEtaCongr], [PCUICWsCumulEtaCtx]); a
    syntactic comparison enters by [ws_cumul_pb_incl_E]; the λ row uses [ws_cumul_pbE_Lambda],
    which takes no domain conversion.
  - The typed facts are over [typingE]: [welltypedE], [wf_localE], [typingE_wf_local],
    [subject_closedE], [wf_local_closed_contextE]; the constant-body facts read
    [on_declared_constantE], [typing_wf_universesE] and [wf_universes_closeduE]; the instance-length
    property [cbn_consts_okb] of E-typed terms is base's proof by [typingE_ind_env]
    ([PCUICCallByNeedEtaSoundHook.cbn_typing_consts_okb]).
  - BET-2428 adds lemmas for the budgeted entries [cbn_run_budget] and [cbn_conv_budget], which
    have no base counterpart: [PCUICCallByNeedEtaSoundLevel.cbn_minv_set_steps], and in this
    file [cbn_conv_budget_unfold], [cbn_run_budget_eq], [cbn_run_budget_full_eq],
    [cbn_conv_budget_sound] and [convert_cbn_budget_sound]. *)

Section HookProof.
  Context {cf : checker_flags} (X_type : abstract_env_impl) (X : X_type.π2.π1).

  (** [cbn_conv] unfolded to [cbn_run]. Do not [unfold cbn_conv, cbn_conv_answer in hc] and
    then [rewrite cbn_run_eq in hc]. The tactics succeed at once, but at [Qed] the kernel
    checks [hc : cbn_conv ... = true] against the rewrite's motive applied to
    [cbn_run ...], evaluates the machine at [cbn_depth] on the way, and runs out of memory
    (more than 8 GB). Rewriting with this [eq_refl] lemma first makes each rewrite's motive
    syntactically the hypothesis, and [Qed] is instant. *)
  Lemma cbn_conv_unfold (le : conv_pb) (Γ : context) (t u : term) :
    cbn_conv X_type X le Γ t u
    = match cbn_run X_type X Γ #|Γ| le t u with CbnYes => true | _ => false end.
  Proof. reflexivity. Qed.

  (** As for [cbn_conv_unfold], expose each entry by a reflexive equation before rewriting. *)
  Lemma cbn_conv_budget_unfold (steps : N) (le : conv_pb) (Γ : context) (t u : term) :
    cbn_conv_budget X_type X steps le Γ t u
    = match cbn_run_budget X_type X Γ #|Γ| steps le t u with CbnYes => true | _ => false end.
  Proof. reflexivity. Qed.

  Lemma cbn_run_budget_eq (Γ : context) (nctx : nat) (steps : N) (le : conv_pb) (t u : term) :
    cbn_run_budget X_type X Γ nctx steps le t u
    = match cbn_conv_term X_type X Γ nctx cbn_depth nctx le
              cbn_env_empty (cbn_run_c1 X_type X t) cbn_env_empty (cbn_run_c2 X_type X t u) []
              (cbn_set_steps steps (cbn_run_s2 X_type X t u)) with
      | CbnCOk (true, _, _) => CbnYes
      | CbnCOk (false, _, _) => CbnNoRule
      | CbnCFail w => CbnFail w
      end.
  Proof.
    unfold cbn_run_budget, cbn_run_c1, cbn_run_c2, cbn_run_s1, cbn_run_s2.
    rewrite (surjective_pairing (cbn_new_entry X_type X t [] cbn_init)).
    cbv beta iota zeta.
    rewrite (surjective_pairing (cbn_new_entry X_type X u []
      (snd (cbn_new_entry X_type X t [] cbn_init)))).
    cbv beta iota zeta. reflexivity.
  Qed.

  (** At the original budget [cbn_steps], the budgeted run gives exactly the answer of [cbn_run],
    for every context, level, conversion problem and pair of terms. [cbn_new_entry] changes only
    the memo, so the start state [cbn_run_s2] already holds [cbn_steps], and [cbn_set_steps]
    copies every other field. Use [change], not [rewrite], for that state equation: [change]
    matches the state syntactically and converts only the two states, while [rewrite] of a closed
    equation tries full conversion with each closed subterm it meets, the [match] on the machine
    included. *)
  Lemma cbn_run_budget_full_eq (Γ : context) (nctx : nat) (le : conv_pb) (t u : term) :
    cbn_run_budget X_type X Γ nctx cbn_steps le t u = cbn_run X_type X Γ nctx le t u.
  Proof.
    rewrite cbn_run_budget_eq, cbn_run_eq.
    change (cbn_set_steps cbn_steps (cbn_run_s2 X_type X t u)) with (cbn_run_s2 X_type X t u).
    reflexivity.
  Qed.

  (** [cbn_lift_conv] at [L = Q = #|Γ|], read at [Δ = []], for two terms scoped in [Γ]. *)
  Lemma cbn_lift_conv_hook (Σ : global_env_ext) (Γ : context) (le : conv_pb) (t u : term) :
    is_closed_context Γ -> closedn #|Γ| t -> closedn #|Γ| u ->
    cbn_lift_conv Γ #|Γ| Σ #|Γ| #|Γ| le t u -> ∥ Σ ;;; Γ ⊢E t ≤[le] u ∥.
  Proof.
    intros hΓ hct hcu hq.
    assert (e : forall v : term, v = lift0 (#|Γ| - #|Γ|) v)
      by (intros v; rewrite Nat.sub_diag, lift0_id; reflexivity).
    exact (hq t u (e t) (e u) (closedn_on_free_vars hct) (closedn_on_free_vars hcu)
             [] ltac:(cbn; lia) hΓ).
  Qed.

  (** The fast path's [true] is a conversion. *)
  Lemma cbn_conv_sound (Σ : global_env_ext) (Γ : context) (le : conv_pb) (t u : term) :
    wfE Σ -> abstract_env_ext_rel X Σ -> welltypedE Σ Γ t -> welltypedE Σ Γ u ->
    cbn_conv X_type X le Γ t u = true -> ∥ Σ ;;; Γ ⊢E t ≤[le] u ∥.
  Proof.
    intros wfΣ hΣ hwt hwu hc.
    pose proof hwt as [A htA]. pose proof hwu as [B huB].
    destruct (cbn_run_gok_frame X_type X Σ Γ t u wfΣ hwt hwu)
      as (_ & _ & hcio & hhyg & hok & hs1 & hc1 & hs2 & hc2).
    assert (hΓ : is_closed_context Γ)
      by exact (wf_local_closed_contextE (wfΣ := wfΣ) (typingE_wf_local htA)).
    rewrite cbn_conv_unfold, cbn_run_eq in hc.
    destruct (cbn_conv_term X_type X Γ #|Γ| cbn_depth #|Γ| le cbn_env_empty (cbn_run_c1 X_type X t)
                cbn_env_empty (cbn_run_c2 X_type X t u) [] (cbn_run_s2 X_type X t u))
      as [[[b rs'] s']|w] eqn:Ec; [|discriminate hc].
    destruct b; [|discriminate hc].
    destruct (cbn_spec_all_holds X_type X Γ #|Γ| Σ wfΣ hΣ eq_refl hΓ hhyg hcio
                (cbn_rb_sound_holds X_type X Γ #|Γ| Σ wfΣ hΓ hhyg) cbn_depth)
      as (_ & _ & _ & hT & _).
    destruct (hT #|Γ| #|Γ| xH (cbn_run_ghost X_type X t u) le cbn_env_empty (cbn_run_c1 X_type X t)
                cbn_env_empty (cbn_run_c2 X_type X t u) t u [] (cbn_run_s2 X_type X t u) true rs' s'
                (cbn_r_minv_start X_type X Σ Γ #|Γ| t u eq_refl hok) (Forall_nil _) hs1 hc1 hs2 hc2
                Ec) as [_ hq].
    exact (cbn_lift_conv_hook Σ Γ le t u hΓ (subject_closedE (wfΣ := wfΣ) htA)
             (subject_closedE (wfΣ := wfΣ) huB) (hq eq_refl)).
  Qed.

  (** [cbn_conv_sound] for every [Σ] with [abstract_env_ext_rel X Σ], from the E well-typedness
    of [t] and [u] at each such [Σ] and the answer [true]; [wfE Σ] comes from
    [abstract_env_ext_sq_wf]. This is the statement of [PCUICCallByNeedSoundEta.CbnConvSoundE]. *)
  Lemma convert_cbn_sound (le : conv_pb) (Γ : context) (t u : term)
      (ht : forall Σ (wfΣ : abstract_env_ext_rel X Σ), welltypedE Σ Γ t)
      (hu : forall Σ (wfΣ : abstract_env_ext_rel X Σ), welltypedE Σ Γ u) :
    true = cbn_conv X_type X le Γ t u ->
    forall Σ (wfΣ : abstract_env_ext_rel X Σ), ∥ Σ ;;; Γ ⊢E t ≤[le] u ∥.
  Proof.
    intros Hcbn Σ wfΣ.
    destruct (abstract_env_ext_sq_wf X_type X Σ wfΣ) as [cbn_hwf].
    exact (cbn_conv_sound Σ Γ le t u cbn_hwf wfΣ (ht Σ wfΣ) (hu Σ wfΣ) (eq_sym Hcbn)).
  Qed.

  (** The budgeted entry's [true] is a conversion, at every budget [steps]. Budget exhaustion
    never enters this theorem: only the positive answer is soundness evidence. *)
  Lemma cbn_conv_budget_sound (steps : N) (Σ : global_env_ext) (Γ : context)
      (le : conv_pb) (t u : term) :
    wfE Σ -> abstract_env_ext_rel X Σ -> welltypedE Σ Γ t -> welltypedE Σ Γ u ->
    cbn_conv_budget X_type X steps le Γ t u = true -> ∥ Σ ;;; Γ ⊢E t ≤[le] u ∥.
  Proof.
    intros wfΣ hΣ hwt hwu hc.
    pose proof hwt as [A htA]. pose proof hwu as [B huB].
    destruct (cbn_run_gok_frame X_type X Σ Γ t u wfΣ hwt hwu)
      as (_ & _ & hcio & hhyg & hok & hs1 & hc1 & hs2 & hc2).
    assert (hΓ : is_closed_context Γ)
      by exact (wf_local_closed_contextE (wfΣ := wfΣ) (typingE_wf_local htA)).
    rewrite cbn_conv_budget_unfold, cbn_run_budget_eq in hc.
    destruct (cbn_conv_term X_type X Γ #|Γ| cbn_depth #|Γ| le cbn_env_empty (cbn_run_c1 X_type X t)
                cbn_env_empty (cbn_run_c2 X_type X t u) []
                (cbn_set_steps steps (cbn_run_s2 X_type X t u)))
      as [[[b rs'] s']|w] eqn:Ec; [|discriminate hc].
    destruct b; [|discriminate hc].
    destruct (cbn_spec_all_holds X_type X Γ #|Γ| Σ wfΣ hΣ eq_refl hΓ hhyg hcio
                (cbn_rb_sound_holds X_type X Γ #|Γ| Σ wfΣ hΓ hhyg) cbn_depth)
      as (_ & _ & _ & hT & _).
    destruct (hT #|Γ| #|Γ| xH (cbn_run_ghost X_type X t u) le cbn_env_empty (cbn_run_c1 X_type X t)
                cbn_env_empty (cbn_run_c2 X_type X t u) t u []
                (cbn_set_steps steps (cbn_run_s2 X_type X t u)) true rs' s'
                (cbn_minv_set_steps X_type X Γ #|Γ| Σ steps #|Γ| #|Γ| xH
                  (cbn_run_ghost X_type X t u) (cbn_run_s2 X_type X t u)
                  (cbn_r_minv_start X_type X Σ Γ #|Γ| t u eq_refl hok))
                (Forall_nil _) hs1 hc1 hs2 hc2 Ec) as [_ hq].
    exact (cbn_lift_conv_hook Σ Γ le t u hΓ (subject_closedE (wfΣ := wfΣ) htA)
             (subject_closedE (wfΣ := wfΣ) huB) (hq eq_refl)).
  Qed.

  (** [cbn_conv_budget_sound] over the premises of [convert_cbn_sound], at every budget. *)
  Lemma convert_cbn_budget_sound (steps : N) (le : conv_pb) (Γ : context) (t u : term)
      (ht : forall Σ, abstract_env_ext_rel X Σ -> welltypedE Σ Γ t)
      (hu : forall Σ, abstract_env_ext_rel X Σ -> welltypedE Σ Γ u) :
    true = cbn_conv_budget X_type X steps le Γ t u ->
    forall Σ, abstract_env_ext_rel X Σ -> ∥ Σ ;;; Γ ⊢E t ≤[le] u ∥.
  Proof.
    intros Hcbn Σ wfΣ.
    destruct (abstract_env_ext_sq_wf X_type X Σ wfΣ) as [cbn_hwf].
    exact (cbn_conv_budget_sound steps Σ Γ le t u cbn_hwf wfΣ
      (ht Σ wfΣ) (hu Σ wfΣ) (eq_sym Hcbn)).
  Qed.

End HookProof.
