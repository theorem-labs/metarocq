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

  [PCUICTypeCheckerEta.convert] answers "convertible" when [cbn_conv X_type X le Γ t u] is
  [true] ([PCUICCallByNeedEta.cbn_conv], the η environment's copy of the machine). This file
  proves that answer sound: [cbn_conv_sound] gives [∥ Σ ;;; Γ ⊢E t ≤[le] u ∥] from [wfE Σ],
  [abstract_env_ext_rel X Σ] and the E well-typedness of [t] and [u] in [Γ], and
  [convert_cbn_sound] restates it in exactly the shape of [convert]'s obligation, which is the
  statement of [PCUICCallByNeedSoundEta.CbnConvSoundE] (its instance [cbn_conv_soundE_proved] is
  there).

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
  is discharged here from the obligation's own context, so [convert_cbn_sound] has no hypothesis
  beyond the obligation's.

  ** What the η copies [PCUICCallByNeedEtaSound*] change in base's proof

  The thirteen files [PCUICCallByNeedEtaSound*.v] are base's [PCUICCallByNeedSound*.v] (integ-all8
  1a92b56c) with the module names renamed (PCUICCallByNeedSound* to PCUICCallByNeedEtaSound*,
  PCUICCallByNeed to PCUICCallByNeedEta, PCUICWfEnv to PCUICWfEnvEta), these premises threaded,
  and the lemmas of the machine's same-suspension rule (the last item) added; no base file is
  changed, no step needs new metatheory, and none uses subject reduction, validity or inversion.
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
  - The η machine's one rule that base's lacks, the same-suspension guard
    [PCUICCallByNeedEta.cbn_susp_same] in the unequal-address arm of [cbn_conv_slot], has four
    lemmas. L1 [PCUICCallByNeedEtaSoundEval.cbn_susp_same_true] (with its walk
    [cbn_slots_same_addrs_true]): a [true] guard means two suspension cells with one environment
    of address slots, equal [nvals] and [goff], and code IDs that [cbn_same_id] accepts. L2
    [PCUICCallByNeedEtaSoundEval.cbn_g_slots_addr_only_eq]: a list of address slots has one
    reading. L3 [PCUICCallByNeedEtaSoundConv.cbn_susp_same_sound]: under [cbn_minv], a [true]
    guard makes the ghost terms of the two addresses convertible at every [conv_pb]. L4:
    [PCUICCallByNeedEtaSoundConv.cbn_conv_slot_eq] states the arm with the guard, and
    [cbn_conv_slot_sound_g] proves the guard's case by L3; [cbn_spec_slot] and the assembly
    [cbn_spec_all_step] keep their statements. *)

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

  (** [cbn_conv_sound] in the shape of [PCUICTypeCheckerEta.convert]'s obligation for the
    branch [@exist true Hcbn]: the premises are exactly that obligation's [ht], [hu] and
    [Hcbn], and [wfE Σ] comes from [abstract_env_ext_sq_wf]. *)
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

End HookProof.
