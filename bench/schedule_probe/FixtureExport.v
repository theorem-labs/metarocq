(* BET-2428 P2 native fixtures. Compile only in the authorized H1 build/workbench.
   Import the plugin's extraction representations before adding fixture-only roots. *)
(* Match eta_cbn_portfolio's bytestring and numeric notation imports. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.SafeCheckerPlugin Require Import Extraction.
From MetaRocq.TestSuite Require Import eta_cbn_portfolio.

Set Extraction Output Directory "fixture-export/raw".

#[local] Existing Instance config.default_checker_flags.
#[local] Existing Instance PCUICWfEnvImplEta.real_guard_impl.
#[local] Existing Instance eta_cbn_portfolio.schedule_normal.

(* These constructors are not exported by the production pack. Inline their
   construction, retaining the pack's environment type, graph/index builders and
   canonical structure. Never inline the checker, conversion or reduction code. *)
Extraction Inline
  PCUICWfEnvImplEta.build_reference_impl_ext
  PCUICWfEnvImplEta.canonical_abstract_env_impl.

(* The test-instance modules are not production pack members. This is only their
   computational fixture-construction closure; their typing witnesses erase. *)
Extraction Inline
  PCUICCumulativitySpecEtaClosureInstances.si_na
  PCUICCumulativitySpecEtaClosureInstances.si_P
  PCUICCumulativitySpecEtaClosureInstances.si_params
  PCUICCumulativitySpecEtaClosureInstances.si_arity
  PCUICCumulativitySpecEtaClosureInstances.si_Σ0
  PCUICInversionEtaInstances.iv_PP
  PCUICInversionEtaInstances.iv_False
  PCUICInversionEtaInstances.iv_id
  PCUICInversionEtaInstances.iv_kn
  PCUICInversionEtaInstances.iv_ind
  PCUICInversionEtaInstances.iv_fna
  PCUICInversionEtaInstances.iv_cdecl
  PCUICInversionEtaInstances.iv_pdecl
  PCUICInversionEtaInstances.iv_idecl
  PCUICInversionEtaInstances.iv_mdecl
  PCUICInversionEtaInstances.iv_env
  PCUICInversionEtaInstances.iv_R
  PCUICInversionEtaInstances.iv_proj
  PCUICFirstorderEtaInstances.fo_kn
  PCUICFirstorderEtaInstances.fo_ind
  PCUICFirstorderEtaInstances.fo_na
  PCUICFirstorderEtaInstances.fo_T
  PCUICFirstorderEtaInstances.fo_N
  PCUICFirstorderEtaInstances.fo_cz
  PCUICFirstorderEtaInstances.fo_cs
  PCUICFirstorderEtaInstances.fo_idecl
  PCUICFirstorderEtaInstances.fo_mdecl
  PCUICFirstorderEtaInstances.fo_env
  PCUICEtaPrimOpInstance.po_dp
  PCUICEtaPrimOpInstance.po_int_kn
  PCUICEtaPrimOpInstance.po_land_kn
  PCUICEtaPrimOpInstance.po_int_body
  PCUICEtaPrimOpInstance.po_land_ty
  PCUICEtaPrimOpInstance.po_land_body
  PCUICEtaPrimOpInstance.po_retro
  PCUICEtaPrimOpInstance.po_univs
  PCUICEtaPrimOpInstance.Σ_po0
  PCUICEtaPrimOpInstance.Σ_po
  List.seq.

(* ASCII API: native callers read the generated fixtureExport.mli for arities.
   normalizing_flags is Prop, so native_normal and all typing witnesses erase. *)
(* Export only functions and data, so that loading this module runs no machine,
   oracle or conversion. OCaml evaluates each closed value at load, outside every
   conversion the harness prints, and under BET2428_PROBE_ALL the reader
   (probe_read._aggregate5) refuses a run whose phase-end [outside] aggregate holds
   work that no printed conversion did. Building the fixture environments' universe
   graphs at load runs none of the three. Hence eta_cbn_portfolio's budget_K,
   budget_shared_K, cfu_K and rfu_K, each a search over 64 runs, are not exported. *)
Definition native_checker_flags := config.default_checker_flags.
Definition native_normal := eta_cbn_portfolio.schedule_normal.
Definition native_guard := PCUICWfEnvImplEta.real_guard_impl.
Definition native_impl :=
  @PCUICWfEnvImplEta.canonical_abstract_env_impl
    config.default_checker_flags PCUICWfEnvImplEta.real_guard_impl.
Definition native_schedule_X := eta_cbn_portfolio.schedule_X.
Definition native_schedule_slow_X := eta_cbn_portfolio.schedule_slow_X.
Definition native_shared_context := eta_cbn_portfolio.schedule_shared_Γ.
Definition native_eta_context := eta_cbn_portfolio.schedule_eta_Γ.
Definition native_false := PCUICInversionEtaInstances.iv_False.
Definition native_pp := PCUICInversionEtaInstances.iv_PP.
Definition native_rel0 := PCUICAst.tRel 0.
Definition native_shared_beta := eta_cbn_portfolio.schedule_shared_beta.
Definition native_prod_t := eta_cbn_portfolio.schedule_prod_t.
Definition native_prod_u := eta_cbn_portfolio.schedule_prod_u.
Definition native_eta := eta_cbn_portfolio.schedule_eta.
Definition native_schedule_accepts := @eta_cbn_portfolio.schedule_accepts.

Definition native_error_only_oracle := eta_cbn_portfolio.error_only_oracle.
Definition native_bounded_error_real_full := eta_cbn_portfolio.bounded_error_real_full.
Definition native_real_bounded_error_full := eta_cbn_portfolio.real_bounded_error_full.
Definition native_real_oracle :=
  @SafeTemplateCheckerEtaConv.eta_conv_oracle
    config.default_checker_flags eta_cbn_portfolio.schedule_normal.
Definition native_ordinary_error := eta_cbn_portfolio.schedule_ordinary_error.
Definition native_full_error := eta_cbn_portfolio.schedule_full_error.
Definition native_bounded_nested_fuel := eta_cbn_portfolio.schedule_bounded_nested_fuel.
Definition native_full_nested_fuel := eta_cbn_portfolio.schedule_full_nested_fuel.
(* The direct errors occur as expressions in R4b, R5 and R7, not named constants. *)
Definition native_bounded_direct_error := PCUICErrorsEta.ConvNotEnoughFuel "bounded-direct-site".
Definition native_bounded_error := PCUICErrorsEta.ConvNotEnoughFuel "bounded-site".
Definition native_full_direct_error := PCUICErrorsEta.ConvNotEnoughFuel "full-direct-site".

Definition native_ignore_X := eta_cbn_portfolio.ignore_X.
Definition native_r8_arg_l := eta_cbn_portfolio.r8_arg_l.
Definition native_r8_arg_r := eta_cbn_portfolio.r8_arg_r.
Definition native_r8_t := eta_cbn_portfolio.r8_t.
Definition native_r8_u := eta_cbn_portfolio.r8_u.
Definition native_r8_cfu := eta_cbn_portfolio.r8_cfu.
Definition native_r8_rfu := eta_cbn_portfolio.r8_rfu.
(* Report the numeric bounds separately from the fuel thunk representations;
   these are the literals in eta_cbn_portfolio.v's r8_cfu/r8_rfu definitions. *)
Definition native_r8_cfu_N := 32%N.
Definition native_r8_rfu_N := 5%N.
Definition native_r8_arg_result pb :=
  SafeTemplateCheckerEtaConv.eta_oracle_conv_bounded native_impl native_ignore_X
    native_r8_cfu native_r8_rfu nil pb
    native_r8_arg_l eta_cbn_portfolio.r8_harg_l
    native_r8_arg_r eta_cbn_portfolio.r8_harg_r.
Definition native_r8_result pb :=
  SafeTemplateCheckerEtaConv.eta_oracle_conv_bounded native_impl native_ignore_X
    native_r8_cfu native_r8_rfu nil pb
    native_r8_t eta_cbn_portfolio.r8_ht native_r8_u eta_cbn_portfolio.r8_hu.

(* Keep well-typedness at the real calls, before extraction erases the proofs.
   These are computational entries, not references to removed Rocq computations. *)
Definition native_eta_bounded_result pb :=
  SafeTemplateCheckerEtaConv.eta_oracle_conv_bounded native_impl native_schedule_X
    PCUICTypeCheckerEta.bounded_oracle_conv_fuel PCUICTypeCheckerEta.bounded_oracle_red_fuel
    native_eta_context pb native_rel0 eta_cbn_portfolio.schedule_heta_l
    native_eta eta_cbn_portfolio.schedule_heta_r.
Definition native_r5_result pb :=
  PCUICTypeCheckerEta.convert native_impl native_schedule_X
    (CO := eta_cbn_portfolio.bounded_error_real_full eta_cbn_portfolio.schedule_ordinary_error)
    pb native_eta_context native_rel0 native_eta
    eta_cbn_portfolio.schedule_heta_l eta_cbn_portfolio.schedule_heta_r.
Definition native_r9_X := eta_cbn_portfolio.r9_X.
Definition native_r9_t := eta_cbn_portfolio.r9_t.
Definition native_r9_u := eta_cbn_portfolio.r9_u.
Definition native_r9_result pb :=
  PCUICTypeCheckerEta.convert native_impl native_r9_X
    (CO := native_real_oracle) pb nil native_r9_t native_r9_u
    eta_cbn_portfolio.r9_ht eta_cbn_portfolio.r9_hu.

Definition native_cfu_t := eta_cbn_portfolio.cfu_t.
Definition native_rfu_t := eta_cbn_portfolio.rfu_t.
Definition native_cfu_result := eta_cbn_portfolio.cfu_result.
Definition native_rfu_result := eta_cbn_portfolio.rfu_result.
(* The full-reference expressions use the very same individual typing witnesses
   as cfu_full_default/rfu_full_default; they are not extracted proof statements. *)
Definition native_cfu_full_result pb :=
  SafeTemplateCheckerEtaConv.eta_oracle_conv native_impl native_schedule_X nil pb
    native_cfu_t eta_cbn_portfolio.cfu_ht eta_cbn_portfolio.cfu_u eta_cbn_portfolio.cfu_hu.
Definition native_rfu_full_result pb :=
  SafeTemplateCheckerEtaConv.eta_oracle_conv native_impl native_schedule_X nil pb
    native_rfu_t eta_cbn_portfolio.rfu_ht native_false eta_cbn_portfolio.schedule_hfalse.

Definition native_all_reduction_sites := eta_cbn_portfolio.all_reduction_sites.
Definition native_reduction_fixture_at := eta_cbn_portfolio.reduction_fixture_at.
Definition native_reduction_site_name := eta_cbn_portfolio.reduction_site_name.
Definition native_entry_result := eta_cbn_portfolio.entry_result.
Definition native_entry_K := eta_cbn_portfolio.entry_K.
Definition native_entry_X := eta_cbn_portfolio.entry_X.
Definition native_entry_context := eta_cbn_portfolio.entry_Γ.
Definition native_entry_t := eta_cbn_portfolio.entry_t.
Definition native_entry_u := eta_cbn_portfolio.entry_u.
Definition native_entry_full_result s pb :=
  let f := eta_cbn_portfolio.reduction_fixture_at s in
  SafeTemplateCheckerEtaConv.eta_oracle_conv native_impl (eta_cbn_portfolio.entry_X f)
    (eta_cbn_portfolio.entry_Γ f) pb
    (eta_cbn_portfolio.entry_t f) (eta_cbn_portfolio.entry_ht f)
    (eta_cbn_portfolio.entry_u f) (eta_cbn_portfolio.entry_hu f).
Definition native_entry_result_nat s pb (n : nat) :=
  eta_cbn_portfolio.entry_result s pb (PCUICFuelEta.fuel_of_N (N.of_nat n)).
Definition native_entry_default_result s pb :=
  eta_cbn_portfolio.entry_result s pb PCUICFuelEta.default_fuel.

Definition native_cbn_why_name := eta_cbn_portfolio.cbn_why_name.
Definition native_conversion_error_name := eta_cbn_portfolio.conversion_error_name.
Definition native_beta_iota := eta_cbn_portfolio.schedule_beta_iota.
Definition native_O := eta_cbn_portfolio.schedule_O.
Definition native_budget_answers := eta_cbn_portfolio.budget_answers.
Definition native_budget_shared_context := eta_cbn_portfolio.budget_shared_Γ.
Definition native_budget_shared_t := eta_cbn_portfolio.budget_shared_t.
Definition native_budget_shared_u := eta_cbn_portfolio.budget_shared_u.
Definition native_budget_shared_answers := eta_cbn_portfolio.budget_shared_answers.

(* typed_fixture's [hw : wf_extE Σ] is used only under [sq] (erased). Extracting it as an informative argument
   fails in Rocq 9.2 ("The informative inductive type prod has a Prop instance"), for typed_fixture, every
   fixture built with it and the wf_extE lemmas they pass (D workbench cfa8985f7cd3, requests 5 and 6).
   Erasing the argument lets the whole Separate Extraction below succeed (request 7). *)
Extraction Implicit eta_cbn_portfolio.typed_fixture [hw].

(* Separate extraction emits dependencies too. Only eta_cbn_portfolio and this
   alias unit may be compiled; every shared implementation comes from the pack. *)
Separate Extraction
  native_checker_flags native_guard native_impl
  native_schedule_X native_schedule_slow_X native_shared_context native_eta_context
  native_false native_pp native_rel0 native_shared_beta native_prod_t native_prod_u native_eta
  native_schedule_accepts
  native_error_only_oracle native_bounded_error_real_full native_real_bounded_error_full
  native_real_oracle native_ordinary_error native_full_error
  native_bounded_direct_error native_bounded_error native_full_direct_error
  native_bounded_nested_fuel native_full_nested_fuel
  native_ignore_X native_r8_arg_l native_r8_arg_r native_r8_t native_r8_u
  native_r8_cfu native_r8_rfu native_r8_cfu_N native_r8_rfu_N
  native_r8_arg_result native_r8_result
  native_eta_bounded_result native_r5_result native_r9_X native_r9_t native_r9_u native_r9_result
  native_cfu_t native_rfu_t native_cfu_result native_rfu_result
  native_cfu_full_result native_rfu_full_result
  native_all_reduction_sites native_reduction_fixture_at native_reduction_site_name
  native_entry_result native_entry_K native_entry_X native_entry_context native_entry_t native_entry_u
  native_entry_full_result native_entry_result_nat native_entry_default_result
  native_cbn_why_name native_conversion_error_name
  native_beta_iota native_O native_budget_answers
  native_budget_shared_context native_budget_shared_t native_budget_shared_u
  native_budget_shared_answers.
