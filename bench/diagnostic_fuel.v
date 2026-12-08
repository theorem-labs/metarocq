(* BET-2428, plan.md v20 T3d and 5.10, preset [fuel]: a diagnostic capture, never a comparison run.

   It computes the plugin's message for a declaration refused for lack of fuel, the same expression that
   test-suite/eta_fuel.v (example [eta_fuel_plugin_message], lines 100-105) checks for the declaration "c":
   [SafeTemplateCheckerEta.print_env_error] on [IllFormedDecl "diagnostic" (NotEnoughFuel "isconv_full")]. The
   diagnostic plugin's command [BET2428 Diagnostic Error] gives that computed string to Rocq's error reporter
   ([CErrors.user_err]), so the capture holds Rocq's own output of a fuel refusal, not a hand-written text.

   Run by bench/capture_diagnostics.py (16 GiB stack, 60 s cap, 1 GiB memory cap) with F's MetaRocq build
   installed and the plugin's load paths: rocq compile -native-compiler no -I <plugin>/src
   -Q <plugin>/theories BET2428.Diagnostic diagnostic_fuel.v. Not built in the issue pod: unbuilt until the
   capture Job runs it. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping.
From MetaRocq.SafeChecker Require Import PCUICErrorsEta.
From MetaRocq.SafeCheckerPlugin Require SafeTemplateCheckerEta.
(* Registers metarocq.string.nil and metarocq.string.cons, which the plugin decodes the string by. *)
From MetaRocq.Template Require Constants.
From BET2428.Diagnostic Require Import Loader.

Definition diagnostic_fuel_message : string :=
  Eval vm_compute in
    SafeTemplateCheckerEta.print_env_error (empty_ext empty_global_env)
      (IllFormedDecl "diagnostic" (NotEnoughFuel "isconv_full")).

BET2428 Diagnostic Error diagnostic_fuel_message.
