(* Row 24 of the rule table of dispatch://BET-2429's spec, a recorded limit:
   an implementation that reaches a declaration that SafeCheck refuses on its
   own is refused (SafeCheck fails closed).  The implementation of the sealed
   module Stdlib.Reals.Rdefinitions.RbaseSymbolsImpl reaches
   Corelib.Classes.CMorphisms.subrelation_proper, which SafeCheck refuses on
   its own, at commit 66799c56 too (dispatch://BET-2451 is its fix); without
   the implementation view the program of Rplus_comm holds the signature's
   fields of RbaseSymbolsImpl, so it never reached subrelation_proper.  The
   constants with no body are the axioms that the implementation reaches.

   Formatting rule for [check_fail_messages.sh]: every [Fail] command starts
   in column 0 and is immediately preceded by column-0 [(* expect: ... *)]
   comments on consecutive lines, one fragment of its failure message each. *)

From MetaRocq.Template Require Import Loader.
From MetaRocq.SafeCheckerPlugin Require Import Loader.
From Stdlib Require Import Reals.

(* rowShapes: row24-reals *)
(* expect: not convertible *)
(* expect: Corelib.Classes.CMorphisms.subrelation_proper *)
Fail MetaRocq SafeCheck Rplus_comm.

MetaRocq Test SafeCheck Bodyless
  "Stdlib.Logic.FunctionalExtensionality.functional_extensionality_dep,Stdlib.Reals.ClassicalDedekindReals.sig_forall_dec"
  Rplus_comm.
