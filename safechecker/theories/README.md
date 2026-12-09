# Safe Checker

Implementation of a fuel-free, correct and complete type checker for PCUIC.
It is suited for extraction which would remove the termination and
correctness/completeness proofs.


| File                  | Description                                          |
|-----------------------|------------------------------------------------------|
| [PCUICWfReduction]    | Well-foundedness of the order used by the reduction machine
| [PCUICErrors]         | Output types used by the different machines
| [PCUICSafeReduce]     | Weak-head reduction machine
| [PCUICSafeConversion] | Conversion checker
| [PCUICWfEnv]          | Helper properties for global environments and universes
| [PCUICCallByNeed]     | Call-by-need conversion fast path that [PCUICTypeChecker] tries before the conversion checker
| [PCUICCallByNeedSound*] | Soundness of the fast path ([PCUICCallByNeedSoundHookProof.convert_cbn_sound])
| [PCUICTypeChecker]    | Type inference and type checking
| [PCUICSafeRetyping]   | Fast type inference, assuming well-typedness
| [PCUICSafeChecker]    | Checking of global environments
| [SafeTemplateChecker] | Checking of Template Rocq programs 
| [Extraction]          | Setup to extract the development
| [Loader]              | For plugins

## Eta checker and finite-fuel portfolio

The table above describes the base checker. The Eta checker uses fuel for
termination and proves its successful answers sound over Eta typing. A refusal
does not prove that the terms are not convertible.

| File | Description |
|------|-------------|
| [PCUICFuelEta] | Lazy fuel values, including the full `default_fuel` of 2^62 units |
| [PCUICCallByNeedEta] | Eta call-by-need machine with full and budgeted conversion entries |
| [PCUICCallByNeedSoundEta] | E soundness of both machine entries |
| [PCUICSafeReduceEta] | Full-default and supplied-fuel weak-head reduction |
| [PCUICSafeReduceEtaBridge] | Reduction facts over Eta typing for both fuel interfaces |
| [PCUICSafeConversionEta] | Full-default and two-fuel Eta conversion, with success soundness |
| [PCUICTypeCheckerEta] | Eta type checker and the fixed five-stage conversion schedule |
| [SafeTemplateCheckerEtaConv] | Closed full and bounded conversion oracle, built from proved facts |

`PCUICTypeCheckerEta.convert` tries these stages in order, accepting the first
successful answer:

1. Syntactic equality up to the environment's universe comparisons.
2. Short call-by-need machine: `cbn_conv_budget`, with **b = 1,000,000** steps.
3. Bounded oracle: **D_c = 1,278** conversion-fuel units and **D_r = 1,760**
   reduction-fuel units.
4. Full call-by-need machine: the unchanged `cbn_conv` entry with 4,000,000,000 steps.
5. Full oracle: `default_fuel` for both conversion and reduction.

`convert` is an ordinary `Definition` with dependent matches and a separate
`convert_eqb_sound` proof for syntactic success. Local opacity and strategy guards
keep both machine entries folded during elaboration; they are made transparent
again after `convert`. Retain the `reduce_stack_full` opacity barrier and do not
unfold `cbn_depth` or `default_fuel` to check this definition.

The benchmark constants and the two immutable finite-fuel roots are top-level
definitions, not rebuilt per conversion or selected at runtime. Conversion fuel
bounds recursion depth; siblings share the predecessor. Each reducer entry starts
again with D_r. These fuels are not shared work counters or CPU limits.

Every bounded error, including direct or nested fuel exhaustion, falls through to
the full machine and then, if needed, the full oracle. A bounded success remains
success even if an internal attempt exhausted fuel before another path succeeded.
Only the final full-oracle error determines refusal diagnostics: fuel exhaustion
gives `NotEnoughFuel`; other errors give `NotCumulSmaller` with that full error.
The codomain walk and all non-oracle reduction and diagnostic calls retain their
full default fuel.

The budgeted entries, including `cbn_conv_budget`, deliberately extend the Eta
copy. The base `PCUICCallByNeed.v` is untouched; the Eta portfolio does not change
its machine, schedule, or primitive semantics.

[PCUICSafeReduce]: PCUICSafeReduce.v
[PCUICSafeConversion]: PCUICSafeConversion.v
[PCUICCallByNeed]: PCUICCallByNeed.v
[PCUICCallByNeedSound*]: PCUICCallByNeedSoundHookProof.v
[PCUICTypeChecker]: PCUICSafeChecker.v
[PCUICSafeRetyping]: PCUICSafeRetyping.v
[PCUICSafeChecker]: PCUICSafeChecker.v
[SafeTemplateChecker]: SafeTemplateChecker.v
[Loader]: Loader.v
[Extraction]: Extraction.v

[PCUICFuelEta]: PCUICFuelEta.v
[PCUICCallByNeedEta]: PCUICCallByNeedEta.v
[PCUICCallByNeedSoundEta]: PCUICCallByNeedSoundEta.v
[PCUICSafeReduceEta]: PCUICSafeReduceEta.v
[PCUICSafeReduceEtaBridge]: PCUICSafeReduceEtaBridge.v
[PCUICSafeConversionEta]: PCUICSafeConversionEta.v
[PCUICTypeCheckerEta]: PCUICTypeCheckerEta.v
[SafeTemplateCheckerEtaConv]: SafeTemplateCheckerEtaConv.v