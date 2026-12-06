# Safe Checker

Implementation of a fuel-free, correct and complete type checker for PCUIC.
It is suited for extraction which would remove the termination and
correctness/completeness proofs.

The η checker (`PCUICTypeCheckerEta.convert`) first compares terms syntactically.
If they differ, it tries the call-by-need machine with 1,000,000 steps
(`PCUICTypeCheckerEta.cbn_short_steps`), then the existing η conversion oracle on
the original inputs. If the oracle reports an error, the checker runs the original
machine with its unchanged budget of 4,000,000,000 steps
(`PCUICCallByNeedEta.cbn_steps`). Only a positive answer accepts a comparison.
When every solver declines, the checker reports the saved oracle error, including
its original nested fuel site and weak-head-normal-form diagnostic fallback.
`PCUICCallByNeedEta.cbn_conv_budget` is sound at every budget by
`PCUICCallByNeedSoundEta.cbn_conv_budget_soundE`; changing the short budget
changes which solver runs, not what counts as evidence of conversion.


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