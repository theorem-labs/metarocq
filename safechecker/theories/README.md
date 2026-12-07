# Safe Checker

Implementation of a fuel-free, correct and complete type checker for PCUIC.
It is suited for extraction which would remove the termination and
correctness/completeness proofs.

The η checker's call-by-need fast path, `PCUICCallByNeedEta` (the copy of
`PCUICCallByNeed` over `PCUICWfEnvEta`, proved sound by
`PCUICCallByNeedSoundEta.cbn_conv_soundE_proved`), has one rule that `PCUICCallByNeed`
does not. When `cbn_conv_slot` compares two different heap addresses, it first tests
`cbn_susp_same`: both cells are suspensions with the same code ID (`cbn_same_id`), equal
`nvals` and `goff`, and environments that hold the same addresses position by position
(`cbn_slots_same_addrs`). If the test passes, the comparison answers convertible without
forcing either cell, spending a step or allocating; otherwise it forces both cells and
compares their values (`cbn_conv_eval`), as the base machine does. The rule's soundness is
`PCUICCallByNeedEtaSoundConv.cbn_susp_same_sound`.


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