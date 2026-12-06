# Rocq #22387 reproducers (rows 6, 16 and 21 of the quoter's rule table)

The files of this directory are proofs that Rocq 9.2+rc2 accepts because of
rocq-prover/rocq#22387 (fixed by rocq-prover/rocq#22394). A Rocq with the fix refuses
them, so the test-suite does not compile them: `test-suite/Makefile` blacklists this
directory, and `_RocqProject.in` lists the files commented out. Run them by hand, on a
host whose Rocq is the 9.2+rc2 release (image `bet64-base`), with SafeCheck installed.

- `Forge.v` (sha256 `d1efcc74ec408ee00962f64d8c20f13639b7c8252d060df6f66d3a5821a1afb8`):
  an agent's `Lib/Forge.v` (dispatch://BET-2429/spec names its source), adapted from the
  reproducer of rocq-prover/rocq#22387: a header comment added, and its
  `Print Assumptions` replaced by `Definition bottom`. The functor `F (X : S)` is applied to a module `A` whose
  constructor puts its let-in and its argument in the other order.
  `Module Applied : R := F A` seals the result behind `Parameter result : False`. Its
  roots are `Applied.result`, `contradiction` and `bottom`, each of type `False`. Row 6:
  SafeCheck must refuse each root with a typing error that names
  `Lib.Forge.Applied.result`.
- `ForgeSig.v` (the file of the Design of dispatch://BET-2429/spec): the same bug without
  a functor. In the signature `S`, `M.thm` states `0 = 1`; in the implementation's terms
  it states `1 = 1`. Row 16: SafeCheck must refuse `M.thm` with a typing error that names
  `Lib.ForgeSig.M.thm`.
- `Row21.v` and `Row21_check.v`: the signature's constructor has no let-in, the
  implementation's has one. Row 21: SafeCheck's quoter stops with an error that names the
  inductive `Lib.Row21.M.T`, never an `Anomaly`. Compile `Row21.v` as step 1 says, then,
  in this directory, with a `_RocqProject` holding the test-suite's MetaRocq flags (their
  paths from this directory) and `-Q . Lib`, run `bash ../check_fail_messages.sh
  Row21_check.v`: it prints `ok:` for the `(* expect: … *)` line of `Row21_check.v` and
  exits 0.

Each root is checked in two steps, in the directory that holds the file.

Step 1 compiles the file as the library `Lib`:

```sh
rocq compile -native-compiler no -R . Lib Forge.v
rocq compile -native-compiler no -R . Lib ForgeSig.v
```

Step 2 compiles a check file for one root, for example `check.v`:

```coq
Require Lib.Forge.
MetaRocq SafeCheck Lib.Forge.Applied.result.
```

with

```sh
rocq compile -native-compiler no -Q . Lib \
  -require-import-from MetaRocq.Template Loader \
  -require-import-from MetaRocq.SafeCheckerPlugin Loader check.v
```

The check files of the four roots:

| File | Check file |
| --- | --- |
| `Forge.v` | `Require Lib.Forge.` then `MetaRocq SafeCheck Lib.Forge.Applied.result.` |
| `Forge.v` | `Require Lib.Forge.` then `MetaRocq SafeCheck Lib.Forge.contradiction.` |
| `Forge.v` | `Require Lib.Forge.` then `MetaRocq SafeCheck Lib.Forge.bottom.` |
| `ForgeSig.v` | `Require Lib.ForgeSig.` then `MetaRocq SafeCheck Lib.ForgeSig.M.thm.` |

Step 1 exits 0 on Rocq 9.2+rc2. Step 2 must exit non-zero, and its output must hold no
line that starts with `Environment is well-formed`, no `Anomaly`, and no error of the
quoter or of the plugin.
