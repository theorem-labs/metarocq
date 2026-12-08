# Sources of `fixtures/record/` (`test_x4_record.py`)

## `guard-axioms/`: two real `guard.sh` outputs of BET-1402

`F-H1-r2/` and `U-H1-r2/` hold four files each of BET-1402's guard-axiom reads (Job `bet1402-guard2-f-h1-4lx7s` for
F; plan.md v20, Section 1), read-only on 2026-12-06 in BET-2428's issue pod:

```sh
D=$(mktemp -d "$TMPDIR/w5-guard.XXXXXX"); cd "$D"
gcloud storage cp -r gs://theorem-build-io/results/BET-1402/w5/guard-axioms/F-H1-r2 \
  gs://theorem-build-io/results/BET-1402/w5/guard-axioms/U-H1-r2 .
for s in F U; do for f in print-assumptions.out print-assumptions.exit roots.txt command.txt; do
  cp "$D/$s-H1-r2/$f" "bench/fixtures/record/guard-axioms/$s-H1-r2/$f"; done; done
```

The other files of each folder (`job.log`, `pod-facts.txt`, the `Locate` and extraction reads) are left out:
`x4_record.compare_assumptions` reads only these. They name MetaRocq's checker roots and assumptions, no r188 content.

| File | sha256 |
| --- | --- |
| `F-H1-r2/command.txt` | `8976f4fa38b233232fc7f10dff5cd7d3dbe5c6139a3b9d497d8ad3b59a527fd7` |
| `F-H1-r2/print-assumptions.exit` | `9a271f2a916b0b6ee6cecb2426f0b3206ef074578be55d9bc94f6f3fe3ab86aa` |
| `F-H1-r2/print-assumptions.out` | `391c278aaa957a6e31c281b91ddd258c825e9fe64f012b0b85ba9cb7178c21a7` |
| `F-H1-r2/roots.txt` | `fa6c832bf25f261c270b4168142f4914c4c756c8d69e170b0c0e49945b61fcf8` |
| `U-H1-r2/command.txt` | `efcc0e463ca7be9c439c2adbb09c2ef6d6b2aa14341d1e251dfec3e775774cfe` |
| `U-H1-r2/print-assumptions.exit` | `9a271f2a916b0b6ee6cecb2426f0b3206ef074578be55d9bc94f6f3fe3ab86aa` |
| `U-H1-r2/print-assumptions.out` | `45957ed68d3b64356096494b2011ac8daa6f5fe3256e425b6b6661de479a0fd5` |
| `U-H1-r2/roots.txt` | `9bca7913dcd3e856b44d726104f58d7fa53edb95f45906969903e52cd598ffcc` |

Read by BET-1402's `axioms.py`, F's output prints 9 roots and U's 3; U's has 5 assumption names that F's has not
(`Eqdep.Eq_rect_eq.eq_rect_eq`, `PCUICGuardCondition.guard_checking_correct`, `PCUICTyping.guard_checking`,
`ProofIrrelevance.proof_irrelevance`, `fake_abstract_guard_impl_properties`), and F's has 1 that U's has not
(`PrimInt63.leb`): the counts plan 5.8 names.

## `diffs/`: diffs that git made of commits built for these tests

Four commits on F (`66799c56d6f73adcaef876c1328b96e2180c5837`), built in a scratch clone (never in the workspace),
each changing one thing; each diff is `git diff F <commit>` of that clone, with no system or global git configuration:

```sh
D=$(mktemp -d "$TMPDIR/w5-diffs.XXXXXX"); export GIT_CONFIG_NOSYSTEM=1 GIT_CONFIG_GLOBAL=/dev/null
git clone -q --shared --no-checkout "$LEGION_WORKSPACE" "$D/clone" && cd "$D/clone"
git checkout -q -b w5-diffs 66799c56d6f73adcaef876c1328b96e2180c5837     # then the edits below, one commit a branch
git diff F F > f-against-f.diff; git diff F w5-diffs > add-directive.diff; git diff F w5-admitted > add-admitted.diff
git diff F w5-quoter > change-quoter.diff; git diff F w5-comment > directive-in-comment.diff
```

| Diff | Commit | The change | sha256 |
| --- | --- | --- | --- |
| `f-against-f.diff` | F | none (empty) | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `add-directive.diff` | `eeaa6281c184c480eb5fddc3bcde31fdbab4e144` | `Extract Inlined Constant ...cbn_memo_find => "Cbn_memo.find".` after line 53 of `safechecker-plugin/theories/Extraction.v`, and a new `test-suite/trans_memo_cbn_find.v` | `cc50c2a706cdc0eb91e4d0b6343d48031870dbae6430ca217295cadb740891bc` |
| `add-admitted.diff` | `a993165911f147bca78b5640ed72bd937f764666` | a lemma ending `Admitted.` after line 128 of `safechecker/theories/PCUICCallByNeedEta.v` | `d0a1c9992ad6d93aaa03204fe281976317f2199b07b724d3c2f8c887e83a4bad` |
| `change-quoter.diff` | `437243529b891cb6cd58775565b486895f08b8c1` | line 1743 of `template-rocq/src/quoter.ml` rewritten | `c738eff4f8de92c762bc25f1984713a62338a6cb26f61da881d0f549edd8d3f0` |
| `directive-in-comment.diff` | `edf696df952fba1eb256429a95ebd1896fb83695` | `(* Not active: Extract Constant ... *)` after line 53 of `Extraction.v` | `d30ffee87cd87c1febe6cf37dcb5036a001ca85e31b697a8f7fbd8b1466e806c` |

The commits are constructed for the tests (author `w5`, dated 2026-12-06T00:00:00Z) and exist only in that clone.
