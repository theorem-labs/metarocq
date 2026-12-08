# PROBE.md: P1 format-5 writer on `bet-2428/m2-shadow`

This diagnostic branch never merges. The approved protocol is BET-2428 plan.md v56, P1.
`safechecker-plugin/src/bet2428_probe.ml` writes these events; `probe_patch.py` installs its
hooks in the extracted checker. This is the proof checker's trusted type checker, not an
operating-system kernel.

The production short-machine budget is **2,000,000,000** steps. S1–S7 and the three original
GC capture modes retain their capture-only **1,000,000**-step budget. The full machine keeps
its original **4,000,000,000**-step budget. No production portfolio or proof is added.

A successful short machine still decides the conversion. A shadow oracle runs on the same
inputs only after that success meets the CPU threshold; its answer is discarded. A verdict
oracle runs after a short-machine failure, with the machine's actual answer/reason retained.
Only a **verdict-oracle cut** changes scheduling: the wrapper returns
`ConvNotEnoughFuel "bet2428-oracle-cpu-cut"`, forcing the existing actual full-machine fallback.
This applies even if an oracle catches its fuel error and returns success. Ordinary and nested
fuel errors still follow the original fallback and diagnostic paths. Observation off preserves
the original oracle and both original `default_fuel` arguments.

## Controls and startup validation

The module reads controls once, before any checker attempt or probe event, even with
observation off. All effective controls appear in the `probe` header.

| Environment variable | Unset | Other values |
| --- | --- | --- |
| `BET2428_PROBE` | off | Only exactly `1` enables observation/events |
| `BET2428_PROBE_ALL` | false | Only exactly `1`, with observation on, prints every conversion |
| `BET2428_ORACLE_CUT` | 1800 CPU seconds | Finite nonnegative decimal seconds; zero requires capture mode |
| `BET2428_CAPTURE` | false | Exactly `1` enables native capture controls; never set in a benchmark |
| `BET2428_CAPTURE_SHORT_STEPS` | extracted production budget | Capture only: nonnegative decimal machine integer |
| `BET2428_CAPTURE_SHADOW_THRESHOLD` | 1 CPU second | Capture only: finite nonnegative decimal CPU seconds |
| `BET2428_CAPTURE_SHADOW_CUT` | paired short machine's measured CPU seconds | Capture only: finite nonnegative decimal CPU seconds |

Explicit empty, negative (including a leading minus on zero), nonfinite, malformed or
out-of-range values fail at startup. Explicit capture controls without `BET2428_CAPTURE=1`
fail even when observation is off. Unset and explicitly empty are not equivalent. F7 covers
unset, empty, zero, 2.5, -1, `nan`, `infinity` and `oops`. The native Makefile clears inherited
controls before each command. Benchmarks must reject capture controls and capture-mode input;
no capture observation is performance evidence.

## Framing, clocks and faults

Each event is one flushed stderr line:

```
BET2428-PROBE {"ev":"probe","seq":0,"t":1765000000.123456,"observer_fault":false,...}
```

Every event has `ev` (string), `seq` (integer starting at zero), `t` (Unix wall-clock seconds),
and `observer_fault` (boolean). `seq` increases for each attempted line. A gap means output
was lost. Noncritical event-output faults set the sticky `observer_fault`; critical runtime
exceptions propagate. A reader must refuse diagnostic evidence with a fault or inconsistent
identity, not turn missing work into zero. A counter, timer or measurement failure propagates;
it cannot supply a checker acceptance. Original checker exceptions keep their backtraces.
Exception cleanup releases retained terms and closes the counting scope without measuring or
writing another event that could replace the original exception.

Machine-result and final-conversion hooks use the propagating measurement boundary, not
best-effort event output. Conversion initialization is inside the generated exception handler.
Final-hook failures also clear the conversion without replacing their exception or backtrace.
The key helper hashes the four exact inputs only at the two oracle call sites, after the
machine closes and before the oracle starts. `conv_begin t u` retains no key-input closure.
`run_oracle ~key` receives the computed integer. A verdict transition starts its clock once.

Wall time is `Unix.gettimeofday ()`; CPU is `Sys.time ()` (process user plus system seconds).
Seconds have six decimal places; words and counts are integers. Strings escape quotes,
backslashes and bytes below 0x20; other bytes are emitted as held by the checker. Event order
is significant, field order is not. A word is 8 bytes on H1. `Gc.quick_stat` major words include
promoted words; neither major words nor heap size is live occupancy. Sampling and probe output
have a cost. These are actual attempt deltas, not estimated allocations or production timings.

## `probe`: header

| Field | Type | Meaning |
| --- | --- | --- |
| `format` | int | `5` |
| `pid`, `ocaml` | int, string | Process ID and OCaml runtime version |
| `capture`, `all` | bool | Effective capture mode and unfiltered conversion output |
| `short_steps` | int or null | The capture override, or null: the short machine then runs the extracted production `cbn_short_steps`, which each machine attempt's `budget` records as evaluated |
| `oracle_cut_s` | number | Effective verdict-oracle CPU limit, default 1800 |
| `shadow_threshold_s` | number | Minimum short-machine CPU for a shadow, default 1 |
| `shadow_cut_s` | number or null | Capture override, or null for the paired machine's actual CPU time |
| `timer_interval` | int | 4096 fuel requests across both dimensions |
| `idx_base` | int | 0 |
| `key_meaningful`, `key_total` | int | 1000 and 100000, the two `Hashtbl.hash_param` bounds |

## Attempt measurements and counting fuel

Normal stages remain `syntactic`, `short-machine`, `oracle`, `full-machine`, in that order.
A shadow is a separate `shadow-oracle` object, never a deciding stage or an extra machine run.
Each completed attempt object has exactly these fields:

| Field | Type | Meaning |
| --- | --- | --- |
| `stage` | string | Normal stage, `shadow-oracle`, or F5's `capture-oracle` |
| `budget` | int or null | Actual starting machine budget; null for other stages |
| `answer` | string | Syntactic: `equal`/`different`; machine: `CbnYes`/`CbnNoRule`/`CbnFail`; oracle: `accepted`/`error`/`fuel`/`cut` |
| `why` | string or null | Actual machine failure constructor; original nested oracle fuel site; `cpu-limit` on a cut; otherwise null |
| `seconds` | number | This attempt's nonnegative wall seconds |
| `cpu_s`, `minor_words`, `major_words` | number, int, int, or null | This machine or oracle attempt's CPU seconds and `Gc.quick_stat` deltas; null for the syntactic attempt, which every conversion makes and which keeps one wall-clock read at each edge |
| `steps` | int or null | Actual known machine steps; null otherwise |
| `limit_s` | number or null | Oracle CPU limit; null for non-oracles |
| `conversion_depth`, `reduction_depth` | int or null | Maximum supplied fuel depth, root numbered one; null for non-oracles |
| `conversion_units`, `reduction_units` | int or null | Fuel requests while the attempt is open, including a request that trips the timer; null for non-oracles |
| `timer_checks` | int or null | Entry plus each multiple of 4096 combined requests; null for non-oracles |
| `cut` | bool | Sticky oracle cut, false for non-oracles |

A machine attempt closes when its actual machine entry returns, before observer aggregates or
a shadow run. Success steps are starting budget minus remaining steps. `CbnWSteps` supplies
its actual starting budget as steps; other failures have unknown steps. Oracle attempts close
when the oracle returns (or at the entry cut). Final refusal-diagnostic construction is not
charged to the preceding solver. Clock/GC samples are per attempt, not declaration-wide aliases.

The two exact default-fuel sites are:

- `pCUICSafeConversionEta.isconv_full`: `isconv_full_fuel cf x_type x default_fuel`.
- `pCUICSafeReduceEta.reduce_stack_full`:
  `reduce_stack_fuel cf flags x_type x _UU0393_ default_fuel`.

Each rewritten extracted module owns its typed `bet2428_counting_fuel : unit -> PCUICFuelEta.fuel`
factory, also exported in its extracted `.mli` for native F5. The runtime observer precedes
`PCUICFuelEta` in the mlpack and does not import it. The factories call
`Bet2428_probe.fuel_request conversion depth`; `true` selects conversion, `false` reduction.
The observer uses int refs. The initial supplied `FuelS` consumes depth one. Recursive and
sibling requests preserve the extracted depth semantics: two sibling calls can both consume
depth two; this is not a global decrementing work budget. Each new reducer invocation starts
at root one, and the attempt keeps its maximum across nested invocations.

An oracle scope resets counters, checks CPU at entry, then checks after each 4096 combined
fuel requests. A zero limit cuts at entry without calling the oracle or requesting any fuel.
At a later cut the triggering request returns `FuelO`, so it counts as a request but not as
supplied depth. All later requests return `FuelO` without increasing counters until the scope
closes. After return, the wrapper reports `cut` regardless of the returned oracle answer.
Outside an oracle scope counting records nothing and never cuts, including after exceptions
or a previous cut. With observation off, the two sites pass `default_fuel` unchanged.
`check_codomain_ind`'s fuel is not changed. No counters, clocks or event records are allocated
per machine tick: that hook remains one enabled test and one int-ref increment.

These checks do not bound work between fuel requests or time to return after a cut. In
particular, a fuel error can be caught inside conversion and lead to a different path.
A shadow can cost more than its paired machine. Shadow work changes GC/cache state; it is not
a production schedule measurement or an exclusion bound for other fuel settings.

## `convert`: completed conversion

Every conversion updates normal aggregates, whether printed or not. A line is printed for
any refusal, at least one wall second of normal solver work, any shadow, any verdict oracle,
or `BET2428_PROBE_ALL=1`.

| Field | Type | Meaning |
| --- | --- | --- |
| `decl`, `pos` | string/int or null | Open declaration and its position, or null outside one |
| `idx` | int | Index among ALL entries in that declaration, starting at zero; unprinted calls still count |
| `key` | int or null | `Hashtbl.hash_param 1000 100000 (le, Gamma, t, u)`, computed only when the conversion reaches a shadow or a verdict oracle: after the machine attempt closes and before the oracle attempt opens, so outside all attempt timing. Null for every other conversion |
| `stage` | string | Actual deciding normal stage |
| `result`, `fuel` | string, bool | `ok`/`refused`; fuel true only for a final fuel refusal |
| `s` | number | Sum of normal attempt wall seconds, excluding the shadow |
| `attempts` | list | Completed normal attempts in execution order |
| `shadow` | object or null | Separately measured shadow, or null when none ran |
| `syntactic_s`, `machine_s`, `oracle_s` | number or null | Normal wall totals; machine includes short plus full; null if the relevant solver did not run |
| `lhs_head`, `rhs_head` | object or null | Original heads on refusal, null on success |
| `lhs_whnf_head`, `rhs_whnf_head` | object or null | Diagnostic weak heads on ordinary refusal, otherwise null |

The key covers the conversion problem, context and both terms, not just the terms. It visits
a bounded number of nodes; collisions and omitted tails remain possible. Equal-key repeat
counts are **upper bounds on actual repeats**, not proved equality, reusable verdicts or
savings. Keep `decl`, `pos`, `idx` and paired attempt identity; do not join on key alone.
Outside-declaration indices are local to the outside accumulator, reset at its phase-end flush.

A head strips all left `tApp` constructors and has `kind` equal to its PCUIC constructor.
`tConst` adds `name`; `tInd` adds `name`, `index`; `tConstruct` adds `name`, `index`, `ctor`.
Other kinds are `tRel`, `tVar`, `tEvar`, `tSort`, `tProd`, `tLambda`, `tLetIn`, `tCase`,
`tProj`, `tFix`, `tCoFix`, `tPrim`.

## Existing phase and declaration events

The format-5 writer retains the normal phase/declaration fields:

- `phase` start: `phase`, `edge:"start"`, `cpu`. End: `phase`, `edge:"end"`, `cpu`,
  `wall_s`, `cpu_s`, `exn` (null or original exception text), `outside`.
  `quoting` and `glue-checking` come from `g_metarocq_safechecker.mlg`; `translation` and
  `checking` come from extracted `infer_and_print_template_program`.
- `decl-start`: `name`, `pos` (number of older declarations), `cpu`. The checker visits oldest
  declarations first, before `check_fresh`, abstract-environment extension, `check_wf_decl`
  and `check_prim_op_decl`.
- `decl-end`: `name`, `pos`, `result` (`ok`/`error`), `failed_at` (null on success or the
  failing step), `wall_s`, `cpu_s`, `fresh_s`, `minor_words`, `major_words`,
  `minor_collections`, `major_collections`, `heap_words`, `top_heap_words`,
  `vm_rss_kb`, `vm_hwm_kb`, `vm_stk_kb`, `proc_error`, `stuck`, `conv`.
  `fresh_s` is null until fresh checking returns. The three memory-kB fields come from
  `/proc/self/status`; unreadable/missing fields are null with `proc_error` explaining why.
  Exceptions and cap kills leave a start without an end, not a synthetic failed declaration.
- `outside` is `{stuck, conv}`, flushed at phase end. Every completed conversion belongs to
  one declaration or one outside flush. A shadow is excluded from normal attempt, machine,
  deciding-stage and stuck-head aggregates; its measurements remain on its conversion.
- `stuck` is a descending-count list of `{name, by, n}`, with name/by tie breaks. Places are
  `machine`, `reducer-axiom`, `reducer-prim-partial`, `reducer-prim-no-denotation`,
  `reducer-prim-not-literal`. Only actual delta-enabled stuck heads count.
- `conv` has `n`, `decided` (each normal stage: `{n,s}`), `refused`, `refused_fuel`,
  `stage_s` (normal stage wall totals), `machine`, `longest` (null or `{s,stage}`).
  Deciding `s` includes preceding normal attempts, never the shadow.
  `machine` has `runs`, `answers`, `why`, `steps_sum`, `steps_max` (null if all unknown),
  `steps_unknown`. Both actual passes count as soon as each returns, even before conversion end.

## `gc`: open work, including a shadow

A GC alarm is installed while phases are open. At a major-cycle end, at most once per 30 wall
seconds, it emits `phase`, `decl`, `pos`, `decl_s`, `decl_conv`, `decl_steps`, `decl_stuck`,
`idx`, `key` (null until computed), `conv_stage`, `conv_s`, `conv_stage_s`, `conv_steps`, `attempts`,
`active_attempt`, `shadow`, `conv_lhs_head`, `conv_rhs_head`, process-wide GC counters and the
same `/proc` fields as `decl-end`.

`attempts` contains only completed normal attempts. `active_attempt` has the attempt schema
above, but `answer`/`why` null, current elapsed measurements, live machine steps when known,
and live oracle counters. It is null between normal attempts, including during a shadow:
the already answered short machine is in `attempts`, while `shadow.answer`/`shadow.why` are
null and its measurements/counters are live. `conv_stage` then remains `short-machine`.
`conv_s` excludes shadow time; `conv_stage_s` is zero for that closed machine. Shadow time is
only in `shadow`. `decl_steps` and `conv_steps` add completed and live machine steps once,
not once more for the shadow. With no conversion, identity/stage/heads and both active objects
are null and `attempts` is empty. Declaration fields are null outside a declaration.

The alarm does not run observer work recursively while a line, slot update or timer check is
in progress. Open terms are retained only until conversion end/abort. A capped run can have
no final conversion or declaration event: preserve the last live snapshot and unknown work.
Do not infer a zero-cost shadow or an unobserved success from a missing end.

## Native captures and exact retained artifacts

Only H1 build Jobs run compilers, native captures or process-control tests. After installation:

```sh
BET2428_PROBE=1 BET2428_PROBE_ALL=1 make -C bench/schedule_probe capture CAPTURE_DIR=/scratch/out/schedule-probe
BET2428_PROBE=1 BET2428_PROBE_ALL=1 make -C bench/schedule_probe capture-gc GC_CAPTURE_DIR=/scratch/out/schedule-probe-gc
```

`capture` first runs a tiny real `MetaRocq SafeCheck`, without PROBE_ALL. It then calls the
actual packed extracted `convert` on the existing typed schedule inputs, at both Conv and
Cumul. No scheduler or successful trace is copied into the harness.

| Row | Native case/control | Required observation |
| --- | --- | --- |
| F1 | `F1`, shared-definition machine-success pair, real oracle, threshold 0 | Actual short-machine acceptance; real shadow `accepted`; evaluated machine budget 2000000000 |
| F2 | `F2`, same pair, existing error-only oracle, threshold 0 | Same machine verdict; shadow ordinary `error` |
| F3 | `F3`, same pair, threshold 0 and shadow limit 0 | Shadow entry `cut`, zero depths/requests; machine still accepts |
| F4 | `F4`, `schedule_prod_t/u`, short budget 0 and verdict limit 0 | Actual short exhaustion, entry cut, then actual full-machine acceptance |
| F5 | `F5`, finite consumers of the two exported extracted factories | Depth/request 7/8/9 (K=8), 4095/4096/4097; timer counts 1/2/2 at the latter boundaries; a zero-limit entry cut that requests no fuel; siblings, nested reducer scopes, exception/critical-exception cleanup and sticky caught-cut dominance |
| F6 | F1–F4 repeated with both probe variables unset, same capture controls | Identical checker stdout/exit and empty diagnostic stderr |
| F7 | `F7`, unset/empty/zero/2.5/-1/nan/infinity/oops limit | Valid controls run; invalid controls fail with no checker stdout or probe event |

F5's `fuel` event is capture only: `sample` names the finite consumer, `oracle` is a measured
`capture-oracle` object. `caught-cut` uses a 0.1-CPU-second limit, consumes 4095 requests,
burns at least 0.2 real CPU seconds and requests again. Its thunk returns success after seeing
FuelO twice, but the scope reports `cut`, 4096 requests and supplied depth 4095. No clock,
fuel counter or event is fabricated. After closing, inactive factories are consumed again.

S1–S7 retain the original inputs and 1e6 capture short budget, with their off twins. They
are not evidence of exhaustion at the new production budget. `identity-Conv/Cumul` contains
six actual conversions in one declaration, with ALL disabled: unprinted syntactic calls,
repeated machine inputs and changed contexts/terms. Stdout records independently evaluated
`idx key` pairs on all four actual inputs; printed conversion identities must match them.

`capture-gc` includes `gc-short`, `gc-oracle`, `gc-full` (short budget 1e6), and `gc-shadow`
(production short budget, shadow threshold zero). They reuse S3/S4's typed product inputs and
add only real idle waits and runtime GC collections. The GC-only error oracle never returns
success. Each mode runs to completion (120 s ceiling, exit 0) and under a cap (exit 124):
31.6, 36, 33 and 36 wall seconds respectively. `gc-shadow` collects while the shadow is open
at about phase second 31, then holds until phase second 41 (`gc_due=31`, `gc_hold=10`).
Its completed short machine must remain separately measured.
These waits perturb timing; none is a benchmark. Exit 124 alone is not evidence of the open
stage: inspect its actual `gc` snapshot and absence of final conversion/declaration/phase-end
records. Historical requests 25/26 proved the old three-mode paths for the format-3 writer,
not this new writer or its shadow path; H1 must verify the new captures.

Retain, unchanged, from the **same build and selected immutable attempt**:

- `schedule-probe/`: `tiny.v`, `tiny.{stdout,stderr,exit}`; each S row and F1–F5 at both
  problems as `<row>-<Conv|Cumul>.{stdout,stderr,exit}`; S and F1–F4 off twins as
  `<row>-<Conv|Cumul>.off.{stdout,stderr,exit}`; `F7-<setting>-<problem>.*` for all eight
  settings; `identity-<problem>.*`; `commands.txt`, `source-sha256.txt`, `raw-sha256.txt`.
  Also retain `sampling-{ok,fail}-<problem>.{stdout,stderr,exit}`: negative sampling captures.
- `schedule-probe-gc/`: `<mode>-<problem>.{end,cap}.{stdout,stderr,exit}` for all four modes;
  `commands.txt`, `source-sha256.txt`, `raw-sha256.txt`.
- Build provenance: exact commit/tree/image, resolved `complete.json`/attempt identity,
  build logs/results, capture command output/exit and source/extraction archives. Source
  hashes cover the harness, Makefile, patcher, production budget source, runtime pair,
  machine and type-checker modules, both fuel-site module/interface pairs and fuel module.
  Raw hashes cover all retained raw output, exit, command and source-hash files.

`commands.txt` records exactly the command values executed, including env clears/overrides.
A failed tiny capture stops before the rows but retains its raw files, exits and hashes. A
failed row keeps all rows that ran and fails the target. Missing captures fail tests, never
skip. No successful captures are stored in source or manufactured for tests.

`sampling-ok` and `sampling-fail` run real extracted conversions with one-shot noncritical
sample failures at initialization, machine completion and syntactic finalization.
The native `capture_fail_sample` API requires both capture mode and observation.
Each injected exception must escape unchanged with a backtrace. The next actual conversion
must accept, proving cleanup. `sampling-fail` uses short budget zero to exercise `machine_fail`,
while `sampling-ok` exercises `machine_ok`. Both run at Conv and Cumul.
These files intentionally contain sticky `observer_fault:true` events after the failures.
They are negative evidence, never successful reader fixtures or benchmark input.
`test_format5_native_sampling_failure_propagates_and_cleans` reads their actual retained output.

## Patch checks, baseline and reader ownership

The patcher validates all anchors, required constructor lists and top-level functions before
writing. Missing, doubled, wrong-function or partial patches refuse without partial writes.
It stages all changed files before replacement, restores originals on an installation I/O
failure, and reports rollback failures rather than claiming success. A second invocation is
idempotent. `apply(src, rewrites=REWRITES)` remains supported, with optional keyword-only `snapshot_clean`.
Structural OCaml bracket tests are lexical checks, not parser/type/link checks; successful
behavior comes from real native captures, not copied-source or hook-count assertions.

## Clean extraction comparison

Historical first-trial build: `925fb26e8372e84045fdc78f6b4c0547503b3595`.
Its retained **post-patch** `extracted-src.tar.gz` has SHA-256
`33ac84565ebfe116ba86bde4e98601604fcf094a457830db5d839986aa5e48d1`.
The selected attempt is `253d5274576d4f4a84f5edb7f64a357f`, under its `-schedule-capture` prefix.
Its historical `safechecker-plugin/probe_patch.py` is Git blob
`6e6a6ef37052bf56a5ac4054dc3474288c0a44ce`, with SHA-256
`a95df9171499d3d97ab3ea1e7593c513de6f0afd6f5b7eca17dc4d6edb127eed`.
The existing stored archive and completion record never change.

`bench/extraction_compare.py recover` verifies both complete hashes before using the inputs.
It streams only these selected stems, each with `.ml` and `.mli`:

```text
pCUICCallByNeedEta
pCUICSafeCheckerEta
pCUICSafeReduceEta
pCUICTypeCheckerEta
safeTemplateCheckerEta
pCUICSafeConversionEta
pCUICFuelEta
```

Recovery reverses the historical table in reverse order, not the current format-5 table.
Each reversal requires one expected patched region in the correct function.
Recovery reapplies the same historical table and requires the original bytes for every selected file.
It also requires the five original `.ml` pins owned by `extraction_compare.py::CANDIDATE_SHA256`.
The output contains fourteen files, `inventory.json` and `recovery.json`.
The report records original/recovered hashes, historical pins, candidate pins and the round-trip result.
An existing output directory is preserved, never overwritten.
A refusal creates only a refusal report in a fresh output directory, with no accepted modules.

P1's build exports `BET2428_CLEAN_SNAPSHOT` before compilation.
After renaming modules and removing template duplicates, `clean_extraction.sh` passes
`--snapshot-clean "$BET2428_CLEAN_SNAPSHOT"` to the patcher, including its up-to-date path.
The patcher validates all rewrites and the complete snapshot state before any module or snapshot changes.
The snapshot contains exactly the fourteen selected files and `inventory.json`.
An already-patched invocation must match the saved clean snapshot after applying the current hooks.
It preserves that first snapshot's bytes and mtimes.
An absent, partial or conflicting snapshot with patched modules refuses.
The patcher never reconstructs clean evidence from patched source.
Clean/partly-patched mixtures also refuse without writes.
Staging or replacement failures restore installed modules where possible and report rollback failures.

`compare` requires complete, matching inventories and valid baseline recovery provenance.
It parses `cbn_short_steps` as an extracted binary `coq_N` literal using
`Npos`, `Coq_xO`, `Coq_xI` and `Coq_xH`. It never evaluates source code.
The sole permitted difference is that literal's 1,000,000-to-2,000,000,000 change.
Every byte outside that literal and every other module/interface must match.
Absent or malformed definitions, wrong budgets, missing modules and other drift refuse.
Both success and refusal reports contain the full archive/table pins.
Refusal exits nonzero and does not report equality.

```sh
python3 bench/extraction_compare.py recover --archive "$BASE_ARCHIVE" --patch-table "$BASE_PATCH" --out "$BASE_CLEAN"
python3 bench/extraction_compare.py compare --baseline "$BASE_CLEAN" --candidate "$P1_CLEAN" --out "$COMPARE_REPORT"
```

For the build Job, `BASE_ARCHIVE` and `BASE_PATCH` are resolved remote input URIs.
The renderer supplies their full hashes and distinct local basenames through `*_SHA256` and `*_NAME`.
The shell downloads them below `/scratch/in/` before invoking these commands with local paths.
The historical table is separate from `PATCH`, the optional Git diff.
`bench/README.md`, “Pinned P1 inputs”, records every staged name and the selected archive URI.

`--schedule-capture` compiles all eight required targets and records each result.
After installation, it compares clean states, generates `Makefile.rocq`, and runs only
`eta_fuel.vo` and `eta_f1.vo`. It then runs `capture`, followed by `capture-gc`.
The build checks `uv` before compilation. It fetches the store pinned by the final fixture lock
with `gcs.py`, then uses `private_fixtures.py fetch --tarball` on the local pinned archive.
After both captures, it unconditionally runs the four approved Python nodes before publication.
Missing tests or fixtures fail. `p1-checks/python-checks.{log,exit}` retains the full result.
All of these commands run on H1, never in the issue pod.
Success publishes clean/post-patch archives, clean inventory, baseline recovery evidence,
comparison reports, target/check receipts and both raw capture directories in one immutable attempt.
The publisher uploads these before `build.json` and `complete.json`.
Ordinary and publication failures retain every available evidence file under `failed/<pod>/`.
An upload failure still fails the pod. No artifact-finalizer guarantee applies after TERM or abrupt pod loss.
See the README failure table for exact exits and retained states.

### Focused checks

The parent may run these small named files in one capped pytest process, without native captures:

```sh
BET2428_GT_E68F=/legion/scratch/tmp/bet2428-impl/src/gt-e68f \
BET2428_EXTRACTED_SRC=/legion/scratch/tmp/bet2428-impl/f-extraction/src \
BET2428_CANDIDATE_EXTRACTED_SRC=/legion/scratch/tmp/bet2428-cand45880.MXfn3b/safechecker-plugin/src \
prlimit --as=2147483648 uv run --with pytest --no-project pytest -p no:cacheprovider \
  bench/test_probe_patch.py bench/build/test_render_build.py bench/test_publication.py \
  -k 'not format5_native' -q
```

The named recovery/comparison tests invoke the actual helper CLI.
They fail rather than skip when a retained input is missing.
Recovery reads the compressed historical archive, so it runs only on H1.
Use the local staged archive/table, the recovered baseline and the same build's raw outputs:

```sh
export BET2428_BASE_ARCHIVE="/scratch/in/$BASE_ARCHIVE_NAME"
export BET2428_BASE_PATCH="/scratch/in/$BASE_PATCH_NAME"
export BET2428_BASE_CLEAN=/scratch/out/baseline-clean
export BET2428_CANDIDATE_EXTRACTED_SRC="$BET2428_BASE_CLEAN"
export BET2428_FORMAT5_CAPTURE=/scratch/out/schedule-probe
export BET2428_FORMAT5_GC_CAPTURE=/scratch/out/schedule-probe-gc
uv run --with pytest --no-project pytest -p no:cacheprovider \
  bench/test_probe_read.py::test_format5_capture_rows \
  bench/test_m2_shadow.py::test_decision_rows \
  bench/test_extraction_compare.py::test_recovery_round_trip \
  bench/test_extraction_compare.py::test_clean_comparison_rows
```

The reader/selector slice must be present before submission. The build never skips its required nodes.
Run the existing patch/native checks below with F's retained clean extraction available as well.
Source-level checks do not establish native interface, type or link correctness.


In that checked-out H1 environment, after retaining/downloading the exact build's captures:

```sh
BET2428_EXTRACTED_SRC="$F_CLEAN_SRC" \
BET2428_CANDIDATE_EXTRACTED_SRC="$RECOVERED_925_CLEAN_SRC" \
BET2428_FORMAT5_CAPTURE=/scratch/out/schedule-probe \
BET2428_FORMAT5_GC_CAPTURE=/scratch/out/schedule-probe-gc \
uv run --with pytest --no-project pytest -p no:cacheprovider bench/test_probe_patch.py
```

The reader/selector and clean-comparison/publication slices are separate from P1A:

| Surface | Owner/consumer |
| --- | --- |
| Runtime wire writer and extracted hook API | `bet2428_probe.ml/.mli`, `probe_patch.py` |
| Actual native conversion and F5 factory callers | `bench/schedule_probe/schedule_probe.ml` |
| Phase callers | `g_metarocq_safechecker.mlg`, extracted `safeTemplateCheckerEta` |
| Patch CLI caller | `clean_extraction.sh`, including `BET2428_CLEAN_SNAPSHOT` after cleanup |
| Format-5 validation/normalization | P1B: `bench/probe_read.py`, `test_probe_read.py::test_format5_capture_rows` |
| Candidate selection (capture mode refused) | P1B: `bench/m2_shadow.py`, `test_m2_shadow.py::test_decision_rows` |
| Clean recovery/snapshot/comparison and immutable publication | `extraction_compare.py`, `probe_patch.py`, `build/build.sh`, and their focused tests |

Stored formats 2, 3 and 4 retain their bytes and decoding. Historical format-2 semantics are
in [8bb102f3's protocol](https://github.com/theorem-labs/metarocq/blob/8bb102f33bdd89d3b0aebd301e3f484cac7c705d/bench/PROBE.md);
format-3 semantics and its frozen native captures are in
[925fb26e's protocol](https://github.com/theorem-labs/metarocq/blob/925fb26e8372e84045fdc78f6b4c0547503b3595/bench/PROBE.md).
Format 4 is the separate pre-force census. A format-5 writer is not evidence that any current
reader accepts it: the later reader slice must add that support without reinterpreting history.
