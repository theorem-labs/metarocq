# PROBE.md: format-3 writer on `bet-2428/probe` (plan.md v25, G1)

The probe branch never merges into shipping source. `safechecker-plugin/src/bet2428_probe.ml` writes the lines
specified here. Format-3 captures must exist before `bench/probe_read.py` changes. The existing format-2 BASE
tarball and raw fixtures are frozen; A/B measurements use that tarball, not a newly instrumented baseline.

The hooks print and return their argument: they change no value, so the probe build's verdicts and output, without
the probe lines, are the base's. `safechecker-plugin/probe_patch.py` writes them into the extracted OCaml (section
"Where the hooks are"), and the glue `g_metarocq_safechecker.mlg` calls the probe around the quotation.

## When the probe prints

Only when the variable `BET2428_PROBE` is exactly `1` in the environment of the Rocq process when the plugin is
loaded (`Bet2428_probe.on`, read once). Unset, empty or any other value: the probe prints nothing, and each hook
costs a boolean test. `BET2428_PROBE_ALL=1`, with the probe on, removes the conversion-output filter: every
conversion prints a `convert` line. The plugin reads this variable in any process that loads it; nothing in the
plugin limits it to the harness. Only the commands that run the capture targets of `bench/schedule_probe/`,
`capture` and `capture-gc` (below), set it. Ordinary probes leave it unset and keep the >=1 s/refusal filter.
Neither variable selects a solver.

## The form of a line

```
BET2428-PROBE {"ev":"decl-start","seq":7,"t":1765000000.123456,...}
```

- The line starts with `BET2428-PROBE` and one space, then one JSON object on the rest of the line, then `\n`.
- Each line goes to standard error in one `output_string` and is flushed at once, so the lines written before a cap
  kill are in the run's output file.
- Text is UTF-8 as the checker holds it. In strings, `"` and `\` are escaped, bytes below 0x20 are written
  `\u00XX`, and other bytes are written as they are. Keys are in the order below. A reader must not depend on the
  order.
- Seconds are decimal numbers with 6 decimals. Word counts, kB and counts are integers. `null` appears only where a
  table below allows it.
- Lines of the probe and lines of Rocq can follow each other in any order on standard error. No probe line is cut
  by another line: each one is written in a single call.

### Fields of every line

| Field | Type | Unit | Source |
| --- | --- | --- | --- |
| `ev` | string | | the event: `probe`, `phase`, `decl-start`, `decl-end`, `convert`, `gc` |
| `seq` | int | | 0 on the process's first line, then 1 more on each line attempted. A gap means a line failed to be made or written. Probe errors stay inside the observer; critical runtime/control exceptions propagate with their backtrace. |
| `t` | number | s since the Unix epoch | `Unix.gettimeofday ()` when the line is made: the clock of `Tm_util.time`, which prints the `Set MetaRocq Timing.` lines |

Two clocks are used in the tables below:

- **wall**: `Unix.gettimeofday ()`.
- **CPU**: `Sys.time ()`, the process's user plus system CPU seconds (`getrusage`).

The [frozen format-2 specification](https://github.com/theorem-labs/metarocq/blob/8bb102f33bdd89d3b0aebd301e3f484cac7c705d/bench/PROBE.md)
defines the historical single-machine conversion and GC fields, including `machine_answer`, `machine_why`,
`steps` and the old null meanings. The tables below define format 3; they do not replace those historical meanings.

## The events

### `probe`: once, when the plugin is loaded

| Field | Type | Unit | Source |
| --- | --- | --- | --- |
| `format` | int | | `3`. Historical format 2 has the old single-machine fields and no attempt budget. Its bytes and meanings are unchanged; readers must not invent budgets for it. |
| `pid` | int | | `Unix.getpid ()` |
| `ocaml` | string | | `Sys.ocaml_version` |

### `phase`: the start and the end of each phase

| `phase` | Who prints it | What it covers |
| --- | --- | --- |
| `quoting` | the glue, `safecheck_program` | `quote_safecheck_program`, the quotation of the term and its environment (`Set MetaRocq Timing.`'s `Quoting`) |
| `glue-checking` | the glue, `safecheck_program` | the call of `Extraction.infer_and_print_template_program_with_guard`: translation, check and the printing of the result (`Set MetaRocq Timing.`'s `Checking`) |
| `translation` | the extracted `SafeTemplateCheckerEta.infer_and_print_template_program` | `trans_program p`, the Template to PCUIC translation |
| `checking` | the same function | `infer_translated_program p'`, the check of the environment and the term |

`translation` and `checking` run inside `glue-checking`. The glue's two phases cover only `MetaRocq SafeCheck` and the
test commands that call `safecheck_program`; the two phases of the extracted code cover every call of
`infer_and_print_template_program`.

A start line:

| Field | Type | Unit | Source |
| --- | --- | --- | --- |
| `phase` | string | | the phase, from the table above |
| `edge` | string | | `start` |
| `cpu` | number | s | CPU clock at the start |

An end line:

| Field | Type | Unit | Source |
| --- | --- | --- | --- |
| `phase` | string | | as in the start line |
| `edge` | string | | `end` |
| `cpu` | number | s | CPU clock at the end |
| `wall_s` | number | s | wall at the end minus wall at the start |
| `cpu_s` | number | s | CPU at the end minus CPU at the start |
| `exn` | string or null | | `null` when the phase returned. When it raised: `Printexc.to_string` of the exception, which the probe raises again with its backtrace. |
| `outside` | object | | the stuck heads and conversions met while no declaration was open, since the previous `phase` end line: `{"stuck": [...], "conv": {...}}`, in the form of `decl-end` |

`outside` closes the count. Every stuck head and every conversion is counted in exactly one `decl-end` or one `phase`
end line. The conversions of the top-level term, which is checked after the last declaration, are counted in the
`outside` of the `checking` end line.

### `decl-start`: before `check_fresh` of each declaration that `check_wf_decls` checks

`PCUICSafeCheckerEta.check_wf_decls` (`PCUICSafeCheckerEta.v:2929-2946`) checks the declarations of the environment
from the oldest to the newest. For `d :: decls` it checks `decls` first, then `d`: `check_fresh`,
`make_abstract_env_ext`, `check_wf_decl`, `check_prim_op_decl`.

| Field | Type | Unit | Source |
| --- | --- | --- | --- |
| `name` | string | | `Caml_bytestring.caml_string_of_bytestring (Kernames.string_of_kername d.1)` |
| `pos` | int | | `List.length decls`: the number of older declarations (0 = oldest) |
| `cpu` | number | s | CPU clock at the start; `t` is the wall clock at the start |

### `decl-end`: when that declaration's check ends

The line is printed when the bind chain of `check_fresh`, `make_abstract_env_ext`, `check_wf_decl` and
`check_prim_op_decl` for `d` returns. When it returns an error (`EnvError`), the line says which step gave it. An
exception (`Stack_overflow`, `Out_of_memory`), or the end of the process at a cap, prints no `decl-end`: the
declaration has a start line and no end line.

| Field | Type | Unit | Source |
| --- | --- | --- | --- |
| `name`, `pos` | | | as in `decl-start` |
| `result` | string | | `ok`: `check_prim_op_decl` passed. `error`: one step returned `EnvError`. |
| `failed_at` | string or null | | `null` when `ok`. Otherwise the step that returned the error: `check_fresh`, `make_abstract_env_ext`, `check_wf_decl` or `check_prim_op_decl` |
| `wall_s` | number | s | wall at the end minus wall at `decl-start` |
| `cpu_s` | number | s | CPU at the end minus CPU at `decl-start` |
| `fresh_s` | number or null | s | wall when `check_fresh d.1 decls` returned, minus wall at `decl-start`. `null` only if `check_fresh` had not returned when the check ended, which the hooks' places exclude. |
| `minor_words` | int | words (8 bytes) | change over the declaration of `Gc.quick_stat`'s `minor_words` |
| `major_words` | int | words | change of `major_words` (promoted words included) |
| `minor_collections` | int | | change of `minor_collections` |
| `major_collections` | int | | change of `major_collections` (completed major cycles) |
| `heap_words` | int | words | `heap_words` at the end (the major heap's size) |
| `top_heap_words` | int | words | `top_heap_words` at the end (the major heap's largest size so far) |
| `vm_rss_kb` | int or null | kB (1024 bytes) | `VmRSS` of `/proc/self/status` at the end |
| `vm_hwm_kb` | int or null | kB | `VmHWM` (peak resident set so far) |
| `vm_stk_kb` | int or null | kB | `VmStk` (the size of the main stack) |
| `proc_error` | string or null | | `null` when `/proc/self/status` was read and has all three fields. Otherwise why it was not, and then the three fields above are `null`. |
| `stuck` | list | | the body-less constants met as stuck heads while checking it (below) |
| `conv` | object | | the conversions made while checking it (below) |

#### `stuck`: body-less constants met as stuck heads

One entry `{"name": <kername>, "by": <where>, "n": <count>}` for each pair of a constant and a place with a count
above 0. Entries are sorted by `n`, largest first, then by `name` and `by`. A constant that is met in two places has
two entries.

| `by` | Counted when |
| --- | --- |
| `machine` | `PCUICCallByNeedEta.cbn_delta kn u s` answers `CbnCOk (None, _)`: the constant has no body, found in the call's memo (`CbnDAxiom`) or by `abstract_env_lookup` (`cst_body = None`) |
| `reducer-axiom` | `PCUICSafeReduceEta._reduce_stack` stops (`give (tConst c u) π`; in the extraction `Some ((Coq_tConst (c, u)), π)`) at a constant with `cst_body = None` for which `abstract_prim_op_of` is `None` |
| `reducer-prim-partial` | the same, for a registered operation with fewer arguments on the stack than its arity |
| `reducer-prim-no-denotation` | the same, for an operation saturated on literals whose `prim_op_denote` is `None` |
| `reducer-prim-not-literal` | the same, for an operation one of whose arguments reduced to a term that is not a literal |

`n` counts the calls. A constant met in each of a million machine steps has `n` = 1,000,000. The `reducer-*` entries
count the stops of every reduction that unfolds constants (`RedFlags.delta`): type inference, `hnf` and the
conversion oracle reach `_reduce_stack` through `reduce_stack`. The oracle compares two constants with no body in
`unfold_constants`, which calls `unfold_prims`; `unfold_one_prim` there reduces each side with `RedFlags.default`, so
a stuck head that the oracle meets is counted under `reducer-*`. A reduction without delta (`RedFlags.nodelta`, which
the oracle runs before it unfolds constants itself) stops at every constant; such a stop is not counted.

#### `conv`: conversions

`PCUICTypeCheckerEta.convert` runs syntactic comparison, the short machine (1,000,000 ticks), the existing
oracle, and the unchanged full machine (4e9 ticks) on **any** oracle error. Only positive solver answers accept.
The full pass may rescue an ordinary or nested fuel error. Otherwise the original oracle diagnostic is preserved.

The declaration and `outside` aggregates keep `n`, `decided`, `refused`, `refused_fuel`, `stage_s`, `machine` and
`longest`. `decided` and `stage_s` now have four keys: `syntactic`, `short-machine`, `oracle`, `full-machine`.
Each deciding-stage entry has `n` and `s`; `s` includes every attempt, including a preceding failed oracle.
`longest` is null when no conversion returned, otherwise `{"s": seconds, "stage": deciding-stage}`.

`machine` still contains `runs`, `answers` (`CbnYes`, `CbnNoRule`, `CbnFail`), `why` (positive counts by failure
constructor), `steps_sum`, `steps_max` (null when unknown for every run), and `steps_unknown`. Both passes count.
Each answer is counted when its machine entry returns, even if the conversion is still open.

### `convert`: >=1 s or refusal; every conversion with `BET2428_PROBE_ALL=1`

All conversions update the aggregates. A completed conversion line has:

| Field | Type | Source |
| --- | --- | --- |
| `decl`, `pos` | string/int or null | the open declaration, or null outside one |
| `stage` | string | deciding stage: syntactic, short-machine, oracle, full-machine |
| `result`, `fuel` | string, bool | `ok` or `refused`; true only for a final fuel refusal |
| `s` | number | sum of **all** attempt seconds |
| `attempts` | list | completed attempts in execution order, as below |
| `syntactic_s` | number | syntactic attempt seconds |
| `machine_s` | number or null | sum of short and full attempt seconds; null if neither ran |
| `oracle_s` | number or null | oracle seconds, including when the full pass later decides |
| `lhs_head`, `rhs_head` | object or null | original terms' heads on refusal, null on success |
| `lhs_whnf_head`, `rhs_whnf_head` | object or null | diagnostic weak-head forms for an ordinary refusal, null otherwise |

Each attempt has **exactly** these six fields:

| Field | Type | Meaning |
| --- | --- | --- |
| `stage` | string | syntactic, short-machine, oracle, full-machine |
| `budget` | integer or null | actual N-valued starting budget supplied by the machine entry; null for other stages |
| `answer` | string | syntactic: equal/different; machine: CbnYes/CbnNoRule/CbnFail; oracle: accepted/error/fuel |
| `why` | string or null | machine failure constructor or original oracle fuel site; null otherwise |
| `seconds` | number | nonnegative wall seconds for this attempt only |
| `steps` | integer or null | nonnegative machine steps when known; null otherwise |

Transitions close the preceding attempt, so no oracle time is lost on full fallback. The deciding attempt includes
final diagnostic construction. Successful machine steps are starting budget minus remaining steps. A CbnWSteps
failure uses that entry's actual starting budget. Other failures carry no state and have null steps.
Machine transitions record the short call's input budget and the full call's initial-state budget before entry
allocation. Each machine entry then supplies its actual starting budget after both roots are built: `steps` for
`cbn_run_budget`, `s0.cbn_st_steps` for `cbn_run`. The latter value is also used for success and exhaustion counts.

Historical format-2 `machine_answer`, `machine_why` and `steps` are replaced by the per-attempt fields; they are not
single-pass aliases in format 3.

A head is the term after every `tApp` is stripped from the left. It is printed as `{"kind": <the PCUIC constructor>}`,
with more keys for three kinds:

- `{"kind": "tConst", "name": <kername>}`
- `{"kind": "tInd", "name": <the inductive's kername>, "index": <inductive_ind>}`
- `{"kind": "tConstruct", "name": <the inductive's kername>, "index": <inductive_ind>, "ctor": <n>}`

The other kinds are `tRel`, `tVar`, `tEvar`, `tSort`, `tProd`, `tLambda`, `tLetIn`, `tCase`, `tProj`, `tFix`,
`tCoFix` and `tPrim`.

### `gc`: at the end of a major GC cycle, at most once every 30 s

A `Gc.create_alarm` runs while a phase is open: it is created when the first phase starts and deleted when the last
phase ends. At the end of each major cycle it prints a line, but only when 30 s or more have passed since the
previous `gc` line, or since the alarm was created. This shows where a capped run spends its time and memory, and how
its heap grows.

A run that its cap stops prints no `decl-end` for the declaration it stops in, and no `convert` line for the
conversion it stops in. So each `gc` line also carries the counts of the open declaration so far and the state of the
running conversion (dispatch://BET-2428/comment/02a16ab6-841d-457b-875c-81a1841eb2f0). The last `gc` line of a
censored run is its evidence for R1.

| Field | Type | Unit | Source |
| --- | --- | --- | --- |
| `phase` | string or null | | the innermost open phase |
| `decl`, `pos` | string, int, or null | | the open declaration; `null` when none is open |
| `decl_s` | number or null | s | wall now minus wall at that declaration's `decl-start` |
| `decl_conv` | object or null | | open declaration's aggregates. Conversion counts/times include returned conversions only. Machine counters include both entries as soon as each returns. |
| `decl_steps` | int or null | machine steps | completed machine steps in `decl_conv.machine.steps_sum`, plus only the active machine's live ticks before its answer. Completed steps are never added twice. |
| `decl_stuck` | list or null | | open declaration's stuck-head counts, null outside a declaration |
| `conv_stage` | string or null | | current stage of the open conversion |
| `conv_s` | number or null | s | completed attempt seconds plus active attempt seconds |
| `conv_stage_s` | number or null | s | active attempt seconds only |
| `conv_steps` | int or null | machine steps | sum of known completed machine steps plus active machine steps; null with no conversion |
| `attempts` | list | | completed attempts of this conversion in execution order, empty with none open |
| `active_attempt` | object or null | | same six fields, but answer/why are null, seconds/steps describe only the open attempt; null with no conversion |
| `conv_lhs_head`, `conv_rhs_head` | object or null | | the heads of the two terms that `convert` was called with (`t0`, `u`), in the form of the `convert` line's heads; made when the `gc` line is printed, from the terms that `conv_begin` keeps until the conversion ends. `null` when no conversion is running. |
| `minor_words`, `major_words` | int | words | `Gc.quick_stat`, since the process started |
| `minor_collections`, `major_collections` | int | | `Gc.quick_stat`, since the process started |
| `heap_words`, `top_heap_words` | int | words | `Gc.quick_stat` now |
| `vm_rss_kb`, `vm_hwm_kb`, `vm_stk_kb`, `proc_error` | | | `/proc/self/status` now, as in `decl-end` |

## Where the hooks are

`safechecker-plugin/clean_extraction.sh` runs `python3 probe_patch.py src` after the extraction and on each later
build. Each rewrite must occur exactly once, or already be present exactly once; missing or ambiguous anchors and
partly patched files refuse before writing. The machine rewrites pin all ten `cbn_why` constructors. The patch tests
require two real extractions and fail, never skip, without either. The patch and cleanup checks run the production
`probe_patch.py` and `clean_extraction.sh` over the candidate's extraction. F's frozen extraction lacks the new entry
points: the patch must refuse it and write no file.

The pinned candidate extraction in the patch tests is workbench `45880eb9ea16`, request 2, based on F. Its source
tarball sha256 is `2f15817d81e24743f73ac13cab12f23e7bfcc5723a93f36ea82ddc00b991d7c9`; the output archive is
`bench/workbench/45880eb9ea16/2/outputs.tar.gz`, sha256
`053ee6c24fd90d116394ac99cee0ac1a66c11503373472628044baf21475a941`, under the issue's results prefix.
This validates extracted source anchors, not an H1 build or capture of these probe changes. The rewrites include:

| File | Function | Rewrite (name printed by `probe_patch.py`) | Hook |
| --- | --- | --- | --- |
| `safeTemplateCheckerEta.ml` | `infer_and_print_template_program` | phases translation and checking | `Bet2428_probe.phase` around `trans_program p` and `infer_translated_program` |
| `pCUICSafeCheckerEta.ml` | `check_wf_decls` | declaration start, steps and end | `decl_start` and `fresh_done` around `check_fresh`; `decl_step` before `make_abstract_env_ext`, `check_wf_decl` and `check_prim_op_decl`; `decl_end` on the bind chain's result |
| `pCUICTypeCheckerEta.ml` | `convert` | ordered conversion attempts and final outcome | begin, transitions, oracle answer with original fuel site, final result; exception cleanup re-raises with the original backtrace |
| `pCUICCallByNeedEta.ml` | `cbn_run`, `cbn_run_budget` | actual starting budget, answer, reason and steps | `machine_begin budget`, `machine_ok b budget left`, `machine_fail why steps` |
| `pCUICCallByNeedEta.ml` | `cbn_tick` | machine steps so far | `if Bet2428_probe.on then Stdlib.incr Bet2428_probe.machine_ticks;` at the start of the `Npos p` branch: one test and one increment for each allowed step, no allocation |
| `pCUICCallByNeedEta.ml` | `cbn_delta` | stuck machine: an axiom in the memo | `machine_stuck kn` |
| `pCUICCallByNeedEta.ml` | `cbn_delta` | stuck machine: a constant with no body | `machine_stuck kn` |
| `pCUICSafeReduceEta.ml` | `_reduce_stack` | stuck reducer: no denotation | `reducer_stuck Prim_no_denotation c` |
| `pCUICSafeReduceEta.ml` | `_reduce_stack` | stuck reducer: an argument not a literal | `reducer_stuck Prim_not_literal c` |
| `pCUICSafeReduceEta.ml` | `_reduce_stack` | stuck reducer: fewer arguments than the arity | `reducer_stuck Prim_partial c` |
| `pCUICSafeReduceEta.ml` | `_reduce_stack` | stuck reducer: an axiom | `reducer_stuck Axiom c` |

Each hook is a statement of type `unit` placed before the expression it precedes, or a function that returns its
argument (`phase`, `fresh_done`). The value that each function returns is the value that F's extraction returns.

`bench/test_probe_patch.py` also scans OCaml brackets outside nested comments, strings and character literals.
Each rewrite must preserve its original bracket balance and lowest depth. The candidate's complete files and their
patched copies must have balanced brackets and every top-level phrase at depth zero. Dropping one `)` from a rewrite
must fail these checks; the test includes the missing `)` in the declaration rewrite that made the `cd5d0867` build
fail. These are lexical checks, not an OCaml parser or typechecker.

## H1 capture surface

`render_build.py --schedule-capture` sets `SCHEDULE_CAPTURE=1` only for a capture build. Guard, workbench,
report-TERM-test and planted modes are refused. It uses a distinct output folder ending `-schedule-capture`,
so a previous ordinary build cannot skip the capture. It can be combined with `--with-test-suite`; k3's targets,
inventory and OCAMLPATH handling are unchanged.

After installing the plugin, build.sh runs this command, with the probe variables on this command only:

```sh
BET2428_PROBE=1 BET2428_PROBE_ALL=1 make -C bench/schedule_probe capture
```

The Makefile links the actual packed plugin using its findlib package. The OCaml harness calls actual `convert`
on the independently typed synthetic terms and error-only oracle of `test-suite/eta_cbn_schedule.v`, for Conv and
Cumul. It covers S1–S7: S3, S4 and both S6 rows use `schedule_prod_t/u` on `schedule_slow_X` in the empty context
(exhausted short machine, then oracle success or full-machine rescue); S7 preserves direct and nested fuel sites.
Each call is inside real checking-phase and declaration hooks. The harness checks the actual verdict and saved
diagnostic. No supplemental S3 no-rule row is run: `test-suite/eta_cbn_schedule.v` checks that pair
(`schedule_eta_Γ`, `tRel 0`, `schedule_eta`) only with `cbn_run_budget`, in `short_eta_no_rule`, and gives it no
typing witness and no `convert` example.
A second run without either probe variable must print the same verdict and no stderr. No event sequence is
manufactured.

Before the S rows, the target runs a tiny synthetic `MetaRocq SafeCheck`, without PROBE_ALL. Raw stdout/stderr,
exits, commands, source hashes and raw-output hashes go to `/scratch/out/schedule-probe/`. Each line of
`commands.txt` is the command value that the target executes next. `source-sha256.txt` is written before the tiny
run. When the tiny run fails, the target stops before the S rows: it keeps the tiny run's exit, stdout and stderr,
writes `raw-sha256.txt` over the files that exist, and fails. Build.sh retains `capture.log` and `capture.exit`
even when the target fails; a missing target or any capture failure gives deterministic build exit 38.
`publication.py` includes the raw `schedule-probe/` files in one immutable build attempt, before its `build.json`
and the final `complete.json` reference. Capture or publication failure retains partial outputs under the build
prefix's `failed/<pod>/schedule-probe/`, without a success marker. A failed upload of the attempt, or of the
retained `schedule-probe/` files, ends the pod with exit 4. Exit 4 is retryable: with `backoffLimit` 3, the Job can
start up to three more pods, each a cold build, within its `activeDeadlineSeconds`. Readers resolve that one
complete attempt; `host_ops` recognizes `<commit>-schedule-capture` and `<commit>-test-suite-schedule-capture` and
binds their commit for immutable and historical direct layouts.

`render_build.py --preforce-capture` (plan.md v31, G1, rows B1 to B13) sets `PREFORCE_CAPTURE=1` only for a
pre-force census capture build. It refuses `--schedule-capture` and the guard, workbench, report-TERM-test and planted
modes before any archive, stage or manifest. Its output folder ends `-preforce-capture`, or
`-test-suite-preforce-capture` with `--with-test-suite`, which it allows: k3's build runs first, then the capture.
build.sh refuses a `PREFORCE_CAPTURE` that is set to anything but `1`, and both capture variables set to `1`, with
exit 2 before the build starts. After installing the plugin, build.sh runs this command, with `BET2428_PROBE` on this
command only (`$OUT` is `/scratch/out`):

```sh
BET2428_PROBE=1 make -C bench/preforce_probe capture CAPTURE_DIR="$OUT/preforce-probe"
```

The target writes its raw `*.stdout`, `*.stderr` and `*.exit` files, `commands.txt`, `source-sha256.txt` and
`raw-sha256.txt` to `CAPTURE_DIR`. It fails when a row fails or a required output is absent. Build.sh writes
`capture.log` in the same folder while the target runs, and `capture.exit` after it, so the target must not clear
that folder or hash those two files. A nonzero exit, or `commands.txt`, `source-sha256.txt` or `raw-sha256.txt`
absent or empty, gives deterministic build exit 39, and no attempt is published: `build.log`, `build.exit` and the
`preforce-probe/` files go under the build prefix's `failed/<pod>/`, where no reader resolves them. On success the
`preforce-probe/` files go into the one immutable build attempt, before its `build.json` and the final
`complete.json`. An upload failure follows the schedule capture's rule above: exit 4, retried.

Readers resolve that one complete attempt. `host_ops.resolve_output` reads the commit from
`<commit>-preforce-capture` and `<commit>-test-suite-preforce-capture` as it does from the schedule suffixes, so
`render_job.read_build` and `capture_diagnostics.resolved_tarball` refuse a marker or a completion reference of
another commit, in the direct and the referenced layout. `publication.resolve`'s commit check is unchanged.

Run no compiler or capture in an issue pod. The implementer must run H1 compilation/linking and capture, then
preserve the real outputs with their command/build provenance and sha256 in the private fixture store. Only then
may reader tests add valid format-3 fixtures and check S1/S2 framing, all S-row attempts and open/censored passes.

## GC capture: `make -C bench/schedule_probe capture-gc`

The writer prints a `gc` line only at the end of a major GC cycle, 30 s or more after its previous `gc` line or the
alarm's creation. Each S-row process of request 23 (workbench 25932694c07f) ended in less than 5 s, so the S-row
captures hold no `gc` line. The target `capture-gc` captures actual writer `gc` lines while a short-machine, oracle
or full-machine attempt is open. It is a separate target: build.sh's capture runs `capture` only. The S rows, the
writer, its 30-s cadence and the ordinary filter do not change. Run it only in the H1 Job, after the plugin is
installed:

```sh
BET2428_PROBE=1 BET2428_PROBE_ALL=1 make -C bench/schedule_probe capture-gc GC_CAPTURE_DIR=<dir>
```

Its three modes are GC-only, not schedule rows, and no benchmark figure comes from them: their attempt seconds
include idle waits. `./schedule_probe.exe <mode> <Conv|Cumul>` runs one checking phase and one declaration, with the
real hooks, around one call of the actual extracted `convert`. Its first stdout line says what the mode adds.

| Mode | Inputs and oracle | What the harness adds | Expected `gc` line |
| --- | --- | --- | --- |
| `gc-short` | S3's, with the real `eta_conv_oracle` | `Gc.full_major` when the phase starts, then an idle wait until 31 s after the phase start, before `decl-start` | in the short machine: `conv_stage` `short-machine`, `attempts` the syntactic attempt (`different`), active `budget` 1000000 |
| `gc-oracle` | S4's, with a GC-only error oracle | in the oracle: `Gc.full_major`, an idle wait until 31 s after the phase start, another `Gc.full_major`, 10 s more of idle wait | in the oracle: `conv_stage` `oracle`, `attempts` the syntactic and short-machine attempts (`CbnFail`, `CbnWSteps`, 1000000 steps), active `steps` null |
| `gc-full` | S4's, with a GC-only error oracle | in the oracle: `Gc.full_major`, an idle wait until 31 s after the phase start | in the full machine: `conv_stage` `full-machine`, `attempts` syntactic, short-machine and oracle (`error`), active `budget` 4000000000 |

Each input is well typed for the reasons S3's and S4's are, in `test-suite/eta_cbn_schedule.v`: the modes use
`schedule_slow_X` (`schedule_slow_wf_extE`), `schedule_prod_t` and `schedule_prod_u` in the empty context
(`schedule_prod_t_typed`, `schedule_prod_u_typed`, `schedule_hprod_t`, `schedule_hprod_u`), unchanged.
`S3_oracle_after_exhaustion` and `S4_full_after_ordinary_error` give the accepted verdict for Conv and Cumul. The
GC-only error oracle answers `Some schedule_ordinary_error` to every call, as `error_only_oracle
schedule_ordinary_error` does. It never answers success, and its waits and GC calls change no value.

Each `gc` line is the writer's own output. The harness never calls `gc_line` and prints no probe line. It changes no
clock or counter: the waits use real time on the writer's clock, and collections use the runtime's `Gc.full_major`.
H1 request 25 observed the expected short-machine and full-machine snapshots in complete and capped runs. Its
oracle mode used `Gc.major`: capped runs had no `gc` line, and complete runs first reported the full machine.
H1 request 26 verified the full-collection oracle variant in Conv and Cumul, both complete and capped. In all
12 accepted captures, `conv_steps` and `decl_steps` equal completed machine steps (0 in `gc-short`, 1000000 in
the others) plus the active machine's steps, counted once. Request 25's oracle captures are not oracle fixtures.

Each mode runs twice for each of Conv and Cumul, with `timeout --foreground --kill-after=5`:

- To its end, at most 120 s: exit 0. Stdout: the mode's line, then `<mode> <Conv|Cumul> Checked`. Stderr: one
  `gc` line, then the `convert`, `decl-end` and phase end lines.
- Capped: exit 124 (`timeout` ended it). Stdout: the mode's line only. Stderr ends inside the target attempt, after
  its `gc` line, with no `convert` or `decl-end` line and no phase end.

The caps are seconds after launch: 31.6 (`gc-short`), 36 (`gc-oracle`) and 33 (`gc-full`). Requests 25 and 26 reached
the intended attempts at those caps. An exit of 124 alone does not prove where a run stopped: validate the active
`gc` stage and the absence of conversion, declaration-end and phase-end events. The target collects every output
and checks exit codes; the reader's fixture inventory must also check these event properties.

`GC_CAPTURE_DIR` (default `/scratch/out/schedule-probe-gc`) receives `<mode>-<Conv|Cumul>.end.*` and `.cap.*`
(`stdout`, `stderr`, `exit`), `commands.txt`, `source-sha256.txt` and `raw-sha256.txt`. The target fails (make's
exit 2) when any run exits otherwise than expected, and keeps every file.

