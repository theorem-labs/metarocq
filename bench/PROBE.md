# PROBE.md: the probe lines of `bet-2428/probe` (plan.md v20, T2)

The probe build is F (or a later head) with hooks that only print. This file is the format of what they print. It
was written before the code that prints it (`safechecker-plugin/src/bet2428_probe.ml`) and before any reader of it
(`bench/probe_read.py`, plan 5.4). Each field below names its unit and its source.

The hooks print and return their argument: they change no value, so the probe build's verdicts and output, without
the probe lines, are the base's. `safechecker-plugin/probe_patch.py` writes them into the extracted OCaml (section
"Where the hooks are"), and the glue `g_metarocq_safechecker.mlg` calls the probe around the quotation.

## When the probe prints

Only when the variable `BET2428_PROBE` is exactly `1` in the environment of the Rocq process when the plugin is
loaded (`Bet2428_probe.on`, read once). Unset, empty or any other value: the probe prints nothing, and each hook
costs one test of that boolean. A run without probe lines is not a probe run (plan 5.4, row 3).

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
| `seq` | int | | 0 on the process's first line, then 1 more on each line that the probe tries to write. A gap means that a write failed with `Sys_error`: that line is lost, and the probe keeps running. |
| `t` | number | s since the Unix epoch | `Unix.gettimeofday ()` when the line is made: the clock of `Tm_util.time`, which prints the `Set MetaRocq Timing.` lines |

Two clocks are used in the tables below:

- **wall**: `Unix.gettimeofday ()`.
- **CPU**: `Sys.time ()`, the process's user plus system CPU seconds (`getrusage`).

## The events

### `probe`: once, when the plugin is loaded

| Field | Type | Unit | Source |
| --- | --- | --- | --- |
| `format` | int | | `2`, the version of this file's format. Version 1 (the probe build at `cd5d0867`) printed `gc` lines without the fields `decl_conv`, `decl_steps`, `decl_stuck`, `conv_steps`, `conv_lhs_head` and `conv_rhs_head`. |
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

`PCUICTypeCheckerEta.convert` (`PCUICTypeCheckerEta.v:603-626`) runs up to three stages and stops at the first
that decides: `syntactic` (`eqb_term_upto_univ`), then `machine` (`PCUICCallByNeedEta.cbn_conv`, whose
`cbn_run` gives the `cbn_answer`), then `oracle` (`oracle_conv`). The syntactic test and the machine decide only
"convertible". The oracle decides "convertible" (`None`) or a refusal (`Some e`). A refusal is for lack of fuel when
`conv_error_fuel e` is `Some _`, and otherwise "not convertible" (`NotCumulSmaller`). The seconds of a conversion and
of its stages are wall seconds.

| Field | Type | Unit | Source |
| --- | --- | --- | --- |
| `n` | int | | the `convert` calls that returned |
| `decided` | object | | `{"syntactic": {"n", "s"}, "machine": {"n", "s"}, "oracle": {"n", "s"}}`: for each stage, the conversions it decided (`n`) and their whole seconds, all their stages included (`s`) |
| `refused` | int | | the conversions whose result is a refusal (all of them are decided by the oracle) |
| `refused_fuel` | int | | the refusals for lack of fuel |
| `stage_s` | object | s | `{"syntactic", "machine", "oracle"}`: the seconds spent in each stage over all the conversions |
| `machine` | object | | the machine's answers, below |
| `longest` | object or null | | `{"s", "stage"}`: the longest single conversion's seconds and the stage that decided it; `null` when `n` is 0 |

`machine`: one count for each `cbn_run` (one for each `cbn_conv` call):

| Field | Type | Unit | Source |
| --- | --- | --- | --- |
| `runs` | int | | the `cbn_run` calls that returned |
| `answers` | object | | `{"CbnYes", "CbnNoRule", "CbnFail"}`: the count of each `cbn_answer` |
| `why` | object | | for `CbnFail`, the count of each `cbn_why` (`CbnWDepth`, `CbnWSteps`, `CbnWDangling`, `CbnWBusy`, `CbnWShape`, `CbnWCtx`, `CbnWDelta`, `CbnWGcDangling`, `CbnWGcFuel`, `CbnWRoots`). Only reasons with a count above 0 are keys: a reason that is not a key has count 0. |
| `steps_sum` | int | machine steps | the sum of the steps used by the runs whose steps are known |
| `steps_max` | int or null | machine steps | the largest of those; `null` when no run's steps are known |
| `steps_unknown` | int | | the runs whose steps are not known |

The steps of a run are known in two cases. When `cbn_conv_term` answers `CbnCOk (_, _, s)` (`CbnYes`, `CbnNoRule`),
they are `cbn_steps - s.cbn_st_steps`. When it answers `CbnCFail CbnWSteps`, they are `cbn_steps` (the budget,
`PCUICCallByNeedEta.cbn_steps`). For every other `CbnCFail`, the answer carries no state, and the steps are unknown.

### `convert`: one line for each conversion that takes at least 1 s, or whose result is a refusal

**Departure from plan T2.** The plan asks for one line for each call of `convert`. A check makes millions of calls,
and one line each would exceed the 10% overhead bound and the size of the output. So each declaration's `conv`
aggregates count every call, and a `convert` line is printed only for a conversion of 1 s or more, or a refusal.
The implementer sends this departure to the architect.

The line is printed when `convert` returns, after the `conv` counts are updated.

| Field | Type | Unit | Source |
| --- | --- | --- | --- |
| `decl`, `pos` | string, int, or null | | the open declaration's `name` and `pos`; `null` when none is open (the top-level term) |
| `stage` | string | | the stage that decided: `syntactic`, `machine` or `oracle` |
| `result` | string | | `ok` (convertible) or `refused` |
| `fuel` | bool | | `true` for a refusal for lack of fuel (`conv_error_fuel e = Some _`) |
| `s` | number | s | wall when `convert` returned minus wall when it was called |
| `syntactic_s` | number | s | the seconds of `eqb_term_upto_univ` |
| `machine_s` | number or null | s | the seconds of `cbn_conv`; `null` when the syntactic test decided |
| `oracle_s` | number or null | s | the seconds of `oracle_conv`, and for a refusal also of the weak-head normal forms that the refusal's message holds; `null` when an earlier stage decided |
| `machine_answer` | string or null | | `CbnYes`, `CbnNoRule` or `CbnFail`; `null` when the machine did not run |
| `machine_why` | string or null | | the `cbn_why` of a `CbnFail`; otherwise `null` |
| `steps` | int or null | machine steps | the run's steps, as in `conv.machine`; `null` when unknown or when the machine did not run |
| `lhs_head`, `rhs_head` | object or null | | for a refusal, the heads of the two terms that were compared (`t`, `u`); `null` for `ok` |
| `lhs_whnf_head`, `rhs_whnf_head` | object or null | | for a "not convertible" refusal, the heads of the two weak-head normal forms (`t'`, `u'`) that its message prints; `null` otherwise |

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
| `decl_conv` | object or null | | the open declaration's counters so far, in the form of `decl-end`'s `conv`: the count and seconds per deciding stage, refusals, seconds per stage and longest conversion include only conversions that returned. The `machine` counters include each `cbn_run` as soon as it returns, even while the conversion is still in its `oracle` stage. `null` when no declaration is open. |
| `decl_steps` | int or null | machine steps | the open declaration's machine steps so far: `decl_conv.machine.steps_sum`, plus `conv_steps` while the running conversion is in its `machine` stage and its `cbn_run` has not answered (once it has answered, its steps are in `steps_sum`). The runs whose steps are unknown (`steps_unknown`) are not in it. `null` when no declaration is open. |
| `decl_stuck` | list or null | | the open declaration's stuck heads so far, in the form of `decl-end`'s `stuck`; `null` when no declaration is open |
| `conv_stage` | string or null | | the stage of the conversion that is running, or `null` when none is running |
| `conv_s` | number or null | s | wall now minus wall when that conversion started |
| `conv_stage_s` | number or null | s | wall now minus wall when its current stage started |
| `conv_steps` | int or null | machine steps | `Bet2428_probe.machine_ticks`: the steps that `cbn_tick` has allowed in the running conversion's machine run, counted live (1 for each `cbn_tick` that answers `Some _`; set to 0 by `conv_begin`). When the run has returned, this equals its steps in `conv.machine`: `cbn_steps - s.cbn_st_steps` for `CbnCOk`, `cbn_steps` for `CbnWSteps`. `null` when no conversion is running, or while it is in its `syntactic` stage. |
| `conv_lhs_head`, `conv_rhs_head` | object or null | | the heads of the two terms that `convert` was called with (`t0`, `u`), in the form of the `convert` line's heads; made when the `gc` line is printed, from the terms that `conv_begin` keeps until the conversion ends. `null` when no conversion is running. |
| `minor_words`, `major_words` | int | words | `Gc.quick_stat`, since the process started |
| `minor_collections`, `major_collections` | int | | `Gc.quick_stat`, since the process started |
| `heap_words`, `top_heap_words` | int | words | `Gc.quick_stat` now |
| `vm_rss_kb`, `vm_hwm_kb`, `vm_stk_kb`, `proc_error` | | | `/proc/self/status` now, as in `decl-end` |

## Where the hooks are

`safechecker-plugin/clean_extraction.sh` runs `python3 probe_patch.py src` after the extraction and on each later
build. Each rewrite replaces one text of F's extraction that must be found exactly once in its file (or its result
once, in a tree already patched); otherwise the build fails. The machine rewrite also requires the declaration
`type cbn_why` with exactly its ten constructors, which its `match` lists. `bench/test_probe_patch.py` runs the patch
over F's real extracted files. The rewrites, in their order:

| File | Function | Rewrite (name printed by `probe_patch.py`) | Hook |
| --- | --- | --- | --- |
| `safeTemplateCheckerEta.ml` | `infer_and_print_template_program` | phases translation and checking | `Bet2428_probe.phase` around `trans_program p` and `infer_translated_program` |
| `pCUICSafeCheckerEta.ml` | `check_wf_decls` | declaration start, steps and end | `decl_start` and `fresh_done` around `check_fresh`; `decl_step` before `make_abstract_env_ext`, `check_wf_decl` and `check_prim_op_decl`; `decl_end` on the bind chain's result |
| `pCUICTypeCheckerEta.ml` | `convert` | conversion stages and outcome | `conv_begin t0 u`, `conv_to_machine`, `conv_to_oracle`, then `conv_ok`, `conv_refused_fuel t0 u` or `conv_refused t0 u t' u'` |
| `pCUICCallByNeedEta.ml` | `cbn_run` | machine answer, reason and steps | `machine_ok b cbn_steps s.cbn_st_steps`, or `machine_fail` with the reason's name and, for `CbnWSteps` only, `Some cbn_steps` |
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
Each rewrite must preserve its original bracket balance and lowest depth. F's complete files and their patched
copies must have balanced brackets and every top-level phrase at depth zero. Dropping one `)` from a rewrite must
fail these checks; the test includes the missing `)` in the declaration rewrite that made the `cd5d0867` build fail.
These are lexical checks, not an OCaml parser or typechecker.
