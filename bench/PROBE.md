# PROBE.md: the probe lines of `bet-2428/preforce-census`, format 4 (plan v31, G1 census)

The census branch builds F (`66799c56d6f7`) with hooks that only print and count; it never merges into shipping
source. `safechecker-plugin/src/bet2428_probe.ml` writes the lines specified here. This specification comes before
the native captures of format 4 and before any reader change for it.

Format 4 is format 2 with the pre-force census added. Format 2's stages (`syntactic`, then `machine`, then
`oracle`), its single machine pass and all its fields keep their meanings. Four events gain a `preforce` envelope:
`decl-end`, the `phase` end line, `convert` and `gc` (section "The pre-force census"). Every enabled probe of this
branch includes the census: no variable, profile value or run-ID dimension selects it.

The historical formats keep their own specifications, and `bench/probe_read.py` keeps their decoding; their bytes
are unchanged:

- format 2: the [frozen format-2 specification](https://github.com/theorem-labs/metarocq/blob/8bb102f33bdd89d3b0aebd301e3f484cac7c705d/bench/PROBE.md);
- format 3, the failed candidate's conversion schedule: the [format-3 specification](https://github.com/theorem-labs/metarocq/blob/55edd3a8f6a54fdb485bc86d6c5108833e1ac532/bench/PROBE.md)
  of tooling commit `55edd3a8`.

The hooks print and return their argument: they change no value, so the probe build's verdicts and output, without
the probe lines, are F's. `safechecker-plugin/probe_patch.py` writes them into F's extracted OCaml (section "Where
the hooks are"), and the glue `g_metarocq_safechecker.mlg` calls the probe around the quotation.

## When the probe prints

Only when the variable `BET2428_PROBE` is exactly `1` in the environment of the Rocq process when the plugin is
loaded (`Bet2428_probe.on`, read once). Unset, empty or any other value: the probe prints nothing, and each hook
costs one test of that boolean. The census observer is then not called: its call site costs the same one test. A
run without probe lines is not a probe run (plan 5.4, row 3). The format-4 writer does not read
`BET2428_PROBE_ALL`, the variable of format 3's capture harness.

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
| `seq` | int | | 0 on the process's first line, then 1 more on each line that the probe tries to make. A line takes its `seq` first; when making or writing it raises a noncritical exception, the line is lost and the probe keeps running, so a gap means a lost line. A probe error stays inside the probe. A critical runtime or control exception (`CErrors.noncritical` false: `Sys.Break`, `Out_of_memory`, `Stack_overflow`, a timeout) propagates with its backtrace. |
| `t` | number | s since the Unix epoch | `Unix.gettimeofday ()` when the line is made: the clock of `Tm_util.time`, which prints the `Set MetaRocq Timing.` lines |

Two clocks are used in the tables below:

- **wall**: `Unix.gettimeofday ()`.
- **CPU**: `Sys.time ()`, the process's user plus system CPU seconds (`getrusage`).

## The events

### `probe`: once, when the plugin is loaded

| Field | Type | Unit | Source |
| --- | --- | --- | --- |
| `format` | int | | `4` |
| `pid` | int | | `Unix.getpid ()` |
| `ocaml` | string | | `Sys.ocaml_version` |
| `preforce_schema` | int | | `1`: the version of the census's objects (section "The pre-force census") |
| `preforce_env_limit` | int | environment positions | `256`: the positions the observer inspects at most in one visit |
| `preforce_counter_max` | int | | `max_int` of the counters' native type, OCaml's `int`: 4611686018427387903 on a 64-bit build. No count exceeds it. |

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
| `preforce` | object | | the census envelope: `outside` holds the census counts of the time no declaration was open, since the latest `checking` phase started; `declaration`, `conversion` and `conversion_index` are null |

`outside` closes the count. Every stuck head and every conversion is counted in exactly one `decl-end` or one `phase`
end line. The conversions of the top-level term, which is checked after the last declaration, are counted in the
`outside` of the `checking` end line. The census's outside counts are not reset at a phase end: each phase end line
shows them since the latest `checking` phase started.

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
| `preforce` | object | | the census envelope: `declaration` holds the declaration's census counts, every conversion of it included, also those that print no `convert` line; `conversion`, `outside` and `conversion_index` are null |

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

A check makes millions of `convert` calls, and one line each would exceed plan T2's 10% overhead bound and the size
of the output (format 2's departure from T2, kept). So each declaration's `conv` aggregates and census counts count
every call, and a `convert` line is printed only for a conversion of 1 s or more, or a refusal.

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
| `preforce` | object | | the census envelope: `conversion` holds this conversion's counts and `conversion_index` its number; `declaration` holds the open declaration's counts so far, or, when no declaration is open, `outside` holds the outside counts so far; the other of the two is null |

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
previous `gc` line, or since the alarm was created, and only when no other hook or line of the probe is running
(the writer's reentrancy guard): it then tries again at the end of the next major cycle. The census observer does
not take that guard, so a `gc` line can be printed during its update (section "Pending snapshots"). This shows where
a capped run spends its time and memory, and how its heap grows.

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
| `preforce` | object | | the census envelope through this event: `conversion` holds the running conversion's counts so far and `conversion_index` its number, both null when no conversion is running; `declaration` holds the open declaration's counts so far, or, when no declaration is open, `outside` holds the outside counts; the other of the two is null. While the observer's update is pending, the three scopes are null. |

## The pre-force census

Plan v31, "Current G1 action: count pre-force matches under F". A diagnostic count, at F's checker, of how often the
call-by-need machine compares two distinct suspensions of one code in one environment before it forces them. It
changes no checker behaviour and selects no algorithm.

### What is counted

`cbn_conv_slot`, local to `PCUICCallByNeedEta.cbn_conv_term`, compares two slots. When both are addresses and the
addresses differ, F tail-calls `cbn_conv_eval`, which forces both cells and compares their values. The observer
`bet2428_preforce_observe a1 a2 s` runs on that arm only, just before the tail call, when the probe is on, and returns
unit. Each call is one **visit**. It is not called when the two addresses are equal (F's alias success), when a slot
is inline, or for a comparison that `cbn_conv_term` makes without slots (P1 and P11 of the plan are these negative
controls).

The observer reads the two cells with `cbn_heap_get` and compares only what F's own functions compare: code IDs with
`cbn_same_id` (the entry and path keys, as F's `cbn_code_eq` does first), `goff` and `nvals` with `reflect_nat` (as
`cbn_conv_same_code`), and environment slots with `cbn_slot_same` (two equal addresses, as `cbn_same_code_cells`).
It evaluates no term, hashes no syntax, calls no `cbn_code_eq`, reads no occurrence, makes no conversion, changes no
state and keeps no value of the checker. Its environment walk is tail-recursive and stops after 256 positions. The
writer keeps only integer counters and boolean flags between calls: no heap, term, code, environment, address or
root, and no per-pair log.

### The classification, in order

| Step | The two cells | Result |
| --- | --- | --- |
| 1 | each cell's kind: `susp` (`CbnCSusp`), `done` (`CbnCDone`), `busy` (`CbnCBusy`), `fwd` (`CbnCFwd`), `missing` (`cbn_heap_get` gives `None`) | the visit's cell pair: the first slot's kind, then the second's. Every pair but `susp/susp` ends here, with no class: busy, forwarded and missing cells are abnormal states, never a match, and F's error or fallback after them is unchanged. |
| 2 | two suspensions whose `goff` or `nvals` differ | `shape_mismatch` |
| 3 | the same shape, different code IDs | `unknown_code`, whatever the terms, the environments and the memo's entry metadata: no structural comparison is made |
| 4 | the same shape and code ID | the environment walk below |

The walk goes along the two slot lists and `nvals` from position 0 and stops at the first row that holds:

| At position i | Result |
| --- | --- |
| i < 256, both lists ended | `free_same_id` when `nvals` is i, else `invalid_environment` |
| i < 256, one list ended and the other not | `invalid_environment`: the lengths differ |
| i < 256, both lists go on and `nvals` is i | `invalid_environment`: the lists are longer than `nvals` |
| i < 256, both lists go on | position i's two slots: two equal addresses go on to position i + 1; a differing address or an inline slot gives `unknown_environment` |
| i = 256, both lists ended | `free_same_id` when `nvals` is 256, else `invalid_environment` |
| i = 256, a slot remains on either side | `inspection_limit`, before any length test |

So 255 and 256 equal positions qualify and 257 give `inspection_limit`; lengths 255/256 give `invalid_environment`;
lengths 256/257 and 257/300 give `inspection_limit`; a length error found before position 256 stays
`invalid_environment`. Two empty environments with `nvals` 0 qualify. Physically separate lists with equal addresses
qualify too: the rule compares addresses, never the physical identity of lists or code records, which `cbn_rn_cell`
rebuilds during collection.

`free_same_id` is the narrow positive class: distinct addresses, two suspensions, one code ID, equal `goff` and
`nvals`, and equally long environments, as long as `nvals`, of pairwise-equal addresses. `unknown_environment`,
`invalid_environment` and `inspection_limit` are unknown, never a failed conversion or a negative semantic result.

The count is structural and only on F's path. It does not show that F's recursive helper has the depth fuel to use
a match, and it measures no work saved, no distinct input pair, and no number of visits that a changed algorithm
would make. A positive count can justify a later proved prototype. Zero excludes only this narrow class on the
observed prefix: it cannot exclude structural code equality across different IDs, unused variables, convertible
environment slots, inline slots, other conversion sites or unobserved tails.

### The counter object

```
{"visits":3,"cell_pairs":{"susp/susp":2,"susp/done":0,...,"done/done":1,...,"missing/missing":0},
 "classes":{"shape_mismatch":0,"unknown_code":1,"free_same_id":1,"unknown_environment":0,
            "invalid_environment":0,"inspection_limit":0},"faults":0,"overflow":false}
```

A counter object has exactly these five keys (the example is cut and wrapped here; on the wire it is one line):

| Key | Type | Unit | Meaning |
| --- | --- | --- | --- |
| `visits` | int | visits | the observer's calls in the scope, a call that faults included |
| `cell_pairs` | object | visits | exactly 25 keys `<first>/<second>`, each of `susp`, `done`, `busy`, `fwd`, `missing`, written in that order, the first slot's kind first: the visits with that cell pair |
| `classes` | object | visits | exactly `shape_mismatch`, `unknown_code`, `free_same_id`, `unknown_environment`, `invalid_environment` and `inspection_limit`: the `susp/susp` visits of each class |
| `faults` | int | visits | the visits whose classification raised an exception (section "Valid and unknown counts") |
| `overflow` | bool | | `true` from the moment a count of the scope was at `preforce_counter_max` and had 1 more to add: that count stays at the maximum and the scope's counts are invalid |

The visits, cell-pair, class and fault values are nonnegative JSON integers, never booleans or fractions, and at
most `preforce_counter_max`.

### The `preforce` envelope

`{"declaration": <counter object or null>, "conversion": <counter object or null>, "outside": <counter object or
null>, "conversion_index": <int or null>, "pending": <bool>}`, exactly these five keys, is the last field of
`decl-end`, of a `phase` end line, of `convert` and of `gc`. A scope is null when it does not apply to the event:

| Event | `declaration` | `conversion` | `outside` | `conversion_index` |
| --- | --- | --- | --- | --- |
| `decl-end` | the ending declaration's counts | null | null | null |
| `phase` end | null | null | the outside counts | null |
| `convert` | the open declaration's counts so far; null outside a declaration | this conversion's counts | the outside counts so far when no declaration is open; else null | this conversion's number |
| `gc` | the open declaration's counts so far; null outside a declaration | the running conversion's counts so far; null when none runs | the outside counts when no declaration is open; else null | the running conversion's number; null when none runs |

While the observer's update is pending (`pending` true), the three scopes are null.

### Scopes, numbers and resets

- A visit adds to the running conversion's counts when a `convert` call is running, and to the open declaration's
  counts or, when no declaration is open, to the outside counts. A visit outside any `convert` (a machine run from
  another caller, or the native harness's direct calls) adds to the declaration or outside counts only.
- The conversion counts are reset when a conversion starts (`conv_begin`), the declaration counts when a
  declaration starts (`decl-start`), and the outside counts when a `checking` phase starts. A completed conversion's
  `convert` line prints its counts before the next conversion resets them.
- A declaration's counts include every conversion of it, also those under 1 s, which print no `convert` line.
- `conversion_index` numbers the `convert` calls from 1 in each declaration, the calls that print no line included.
  The conversions outside a declaration have their own numbers, from 1 since the `checking` phase started.

### Pending snapshots

The observer marks its update as pending from its start until its counts are added. A `gc` line made then, by the
GC alarm at an allocation inside the observer, has `pending: true` and null scopes: its counts are unknown, not zero.
Its `conversion_index` is still the running conversion's number. Every other snapshot has `pending: false`. The
other events cannot happen during the observer's update.

### Valid and unknown counts

- A snapshot is valid only when `pending` is false and, in each of its non-null scopes, `faults` is 0, `overflow` is
  false and the totals hold: `visits` equals the sum of `cell_pairs`, and the sum of `classes` equals
  `cell_pairs["susp/susp"]`. No class is given to another cell pair.
- A fault is a visit whose classification raised an exception. A noncritical one (`CErrors.noncritical` true) is
  counted and stays in the probe: the observer returns unit, and F's tail call runs as it does without the probe. A
  critical one (`Sys.Break`, `Out_of_memory`, `Stack_overflow`, a timeout) is counted and raised again with its
  backtrace, as F would have met it at its next allocation; the checker's exception is not suppressed. Either way
  the scope's evidence is invalid.
- An overflow invalidates the scope; a count never wraps.
- An observer fault, a counter overflow, a pending snapshot, and an absent, unreadable or malformed capture, line or
  count are unknown or invalid census evidence, never a zero-opportunity finding.

### Reading the counters

Each wire snapshot is independent: a reader parses each line's envelope on its own. Within one immutable read result,
a reader may reuse the counter trees it has parsed, for example the envelopes that a declaration, a printed
conversion and the `last_gc` object keep, instead of copying them. It never reuses a mutable buffer across captured
snapshots, and never changes an earlier parsed snapshot while it processes a later one. The writer likewise makes
each line in a new buffer.

`bench/probe_read.py` reads format 4 by these rules. It refuses, naming the line, every census field that this
section does not describe, and totals that do not hold in a scope with no fault and no overflow. It keeps each parsed
envelope where its line is kept: a declaration's latest (`preforce`, with `preforce_line`), each printed
conversion's, the `last_gc` line's and each phase end's. It also gives a top-level `preforce` object of the header's
`schema`, `env_limit` and `counter_max` and the last `outside` snapshot. A conversion of no declaration may come
before the first declaration in format 4, though format 2's reader refuses one there: the outside counts start with
the `checking` phase. `bench/preforce_read.py` reads the counts: it uses only valid snapshots, lists every other one
as unknown with its cause, and gives a zero only for a complete, valid census. Its V4 check times a DIAG run against
same-day runs of F's build without the probe, which it never reads as probe runs, not against BET-1402's historical F
wall (bench/README.md, "Format 4 and the census reading").

## Native census rows: `bench/preforce_probe`

Plan v31: real native captures come before the parser work. `bench/preforce_probe/` sits beside
`bench/schedule_probe/`, which targets the failed candidate's format 3 and does not build against F. In the H1 build
Job, after the plugin is installed, `bench/build/build.sh` runs:

```sh
BET2428_PROBE=1 make -C bench/preforce_probe capture
```

The Makefile builds `preforce_probe.exe` from `preforce_support.mli`, `preforce_support.ml` and `preforce_probe.ml`,
linked with the packed plugin through its findlib package: the actual extracted F modules, the patched observer and
the writer. Each row below is one process, `./preforce_probe.exe <row>`, run with the probe on and then with
`env -u BET2428_PROBE`. A row runs one or more `checking` phases with the real phase hook, and one declaration
`Bet2428PreforceProbe.<case>` with the real declaration hooks for each case. A case runs the actual observer on a
machine state that the harness builds through the generated interface (`cbn_init`, `cbn_alloc_now`,
`cbn_memo_add_entry`, `cbn_new_entry`), the actual `cbn_conv_term` on constructed environments (P11), or the actual
`cbn_run` or `convert` on synthetic terms. The harness classifies nothing and
prints no probe line: the writer's lines carry the counts, and `bench/test_preforce_read.py::test_preforce_class_rows`
checks them against the plan's table. Stdout has one line per case, the same with the probe on and off.

| Row | Process: cases | What each case runs |
| --- | --- | --- |
| P1 | `P1`: `P1` | `cbn_run` on `f x` against `f x`, with `x := Prop` a definition and `f` an assumption of the context: both spines hold `x`'s one cell, so `cbn_conv_slot` takes its alias arm and calls no observer |
| P2 | `P2`: `P2.<first>.<second>`, 25 cases | the observer on two cells of those kinds; `susp` is P5's suspension, `missing` an address that no state allocates |
| P3 | `P3`: `P3.goff`, `P3.nvals`, `P3.goff-and-code` | the observer on two suspensions whose `goff` or `nvals` differ, the last with different code IDs too |
| P4 | `P4`: `P4.entry`, `P4.path`, `P4.environment-too` | the same shape and different code IDs: another entry key, another path key, or different environments too |
| P5 | `P5`: `P5` | one code ID, two empty environments, `nvals` 0 |
| P6 | `P6`: `P6.1`, `P6.8`, `P6.256`, `P6.shared`, `P6.goff` | equal addresses at 1, 8 and 256 positions in physically separate lists, at 3 in one shared list, and at 2 with `goff` 2 |
| P7 | `P7`: `P7.address`, `P7.inline-left`, `P7.inline-right`, `P7.inline-both` | a differing address at position 3 of 5, an inline slot at position 0 on either side or both |
| P8 | `P8`: `P8.left-short`, `P8.right-short`, `P8.nvals-above`, `P8.nvals-below`, `P8.255-256` | lengths 2/3 and 3/2 with `nvals` 3, 2/2 with `nvals` 3, 3/3 with `nvals` 2, 255/256 with `nvals` 256 |
| P9 | `P9`: `P9.255`, `P9.256`, `P9.257`, `P9.256-257`, `P9.257-300`, `P9.100-300`, `P9.300-nvals-10`, `P9.256-nvals-300` | equal addresses at those lengths; the last three meet a length error before position 256, or at 256 with both lists ended |
| P10 | `P10`: `P10.equal-structure`, `P10.different-structure`, `P10.ill-formed` | different code IDs with one term and equal environments, with two terms, and with two entries that the state's memo records as not well formed |
| P11 | `P11`: `P11.inline-inline`, `P11.address-inline`, `P11.inline-address`, `P11.direct`, `P11.address-address-control` | the actual `cbn_conv_term` on two closures of one code of `fun z : Prop => Rel 1`, whose body uses environment position 0, with one slot in each environment: `Prop` inline on both sides, or on one side the address of a cell holding `Prop`'s value (as `cbn_materialize` allocates a sort). `cbn_same_code_cells` compares position 0 with `cbn_conv_slot`, which takes its inline/inline, address/inline or inline/address arm and calls no observer: 0 visits. `P11.direct`: `cbn_conv_term` on two codes of `Prop` in empty environments, which compares no slot: 0 visits. `P11.address-address-control`, the positive path control: the same closures with two distinct cells holding `Prop`'s value, so `cbn_conv_slot` takes its unequal-address arm and calls the observer once: 1 visit, `done/done`, no class. The codes are made by `cbn_new_entry`, as `cbn_run` makes them. Each case prints `CbnCOk true`. The source path of each case is below the table. |
| P12 | `P12-fault`: `P12.fault` | P5's observer call; the support module raises `Failure` at the observer's first allocation: counted as a fault, the observer returns |
| P12 | `P12-critical`: `P12.critical` | the same with `Sys.Break`: counted as a fault, and it comes out of the observer |
| P12 | `P12-overflow`: `P12.max-1`, `P12.max`, `P12.max+1` | P5's observer call after the support module presets the declaration's `visits`, `susp/susp` and `free_same_id` to max−2, max−1 and max: the counts reach max−1 and max, and the third attempt, max+1, sets `overflow` |
| P12 | `P12-pending`: `P12.pending` | P5's observer call 31 s after the phase start; the support module runs `Gc.full_major` at the observer's first allocation, whose end runs the writer's alarm: a `gc` line with `pending: true` |
| — | `PROTO-scopes`: `PROTO.D1`, `PROTO.D2`, and cases outside a declaration | an observer call and refused `convert` calls outside a declaration, two declarations with refused calls, then a second `checking` phase: the scopes, numbers and resets through actual events |
| — | `PROTO-gc`: `PROTO.gc.conversion`, and a case outside a declaration | a `gc` line outside a declaration after an observer call, then one inside a refused `convert` whose oracle runs `Gc.full_major` 31 s later |

P11's source paths. Lines are of F's `safechecker/theories/PCUICCallByNeedEta.v` (`.v`) and of the patched extraction
`pCUICCallByNeedEta.ml` that the census build compiles (`ml`, sha256
`53b0a17c9d8371b722c89eea85998a69c4ae144995345c02cc92262e806c0810`: F's frozen extraction, sha256 `ad82f710…`, after
`probe_patch.py`). In F's frozen extraction, `cbn_conv_slot`'s arms are at 3074–3080, where the patched file has them
at 3137–3144 (the observer's definition comes before them, and its call adds one line); the lines before
`cbn_slot_same` shift by at most 2.

- The four closure cases share this start. `cbn_conv_term` (`.v` 2657–2671; `ml` 3127) runs `cbn_whnf` on `lam`
  with an empty stack twice: `CbnVLam e1 lam` and `CbnVLam e2 lam` (`.v` 2292, 2301; `ml` 2452). `cbn_conv_value`
  (`.v` 2906; `ml` 3882) ticks and, for two closures, runs `same … false` (`.v` 2927; `ml` 3924), then
  `cbn_conv_same_code` (`.v` 2678–2690; `ml` 3264). There `goff` 0 = 0 and `nvals` 1 = 1, and `cbn_code_eq lam lam`
  (`.v` 1980–1981; `ml` 1420–1421) is `cbn_same_id` (`.v` 293–294), true. So `cbn_same_code_cells … 0 [x1] [x2]`
  runs (`.v` 2687; `ml` 3273). At position 0 (`.v` 2702; `ml` 3291), `cbn_slot_same x1 x2` (`.v` 2591–2595) is false:
  one slot is inline, or the two addresses differ. `noccur_between 0 1 (tLambda _ Prop (tRel 1))` is false too
  (`pcuic/theories/PCUICAst.v` 376–379: under the binder, `tRel 1` at k = 1 is in [1, 2)). So `cbn_conv_slot Conv x1
  x2` runs (`.v` 2705; `ml` 3293).
- `P11.inline-inline`: the inline/inline arm (`.v` 2606–2613; `ml` 3142–3170) runs `cbn_conv_same_code` on two empty
  environments with one code of `Prop`. That is true with no cell to compare (`.v` 2697). It answers true at `.v` 2612
  and runs no `cbn_conv_eval`.
- `P11.address-inline`: the arm of an address slot against an inline slot (`.v` 2615; `ml` 3141) runs `cbn_conv_eval`
  (`.v` 2619–2634; `ml` 3171). `cbn_eval_slot` forces the address (`.v` 2259–2264, then `cbn_force`'s `CbnCDone` at
  2230; `ml` 1816) and evaluates the inline slot in place (`.v` 2265), a sort with an empty stack: `CbnVOpen` (`.v`
  2400–2402; `ml` 2142). `cbn_conv_value` on the two `CbnVOpen` of one code and two empty environments is true (`.v`
  2927; `ml` 3944). `cbn_same_code_cells` then ends with both lists empty (`.v` 2707, 2697).
- `P11.inline-address`: the same as `P11.address-inline`, mirrored, through the arm of an inline slot against an
  address slot (`.v` 2615; `ml` 3144).
- `P11.direct`: `cbn_whnf` on each code of `Prop` gives `CbnVOpen` (`.v` 2400–2402; `ml` 2728). `cbn_conv_value`
  runs `same` on two empty environments; whichever way `cbn_code_eq` answers for the two entries, no slot is compared.
- `P11.address-address-control`: at position 0, two distinct addresses take the unequal-address arm (`.v` 2604–2605;
  `ml` 3137–3140). There, with the probe on, the observer runs before F's tail call of `cbn_conv_eval`. It reads two
  `CbnCDone` cells: one visit, `done/done`. `cbn_conv_eval` then forces both cells and compares the two `CbnVOpen` of
  one code, as in `P11.address-inline`: true.

`cbn_conv_slot` runs once in each closure case, on position 0. Only the control reaches the unequal-address arm, and
its one visit shows that this construction reaches `cbn_conv_slot` on position 0. So the three inline cases' 0 visits
come from the arm they take, not from skipping the slot.

The refused conversions use an oracle that answers one ordinary error. Their terms are, in a context with
`f : Prop -> Prop`: `f (id Prop)` against `f (id (Prop -> Prop))`, and `A2 H Prop` against `A2 (id H) (Prop -> Prop)`,
with `A`, `A2` constants without body and `H := A (id Prop)`. Counter presets and fault injection live only in the
harness's support module, `preforce_support.ml`: a preset calls `Bet2428_probe.preforce_set` before an observer call,
and an injection runs from OCaml 4.14's allocation profiler (`Gc.Memprof`, every word sampled) at the observer's own
first allocation. Neither adds a flag or a branch to the observer's path. The harness fails when an injection did not
run inside the observer, or when `Sys.Break` did not come out of it.

After the rows, two actual `MetaRocq SafeCheck` controls run, each `rocq compile -native-compiler no <control>.v` in
the capture directory, with the probe on and then off:

| Control | Declaration | Why |
| --- | --- | --- |
| `control_positive` | `bet2428_h := S (bet2428_big bet2428_k)`; `bet2428_positive : (bet2428_h, 0) = (bet2428_h, 1 - 1) := eq_refl` | the candidate positive control: each side has its own cell for `bet2428_h`, and forcing each one evaluates `bet2428_h`'s one code, so the machine compares two suspensions of `S`'s argument with one code ID and one empty environment. Its `decl-end` must show a `free_same_id` visit; else the control is replaced by one that reaches the site. |
| `control_blind` | `bet2428_blind : (bet2428_big bet2428_k, 0) = (bet2428_big bet2428_k, 1 - 1) := eq_refl` | the separate-root blind-spot control: each side writes the argument itself, so its two suspensions have two roots' codes. It is not assumed positive. |

All captured contents are synthetic, never r188 text. In `CAPTURE_DIR` (default `/scratch/out/preforce-probe`) the
target writes `<row>.stdout`, `.stderr`, `.exit` and `<row>.off.stdout`, `.off.stderr`, `.off.exit` for each row; the
copy `<control>.v` and the same six files for each control; `commands.txt`, each command line as it runs, in order;
`source-sha256.txt` before any run; and `raw-sha256.txt` after the last run. It removes each control's `.vo`,
`.vok`, `.vos`, `.glob` and `.aux`. It fails (make's exit 2), keeping every file, when a run exits otherwise than 0,
a row's stdout differs with the probe off or a probe-off row writes stderr, a control's stdout differs with the probe
off or its stderr without the probe lines differs, `P12-pending.stderr` has no `"pending":true`, the
`decl-end` of `control_positive.bet2428_positive` has no `free_same_id` above 0, or a hash cannot be written.
`bench/test_preforce_probe.py::test_preforce_class_inventory` requires these real captures of every row P1–P12 in the
private fixture store's `probe/preforce-v4/` and fails, naming each missing one, until they are there.

## Where the hooks are

`safechecker-plugin/clean_extraction.sh` runs `python3 probe_patch.py src` after the extraction and on each later
build. Each rewrite replaces one text of F's extraction that must be found exactly once in its file (or its result
once, in a tree already patched: then the patch writes nothing and prints `already made`). Any other count refuses.
So does a file in which some rewrites are made and others are not, and a tree in which some files are patched and
others are not, such as a patched `pCUICCallByNeedEta.ml` beside an unpatched `pCUICCallByNeedEta.mli`. The machine
rewrite also requires the declaration `type cbn_why` with exactly its ten constructors, which its `match` lists. A
refusal names its reason and writes no file, and the build stops. `bench/test_probe_patch.py` runs the patch over F's
real extracted files (`BET2428_EXTRACTED_SRC`, each file pinned by its sha256), and fails, never skips, without them.
The rewrites, in their order:

| File | Function | Rewrite (name printed by `probe_patch.py`) | Hook |
| --- | --- | --- | --- |
| `safeTemplateCheckerEta.ml` | `infer_and_print_template_program` | phases translation and checking | `Bet2428_probe.phase` around `trans_program p` and `infer_translated_program` |
| `pCUICSafeCheckerEta.ml` | `check_wf_decls` | declaration start, steps and end | `decl_start` and `fresh_done` around `check_fresh`; `decl_step` before `make_abstract_env_ext`, `check_wf_decl` and `check_prim_op_decl`; `decl_end` on the bind chain's result |
| `pCUICTypeCheckerEta.ml` | `convert` | conversion stages and outcome | `conv_begin t0 u`, `conv_to_machine`, `conv_to_oracle`, then `conv_ok`, `conv_refused_fuel t0 u` or `conv_refused t0 u t' u'` |
| `pCUICCallByNeedEta.ml` | `cbn_run` | machine answer, reason and steps | `machine_ok b cbn_steps s.cbn_st_steps`, or `machine_fail` with the reason's name and, for `CbnWSteps` only, `Some cbn_steps` |
| `pCUICCallByNeedEta.ml` | `cbn_tick` | machine steps so far | `if Bet2428_probe.on then Stdlib.incr Bet2428_probe.machine_ticks;` at the start of the `Npos p` branch: one test and one increment for each allowed step, no allocation |
| `pCUICCallByNeedEta.ml` | `cbn_delta` | stuck machine: an axiom in the memo | `machine_stuck kn` |
| `pCUICCallByNeedEta.ml` | `cbn_delta` | stuck machine: a constant with no body | `machine_stuck kn` |
| `pCUICCallByNeedEta.ml` | `bet2428_preforce_observe` (new) | pre-force census observer | the observer's definition, between the last arm of `cbn_slot_same` and `cbn_conv_term`; the text to rewrite spans both, through the first lines of `cbn_conv_slot`, so an extraction where they are apart or in another order refuses |
| `pCUICCallByNeedEta.ml` | `cbn_conv_term` | pre-force census visit | on `cbn_conv_slot`'s unequal-address arm, `if Bet2428_probe.on then bet2428_preforce_observe a1 a2 s;` before the arm's unchanged tail call `cbn_conv_eval d0 lvl le x1 x2 rs s` |
| `pCUICCallByNeedEta.mli` | `bet2428_preforce_observe` (new) | pre-force census observer signature | `val bet2428_preforce_observe : cbn_haddr -> cbn_haddr -> cbn_state -> unit` after `cbn_slot_same`, for the native harness |
| `pCUICSafeReduceEta.ml` | `_reduce_stack` | stuck reducer: no denotation | `reducer_stuck Prim_no_denotation c` |
| `pCUICSafeReduceEta.ml` | `_reduce_stack` | stuck reducer: an argument not a literal | `reducer_stuck Prim_not_literal c` |
| `pCUICSafeReduceEta.ml` | `_reduce_stack` | stuck reducer: fewer arguments than the arity | `reducer_stuck Prim_partial c` |
| `pCUICSafeReduceEta.ml` | `_reduce_stack` | stuck reducer: an axiom | `reducer_stuck Axiom c` |

Each hook is a statement of type `unit` placed before the expression it precedes, or a function that returns its
argument (`phase`, `fresh_done`). The value that each function returns is the value that F's extraction returns.

`bench/test_probe_patch.py` also scans OCaml brackets outside nested comments, strings and character literals.
Each rewrite must preserve its original bracket balance and lowest depth. F's complete files and their patched
copies must have balanced brackets and every top-level phrase at depth zero, as many as in F's file plus the
observer's. Dropping one `)` from a rewrite must fail these checks; the test includes the missing `)` in the
declaration rewrite that made the `cd5d0867` build fail. These are lexical checks, not an OCaml parser or
typechecker: the H1 build compiles and links the patched files.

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

