# PROBE.md: BET-2428 diagnostic event formats

## Format 6: P2 direct finite-fuel portfolio (`bet-2428/p2-direct`)

This is the frozen P2 wire contract from BET-2428 plan v59, P2.5–P2.7 and P2.11.
`safechecker-plugin/src/bet2428_probe.{ml,mli}` and `probe_patch.py` observe the real
five-stage checker. `probe_read.py` owns strict decoding; `p2_measure.py` owns the
G1 milestone analysis. Format 6 is not a P1 shadow measurement or a shipping authorization.
The format-2–5 and P1 documentation below is historical and remains separate.

### Framing, controls and header

Each event is one flushed stderr line prefixed with `BET2428-PROBE ` and followed by
one JSON object. Every event has `ev`, a monotone integer `seq`, finite nonnegative
Unix wall seconds `t`, and boolean `observer_fault`. The header is the first event,
with exactly these fields:

| Field | Type | Required value or meaning |
| --- | --- | --- |
| `ev` | string | `"probe"` |
| `seq` | int | `0`; subsequent events advance the stream sequence |
| `t` | float | Finite nonnegative Unix wall seconds |
| `observer_fault` | bool | `true` invalidates diagnostic evidence |
| `format` | int | `6` |
| `pid` | int | Positive process ID |
| `ocaml` | string | Nonempty OCaml runtime version |
| `capture` | bool | True only under `BET2428_CAPTURE=1`; refused by `p2_measure.py` |
| `all` | bool | Effective `BET2428_PROBE_ALL=1` |
| `short_steps` | nonnegative int | `1000000` in benchmarks; effective capture override otherwise |
| `bounded_conv_fuel` | nonnegative int | `1278` |
| `bounded_red_fuel` | nonnegative int | `1760` |
| `full_steps` | nonnegative int | `4000000000` |
| `full_conv_fuel` | nonnegative int | `4611686018427387904` (`2^62`) |
| `full_red_fuel` | nonnegative int | `4611686018427387904` (`2^62`) |
| `idx_base` | int | `0` |
| `key_meaningful` | int | `1000` |
| `key_total` | int | `100000` |

Only `BET2428_PROBE=1` enables observation. `BET2428_PROBE_ALL=1` prints every conversion
when observation is enabled. `BET2428_CAPTURE_SHORT_STEPS` is a capture-only nonnegative
decimal machine integer, not a benchmark parameter. An explicit value without
`BET2428_CAPTURE=1`, or an empty, signed, fractional, nonfinite, malformed or overflowing
value, fails at startup, including with observation off. Unset uses the extracted budget;
the format-6 header records its effective integer value, not null.

The benchmark domain is the singleton `(b, D_c, D_r) = (1000000, 1278, 1760)`.
There are no P1 CPU-cut or shadow controls in this protocol.

### Five stages and transitions

The stage ordinal used in emission rules is the index in this ordered tuple:

| Ordinal | Stage | Acceptance | Continue only on |
| --- | --- | --- | --- |
| 0 | `syntactic` | `equal` | `different` → `short-machine` |
| 1 | `short-machine` | `CbnYes` | `CbnNoRule` or `CbnFail` → `bounded-oracle` |
| 2 | `bounded-oracle` | `accepted` | `error` or `fuel` → `full-machine` |
| 3 | `full-machine` | `CbnYes` | `CbnNoRule` or `CbnFail` → `full-oracle` |
| 4 | `full-oracle` | `accepted` | Terminal: `accepted`, `error` or `fuel` |

Keep both oracle identities and both full-default fallbacks. A bounded error does not
establish non-convertibility and cannot become an immediate refusal. Only the final
full-oracle error determines an oracle refusal and its original fuel site.

### Exact attempt object: 20 fields

Every completed or active attempt has the following nine common fields and eleven
oracle fields. No field is omitted.

| Common field | Type and meaning |
| --- | --- |
| `stage` | One of the five stages; `bounded-entry` only inside its capture-only event |
| `budget` | Nonnegative int for either machine stage; null otherwise |
| `answer` | Null while active. Syntactic: `equal` or `different`; machine: `CbnYes`, `CbnNoRule` or `CbnFail`; oracle: `accepted`, `error` or `fuel` |
| `why` | Null while active or without a reason; actual `cbn_why` string for `CbnFail`; fuel-site string for `fuel` |
| `seconds` | Finite nonnegative float, this attempt's wall seconds |
| `cpu_s` | Null for syntactic; finite nonnegative float otherwise |
| `minor_words` | Null for syntactic; finite float otherwise |
| `major_words` | Null for syntactic; finite float otherwise |
| `steps` | Nonnegative int for a machine when known, including live ticks in `gc.active_attempt`; null when unknown or non-machine |

The oracle fields are null for `syntactic`, `short-machine` and `full-machine`.
They are populated for `bounded-oracle`, `full-oracle` and `bounded-entry`, with the
two active-result booleans remaining null until the attempt finishes:

| Oracle field | Type and meaning |
| --- | --- |
| `conv_fuel_bound` | Nonnegative int, supplied conversion-fuel bound |
| `red_fuel_bound` | Nonnegative int, supplied reduction-fuel bound |
| `conversion_depth` | Nonnegative int, maximum depth of `FuelS` taken; zero if none |
| `reduction_depth` | Nonnegative int, maximum depth of `FuelS` taken in any single reducer entry; zero if none |
| `conversion_units` | Nonnegative int, total conversion `FuelS` steps |
| `reduction_units` | Nonnegative int, total reduction `FuelS` steps across all reducer entries |
| `conv_fuel_o_hits` | Nonnegative int, conversion `FuelO` hits |
| `red_fuel_o_hits` | Nonnegative int, reducer `FuelO` hits |
| `red_entry_resets` | Nonnegative int, reducer entries initialized with fresh `rfu` |
| `nested_fuel` | Null while active; otherwise true iff `answer == "fuel"` inside a structured `ConversionError` wrapper, false otherwise |
| `caught_exhaustion` | Null while active; otherwise true iff `answer == "accepted"` and `conv_fuel_o_hits + red_fuel_o_hits > 0`, false otherwise |

### Real finite-fuel observation

The extracted wrapper `PCUICFuelEta.bet2428_observe_fuel` returns the supplied fuel's exact
`FuelO`/`FuelS` structure and the oracle's original result: each call of a returned thunk
calls the original thunk once. It never substitutes unbounded fuel for `FuelO`, supplies an
extra successor, restarts conversion fuel in a child, or implements a CPU cut. The root has
depth one. Every taken `FuelS` is one unit at its depth; every request that finds `FuelO` is
one hit at its depth. Siblings share predecessors: this is a depth bound, not a global
decrementing work allowance. The wrapper records only the successors of a root, from depth
two; the root is recorded where its consumer takes it, by `PCUICFuelEta.bet2428_fuel_root`.
`isconv_full_fuel` takes the conversion root at once, so the conversion entry records it.
Each reducer entry restarts with the one wrapped `rfu` and records its root once, at depth
one (or one `FuelO` hit), with `red_entry`; `red_entry_resets` counts those entries. Thus
an oracle that never enters the reducer has zero reduction depth, units and hits, and no
recorded depth exceeds its units.

An oracle can encounter `FuelO`, catch its error and genuinely succeed through another
path. The wrapper preserves that success and reports `caught_exhaustion:true`; it never
cuts or overrides the result after seeing exhaustion. Counters distinguish successful
`FuelS` units from `FuelO` hits. Full-oracle attempts observe the actual two default
fuels, not the bounded pair. Observation off preserves the original computation.

### Extracted hooks (`probe_patch.py`)

`clean_extraction.sh` runs `probe_patch.py src --snapshot-clean "$BET2428_CLEAN_SNAPSHOT"`
after module renaming and template-duplicate removal. The patch first validates every
rewrite of every file: each text it rewrites is found exactly once, inside the one
top-level definition it names, and every required declaration (the `cbn_why` constructor
list) exactly once. A missing, doubled, misplaced or partly patched text, or an unreadable
file, refuses the whole plan, writes nothing and exits 1. A second run reports `already
made` and writes nothing. The clean snapshot holds the 18 unpatched files of
`extraction_compare.py`'s `P2_BASE_STEMS`, including `pCUICSafeReduceEtaBridge` and
`safeTemplateCheckerEtaConv`, which no rewrite changes; it is written from the
unpatched modules before any patched module is installed, and later runs preserve it.
Every anchor is C's real extraction (73e5410b24d2, H1 build attempt `8111199729cf`);
F's extraction refuses at `cbn_run_budget`, which F lacks.

With observation off (`Bet2428_probe.on = false`) every solver site evaluates its original
extracted expression with its original arguments, in the `else` branch of a test of
`Bet2428_probe.on` (or of `Bet2428_probe.oracle_active ()`, false when off): no fuel is
wrapped and no key is computed. The short budget passes through
`Bet2428_probe.short_budget`, which returns the extracted `cbn_short_steps` itself unless
`BET2428_CAPTURE=1` and `BET2428_CAPTURE_SHORT_STEPS` are set (the capture-only override,
applied off too for verdict parity). The other hooks below test `on` themselves.

| Module and function | Hook |
| --- | --- |
| `pCUICTypeCheckerEta.convert` entry | `conv_begin t0 u`, then the extracted decision tree inside `match begin … end` |
| `convert`, stage 1 | `conv_to_machine` with `short_budget cbn_short_steps`, then `cbn_conv_budget` at that budget |
| `convert`, after stage 1 closes | `oracle_key le Γ t u`, once per conversion and only when on; its `let` spans the bounded and full oracle stages |
| `convert`, stage 2 | `run_oracle ~stage:2 ~key` around `oracle_conv_bounded` at `bounded_oracle_conv_fuel`/`bounded_oracle_red_fuel`; bounds `bet2428_fuel_bound` of the extracted `bounded_oracle_conv_fuel_N` (1278) and `bounded_oracle_red_fuel_N` (1760) |
| `convert`, stage 3 | `conv_to_full_machine PCUICCallByNeedEta.cbn_steps` (4e9, the steps of the `cbn_init` state that `cbn_conv` runs) before `cbn_conv` |
| `convert`, stage 4 | `run_oracle ~stage:4` with the same key around `oracle_conv`; both bounds `bet2428_fuel_bound PCUICFuelEta.checker_fuel` (2^62, int64) |
| `convert`, after the outer `None` arm | `conv_ok`, `conv_refused_fuel t u`, `conv_refused t u t' u'` (the `NotCumulSmaller` whnf terms), `conv_abort`; an exception calls `conv_abort` and is raised again with its raw backtrace |
| `pCUICFuelEta` (`.ml` and `.mli`) | `bet2428_fuel_bound : coq_N -> int64`, `bet2428_fuel_root : bool -> fuel -> unit`, `bet2428_observe_fuel : bool -> fuel -> fuel`; they record only while `oracle_active ()` |
| `pCUICSafeConversionEta.isconv_term_fuel` | while `oracle_active ()`: `bet2428_fuel_root true cfu`, then `isconv_fuel` with `bet2428_observe_fuel true cfu` and `bet2428_observe_fuel false rfu`. This is the one entry of the bounded oracle, the harness's `capture_bounded_entry` (both through `eta_oracle_conv_bounded`) and the full oracle (through `isconv_term`) |
| `pCUICSafeReduceEta.reduce_stack_with` | while `oracle_active ()`: `red_entry ()` and `bet2428_fuel_root false f`, once per reducer entry |
| `pCUICCallByNeedEta.cbn_run`, `cbn_run_budget` | `machine_begin` with the state's actual steps after both roots; `machine_ok` or `machine_fail` with the actual `cbn_why` (steps only for `CbnWSteps`) |
| `pCUICCallByNeedEta.cbn_tick` | `machine_ticks` incremented for each allowed step, only when on |
| `pCUICCallByNeedEta.cbn_delta`; `pCUICSafeReduceEta._reduce_stack` | `machine_stuck`; `reducer_stuck` with its `reducer_stop` |
| `safeTemplateCheckerEta.infer_and_print_template_program`; `pCUICSafeCheckerEta.check_wf_decls` | `phase` translation/checking; `decl_start`, `fresh_done`, `decl_step`, `decl_end` |

`run_oracle` receives the extracted `conv_error_fuel` as its fuel-site function; its nested
predicate is true only when the error is not a top-level `ConvNotEnoughFuel` but
`conv_error_fuel` finds a site. P1's shadow execution, CPU cut and counting-fuel factories
are not written. `bench/test_probe_patch.py` checks these placements and off branches
against C's real extraction; H1's build is the first type check and link of the result.

### `convert`: complete identity, including sub-second oracle calls

Emit a completed conversion whenever
`all || refused || s >= 1.0 || stage >= 2`.
Thus every conversion reaching `bounded-oracle` or `full-oracle` is printed even below
one second. The exact keys are:

```text
ev seq t observer_fault decl pos idx key stage result fuel s attempts
syntactic_s machine_s oracle_s lhs_head rhs_head lhs_whnf_head rhs_whnf_head
```

`ev` is `convert`. `decl`/`pos` identify the open declaration or are null outside one;
`idx` counts all conversion entries from zero, including unprinted entries.
`key` is null below stage 2 and an int at stage 2 or later:
`Hashtbl.hash_param 1000 100000 (le, Gamma, t, u)`.
Keep `decl`, `pos`, `idx` and the ordered attempt identity; a bounded hash is not proof
of equal inputs or a reusable answer.

`stage` is the final reached stage. `result` is `ok` or `refused`; `fuel` is boolean.
`s` is the whole conversion's solver wall seconds, including all preceding attempts.
`attempts` contains completed attempts for stages `0..stage` in order.
`syntactic_s` is a float; `machine_s` is null below stage 1 and otherwise the sum of
machine wall seconds. `oracle_s` is null below stage 2 and otherwise the sum of
bounded-oracle and, when reached, full-oracle wall seconds. The four head fields retain
the format-5 original/refusal-diagnostic meanings. There is no `shadow` field.

### `gc`, phase and declaration events

Format 6 retains the format-5 `gc` structure without `shadow`. In particular:

- `decl_conv.decided` and `decl_conv.stage_s` use all five format-6 stage keys.
- `conv_stage` is null or one of the five stage names.
- `attempts` contains only completed attempts, in stage order.
- `active_attempt` is null or the current open stage's 20-field attempt object.
  It contains live elapsed `seconds`, `cpu_s`, word deltas and machine ticks, not only
  the last completed machine's steps. An active oracle also has live fuel bounds,
  depths, units, `FuelO` hits and `red_entry_resets`. Its `answer`, `why`,
  `nested_fuel` and `caught_exhaustion` are null.

An unfinished snapshot is elapsed work, not a completed attempt or a prediction of
the work after a cap. Preserve missing ends as unknown. `phase`, `decl-start` and
`decl-end` keep their format-5 fields; `decl_conv`, `conv` and `outside.conv` aggregates
use the five new stage keys in `decided` and `stage_s`.

### `bounded-entry`: native captures only

Only a stream whose header has `capture:true` may contain `ev:"bounded-entry"`.
Its exact keys are:

```text
ev seq t observer_fault mode sample pb oracle
```

`mode` is `bounded-entry`, `sample` is a nonempty string, and `pb` is `Conv` or `Cumul`.
`oracle` is a completed attempt with `stage:"bounded-entry"` and all eleven oracle
fields populated. These are direct real `oracle_conv_bounded` captures for
`P2-R5-bounded`, `P2-R8` and B01–B14, not evidence that `convert` reached every stage.
The B09/B10 sample named `full` observes the real full oracle with both default
fuel bounds through this same capture-only measurement API.
`p2_measure.py` refuses
bounded-entry events and capture-mode streams in benchmarks.

### Native capture inventory and exact C-versus-D extraction

Only H1 build/tester Jobs run native capture commands, never the shared issue pod:

```sh
BET2428_PROBE=1 BET2428_PROBE_ALL=1 make -C bench/schedule_probe capture CAPTURE_DIR=/scratch/out/schedule-probe
BET2428_PROBE=1 BET2428_PROBE_ALL=1 make -C bench/schedule_probe capture-gc GC_CAPTURE_DIR=/scratch/out/schedule-probe-gc
BET2428_PROBE=1 BET2428_PROBE_ALL=1 make -C bench/schedule_probe capture-guarded CAPTURE_DIR=/scratch/out/schedule-probe-native
BET2428_PROBE=1 BET2428_PROBE_ALL=1 make -C bench/schedule_probe capture-timeout TIMEOUT_CAPTURE_DIR=/scratch/out/schedule-probe-timeout
```

For `capture-timeout`, build.sh's `optional_timeout_capture` exports `BET2428_TIMEOUT_UPLOAD_PREFIX`,
`BET2428_TIMEOUT_READBACK_URI` and `BET2428_TIMEOUT_CORE_REFERENCE` and downloads `job-created.json`
into the capture directory before that command; run bare, the command refuses without the upload prefix
and leaves every row unrun without the readback.

The P2 capture Makefile runs `P2-R1`, `P2-R2`, `P2-R3`, `P2-R4a`,
`P2-R4b-direct`, `P2-R4b-nested`, `P2-R5`, `P2-R6`, `P2-R7-direct`,
`P2-R7-nested` and `P2-R9` through the schedule. `P2-R5-bounded`, `P2-R8` and
`B01`–`B14` call the bounded entry directly. `capture` runs all but the six guarded
rows below; `capture-guarded` runs those. Every row runs at both `Conv` and `Cumul`
with a `.off` twin. Completed witnesses require identical checker stdout and exit,
and empty off stderr. An off command that is cut or unrun is not a parity witness.
Keep the production-default `tiny.v` SafeCheck, identity captures,
`sampling-ok`/`sampling-fail` negative fault captures, and startup refusal captures
for invalid or uncaptured `BET2428_CAPTURE_SHORT_STEPS`.

`capture-gc` runs `gc-short:31.6`, `gc-bounded-oracle:36`, `gc-full:33` and
`gc-full-oracle:36`. Each mode runs to completion under a 120-second ceiling and
under its listed cap. Inspect actual live attempts in both oracle stages and after
both oracle-to-machine and machine-to-oracle fallback transitions; exit 124 alone
does not prove the intended stage was open. These deliberate waits are not benchmarks.

Every `./schedule_probe.exe` command of `capture` and `capture-gc` runs at the stack the
grade's measurement runner gives the checker, 16 GiB soft and hard (BET-59's condition 2;
`native_capture.STACK_BYTES`, the Makefile's `NATIVE_STACK_BYTES`): each row and its `.off`
twin, every startup control, the refused ones included, identity, sampling, and each GC
mode's end and cap run. The Makefile's `capture_native` runs the command, unchanged, as
COMMAND in:

```text
prlimit --stack=17179869184:17179869184 bash -c 'printf "stack_soft_bytes=%s\nstack_hard_bytes=%s\n" ... > "$1" && shift && exec "$@"' native-stack STEM.limits.txt COMMAND
```

The shell records the effective soft and hard stack, one `name=value` line each, in
`<stem>.limits.txt` before it executes COMMAND, and `commands.txt` records the whole
command. A GC run's `timeout --foreground --kill-after=5 LIMIT` stays inside COMMAND, so its
limit, its exit 124 and both expected exits are unchanged. make, the compile and link of
`schedule_probe.exe`, tiny.v's `rocq compile` (which has no limits file) and the
`capture-timeout` rows keep the stack they inherit, `harness_env`'s unlimited one.

A native command of `capture` or `capture-gc` that exits nonzero with OCaml's exact line
`Fatal error: exception Stack overflow` as a whole line of its stderr is a **stack cut**
(option A under plan v70: a stack overflow in any native row is a cut of kind `stack`):
`probe_read.STACK_OVERFLOW_LINE`, the line `classify_portfolio_row` matches for a guarded
row, which the Makefile's `STACK_OVERFLOW_LINE` repeats under a test. A stack cut does
not fail its target. `capture_native` appends its stem to the folder's `stack-cuts.txt`
(one stem per line in the order they ran; the target creates it empty), and its
`.stdout`, `.stderr`, `.exit` and `.limits.txt` are kept and hashed like any other.
Every other exit meets its call site's policy as before: a row, off twin, identity or
sampling command that exits 2 without the line, or with another text, fails the target;
so does a startup control or a GC end or cap run with an unexpected exit and no line.
The line in a command that exits 0 is no cut. Parity of a row with its `.off` twin
compares their stdout only when neither is cut, since a stack cut has no witness; the
twin's stderr must still be empty unless the twin itself is cut. A stack cut is no
witness anywhere, and each one is a report trigger to the architect before any preflight
Job, as a cut guarded row is.

Retain every `.stdout`, `.stderr`, `.exit`, `.limits.txt`, `stack-cuts.txt`, `tiny.v`,
`commands.txt`, `source-sha256.txt` and `raw-sha256.txt` from the same immutable build
attempt; `raw-sha256.txt` hashes each limits file and the stack-cut list too.
The source inventory includes both interfaces and implementations of
`pCUICSafeReduceEtaBridge` and `safeTemplateCheckerEtaConv`, as well as the other
changed checker modules, patcher, harness, Makefile and observer pair.

Before publication, build.sh's P2 `python-checks` runs
`bench/test_probe_read.py::test_format6_capture_limits` over the two folders it has just
written (`BET2428_FORMAT6_CAPTURE`, `BET2428_FORMAT6_GC_CAPTURE`); a refusal fails the
build (exit 38). The node applies `probe_read.read_capture_limits(folder)`: each file that
`raw-sha256.txt` lists must be of its listed sha256; each stem of a listed `.exit` file but
`tiny` is a native command, whose `.stdout`, `.stderr` and `.limits.txt` must be listed and
whose limits file must be exactly `stack_soft_bytes=17179869184` and
`stack_hard_bytes=17179869184`, a stack cut's included; a limits file of no native command,
tiny's included, is refused too. `stack-cuts.txt` must be listed and name, once each,
exactly the native commands that exit nonzero with the line: a listed stem whose stderr
lacks it or that exits 0, a listed stem of no native command, and an unlisted overflow are
refused. Each refusal names the stem or `stack-cuts.txt`. It reads no probe line; the
historical format-2–5 folders have no limits file and keep their own readers.

Then the same phase runs `probe_read.write_stack_cuts` over `$OUT`
(`PYTHONPATH="$PWD/bench" uv run --no-project python`): it reads both folders again with
`read_capture_limits` and writes the core's record of every stack cut by name,
`stack-cuts.json` (`{"schedule-probe": [...], "schedule-probe-gc": [...]}`, each list
sorted, in `probe_read.stack_cut_bytes`'s one form), and prints one report-trigger line
`stack cut: <folder> <stem>` for each into `build.log`. The phase passes with stack cuts
and fails with exit 38 for a list the reader refuses. `stack-cuts.json` is a core artifact:
`complete.json` lists it and `core-sha256.txt` hashes it at `/scratch/out/stack-cuts.json`.
A core whose `stack-cuts.json` lists any stack cut is no full pass.

#### Guarded native oracle rows (plan v66)

These captures, not Rocq evaluation, establish the real-oracle answers on the eta,
R8/R9 and B09/B10 pairs. `FixtureExport.v` calls the current typed fixtures; it
does not extract references to the removed computational lemmas.

| Row | Native command after the common guard | Required evidence |
| --- | --- | --- |
| `P2-R5` (`schedule`) | `./schedule_probe.exe P2-R5 PB main` | `convert` on the eta pair in `schedule_eta_Γ`, error-only bounded field, real full oracle at F's `default_fuel`; both machines `CbnNoRule`, bounded ordinary error, full acceptance, final `Checked` |
| `P2-R5-bounded` (`bounded-entry`) | `./schedule_probe.exe P2-R5-bounded PB main` | Direct real bounded entry on the same pair at 1278/1760; retain its actual success, ordinary error, or direct/nested fuel error |
| `P2-R8` (`bounded-entry`) | `./schedule_probe.exe P2-R8 PB main` | Real bounded entry on `r8_t`/`r8_u` in `ignore_X` at 32/5; positive inner `FuelO` hits and returned success in the same attempt |
| `P2-R9` (`schedule`) | `./schedule_probe.exe P2-R9 PB main` | Real bounded oracle on `r9_t`/`r9_u` in `r9_X` at 1278/1760; ordinary error, inner-hit counters (zero allowed), ordered full-machine/full-oracle fall-through, final `Checked` |
| `B09`/`B10` (`bounded-entry`) | `./schedule_probe.exe Bxx Conv search` | All reduction fuels 0..127, conversion fuel 128; actual answers and the first successful, positive K. No success, or K=0, is a failed witness, never a default K |
| `B09`/`B10` boundary | `./schedule_probe.exe Bxx PB SAMPLE K` | `SAMPLE` is `K-1`, `K`, `K+1`, `default` or `full`. The first four use conversion fuel 128; `default` uses F's default reduction fuel. `full` calls the real full oracle with both defaults. `K-1` must return the site's direct fuel error; the other four must accept |

`PB` is `Conv` or `Cumul`. Both problems use the site's recorded **Conv** search K.
Each search, boundary command and `.off` twin is a separate guarded process; their
exit, process CPU/wall seconds, effective limits and raw outputs are retained.
Format-6 attempt records also retain each oracle's CPU/wall seconds, answer and fuel
observations. The off twin disables only `BET2428_PROBE`/`BET2428_PROBE_ALL`; it is
not a second observed oracle trace.

`capture`'s exit covers only its own rows, the startup/identity/sampling controls,
their parity and `raw-sha256.txt`, never a guarded row. The six rows run through
`capture-guarded` (`schedule_probe/native_capture.py`) only after D's core publication:
build.sh's `p2_native_rows` starts it once `capture`, `capture-gc`, the core Python
checks, the rest of the core build and the immutable `complete.json` are done, and
`optional_timeout_capture` follows it. A cut, unrun or unexpected guarded row is a
report trigger, not a build failure, so it cannot stop the publication of D's build
archive; and up to 60 commands of 600 seconds no longer stand between the deadline and
the core's remaining steps and archive upload. That publication already holds
`metarocq.tar.gz`, every earlier capture output and the core's `stack-cuts.json`, hashed
in `core-sha256.txt`.
Before R5, the runner's checkpoint downloads that `complete.json` and the attempt's
`core-sha256.txt`, keeps them as `core-complete.json` and `core-sha256.txt`, and records
in `before-native.json` the reference, the attempt it names, its commit, the
`metarocq.tar.gz`, `schedule-probe/raw-sha256.txt` and `stack-cuts.json` SHA-256 values and,
as `stack_cuts`, the core's stack-cut record; it uploads no archive. It reads that record
where main left it (`BET2428_NATIVE_STACK_CUTS`, `$OUT/stack-cuts.json`), with no further
transfer, and it must have the published `core-sha256.txt` digest and
`probe_read.read_core_stack_cuts`'s form. Each stack cut of the core is a report trigger
`stack cut: <folder> <stem>` at the head of `native-report.json`'s triggers, and
`capture-guarded` then exits 1 even when every guarded command is a witness: such a core is
no full pass.
The retained reference must pass `publication.check_reference`, the one rule
`publication.resolve` also applies (exact keys, format 1, a full commit, the `build.json`
marker, a safe attempt and a sorted, duplicate-free file list holding `build.json`,
`metarocq.tar.gz`, `metarocq.tar.gz.sha256` and `build.log`), with the build's commit
(`BET2428_NATIVE_EXPECTED_COMMIT`, which `p2_native_rows` sets to `COMMIT` and
`native-context.json` records), and must list `core-sha256.txt`,
`schedule-probe/raw-sha256.txt` and `stack-cuts.json`. A missing, unreadable or malformed
core reference or stack-cut record, a record of other bytes than the published one, a
reference of another commit or a missing expected commit leaves every guarded command
unrun with that reason, as does a checkpoint upload failure. `p2_native_rows` sets
`BET2428_NATIVE_UPLOAD_PREFIX` (`<output>/native-captures/<pod>`),
`BET2428_NATIVE_CORE_REFERENCE` (`<output>/complete.json`),
`BET2428_NATIVE_EXPECTED_COMMIT`, `BET2428_NATIVE_STACK_CUTS` and
`BET2428_NATIVE_READBACK_URI`, downloads the manager create readback into
`schedule-probe-native/job-created.json`, and records and uploads the target's
`capture.exit` and `capture.log`; that exit never changes the Job's exit. No native
command is allowed to use an unknown Job clock. `p2_native_rows` and
`optional_timeout_capture` run after main's subshell has ended, so each enters main's
harness environment again (`harness_env`: no stack limit, the opam `harness` switch,
its `bin` first on `PATH`, `COQBIN` and `COQEXTRAFLAGS=-native-compiler no`) before
its `make`; when opam cannot give that environment, the phase runs no `make`,
records exit 13 and the reason in its `capture.exit` and `capture.log`, and uploads
them as usual. The `make` and its compile steps keep that unlimited stack; each guarded
command then runs at its own 16 GiB stack (below).

Before **every** command the runner reads `/sys/fs/cgroup/memory.current`. A missing,
empty, unreadable, malformed or greater-than-34359738368 value refuses the start;
equality is allowed. The runner recomputes the conservative time left with
`timeout_path.job_clock`/`row_window`: a command starts only when the current time
(rounded up) + `ROW_LIMIT` + `NATIVE_TAIL` + `TIMEOUT_NEED` is at most
creationTimestamp (fractional second floored) + activeDeadlineSeconds, and
`native-context.json` records the three terms. `native_capture.py` derives the last two
from `timeout_path` and its own bounds, where every transfer ends within 30 s (TERM at
25 s, KILL 5 s later). `NATIVE_TAIL` (425 s) bounds the time from the TERM at `ROW_LIMIT`
of the last command that starts to the end of `p2_native_rows`: that command's 5 s KILL
grace, its six uploads, one bundle upload, the two final uploads and build.sh's four
uploads, each 30 s, and 30 s of local work. `TIMEOUT_NEED` (1,471 s) is what
`optional_timeout_capture` needs so that both C Timeout rows pass `row_window` and run:
its readback download, 60 s for `harness_env`'s `opam env`, make start and source
checks, the three uploads before the first row, `timeout_c_24`'s 90 s and its seven
receipt uploads, `timeout_c_40`'s 90 s, the 900 s upload margin and one rounding
second. A missing bound or term, or a
start that does not fit, means unrun.
The whole native phase must start by second **12,449** after the floored creation
timestamp (`NATIVE_LATEST_START`, allowing 15 fixed transfers and 30 s local work),
or it may leave less than `TIMEOUT_NEED` for both C Timeout rows even if no native
command starts.

The executable command is:

```text
timeout --foreground --kill-after=5 600 prlimit --as=25769803776 --stack=17179869184:17179869184 bash -c 'ulimit -c 0 && ... && exec "$@"' native-capture LIMITS_FILE ./schedule_probe.exe ROW PB SAMPLE [K]
```

The stack is the one the grade's measurement runner gives the checker, 16 GiB soft and
hard (BET-59's condition 2; grading-tools `2f64b738c225`,
`scripts/metarocq_measurement/setup_gate.py` `STACK_LIMIT_KB` and `runner.py` `STACK_BYTES`).
The shell records effective `core_blocks=0`, `as_bytes=25769803776`,
`stack_soft_bytes=17179869184` and `stack_hard_bytes=17179869184`, one `name=value` line
each, in `LIMITS_FILE` before executing the checker; a completed command whose file is
absent or holds anything else is `wrong answer` (`effective process limits not
established`), a cut included: a stack or memory cut stands only at these limits, and a
time cut has the file too, written before `timeout`'s TERM at 600 s. There is no sticky
fuel override.
The record, stdout, stderr, exit, effective-limit file and SHA-256 receipt are uploaded
as soon as that command ends, before the next start is considered. From the first
command the time gate refuses on, every command is written unrun (each later one with
that refusal's reason unless a core-reference or upload-failure reason applies) and
none uploads its own files: they go up once, in `native-unrun.tar`, before
`native-report.json` and `native-raw-sha256.txt`. An upload failure prevents every later
start and a memory refusal that one start; their unrun records are still written and
uploaded while the time gate admits a start, so the same rule bounds them.
Use `capture-guarded` for mutant reruns, with a fresh capture directory containing
the same manager readback, the same core reference and a fresh immutable native upload
prefix. Never run a mutant or its parity twin outside these guards. Retain all fourteen
physical-site default-fuel replacement mutants; this runner does not implement or certify them.

Download the native prefix without changing file names. Retain `native-context.json`,
`before-native.json`, `core-complete.json`, `core-sha256.txt`, `job-created.json`,
every `.record.json`/`.sha256.txt`, `native-unrun.tar` when present and
`native-raw-sha256.txt`; the core attempt keeps
the earlier `schedule-probe/raw-sha256.txt`. Read with the matching D tooling:

```sh
PYTHONPATH=bench python3 -m schedule_probe.native_capture "$CAPTURE_DIR"
```

`probe_read.classify_portfolio_row` classifies each command as `witness`, `cut`,
`unrun` or `wrong answer`; `native_capture.read_capture` checks hashes, manager clock,
the recorded time terms, the recorded core reference against the retained
`core-complete.json` (with `publication.check_reference` and the recorded expected commit)
and `core-sha256.txt` (no command may start without it), start guards (a completed
command's recorded window must pass the rule), effective limits, command inventory,
native K and off parity before recomputing those classifications. Each member of
`native-unrun.tar` reads as the file of its name, under the same raw digest and command
inventory; a bundle that is not hash-bound or holds any other member is refused.
The reader's report includes `core_commit`, `core_attempt` and `core_stack_cuts` from that
verified receipt, with `core_error: null`, and its `report_triggers` start with one
`stack cut: <folder> <stem>` per core stack cut; a receipt whose stack-cut list is not the
published record is refused. If the core reference was not established, the three fields
are null, no core stack cut is reported and `core_error` holds the receipt's error.
Exit 124/137 is a time cut; allocation failure at the address cap is a memory cut; OCaml's
`Fatal error: exception Stack overflow` at the 16 GiB stack is a stack cut (`cut_kind`
`stack`, reason `stack overflow (exit N)`). None is a witness, even if earlier output
looks successful. Any cut, unrun command, missing positive K or unexpected answer
is a report trigger **before preflight**. More than 1 second of recorded real
bounded wall time in `P2-R5-bounded` or `P2-R9` is also a report trigger, not a changed
acceptance rule. `native-report.json` exposes those facts. No native answer, boundary
or measurement is established by the synthetic Python tests.

C's uninstrumented `extracted-src.tar.gz` is the source reference. Snapshot D's generated
checker immediately before observer patching and preserve the first clean snapshot on
repeated cleanup. Require exact byte equality of C and clean D using:

```sh
python3 bench/extraction_compare.py compare-exact \
  --c-archive "$C_EXTRACTED_ARCHIVE" --c-archive-sha256 "$C_EXTRACTED_SHA256" \
  --d-clean "$D_CLEAN_SNAPSHOT" --changed-files "$CHANGED_FILES" \
  --out "$EXACT_COMPARISON"
```

`CHANGED_FILES` is the BASE..C source-delta path list, one relative repository path per
line. The comparison requires at least 18 files: `.ml` and `.mli` for
`pCUICCallByNeedEta`, `pCUICSafeCheckerEta`, `pCUICSafeReduceEta`,
`pCUICSafeReduceEtaBridge`, `pCUICTypeCheckerEta`, `safeTemplateCheckerEta`,
`safeTemplateCheckerEtaConv`, `pCUICSafeConversionEta` and `pCUICFuelEta`.
Derive additional module pairs from the source delta and extraction inventory; use
repeatable `--extra-stem` for additional required pairs. An omitted changed module
fails the comparison. There is **zero budget-literal exception**: P1's historical
`compare` is not an alternative. Observer modules are not generated checker code.
Retain C's reference archive and digest, D's clean inventory/hashes and patched sources,
the exact-comparison report, and all native capture hashes.

`build/render_build.py --p2-capture` wires this comparison and the native captures into
D's build. It requires `--clean-ref-archive`, `--clean-ref-sha256` and `--changed-files`;
see [README.md](README.md) for the invocation and `p2_measure.py`'s retained report.
This documentation defines the contract; it does not assert a successful build,
capture, proof or independent replay.

### Timeout path captures and conditional FCASE eligibility

`capture-timeout` is optional, H1-only evidence, with no `schedule_probe.exe`
prerequisite and no change to C. It runs **last**, after the core build/archive,
portfolio/GC captures and core Python checks are uploaded, with
`core-sha256.txt` and the ordinary immutable `complete.json` already kept, and after
the six guarded native rows.
Optional failure never invalidates core completion.

The build reads the immutable ledger Job readback from
`gs://theorem-build-io/${BET2428_REPORTS}created/${BET2428_INTENT}.json`.
`ledger.read_created` checks the issue and intent. The runner also checks the Job name
and the renderer-provided P2 deadline of 14400 seconds. Keep `job-created.json`
and `capture-context.json`. Creation time plus duration is a **conservative
lower bound** on the deadline, not actual Job-start time: Job start cannot
precede creation. Creation is rounded down and current readings up to whole
seconds. Before every row, subtract elapsed time and a recorded **900-second
upload margin**. Start only if the whole-process limit fits. Unknown, malformed
or mismatched clocks leave rows unrun. Capture start never resets the clock.

Rows run in this order, through the installed plugin, from the absolute
`TIMEOUT_CAPTURE_DIR` (default `/scratch/out/schedule-probe-timeout`):

| Rows | Source / Rocq command limit | Whole-process limit | Effective controls |
| --- | --- | --- | --- |
| `timeout_c_24`, `timeout_c_40` | Exact C files, including `Timeout 30` | 90 s each | Probe and ALL on. Capture/short override unset |
| `timeout_fbudget_24` | Only the final line changes to `Time MetaRocq SafeCheck schedule_timeout_pair.` with inner `timeout --foreground --kill-after=5 1800` | 1860 s | Probe and ALL on. Capture on, short budget 4000000000 |
| `timeout_law_4` through `timeout_law_20` | Only size and final command lines change, with `Timeout 600` | 660 s each | Same full-budget capture controls |

Budgets include load time and a five-second hard-stop allowance. Every wrapper,
including size-24/F's inner 1800-second compiler limit, uses `timeout --foreground`
with `--kill-after=5`: a foreground timeout does not signal its child's children,
so each wrapper kills its own child five seconds after its TERM. The outer wrapper
sends TERM at the whole-process limit minus five seconds; F's inner wrapper has
killed its compiler by 1805 s, before the outer TERM at 1855 s. No sessions or
process groups are created. Each compiler runs `rocq compile -native-compiler no <row>.v`.
Module names use underscores, not hyphens. Nonzero executed C/law exits fail
the optional target, but later rows are still considered and hashed. Every
size-24/F exit is evidence, never a target failure by itself.

Each row sets `ulimit -c 0`, records its effective value in
`<row>.core-limit.txt`, and checks zero before executing the compiler.
The row record keeps that observed value, or null when unobserved.
The core build also sets this limit before its first compiler, failing
explicitly if it cannot. Its compiler and capture children inherit the limit. This is
prevention, not evidence of what caused any earlier storage loss.

Before size-24/F launch, `/sys/fs/cgroup/memory.current` must be readable,
numeric and at most 30064771072 bytes (28 GiB). Add the 34359738368-byte
(32 GiB) address-space cap (`ulimit -v 33554432`): the sum must leave at least
4294967296 bytes (4 GiB) below the 68719476736-byte (64 GiB) Job limit.
`timeout_fbudget_24.memory.json` records the reading, cap, sum, limit, margin,
read error and decision. Unknown values never prove fit. Resource refusal
launches no compiler, records exit 125 and leaves the path unobserved.

Both C copies are verified before any compiler starts:

- Size 24 SHA-256: `ee02c94abd23a5d2ea0f6ee31d94a27066a7ce027aa46d5cd3bc48cd0383647d`.
- Size 40 SHA-256: `cca91952a3ab991f6987b1555f6b04efb888796d8f7bb679435596a6a471a16e`.

`prepare_sources` checks every generated file's exact one- or two-line change.
Keep every row's `.v`, `.stdout`, `.stderr`, `.exit`, `.record.json` and any
observed core limit. Records name unrun rows and reasons, command argv,
controls and deadline windows. Upload each row immediately, its
`<row>.sha256.txt` last, before considering another compiler. An upload failure
prevents later compilers from starting. `commands.txt` keeps command/control
history. `source-sha256.txt` records both C sources and the Makefile.
`raw-sha256.txt` hashes these files, row receipts, memory receipt and retained
readback/context, using capture-relative paths.

Read a downloaded capture with the matching D/tooling checkout:

```sh
python3 bench/timeout_path.py read "$TIMEOUT_CAPTURE_DIR" --out "$NEW_REPORT_DIR"
```

The output directory must not exist. The reader writes `timeout-path.json`
and `timeout-path.md`. It checks raw digests, pinned C hashes, the Makefile
against the reader checkout, generated sources and recorded deadline windows.
Accepted paths require both the hash-bound capture context and authoritative
Job readback. Every row clock must match that derived clock. A completed row
also needs its exact per-row receipt, including F's memory receipt and any
observed core-limit file. Missing provenance or receipts cannot establish a path.
Full row records must agree with retained exits, probe controls, row identity
and deadline windows. The reader refuses contradictions. Genuine unrun rows remain
`unobserved`, including when the Job clock is unknown.
Stderr uses `probe_read.read_native_capture`, the record-free entry to the
same strict `_fold` as `read_probe`. No benchmark record is fabricated.
Only format 6 is allowed. Faults, sequence gaps, malformed events and steps
above budget refuse the capture.

Select only syntactic-`different` conversions of the unique declaration
`schedule_timeout_pair` or a name ending in `.schedule_timeout_pair`.
Outside conversions are ignored. Zero selected conversions cannot succeed.
Report exits, declaration endings, execution/deadline receipts and each
ordered attempt's stage, answer, why, steps, budget and seconds.
Every row's header must also carry the production bounds `bounded_conv_fuel=1278`,
`bounded_red_fuel=1760`, `full_steps=4000000000` and `full_conv_fuel=full_red_fuel=2^62`.
Any other value of these bounds makes a C or law row `other_path` and size-24/F `unobserved`.

- `c_path`: every selected call is syntactic `different`, short-machine
  `CbnFail` / `CbnWSteps` at steps=budget=1000000, then bounded-oracle
  `accepted`, without a later stage. The header must use production settings.
  The declaration must be accepted with exit 0. Other completed paths are `other_path`, with the first difference.
  `CbnWSteps` is the actual reason emitted by the machine rewrite in
  `safechecker-plugin/probe_patch.py`. Format-6 decoding checks steps=budget.
- `machine_success`: every selected law-row call succeeds at budget
  4000000000 in capture mode, with declaration acceptance and exit 0.
  Report all selected counts and their maximum steps(n). Adjacent measured
  ratios are exact `Fraction` strings. `doubling_holds` and
  `exceeds_2_pow_n` require all 17 sizes and their respective integer
  inequalities. Never fill missing or failed measurements.
- `f_success_observed`: exit 0, declaration accepted, and every selected
  size-24/F short-machine call is `CbnYes` at budget 4000000000 with
  1000000 < steps <= 4000000000. Otherwise it is `unobserved`, retaining
  timeout, explicit memory error, other exit, missing stream, resource or
  deadline refusal and budget exhaustion. An unexplained exit is not
  labelled a memory failure.

Machine equivalence comes from
`git diff 66799c56d6f73adcaef876c1328b96e2180c5837 140fd799a6ed1ed194a6ce773451bdb1ef4d2e07 -- safechecker/theories/PCUICCallByNeedEta.v`:
`cbn_init`, `cbn_run`, `cbn_conv` and `cbn_steps` are preserved. C adds
`cbn_set_steps`, `cbn_run_budget` and `cbn_conv_budget`.
`safechecker/theories/PCUICCallByNeedEtaSoundHookProof.v:124`,
`cbn_run_budget_full_eq`, rewrites to the same start state at `cbn_steps`.
The hooks therefore count F's same machine step for step, not merely equal
answers. Their times are not F timings.

Size 40 at F is **not run or observed**. `inferred` requires all 17 law
rows to satisfy both growth checks and `2**20 * steps(20) > 4000000000`.
Otherwise it is `not_inferred`. This architect-accepted **empirical
extrapolation** assumes growth continues through size 40. Finite samples
prove neither that continuation nor a size-40 lower bound. JSON keeps the
assumption, approval, measured basis and `size40_observed:false`.
`fcase_create_ready` requires both C paths, direct size-24/F success and
that conditional inference. It means the accepted capture procedure met,
not measured/proved size 40 or Job authorization. The parent decides create.
An unrun/missing row or size-24 timeout/cap/refusal leaves eligibility false
and goes to the architect.

After the optional target, the build explicitly runs
`test_timeout_path.py::test_timeout_capture` with `BET2428_TIMEOUT_CAPTURE`.
The node fails on an unset variable when explicitly selected and creates
`report/timeout-path.{json,md}` without requiring a particular verdict.
It is not a core-publication prerequisite. Unit streams and substituted
executors test contracts, never native evidence.

Optional evidence uses the existing GCS client's create-only uploads at
`$DEST/timeout-captures/$HOSTNAME/`, separate from the completed core attempt.
The final raw receipt, later `capture.{log,exit}`, reader-check logs/exits,
reports and `post-sha256.txt` are kept there too. The post receipt hashes
those later wrapper/check/report files. They are not raw-receipt inputs.
No core marker is rewritten and no optional result creates a Job.
These instructions establish no successful native capture or calibration.

## Historical formats 2–5 and P1: format-5 writer on `bet-2428/m2-shadow`

Everything below is retained historical documentation. Its P1 controls, schedules,
comparison exception, selectors and recorded observations do not describe format 6.
Historical format-2–4 readers, captures and stored bytes retain their original meaning.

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

### Controls and startup validation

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
unset, empty, zero, 2.5, -1, `nan`, `infinity` and `oops`. Supplemental precision rows use
`0.0000001` and `2.1234567890123457` as real positive limits, with and without capture.
The native Makefile clears inherited controls before each command. Benchmarks must reject
capture controls and capture-mode input; no capture observation is performance evidence.

Configured `oracle_cut_s`, `shadow_threshold_s`, `shadow_cut_s` and oracle `limit_s` use
17 significant digits, so finite binary64 controls round-trip without rounding a positive
limit to zero. Measured durations retain their six decimal places; formats 2–4 are unchanged.
Configured header/attempt limits must agree exactly. A default shadow's limit is the
machine's underlying CPU duration, so comparison with its six-decimal `cpu_s` allows the
reader's existing measured-number rounding tolerance.

### Framing, clocks and faults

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

### `probe`: header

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

### Attempt measurements and counting fuel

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
| `limit_s` | number or null | Oracle CPU limit in seconds, round-trip precision; null for non-oracles |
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

### `convert`: completed conversion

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

### Existing phase and declaration events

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

### `gc`: open work, including a shadow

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

### Native captures and exact retained artifacts

Only H1 build Jobs run compilers, native captures or process-control tests. After installation:

```sh
BET2428_PROBE=1 BET2428_PROBE_ALL=1 make -C bench/schedule_probe capture CAPTURE_DIR=/scratch/out/schedule-probe
BET2428_PROBE=1 BET2428_PROBE_ALL=1 make -C bench/schedule_probe capture-gc GC_CAPTURE_DIR=/scratch/out/schedule-probe-gc
```

`capture` first runs a tiny real `MetaRocq SafeCheck` with `BET2428_PROBE=1`, but with
`BET2428_PROBE_ALL`, `BET2428_CAPTURE`, `BET2428_ORACLE_CUT` and all three capture overrides
unset. This tests the loaded plugin's production defaults: `capture:false`, production short
budget, 1800-second verdict limit, one-second shadow threshold and no shadow-limit override.
The existing tiny reader assertions enforce those defaults. The harness then calls the actual
packed extracted `convert` on the existing typed schedule inputs, at both Conv and Cumul.
No scheduler or successful trace is copied into the harness.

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

Supplemental `precision-<small|precise>-<verdict|shadow|plain>-<Conv|Cumul>` rows call the
same real F7 input. `small` is `0.0000001`; `precise` is `2.1234567890123457`. Verdict rows
force short budget zero to measure the configured verdict limit and retain all three header
controls. Shadow rows force threshold zero to measure the configured shadow limit. Plain
rows clear capture and its overrides and print all conversions; both positive limits must
remain readable with `capture:false`. `precision-zero-plain-<problem>` must fail at startup.
The format-5 reader node checks these real files and rejects synthetic malformed derivatives
whose configured attempt limit differs from the header by even `1e-8`.
F7 uses the F1 shared-context `rel0` versus `app id rel0` pair, not syntactically equal terms.
With zero short budget the first weak-head tick fails with `CbnWSteps`, reaching the verdict
oracle. With the production budget the machine accepts and threshold zero forces the shadow.
Both precision modes assert the actual oracle stage and machine route; precise rows also
require real consumed conversion fuel, rather than only checking configured header fields.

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
  Retain all `precision-*.{stdout,stderr,exit}` rows, including the uncaptured zero refusal.
- `schedule-probe-gc/`: `<mode>-<problem>.{end,cap}.{stdout,stderr,exit}` for all four modes;
  `commands.txt`, `source-sha256.txt`, `raw-sha256.txt`.
- Build provenance: exact commit/tree/image, resolved `complete.json`/attempt identity,
  build logs/results, capture command output/exit and source/extraction archives. Source
  hashes cover the harness, Makefile, patcher, production budget source, runtime pair,
  machine and type-checker modules, both fuel-site module/interface pairs and fuel module.
  Raw hashes cover all retained raw output, exit, command and source-hash files.
- Historical replay dependency: the renderer validates `BET2428_GT_E68F` at
  `e68f6769c57e3d58ca22c2075f5f78eb5aec2145`, then stages its authentic commit, all HEAD trees
  and only committed import sources plus metadata-declared runtime resources, in a
  SHA-256-addressed plain tar. The renderer's `checkpoint_paths(source)` retains the unchanged
  `bet1402.SOURCE_DIRS`. For each `/src` package, it reads the pinned `pyproject.toml` and adds
  the source keys of `[tool.hatch.build.targets.wheel.force-include]`, relative to that package.
  No separate resource list or full-package traversal is used.
  H1 verifies that checkpoint and `gt_checkpoint.py` before
  restoring `/scratch/grading-tools`, exports that path as `BET2428_GT_E68F` and preflights
  `bet1402.load("records")` before compilation. It neither clones from the network nor
  receives source Git configuration, credentials or full history. Retain
  `gt-checkpoint/inputs.txt`, `restore.{log,exit}` and `load.{log,exit}` with the same immutable
  success attempt; ordinary failures retain all available receipts under `failed/<pod>/`.
  Git's native pack/index operations restore an offline shallow sparse/promisor checkout:
  only the selected import directories, declared resources and required `.gitattributes`
  files materialize;
  the generated promisor has no URL. Sparse patterns support both files and directories.
  Create and restore derive those attribute blobs from the pinned tree at the root and each
  selected path's ancestor directories, requiring them offline before sparse materialization.
  Tree and selected-blob checks reject missing required objects even when fsck permits
  intentionally omitted blobs. The source config/auth/alternates are never copied.
  Measure the declared resource blobs before construction, in addition to the import sources,
  package metadata and HEAD commit/tree metadata. A sparse working-tree size does not bound
  absent committed blobs. No full-package/full-history/whole-HEAD blob scan or fallback fetch
  runs. Unknown or over-100-MiB generator inputs go to `builds-bet`.

`commands.txt` records exactly the command values executed, including env clears/overrides.
A failed tiny capture stops before the rows but retains its raw files, exits and hashes. A
failed row keeps all rows that ran and fails the target. Missing captures fail tests, never
skip. No successful captures are stored in source or manufactured for tests.

The Makefile's local `capture_command` helper records the unchanged command string, runs it
without `eval`, and writes its stdout, stderr and exact exit status. `capture_parity` compares
the on/off stdout bytes and requires empty off stderr. Expected-exit checks stay at each call
site, so failures accumulate while later rows still run. The tiny production-default command
still stops the target on failure; both targets hash the same raw filenames in the same order.

`sampling-ok` and `sampling-fail` run real extracted conversions with one-shot noncritical
sample failures at initialization, machine completion and syntactic finalization.
The native `capture_fail_sample site fail` API requires both capture mode and observation.
It arms a callback, clears that callback before calling it at the selected hook, and rejects
a callback that returns. The only caller is `sampling_cases` in `schedule_probe.ml`.
The capture Makefile compiles that harness with `-g`, not the benchmark checker or plugin.
Its non-inlined `raise_sample_failure` supplies the controlled origin inside the actual conversion.
The callback saves the original raw backtrace immediately and reraises the same exception with it.

The receiving handler saves the transported trace before any assertions. It requires:

- Physical identity with the injected exception.
- A nonempty original trace whose first entry is a raise in `Schedule_probe.raise_sample_failure`.
- Exact equality of every original raw entry with the transported trace's prefix.

Reraises may append frames, but cannot remove or replace that prefix. Raw entries are compared
only within the capturing process, as the OCaml 4.14.2
[`Printexc` contract](https://github.com/ocaml/ocaml/blob/4.14.2/stdlib/printexc.mli#L144-L166) requires.
The next actual conversion must accept, proving the one-shot reset and exception cleanup.
`sampling-fail` uses short budget zero to exercise `machine_fail`, while `sampling-ok` exercises
`machine_ok`. Both run at Conv and Cumul. Stdout retains exactly `begin propagated cleaned`,
`machine propagated cleaned` and `final propagated cleaned`, in that order.
These files intentionally contain sticky `observer_fault:true` events after the failures.
They are negative evidence, never successful reader fixtures or benchmark input.
`test_format5_native_sampling_failure_propagates_and_cleans` reads their actual retained output.

Backtrace recording alone does not guarantee a recorded native raise. In OCaml 4.14.2,
[`raise_prim`](https://github.com/ocaml/ocaml/blob/4.14.2/asmcomp/cmm_helpers.ml#L2115-L2119)
uses `Raise_notrace` without `-g`. The
[`amd64` emitter](https://github.com/ocaml/ocaml/blob/4.14.2/asmcomp/amd64/emit.mlp#L842-L856)
then jumps to the handler without recording a trace. The old exception-value injection
did not save an original trace, so an empty received trace alone cannot locate a transport failure.
The controlled origin above removes that ambiguity without changing benchmark compilation.

For an H1-only negative control, replace only `measuring`'s
`let bt = Printexc.get_raw_backtrace () in` with `let bt = Printexc.get_callstack 32 in`
in a separate mutant checkout. Keep `Printexc.raise_with_backtrace e bt` unchanged.
Rebuild its plugin and rerun the four sampling rows there. The witness must reject that replacement,
even if the replacement trace is nonempty. Keep mutant artifacts separate from the real capture.

### Patch checks, baseline and reader ownership

The patcher validates all anchors, required constructor lists and top-level functions before
writing. Missing, doubled, wrong-function or partial patches refuse without partial writes.
It stages all changed files before replacement, restores originals on an installation I/O
failure, and reports rollback failures rather than claiming success. A second invocation is
idempotent. `apply(src, rewrites=REWRITES)` remains supported, with optional keyword-only `snapshot_clean`.
Structural OCaml bracket tests are lexical checks, not parser/type/link checks; successful
behavior comes from real native captures, not copied-source or hook-count assertions.

### Clean extraction comparison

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
`test_recovery_round_trip` independently reapplies the pinned historical CLI to the recovered
files and compares all fourteen selected files with the retained archive. It checks the five
candidate pins and unchanged archive hash; it does not compare one recovery with another.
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

#### Focused checks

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
export BET2428_FORMAT5_CAPTURE=/scratch/out/schedule-probe
export BET2428_FORMAT5_GC_CAPTURE=/scratch/out/schedule-probe-gc
uv run --with pytest --no-project pytest -p no:cacheprovider \
  bench/test_probe_read.py::test_format5_capture_rows \
  bench/test_m2_shadow.py::test_decision_rows \
  bench/test_extraction_compare.py::test_recovery_round_trip \
  bench/test_extraction_compare.py::test_clean_comparison_rows
```

The reader/selector slice is required before submission. The build never skips its required nodes.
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
| Format-5 validation/normalization | P1C: `bench/probe_read.py`, `test_probe_read.py::test_format5_capture_rows` |
| Candidate selection (capture mode refused) | P1C: `bench/m2_shadow.py`, `test_m2_shadow.py::test_decision_rows` |
| Clean recovery/snapshot/comparison and immutable publication | `extraction_compare.py`, `probe_patch.py`, `build/build.sh`, and their focused tests |

Stored formats 2, 3 and 4 retain their bytes and decoding. Historical format-2 semantics are
in [8bb102f3's protocol](https://github.com/theorem-labs/metarocq/blob/8bb102f33bdd89d3b0aebd301e3f484cac7c705d/bench/PROBE.md);
format-3 semantics and its frozen native captures are in
[925fb26e's protocol](https://github.com/theorem-labs/metarocq/blob/925fb26e8372e84045fdc78f6b4c0547503b3595/bench/PROBE.md).
Format 4 is the separate pre-force census, decoded by the frozen PTOOLS reader slice
`bccb14560d8d1cee77e5645824df06884d870f63`. Format 5 adds diagnostics without changing those
historical normalized result shapes. Native execution and compilation still require the real H1 evidence.

### P1C reader result and refusal boundary

`read_probe(output_text, samples_text, record)` and `read_native_capture(output_text)` keep their
signatures. The former still validates the actual `check_run.read_record` bytes and applies T1 to
non-probe output. The latter has no record, run/sample/object identity, verdict, locations or censoring.
Do not attach a manufactured grade record to a native fold. Capture mode is separate from record
identity: even the tiny non-capture native fold is not a grade observation.

Formats 2/3 keep every historical normalized field. Format 4 adds only its frozen `preforce` object,
per-declaration envelope/line, conversion/GC envelopes and phase-end envelopes. Its faults, pending
updates and overflows retain their original meanings. The lock now names the existing historical
store `6d5a05aad6bdc2b1a956f6eeb07c4068af8a55d93796cc3a555ce1594bd20d39`; all older members
remain in that store. No new native capture is claimed to exist in it.

For format 5, both readers additionally return:

| Normalized field | Exact source |
| --- | --- |
| `format:5`, `probe` | Header fields except `ev`, `seq`, `t`; effective controls and writer identity retained |
| `declarations[].conversions[]` | Completed conversion fields unchanged, plus original input line |
| `declarations[].last_gc` | Last actual snapshot, including completed `attempts`, nullable `active_attempt`, separate `shadow`, `idx` and `key` |
| `outside_conversions[]`, `outside_gc` | Corresponding outside-declaration observations; `outside_epoch` separates indices reset at each phase-end flush |
| `phases[].outside`, `phases[].outside_epoch` | Actual normal aggregate of that flush and its index namespace |
| `fuel_samples[]` | Capture-only `{sample, oracle, line}`; not conversions, machine pairs or grade observations |

Attempts keep the wire fields, seconds, CPU seconds, integer words, depths, units, reasons and cut
status; the reader invents none. Syntactic CPU/words remain null. Keys remain null until an oracle
was reached. Closed machines stay completed while a shadow is active; `active_attempt` is then null.
Open shadow and normal work remain unknown, even when a later declaration has not been reached.

Every key/type/null, stage path, normal sum and cut flag is checked. Format-5 integer counters must
fit H1's OCaml integer range; word totals must be finite integers. Sequence gaps or observer faults
refuse diagnostic evidence. Reused declaration-local indices, inconsistent keys/completed attempts,
missing paired machines and contradictory normal aggregates refuse too. With `all:true`, normal
aggregates must match all printed completed calls; otherwise they must cover the observed subset.
Shadow work never enters those sums. Historical lost-line handling is unchanged.

`probe_read.validate_conversion(call)` and `probe_read.validate_open_call(snapshot)` own the
normalized format-5 call checks. The wire reader calls them after checking event keys,
sequence/timestamp fields and observer faults; `m2_shadow.decide` calls them before scoring.
They validate call identities, primitive fields, heads, attempt paths, accounting and shadows
without changing the input. Open-call validation also checks declaration aggregates and
GC/process counters. Malformed semantic inputs raise `probe_read.Refused`, not a bare
`KeyError` or `TypeError`. The selector adds `<object>: conversion:` or
`<object>: open conversion:` and raises its own documented `Refused`.
Run-object/capture restrictions and duplicate identities remain selector-owned; declaration,
phase and header/attempt consistency remain reader framing checks.

`outside_epoch`, when supplied on a normalized call, is a nonnegative Python integer, not a
bool or null. It is generated by the reader, so it has no OCaml-integer upper bound.
Declaration and outside identity tracking use distinct scoped state objects, each containing
completed indices, snapshots and the last index. A phase-end flush replaces only the outside
object. The current object follows that replacement only when no declaration is open; ending
an open declaration returns to the latest outside object.

Numeric bounds are checked where each schema owns its values, not by a recursive search for
field names. The former recursive walk's coverage is retained:

| Numeric positions | Rule |
| --- | --- |
| Header format/PID, sequence, short-step override and fixed timer/index/hash controls | H1 OCaml integers; fixed controls retain their exact required values |
| Declaration positions, call `idx`/`key`, head `index`/`ctor`, stuck counts | H1 OCaml integers, with the existing null/positive rules |
| Aggregate conversion/decision/refusal counts; machine runs, answers, reasons and known/unknown steps | H1 OCaml integers |
| Attempt budgets/steps; oracle depths, units and timer checks; GC declaration/conversion steps | H1 OCaml integers |
| GC collections, heap/top-heap words and process kB counts | H1 OCaml integers |
| Attempt/declaration/GC `minor_words` and `major_words` | Finite nonnegative integers printed from Gc floating word counters, not bounded OCaml counters |
| Clocks, durations, limits, aggregate decision/stage/longest seconds | Existing finite, nonnegative format-5 number rules |

Formats 2/3/4 keep their original numeric primitives and folds. Configured-limit comparisons
still use exact round-tripped controls, not the measured-duration rounding allowance.

The two live wall readings on a GC line are independent: `conv_stage_s` is sampled before rendering
`active_attempt.seconds`. They are not copied aliases and need not be equal. `conv_s` sums completed
normal seconds plus `conv_stage_s`, not the later sample and not the shadow. Six-decimal rounding
allows one microsecond of ambiguity when comparing independently rounded CPU and threshold values.
This wire-rounding allowance is not a selection-score tolerance. Oracle cut checks do not bound the
time between requests or the time needed to return after a cut.

### P1C selection and hash-bound index

```sh
prlimit --as=2147483648 python3 bench/m2_shadow.py --index "$NORMALIZED_INDEX" --out "$REPORT"
```

`REPORT` is a new JSON file. Exit 0 means the report was written, not a performance pass.
Exit 1 names a refusal on stderr. An absent/unreadable/hash-mismatched/malformed input never becomes
a zero score. Input-size and execution-placement rules apply externally; the helper adds no size gate.

The format-1 index has exactly these keys:

```text
format: 1
objects: {path, sha256}
build: {path, sha256}
build_manifest: {path, sha256}
runs: [{object, run_id, sample, status, record, output, samples, manifest}, ...]
exclusions: [{object, reason}, ...]
reserved_rerun_used: boolean
```

Every file reference is `{path, sha256}` with a full 64-hex digest. Relative paths resolve beside the
index. `objects` is the real pinned r188 `objects.json`, not a copied task inventory in source.
The four approved plan labels are resolved to their unique actual inventory names by suffix.
`runs[].object` is that full real name; the report retains it with record/run/sample identity.
The semantic decision uses the plan labels `directed_both_ca_total`, `fuzzdecoder_both_cb_total`,
`fuzzdecoder_both` and `json_fuzzer_both_ca_total`. No raw record or object name is rewritten.

`build` is the selected immutable attempt's actual `build.json`. `build_manifest` is its exact rendered
P1 build Job, with the same commit/image, no patch and schedule capture enabled. Each `manifest` is
the actual one-object benchmark Job: sample 1, full object, no profile/declaration/planted control,
19,780-second cap and 21,580-second deadline. Its pinned `BET2428_CONFIG` supplies build, tree,
inventory, driver and child-environment identity. All four entries must share those inputs. Record
fields, Job/intent, full output hash and build.json hash must agree with those manifests.
These are trusted provenance inputs, not cryptographic proof that a remote machine ran the code.

`status` is `finished`, `lost`, `no finished record` or `excluded`. `finished` requires real `record`
and `output` references. `samples` is null when absent, otherwise one pinned file (join real sampler
parts in order and pin the joined bytes). Absent samples keep `no samples`; they are not zero memory.
Other statuses require a null record, retain the planned identity and any available pinned
output/samples, and cannot contribute scores. Declared exclusions must exactly match the entries
whose status is `excluded`; their reasons stay in the report. All four sources must be listed.

The CLI uses `read_probe`, never the native reader, for finished runs. It refuses capture headers,
capture-only controls in benchmark Jobs, unverified inherited `envFrom`, non-default limits and
an evaluated short budget other than 2e9. The existing renderer emits explicit pod variables and
does not forward the caller's capture variables. Its opam child inherits that pod environment.
No renderer/runner sanitization or new retry is added. A deterministic input/probe defect needs
repair, not another attempt hidden by a default.

`decide(runs, reserved_rerun_used=False)` accepts only semantic observations: `object` (plan label),
opaque `identity`, `status`, `capture`, `calls`, `open_calls`, `unknown` and `milestone`. Calls are
parsed completed conversions; open calls are last GC snapshots not already completed. Unknown
entries name `cause` and `savings:"unknown"`. Tests explicitly label semantic perturbations as
synthetic; the CLI does not accept that representation in place of raw record-bound input.

Only the first two objects nominate. Each contributes CPU-weighted successful-shadow 90/99/100%
depths to a common union in each dimension. The full Cartesian grid crosses those dimensions with
budgets 1e6/3e6/1e7/2.6e7. An empty dimension gives no rows. Each object needs at least 2,500 observed
paired machine CPU seconds. Route only `n>b`; estimate its short cost as `m*b/n`. Successful shadows
fitting both `K<=D` depths contribute `m-o-m*b/n`; other observed routed calls contribute `-m*b/n`.
Divide by observed paired machine CPU. Decimal wire values use exact rational arithmetic for the
43.9%/37.2% comparisons and tie ordering; no score tolerance is added.

M1 means actual `CbnWSteps`, not every machine failure. Every observed M1 success across all four
objects must fit both candidate depths. M1 cut/error/fuel/open preservation is unknown and blocks
nomination. A common eligible row with greatest minimum score wins; ties prefer smaller conversion
depth, smaller reduction depth, then larger short budget. Valid evidence returns only `candidate`
or `not measured`. Neither excludes alternate fuel paths, unsampled settings, omitted/censored
work or a short pass cheaper than the estimate. Both `exclusion` and `performance_pass` are false.

The report keeps every grid row/reason, all sources, M1 depths, unknown calls, actual allocation
counters and equal-key candidate-repeat pair counts within/across declarations. Raw milestone
declaration progress/timing and completed shadow overhead are labelled diagnostic measurements.
Other observer overhead and a milestone speed factor remain null; there is no fabricated measured
factor from a shadow-perturbed run. A lost run retains its identity and the wave's single reserved
rerun-slot status. Using that slot does not authorize a further rerun.

#### Acceptance rows and prerequisites

`test_format5_capture_rows` checks F1-F7 through the reader at Conv and Cumul, F5's 7/8/9 and
4095/4096/4097 depths/units/timer cadence, entry/sticky cuts, exception cleanup observations,
identity indexing/keys, all four end/cap GC modes and negative sampling captures. It also checks
historical normalized output and malformed copies of real events. It imports no patch-test module.

`test_decision_rows[A1]` covers missing/invalid input and CLI file/control refusals; `[A2]` lost
identity/reservation; `[A3]` capped prefixes; `[A4]` cut/error/fuel and short-cost deduction;
`[A5]` open/unreached work; `[A6]` paired machine/index/fault/capture/identity defects; `[A7]`
2499/2500/2501; `[A8]` N-.001/N/N+.001; `[A9]` K=D-1/D/D+1; `[A10]` M1 depth and actual
exhaustion reason; `[A11]` M1 cut/open; `[A12]` common nomination, all tie breaks and weighted
quantiles; `[A13]` finite-grid failure; `[A14]` incompleteness; `[A15]` omitted savings;
`[A16]` alternate paths; `[A17]` out-of-grid settings/common Cartesian union; `[A18]` cost
uncertainty and at/below-budget routing. No row can produce exclusion or a performance pass.

The two new nodes require `BET2428_FORMAT5_CAPTURE` and `BET2428_FORMAT5_GC_CAPTURE` from the
same real H1 build; missing artifacts fail with retrieval instructions, never skip. Historical
fixtures need the final locked store through `BET2428_PRIVATE_FIXTURES`. Record-bound historical
verdicts need `BET2428_GT_E68F`. The approved four-node H1 command above additionally needs
`BET2428_BASE_ARCHIVE`, `BET2428_BASE_PATCH` and `BET2428_BASE_CLEAN` as build.sh already
supplies. It needs neither `BET2428_CANDIDATE_EXTRACTED_SRC` nor `BET2428_EXTRACTED_SRC`,
because it does not import `test_probe_patch.py`.

Safe focused historical check for the parent (one process, no native execution):

```sh
BET2428_PRIVATE_FIXTURES="$HISTORICAL_STORE" BET2428_GT_E68F="$GT_E68F" \
prlimit --as=2147483648 uv run --with pytest --no-project pytest -p no:cacheprovider \
  bench/test_probe_read.py::test_historical_exact_reads
```

Native capture, the approved four-node command and all extraction/Rocq/OCaml work remain H1-only.
Real reader/selector success is unverified until those retained captures exist and the parent runs it.
