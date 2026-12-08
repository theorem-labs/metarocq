# bench/: BET-2428's tools (branch `bet-2428/probe`, never merged)

## The pre-drivers ledger: `podreport.py`, `ledger.py`, `bet1402.py`

Plan.md v20, section 5.11. Every bench Job of the issue is known by its intent id (12 hex, `ledger.new_intent_id()`),
on the label `theorem.dev/bench-intent` of the Job and its pod template. A report folder `<prefix>` is
`pre-drivers/` (before the cutover) or `bench/post-cutover/` (after it), below `gs://theorem-build-io/results/BET-2428/`;
it holds `intent/<id>.json`, `created/<id>.json`, `jobs/<id>.json`, `jobs/<id>/manager-final.json` and
`jobs/<id>/pods/<pod>/{start.json,beats/<seq>.json,end.json}`. The create lock is
`gs://theorem-build-io/in/bet/bet2428/lock`.

**`bet1402.py`** loads BET-1402's modules (`manifests`, `records`, `runner`, `pins`, `submit`, `grade_stage...`) from
the grading-tools checkout that `BET2428_GT_E68F` names, after checking it is at
`e68f6769c57e3d58ca22c2075f5f78eb5aec2145`; it refuses an unset variable, a path that is no directory, a failed git
call, another commit, and a second root in one process.

**`podreport.py`** (pod side, standard library, Python 3.12) writes the pod's reports. Inputs: `BET2428_REPORTS`
(`results/BET-2428/pre-drivers/` or `results/BET-2428/bench/post-cutover/`), `BET2428_INTENT` and `BET2428_JOB_NAME`
(the downward API of the pod's labels `theorem.dev/bench-intent` and `batch.kubernetes.io/job-name`) and `HOSTNAME`;
an absent or other input stops it before any work (exit 2). Every object it writes is create-only
(`ifGenerationMatch=0`): the Job accounts (`builds-bet-jobs@`, `grade-jobs@`) hold only create under `results/`, and a
rewrite needs delete. Measured: the first build Job, `bet2428-bench-build-66799c56d6f7-9tclr`, failed in all 4 pods
30 s after start, when the second write of a rewritten `beat.json` got HTTP 403 `storage.objects.delete`
(`pre-drivers/jobs/288cf6cbf394/pods/*/end.json`, `setup_error` step `beat`). So each beat is a new object,
`beats/<seq>.json` (`<seq>` the zero-padded `000001`, `000002`, ... within the pod). Each write is tried for at most
20 s through the metadata server's token. A beat write that fails, an `Exists` answer included (two writers), is logged
with its time and error; its `<seq>` is skipped, never reused, and the next beat is tried 30 s later. It stops nothing
(dispatch://BET-2428/comment/066ad4eb-dcb3-461d-b4fa-8612b74584f6): only a failed `start.json` stops a pod at its
setup, and the work stops only when the beat thread or the `beat-loop` process itself dies. The ledger charges a pod
with no `end.json` up to its newest written beat plus 60 s (P3, P12). So "a pod's work never runs past its last beat
plus 60 s" now holds only while its beats are written: a pod whose beat writes fail works on, and if it then ends with
no `end.json`, it is charged less than it ran. `end.json` is BET-1402's exact `runner.end_record` shape, with no
intent. The `start` command keeps a local copy of `start.json` in `/tmp/bet2428-podreport/`, from which `end` takes
`started_at`.

```sh
python3 podreport.py start                  # before the first step; exit 1: stop before any work
python3 podreport.py beat-loop &            # a beat every 30 s until killed; a failed write is logged, the loop goes on
python3 podreport.py end --exit-code N [--setup-error-step S --setup-error-message M]
```

From Python (`check_run.py`): `r = podreport.Reporter.from_environ(os.environ)`, `r.start()`,
`b = r.beater(on_exit=...)`, `b.start()`; `b.failed_writes` and `b.last_error` count the failed beat writes (they stop
nothing); `b.exited`, `b.failure()` and `on_exit(reason)` tell the caller that the beat thread died; `b.stop()`;
`r.end(exit_code, setup_error)`.

**`ledger.py`** (host side, Python 3.13) reads the bucket with `gcloud storage` (BET-1402's `submit.Bucket` for `ls`,
`cp` and create-only writes; `gcloud storage rsync` into a scratch directory for a folder) and the MultiKueue manager
with `kubectl` (`grade_stage.kubectl`): namespace `grade` through `$TMPDIR/grade-kubeconfig`, namespace `builds-bet`
through `$TMPDIR/multikueue-kubeconfig`, both with the context `gke_theorem-agent-infra_us-central1_theorem-multikueue`;
`gke-gcloud-auth-plugin` must be on `PATH` (`$TMPDIR/gke/bin`). Each call has a timeout. A snapshot or a record reads
a pods folder without its beats (`rsync --exclude '.*/beats/[^/]+$'`), then the beats of each pod that has no
`end.json` alone: `pod_hours` reads no beat beside an `end.json`, and the beats grow by one object every 30 s of each
pod (`gcloud storage cp -r` copied 615 small objects in 4.8 s here, 2026-12-06). The legacy `beat.json` of the first
two Jobs (`288cf6cbf394`, `74b4aa05b1f1`), which the issue pod cannot delete, is a known name that gives no hours
(P8). Commands (`--help` of each):

```sh
python3 ledger.py record-job <id> --reports pre-drivers/        # an ended Job: manager-final.json and jobs/<id>.json
python3 ledger.py record-ended --reports pre-drivers/           # record-job for every ended Job with no record yet
python3 ledger.py hand-record <id> --reports pre-drivers/ (--never-created --create-output FILE | --unknown-outcome | --ran)
python3 ledger.py may-create --manifest job.json --namespace grade --deadline-seconds N
python3 ledger.py create --manifest job.json --namespace grade --deadline-seconds N
```

`may-create` and `create` take a rendered Job manifest in JSON that `ledger.stamp_intent(manifest, id)` stamped: the
intent label on the Job and its pod template, and each container's `BET2428_INTENT`, `BET2428_JOB_NAME` (downward API)
and `BET2428_REPORTS` (`results/BET-2428/pre-drivers/`). `create` needs `DISPATCH_SESSION_ID` (the lock names its
writer). Its steps: the manifest checked; the lock taken (one found is refused, naming its writer and time); a fresh
`budget_snapshot` and BET-1402's `manifests.may_submit` at 450 pod-hours; the server dry run, which must print
`kueue.x-k8s.io/multikueue`; `intent/<id>.json`; `kubectl create`; the Job read back by its intent label into
`created/<id>.json`; the lock deleted. A failure before the create is sent deletes the lock. A failure of the create or
of the read-back keeps it: delete it by hand (`gcloud storage rm gs://theorem-build-io/in/bet/bet2428/lock`) once a
fresh `may-create` shows the Job, or after the hand record of a failed create. The output of a create that failed, or
that was never sent because its intent was not written, is kept in `$TMPDIR/bet2428-ledger/create-output-<id>.txt`
for `hand-record --never-created --create-output`.

A record's `run_ids` are the JSON list in the Job's annotation `theorem.dev/bench-run-ids`, and null for a Job without
it. A record's `node` and `instance_type` are null: no pod report carries them.

A count of hours (a record's `hours`, and each pod entry's `hours`) is an int or a float, not a bool, 0 or more,
that a float holds as a finite value. A JSON integer beyond the float range makes the record one of the wrong
format: row 9 in a snapshot, and a refusal of `hand-record` when it reads that record as a prior record. A Job's
deadline is a positive whole number of seconds, with no other bound. `_deadline_hours` converts it to hours, and
refuses hours that no finite float holds, naming the pod, the hand record or the Job. A snapshot refuses such a record
by row 10, and such a manager or proposed Job by row 14. The ledger converts a deadline only where a record counts
it: a never-created hand record, or a record with no deadline pod, keeps its hours.

`_sum_hours` adds counts of hours with `math.fsum` and refuses a sum that no finite float represents. Then `record-job`
and `hand-record` write no record, `check_record` refuses by row 10, and `budget_snapshot` refuses by row 8. Row 8
also refuses spent hours plus reservations plus the proposed deadline when that total is beyond the float range. So
`manifests.may_submit` and `describe` never get or print an infinite total. `record-job` refuses a status count that
gives a count of unseen pods larger than a list index takes (`sys.maxsize`), before it makes the pod list. That limit
is the index range, not a memory limit. In `create`, a snapshot refusal of row 8, 9, 10 or 14 makes no Job, and the
loop deletes the lock it took.

Tests (fakes of the bucket, the metadata server and the manager in `conftest.py`; no test reaches gs:// or a cluster;
fixtures and their sources in `fixtures/ledger/SOURCES.md`):

```sh
cd "$LEGION_WORKSPACE" && BET2428_GT_E68F=/legion/scratch/tmp/bet2428-impl/src/gt-e68f \
  uv run --with pytest --no-project pytest bench/test_ledger.py bench/test_podreport.py -q
```

## The builds-bet Jobs: `build/`

Plan.md v20, T2 and 5.11. Four Jobs in namespace `builds-bet` on the MultiKueue manager, each rendered by
`build/render_build.py` (host side, Python 3.13) and submitted through `ledger.py create`:

| Job | `--` | Kind label | generateName | Script | Reads | Writes |
| --- | --- | --- | --- | --- | --- | --- |
| build of one commit | (default) | `bet2428-bench-build` | `bet2428-bench-build-<12 hex>-` | `reports.sh` + `build.sh` | `in/bet/bet2428/build-inputs/` | `results/BET-2428/bench/build-outputs/<commit>/` |
| guard-axiom read of a build | `--guard` | `bet2428-bench-guard` | `bet2428-bench-guard-<12 hex>-` | `reports.sh` + `guard.sh` | that build's folder | `results/BET-2428/bench/guard-axioms/<commit>/` |
| TERM test of the pod reports | `--test-build-end` | `bet2428-bench-build` | `bet2428-bench-build-end-test-` | build.sh's GCS block + `test_build_end.sh` | | its own pod reports |
| workbench of one commit (below, "The workbench") | `--workbench` | `bet2428-bench-build` | `bet2428-bench-workbench-<12 hex>-` | `reports.sh` + `workbench.sh` | `in/bet/bet2428/build-inputs/`, `in/bet/bet2428/workbench/<intent>/` | `results/BET-2428/bench/workbench/<intent>/` |

`--with-test-suite` makes the build k3's build of one tree (below, "k3's build") into
`build-outputs/<commit>-test-suite/` (and makes a guard read that build into `guard-axioms/<commit>-test-suite/`);
`--added-test <target>.vo` (repeated, only with `--with-test-suite`) gives it `ADDED_TESTS`. Each Job has the shape of
BET-1402's (`w4-builds/jobs/H1-F.yaml`,
`guard-F-H1-r2.yaml`; their JSON copies are in `build/fixtures/`, and `test_render_build.py` pins every field that
differs): H1's image, the Spot compute class, 16 CPUs and 64 GiB for a build (2 and 16 GiB for a guard read, 1 and
1 GiB for the test), `podReplacementPolicy: Failed`, `ttlSecondsAfterFinished` 86,400, `activeDeadlineSeconds` 14,400
(guard 7,200, test 900) on the Job and the pod. Labels on the Job and its pod template: `theorem.dev/issue: BET-2428`,
the kind, `theorem.dev/omp-session` (`--session`) and the intent; `theorem.dev/cpu-qos: guaranteed` on the pod
template; the annotation `theorem.dev/omp-session-title: BET-2428 implementer` on both; no queue label (the build
queue policy writes it) and no BET-1402 label, annotation or variable. `--reports post-cutover` writes the pods'
reports under `bench/post-cutover/` and renders the Job with `suspend: true`; `ledger.py create` takes pre-drivers
manifests only, so after the cutover the drivers' `budget` gates the create (5.11, "The cutover", step 4).

Every renderer takes H1's image from `bench/h1.py`: the digest is pinned there, and the repository comes from
`BET2428_H1_IMAGE_REPO` (the reference that `dispatch://BET-2428/spec`, "Where the work runs", names, without its
digest). The name is not written in this public repository, because its push check refuses a word in it; a render
with the variable unset or of another form is refused.

```sh
python3 bench/build/render_build.py --commit <40 hex> --reports pre-drivers --session <omp session id> \
  [--with-test-suite [--added-test <target>.vo]...] [--guard | --test-build-end | --workbench] [--planted no-end] \
  [--stage] --out job.json
```

It draws an intent id, stamps the manifest (`ledger.stamp_intent`), writes it as JSON to `--out` (never over a file:
a rendered manifest is never created twice), and prints its sha256 and the `ledger.py create` command. It never
submits. The source tarball of a commit is `git archive --format=tar.gz --prefix=metarocq/ <commit>` of this
repository, run with no system, global or `GIT_*` git configuration and git's own gzip; for F it is BET-1402's staged
tarball byte for byte (sha256 `7bf018a1…`), and its sha256 goes into the build's `INPUTS` beside BET-1402's other
three inputs, staged already. `--stage` first writes, create-only, the tarball to
`in/bet/bet2428/build-inputs/metarocq-<commit>.tar.gz`, and `podreport.py` plus the Job's helper modules to
`in/bet/bet2428/bench/<sha256>/<name>` (through `ledger.GcloudBucket`, so `BET2428_GT_E68F` must be set).
An object there with other bytes is refused. Jobs verify each helper's digest before executing it; an absent or corrupt
helper stops before compilation, exit 2. A guard render resolves the completed build, then reads its unchanged
`build.json` (it must name the commit) and `metarocq.tar.gz.sha256` for `TARBALL_SHA`.

### Publication of build, guard and diagnostic-plugin outputs

`publication.py` owns publication and resolution. Each pod uploads its artifacts, including the unchanged historical
completion record (`build.json`, `pod-facts.txt` or `plugin.json`), below a fresh immutable
`<output>/attempts/<random id>/` prefix. Only after all uploads succeed does it create `<output>/complete.json`.
That reference names the commit, completion record, attempt and artifact list. It is never replaced. Readers resolve
one complete attempt before reading any artifacts; explicit tarballs may name that resolved prefix directly.
Historical outputs keep their direct layout and their exact bytes.

| State or event | Publication and reader result |
| --- | --- |
| Failure after the first artifact; replacement produces different bytes | Leave the partial attempt untouched; publish a fresh attempt and read only its artifacts |
| Failure immediately before the final reference | No finished output; a replacement can publish a fresh attempt |
| No reference and no historical completion record | Not finished; artifacts alone do not count |
| Incomplete, malformed or other-commit reference | Refuse with its cause; never fall back to historical artifacts |
| Complete historical direct layout | When an expected commit is supplied, require the marker to name it; read the original prefix without rewriting any object |
| Historical marker with a wrong or unreadable commit, expected commit supplied | Refuse with the commit identity cause; never skip work as already finished |
| Partial historical direct layout without its completion record | Not finished; it cannot block a new immutable attempt |
| Two attempts race to create the final reference | Resolve the complete winner; refuse an unreadable or conflicting winner |
| Authentication, permission or service refusal | Preserve the service error; do not treat it as an absent object or a publication race |
| Artifacts from several attempts are present | Read only the one prefix named by the final reference; never fill missing files from another attempt |

Shared host operations belong to `host_ops.py`: `stage`, `write_out`, `git_archive`, `source_tarball`,
`build_output`, `guard_output`, `podreport_object`, helper staging (`helper_input`, `helper_env`), and GCS composition
(`gcs_block`, `compose_gcs`). `container_command(prelude, bootstrap)` keeps the strict cgroup prelude shared by the
check and diagnostic renderers. No renderer imports another renderer.

`publication.publish(store, prefix, marker, commit, files, *, attempt=None)` streams local files into an immutable
attempt and returns the completed winner's prefix. `publication.resolve(store, prefix, marker, *, commit=None)`
returns one completed prefix or `None`; a present malformed or incomplete reference raises `publication.Refused`.
The store provides `read`, `exists`, `create` and `upload`; `GcsStore` uses build.sh's shared client in Jobs, while
`host_ops.resolve_output` adapts the host bucket and checks the commit encoded by a bench output path. Without an
explicit commit, it reads the commit from the output folder's name: `<commit>`, `<commit>-test-suite`,
`<commit>-schedule-capture`, `<commit>-test-suite-schedule-capture`, `<commit>-preforce-capture`,
`<commit>-test-suite-preforce-capture` or `<commit>-diagnostic-plugin`, then passes it to `publication.resolve`.
`publication.resolve`'s commit check is unchanged: given a commit, it refuses a reference of another commit and, in
either layout, a marker of another commit. A folder name of another form binds no commit.
`publication.local_folder` resolves downloaded guard folders for `x4_record.compare_assumptions`, including k3's
`assumptions` command. `render_build.built_tarball`, `render_job.read_build` and
`capture_diagnostics.resolved_tarball` resolve before pinning any artifact paths. The raw `build.json` or `plugin.json`
stays beside the selected tarball, so pod configs and historical records keep their accepted schemas.


**`build.sh`** and **`guard.sh`** are BET-1402's `w4-builds/build.sh` and `guard.sh` with these changes: their input
and output folders come from the Job (`IN`, `DEST`, and `BUILD` for the guard); BET-1402's done check, `main` and
uploads run as the function `work`; with `WITH_TEST_SUITE=1` the compile step is k3's build (below; it needs GNU time
for `TIMED=1`, else the build stops at exit 35), and the install loop keeps the seven directories; the build uploads
`extracted-src.tar.gz`, a tar of `safechecker-plugin/src/` after the build, on success (required) and on failure. A
build's `build.json` names checker `F` (BET-1402's `build_record.py` takes only its checkers), and its `commit` is the
commit built.

**Probe-only schedule captures** (plan.md v25, G1; `PROBE.md`): add `--schedule-capture` to a build render.
It refuses guard, workbench, report-TERM-test and planted modes. The renderer adds `SCHEDULE_CAPTURE=1` only for
this mode and uses a separate destination, `<commit>[-test-suite]-schedule-capture/`; ordinary builds and the
frozen format-2 F tarball are unchanged. After plugin install, build.sh runs
`BET2428_PROBE=1 BET2428_PROBE_ALL=1 make -C bench/schedule_probe capture`, with those variables on this command
only. Missing target, harness link failure or a failed capture gives deterministic exit 38. The plugin reads
`BET2428_PROBE_ALL` in any process that loads it; only the commands that run `capture` and `capture-gc` set it.

The harness calls actual extracted `convert` on schedule_rows' synthetic inputs, for S1–S7 and Conv/Cumul, and
checks the saved ordinary/nested-fuel diagnostic and full-machine rescue. It uses real phase/declaration hooks,
compares verdict output with the probe off, and first captures a tiny synthetic SafeCheck. Raw output, exits,
the commands as executed, and hashes are included as `schedule-probe/` files in the selected immutable build
attempt. A failed tiny run stops the target before the S rows and keeps its exit, stdout, stderr,
`source-sha256.txt` and `raw-sha256.txt`. The files upload before that attempt's `build.json` and the final
`complete.json` reference. A capture or publication failure retains partial raw files under
`<output>/failed/<pod>/schedule-probe/`, without publishing a success marker. A failed upload of the attempt, or of
the retained `schedule-probe/` files, ends the pod with exit 4, which is retryable: with `backoffLimit` 3, the Job
can start up to three more pods, each a cold build, within its deadline. Shared `host_ops` build-path resolution
recognizes both capture suffixes and checks their encoded commit, including legacy direct layouts. No compiler runs
in the issue pod. The implementer runs H1 capture and preserves its raw files and provenance privately before any
format-3 parser/valid-fixture work; no successful traces are fabricated.

The S-row processes end before the writer's first 30-s `gc` line, so their captures hold no `gc` line. A separate
target, `BET2428_PROBE=1 BET2428_PROBE_ALL=1 make -C bench/schedule_probe capture-gc GC_CAPTURE_DIR=<dir>`, run by
an explicit command in the H1 Job (build.sh does not run it), captures actual writer `gc` lines inside an open
short-machine, oracle and full-machine attempt. Its modes `gc-short`, `gc-oracle` and `gc-full` reuse S3's and S4's
typed inputs, add only idle waits and runtime GC calls, and are labelled GC-only: no benchmark figure comes from
them. Each runs to its end (exit 0) and under a cap inside its target attempt (exit 124); `PROBE.md`, "GC capture",
gives the modes, the expected lines and the caps.

**Probe-only pre-force census captures** (plan.md v31, G1, rows B1 to B13; `PROBE.md`, "H1 capture surface"): add
`--preforce-capture` to a build render. The renderer adds `PREFORCE_CAPTURE=1` only for this mode and uses its own
destination, `<commit>-preforce-capture/`, or `<commit>-test-suite-preforce-capture/` with `--with-test-suite` (k3's
build, then the capture). It refuses `--schedule-capture`, guard, workbench, report-TERM-test and planted modes before
any archive, stage or manifest. build.sh refuses a `PREFORCE_CAPTURE` that is set to anything but `1` (empty, `0` or
another value), and both capture variables set to `1`, with exit 2 before the build starts. After plugin install,
build.sh runs `BET2428_PROBE=1 make -C bench/preforce_probe capture CAPTURE_DIR="$OUT/preforce-probe"`, with
`BET2428_PROBE` on this command only, and keeps `capture.log` and `capture.exit` in that folder. A nonzero exit, or
`commands.txt`, `source-sha256.txt` or `raw-sha256.txt` absent or empty, gives deterministic exit 39 and publishes no
attempt: `build.log`, `build.exit` and the `preforce-probe/` files go to `<output>/failed/<pod>/`, where no reader
resolves them. On success the `preforce-probe/` files go into the immutable build attempt before its `build.json` and
the final `complete.json`. A failed upload ends the pod with exit 4, retried as for the schedule capture. Readers
resolve the complete same-commit attempt of either folder, in the direct or the referenced layout, and refuse a marker
or reference of another commit (`host_ops.resolve_output`, above). `build/test_render_build.py::test_render_preforce_capture`
runs rows B1 to B13; `test_preforce_read.py::test_preforce_capture_resolution` runs `render_job.read_build` and
`capture_diagnostics.resolved_tarball` on valid, wrong-commit and incomplete captures.

**k3's build** (Verification document v4, k3; plan.md v25, T6; the architect's target set,
dispatch://BET-2428/comment/38c670de-5bfb-492d-ac43-d1fc05db8500), build.sh's `k3_build`, after `configure.sh local`,
in a subshell whose `OCAMLPATH` is this tree's `template-rocq/`, `safechecker-plugin/src` and `erasure-plugin/src`,
then the inherited toolchain `OCAMLPATH` (set from that value alone; unset gives an empty last entry, as the root
Makefile's own form). Each command runs through `k3_run`: its whole output goes to `k3/<name>.log`, whose first line
is `OCAMLPATH=<value>`, and its exit to `k3/commands.tsv` and to `build.log` (`k3 <name> exit <rc>`):

1. `required`: `make -j$JOBS utils common template-rocq pcuic safechecker template-pcuic safechecker-plugin quotation
   TIMED=1`; a nonzero exit ends the build at exit 36 (nothing more runs, no inventory);
2. keep-going, none of them failing the build: `erasure` (`make -k -j$JOBS -C erasure TIMED=1`), `erasure-plugin`
   (the same `-C erasure-plugin`), `test-suite-makefile` (`make -C test-suite Makefile.rocq`), `test-suite`
   (`make -k -j$JOBS -C test-suite -f Makefile.rocq TIMED=1`), then `check-1` ... `check-9`, `K3_CHECKS`, each alone
   in `test-suite/`: `bugs`' eight shell checks and `all`'s `make -C plugin-demo`, as F's `test-suite/Makefile` lists
   them (`test_render_build.py` holds the list equal to F's Makefile), then `added-1`, ... (`make -C test-suite -f
   Makefile.rocq TIMED=1 <target>`, each target of `ADDED_TESTS`);
3. `k3-inventory.json` by `k3_inventory.py`, staged unchanged as `/scratch/k3-inventory.py` (standard library);
   a helper that refuses (an unreadable log or project file, ...) ends the build at exit 37.

The install, pack, cmxs, smoke and record steps then run as in the plain build, with the inherited `OCAMLPATH`. The
build uploads `k3-inventory.json` and every file of `k3/` beside `build.json` (before it), and on failure what it has
below `failed/<pod>/`. `ADDED_TESTS` is checked before any work, by the helper's `targets_refusal` (the renderer and
`k3.py` import `k3_inventory.targets_refusal` directly): each word a `.vo` target below `test-suite/` (segments of
letters, digits, `_` and `-`), none twice; unset with the test-suite, or set without it, exits 2. Exits 36 and 37 are
in `BUILD_DETERMINISTIC_EXITS`. A second build of the same commit resolves a completed output and does nothing,
whatever its `ADDED_TESTS`: `k3.py compare` then refuses a head build whose `ADDED_TESTS` are not `--added`.

The inventory (format 1; the helper's `inventory_problem` is the one check of its form, for the writer and for
`k3.py`): the commit; `ocamlpath` and `ocamlpath_inherited` (null: unset); each command's text and exit; for each
`.v` file that `erasure/_RocqProject.in`, `erasure-plugin/_RocqProject.in` and `_PluginProject.in`, and
`test-suite/_RocqProject.in` list, `compiled` (its `.vo` exists: the tree is fresh), `failed` (its project's log, or
an added target's for the test-suite, holds a Rocq error located in it: `File "./<path>", line ...` then `Error:`;
the message is kept) or `blocked` (neither); for each added target, `compiled`, `failed`, `blocked` or `missing` (no
`.v` source); `makefile_checks`, the tree's own `test-suite/Makefile` checks, or `{refused: <why>}`; and
`tool_errors` (at most 50 of `tool_errors_total`): an exit 126 or 127, a shell's or make's "not found" / "No such
file or directory", `Findlib error`, `ocamlfind: Package ... not found`, a missing logical path or library, `Dynlink
error`, inconsistent assumptions, coqdep's library "not found in the loadpath", make's "No rule to make target" for
anything but a `.vo` whose source exists (that one is a dependency block) or an added target itself (its state says
it), and a `.vo` recipe of a keep-going build or an added target that failed with no Rocq error located in its file.
A make line's path is read against the directory its make level entered, or the nearest level above that entered one.

**`reports.sh`** (definitions only) writes the pod's reports through `podreport.py`'s command line. `reports_begin`,
before any work: `podreport.py` downloaded and its sha256 checked, `start` (a pod that cannot write `start.json`
stops, exit 1; an input refused, exit 2), the traps, and `beat-loop` in the background. `reports_run work`: the work
in the background in a process group of its own (`set -m`), beside the beat loop; the work's end gives `end.json` with
its exit code and that exit; the beat loop's end sends TERM to the work's group and gives `end.json` with exit 6 and
`setup_error` `{step: beat}` whose message gives the loop's exit and last line. TERM sends TERM to the work's group, waits for it, and
writes `end.json` with exit 143 (no upload: the pod has 25 s). Any other exit after the traps writes `end.json` with
`setup_error` `{step: exit}`. A flag file lets `end.json` be tried once. `BET2428_PLANTED=no-end`, only with the Job's
label `theorem.dev/planted: no-end` (`--planted no-end`; the renderer refuses a mode without its label, a label
without its mode and an unknown mode), writes no `end.json` (plan Section 9). Needs bash 5.1 (`wait -n -p`).

**`test_build_end.sh`** sends signals, so it runs in its Job only, never in the issue pod: it runs `reports.sh` with a
`sleep 3141` body in a child bash, waits for the body and the pod's first beat (`beats/000001.json`, or
`beats/000002.json` when the first write failed), sends TERM, and passes when the child exits 143, the body is gone,
the child's log shows one `end.json` write, and the bucket holds this pod's `start.json`, its newest beat (the largest
`<seq>` present below 20) and `end.json` (`exit_code` 143, `setup_error` null, start ≤ newest beat ≤ end). The
child's reports are the test pod's own; the read-back after `end.json` takes seconds more of the pod.

Tests (BET-1402's Job specs and F's build outputs in `build/fixtures/`, sources in `build/fixtures/SOURCES.md`; the
real `git archive` of F; the fakes of `conftest.py`):

```sh
cd "$LEGION_WORKSPACE" && BET2428_GT_E68F=/legion/scratch/tmp/bet2428-impl/src/gt-e68f \
  uv run --with pytest --no-project pytest -p no:cacheprovider bench/build/test_render_build.py -q
```

## Check k3: `k3.py`

Verification document v4, k3 (and so T6 and k8's build comparison), host side, Python 3.13; the module docstring is
the contract. One owner function per rule, each with its table in `test_k3.py`:

```sh
python3 bench/k3.py compare --base <BASE k3-inventory.json> --base-commit <40 hex> \
  --head <head k3-inventory.json> --head-commit <40 hex> [--added <target>.vo ...]
python3 bench/k3.py negative-control --base <inventory> --base-commit <hex> --head <inventory> --head-commit <hex>
python3 bench/k3.py audit --base <40 hex> --head <40 hex> --repo <jj repository>
python3 bench/k3.py assumptions --base <BASE guard.sh output folder> --head <head guard.sh output folder>
```

Exit 0: passed; 1: refused or failed (`refused: <reason>` when no verdict can be made); 2: a usage error.

- `compare_builds(base, head, added, *, base_commit, head_commit)`: no comparison (`refused:`), in this order, for a
  claimed commit not 40 hex or an `--added` target of another form; an inventory absent, empty, unreadable or of
  another form; one of another commit than claimed; the eight targets not exiting 0 at BASE or HEAD; a tool,
  configuration or missing-package error line at either tree; BASE's `makefile_checks` other than the checks it ran,
  or a head that ran other checks. Then each refusal names its item: a file compiled at BASE that is missing, failed
  or blocked at HEAD; a check passing at BASE that does not at HEAD; a check of HEAD's `test-suite/Makefile` that was
  not run, or that Makefile not read; an `--added` target the head build did not attempt, or attempted and not
  compiled; a target the head build attempted that `--added` does not name; a `test-suite/` file new at HEAD that is
  not compiled. BASE's own failed and blocked files and failing checks are printed with their state at HEAD, and
  refuse nothing.
- `negative_control(base, head, *, base_commit, head_commit)`: k3's negative control. Copy 1 removes the first file
  (projects in order, paths sorted) compiled at BASE and HEAD from HEAD's inventory; copy 2 makes the first check
  passing at both exit 1 at HEAD. Each copy, written by the helper's serializer, goes through `compare_builds` with
  the head build's own `ADDED_TESTS`; the control passes when each adds to the real comparison exactly the refusal
  naming its item, and BASE's and HEAD's keep-going exits (erasure, erasure-plugin, test-suite) are not all 0 in
  each copy. The inventories are read, never written.
- `audit_source(diff_text, head_tree)`: k3's source audit. `x4_record.diff_rules` gives the added `Admitted`,
  `admit`, `Axiom(s)`, `Parameter(s)` and `Conjecture(s)` lines and every changed line of `quoter.ml` (each a
  refusal) and the added extraction directives (printed for the record's trusted-code list, 5.7 rows 18 and 19).
  `x4_record.head_changes` gives each changed file's changed lines at the head; `read_proofs` reads each changed `.v`
  file whole at the head: its sentences (Rocq's lexer: a `.` and a blank, out of nested comments and strings), and
  each declaration with its span and closing: `Lemma`, `Theorem` and the other theorem keywords, `Goal`,
  `Definition`, `Fixpoint`, `CoFixpoint`, `Let`, `Instance`, `Function`, `Coercion` (a proof unless a `:=` out of
  brackets and of `let`s gives a body; `Function ... {measure}` and `Equations?` are proofs), Program definitions,
  `Equations`, `Derive ... for`, `MetaRocq Run` (their obligations follow: `Next Obligation`, `Obligation <n>`, `Final
  Obligation`, `Admit Obligations`), past attributes, `Local`/`Global`/`Program`/... and `Time`/`Timeout`/`Redirect`;
  `Fail` and `Succeed` change nothing. A proof is touched when its span holds an added line or a removal right
  after one of its lines; the obligations of a touched declaration are touched too. Each touched one is printed with
  its closing; anything but `Qed`, `Defined`, `Proof <term>` or a body (`:=`) is refused: `Admitted`, `Abort`, `Save`,
  an obligation or proof left open (a declaration begins first, or the file ends), `Admit Obligations`, also when the
  closing line is unchanged. A closer or `Proof` with no proof open, or an obligation of no declaration, refuses its
  file as not read. Over F's 838 `.v` files the reader reads all but `erasure/theories/EGlobalFragment.v` (an
  `Abort.Lemma` with no blank, in no project), and finds no unclosed proof in utils, common, template-rocq,
  template-pcuic, safechecker or safechecker-plugin (`test_read_proofs_over_every_v_file_of_f`).
- `audit` reads `jj --ignore-working-copy diff --git --from BASE --to HEAD` and each changed `.v` file with `jj file
  list` (empty: no such file) then `jj file show`, each call bounded by 120 s.
- `assumptions` prints `x4_record.compare_assumptions` over two `guard.sh` folders (5.8): F's read against U's gives
  the five names only U's has and `PrimInt63.leb`, only F's.

Tests (inventories written by build.sh's real `k3_build` and its helper over trees of F's files, with make and the
check scripts as bash fakes; F's real erasure errors from workbench `da8f74685bed`'s `base/log.txt`; diffs made by git
of F's files in a scratch repository, and one real jj repository for the command line):

```sh
cd "$LEGION_WORKSPACE" && BET2428_GT_E68F=/legion/scratch/tmp/bet2428-impl/src/gt-e68f \
  uv run --with pytest --no-project pytest -p no:cacheprovider bench/test_k3.py -q
```

## The workbench: `build/workbench.sh`, `workbench.py`

Plan.md v23, G1: development tooling for T5 and T6. The issue pod runs no Rocq, and a build Job takes about 35 minutes
a try, so one builds-bet Job builds a tree once and then compiles, one at a time, the file sets a proof worker sends
it, and returns each log. `render_build.py --workbench` renders it: the build Job's shape (H1's image, 16 CPUs and
64 GiB, the kind `bet2428-bench-build`, `theorem.dev/cpu-qos: guaranteed` on the pod) with the generateName
`bet2428-bench-workbench-<12 hex>-`, `activeDeadlineSeconds` 21,600, the pool's on-demand compute class `default`
(it cannot resume and runs past 4 hours, the case that class's use rule names; a Spot reclaim ended workbench
`243e4d926a35` after 18 minutes), `backoffLimit` 0 and the disruption rule alone;
the build's variables without `PATCH`, `WITH_TEST_SUITE` and `DEST`, and `WB_IN`
(`gs://theorem-build-io/in/bet/bet2428/workbench`), `WB_OUT` (`gs://theorem-build-io/results/BET-2428/bench/workbench`),
`WB_SECONDS` 20,700 (the loop's own stop, 900 s before the deadline) and `WB_POLL` 15. Its script is `reports.sh`, then
`workbench.sh` with its marker line replaced by build.sh's GCS client block (`host_ops.compose_gcs`; a marker other
than once, as a line of its own, is refused). It refuses `--with-test-suite` and `--planted`; `--stage`
stages the source tarball, `podreport.py` and `workbench_sync.py`.

```sh
export PATH="$TMPDIR/gke/bin:$PATH"   # kubectl's gke-gcloud-auth-plugin, for wait
python3 bench/build/render_build.py --workbench --commit <40 hex> --reports pre-drivers --session <omp session id> \
  --stage --out wb.json                # then the ledger.py create line it prints
python3 bench/workbench.py send --intent <id> --repo <jj workspace root> --base <the same commit> \
  --cmd 'make -C test-suite -f Makefile.rocq eta_cbn_schedule.vo' [--output <path>]...
python3 bench/workbench.py wait --intent <id> --n <n> [--timeout 10800] [--log-out <file>]
python3 bench/workbench.py stop --intent <id>
```

**`workbench.sh`** (in the Job only): build.sh's phases start, inputs, env, deps-check, extlib, equations and configure,
with their commands and exit codes (the tree is copied to `/scratch/pristine` before configure); then
`make -j"$JOBS" $TARGETS TIMED=1` (build.sh's seven TARGETS; at F the root `all` fails in `erasure/`), uploaded as `base/log.txt` and `base/exit.json` (`{exit, seconds, commit}`), and the line
`workbench base exit <rc> seconds <s>` (a failed base build ends the work, exit 33). Then the loop over
n = 1, 2, ...: the object `stop` ends it (`workbench stop`, exit 0); past `WB_SECONDS` it ends (`workbench out of time`,
exit 0, and a request found then is not started); request `<n>.tar.gz` is processed, then n + 1; else
`workbench idle <UTC time>` at most once a minute and a poll every `WB_POLL` s. Three polls in a row with a failed
bucket read (an existence check or a request's download) end the work, exit 70; a failed upload, exit 4; a failed step
on the pod's disk, exit 5. A request tarball holds `cmd` (bash text, required), `files/<path>` (the whole content of
each file that differs from the base commit), `deleted` and `outputs` (optional, one repository path a line). It is
extracted to `/scratch/wb/<n>/`, synced (below), and its `cmd` runs in the tree under `timeout <L>`, L = 10,800 s, or
the seconds left before `WB_SECONDS` when fewer. Then, each create-only: `<n>/log.txt` (the sync's and the command's
output), `<n>/outputs.tar.gz` when the request lists outputs and its command ran (each listed path there, a directory
with its tree, and a member `missing` naming the others), and `<n>/exit.json` last
(`{n, exit, seconds, tarball_sha256, cmd}`); then the line `workbench <n> exit <rc> seconds <s>`. `exit` is the
command's (124: its time ran out) or, when it did not run, tar's or the sync's (1: refused, the reason in the log).

The sync (`workbench_sync.py`, imported directly by the host and staged as `/scratch/wb-helper.py`): for each path of the previous request,
or given or deleted by this one, the tree gets the request's file, else nothing when the request deletes it, else the
pristine tree's file, else nothing. A file is written only where its bytes differ, so an unchanged file keeps its mtime
and make rebuilds only what changed; a file created takes the mode of the file it copies; each written or removed path
is printed; `/scratch/wb/state.json` keeps the request's paths for the next one. It refuses (exit 1, writing nothing) a
path that is empty, absolute, holds a `..`, `.` or empty segment or is below `.git/`, a path both given and deleted, an
outputs line `missing`, a member other than the four, a `cmd` absent or empty, a list that is empty, not UTF-8 or
without its last newline, a symbolic link or other non-regular file on the way, and a file to write whose parent is a
file in the tree.

**`workbench.py`** (host side, standard library; `jj`, `gcloud` and `kubectl` as subprocesses, each with a timeout).
`send` takes the paths of `jj -R <repo> diff --from <base> --name-only` (run in the workspace root), but those below
`bench/` and below any `__pycache__`: a regular file on disk goes to `files/`, an absent path to `deleted`, and
`jj diff --summary` of the same snapshot must agree line by line (`M`, `A`, `C` on disk, `D` absent). It refuses a
rename (`--name-only` lists only its new path, so the old one would stay in the tree), a symbolic link or directory, a
path or `--output` that the helper's own `path_refusal` refuses, an empty `--cmd`, a `--base` that is not 40 hex and an
intent of another form. n is one more than the largest `<n>.tar.gz` of the intent's folder (1 when there is none); a
listing that fails, holds `stop` or another name, or lacks a number below its largest is refused. The tarball is built
below `$TMPDIR` and uploaded with `gcloud storage cp --if-generation-match=0`: an object there already is refused as a
race with another send. `wait` finds the one pod of the intent in builds-bet of the worker (`$TMPDIR/central-kubeconfig`,
context `gke_theorem-agent-infra_us-central1_theorem-us-central1`), reads its log with
`timeout --foreground <s> kubectl logs -f --tail=-1 <pod>` up to the line `workbench <n> exit <rc> seconds <s>`, closes
the pipe (no signal: kubectl ends at its next write, the workbench prints a line at least once a minute and a poll),
reads `<n>/exit.json` (which must agree with the line) and `<n>/log.txt` with `gcloud storage cat`, writes the log to
`$TMPDIR/bet2428-impl/wb-logs/<id>-<n>.log` (never over a file), prints its last 150 lines, and exits with the
request's exit code. A read that ends with exit 0 before the line is no refusal: kubectl ended so while the pod still
ran for request 23 of workbench 25932694c07f. `wait` prints a line, pauses `PAUSE_SECONDS` (10 s) or half the time
left of `--timeout` if that is less, and reads the log again from its first line for all the time left (one timeout
for all the reads; less than a second left is still a read). It reads again so until it finds the line or `--timeout`
ends. Not one pod of the intent, a read that ends with another exit (124: the timeout passed), or the end of
`--timeout` (at or after it) without the line, is a refusal (exit 1) that still prints `exit.json` as read once; it
does not stop the workbench. `stop` writes `stop` create-only.

Tests (the staged module run with `python3` on temporary trees; the requests made by send's
writer and extracted by tar; workbench.sh's `request` and `loop` run in bash over a local folder as the bucket; fakes of
jj, gcloud and kubectl in the shapes they print, and `fixtures/nodes/pods-builds-bet.json`):

```sh
cd "$LEGION_WORKSPACE" && BET2428_GT_E68F=/legion/scratch/tmp/bet2428-impl/src/gt-e68f \
  uv run --with pytest --no-project pytest -p no:cacheprovider bench/test_workbench.py -q
```

## The check Jobs: `render_job.py`, `check_run.py`, `make_f_rows.py`

Plan.md v20, T3, 5.2, 5.3, 5.12, C3 and Section 11. One Job in namespace `grade` of the MultiKueue manager runs one or
more check runs in turn (one `rocq` process at a time), each with its own inputs, caps, run directory and record:
the 45 objects F accepts go in Jobs of 15, each of the 15 slow objects and each declaration run in a Job of its own
(5.12 D9 refuses a render that puts them beside another run).

```sh
python3 bench/render_job.py --object <object> [--object <object> ...] --kind object|declaration --profile none|perf \
  [--declaration <qualified name> [--probe-run <run id>]] [--sample N] \
  --build-tarball <object .../metarocq.tar.gz> --build-sha256 <sha256> [--probe] [--rerun] [--instance-type] \
  [--planted-deadline S | --planted-cap S | --planted-no-end] --reports pre-drivers|post-cutover \
  --session <omp session id> [--stage] --out job.json
```

`render_job.py` (host side, Python 3.13) reads the build's `build.json` beside its tarball (format 1, tarball
`metarocq.tar.gz`, built on H1's image, its `commit`: the commit built, never its `checker`), F's rows
(`f_rows.json` of the private fixture store, below), and `answers/r188/objects.json`, `compile.json`, `runner.py`,
`setup_gate.py` and the strict cgroup prelude of BET-1402 at `e68f6769c57e` (`git show` in `BET2428_GT_E68F`). It
checks each run with the pod's own rules
(`check_run.sample_problem`, `run_id`, `declaration_refusal`, `caps_refusal`, `parse_config`), draws an intent id, and
writes the Job as JSON to
`--out` (never over a file), stamped by `ledger.stamp_intent`; it prints the manifest's sha256 and the
`ledger.py create` command, and never submits. `--stage` first writes, create-only (`host_ops.stage`: an object
there with other bytes is refused), `check_run.py`, `podreport.py`, the store's `f_rows.json`, BET-1402's `runner.py` and
`setup_gate.py` and `objects.json` to `gs://theorem-build-io/in/bet/bet2428/driver/<sha256>/<name>`, and prints each
sha256. `in/` objects expire after 14 days: stage again before a later Job.

**Independent samples** (plan.md v23, "Independent samples and historical records";
dispatch://BET-2428/comment/1192695f-dc70-414b-abeb-9f7c4d2b71d3): `--sample N` (default 1) gives every run of the Job
its sample index, a whole number of 1 or more (any other text, `0`, `-1`, `1.5`, `nan`, `+2` or `02` included, is
refused, naming `--sample`, before anything is written). An independent sample is its own run: its own run id, run
directory and record. Sample 1's run id has no suffix: it is the run id, and the directory, that every run had before
the sample index, and a run id with no suffix means sample 1. Sample 2 and above end in `-sample<N>`; `-sample1`, a
suffix with a leading zero and any other suffix are refused. A retry of a sample renders the same `--sample`, so it
lands in the same directory and step 1 skips it once finished; a new Job, pod or session alone makes no new sample.
The full-object probe a declaration run names by default is sample 1's, whatever the declaration's own sample. The
config carries `sample` in each run (config format 2, `check_run.CONFIG_FORMAT`), and the run ids in the annotation
`theorem.dev/bench-run-ids` carry the suffix, which `ledger.py` keeps as opaque text. Tests: rows I1 to I15 are the
cases of `test_check_run.py::test_sample_identity_table` (I9 to I13 through `CheckJob.run_one`, counting the fake
host's runs of `rocq`; I14 and I15 also of `::test_sample_probe_admission`, over a probe that check_run wrote), rows
I1 to I8 through the renderer those of `test_render_job.py::test_sample_manifest_table`; the readers are held by
`test_probe_read.py::test_sample_profile_rows`, `test_x4_record.py::test_schedule_record_evidence` (its sample part)
and `test_check_run.py::test_sample_fixture_inventory`, which pins the historical fixtures byte for byte. No run of
sample 2 or above has run yet: the sampled inputs of these tests are the renderer's and the record writer's own output.

The Job has the shape of BET-1402's check Jobs (`submit.render`). `test_render_job.py::DIFFERS_FROM_BET1402` lists
every field that differs from the Job `submit.render` makes for F's run of the same object: the name
`bet2428-bench-check-<intent id>` (an intent id is unique, so no `generateName`); the labels `theorem.dev/issue:
BET-2428`, `theorem.dev/kind: bet2428-bench-check` and `theorem.dev/bench-intent` on the Job and its pod template, and
`theorem.dev/cpu-qos: guaranteed` on the pod template only (architect's note 4), `theorem.dev/planted: <mode>` on both
with a planted mode; the annotations `theorem.dev/omp-session-title: BET-2428 implementer` and, on the Job,
`theorem.dev/bench-run-ids` (the record's `run_ids`), none of BET-1402's; `activeDeadlineSeconds` from 5.12 on the Job
and the pod; `podReplacementPolicy: Failed`; the bootstrap of the container's command; and the env: `BET2428_CONFIG`,
`BET2428_PLANTED` (the planted label by the downward API), `BET2428_PROBE=1` with `--probe` (the `rocq` child inherits
it), `NODE_NAME`, and `ledger.stamp_intent`'s `BET2428_INTENT`, `BET2428_JOB_NAME` and `BET2428_REPORTS`; no
`BET1402_*` variable. Everything else is BET-1402's: queue label `legion`, `suspend: true`, ServiceAccount
`grade-jobs`, `hostUsers: false`, `procMount: Unmasked`, the writable-cgroups annotation, compute class `grade` with its
toleration, Unconfined profiles, 2 CPUs, memory of the largest memory cap plus 4 GiB, 32 GiB of disk, requests equal to
limits, the on-demand affinity for a time cap of 4 hours or more, the `podFailurePolicy` rule that ignores
`DisruptionTarget`, `backoffLimit` 1 and `ttlSecondsAfterFinished` 86,400 s (note 4). The acceptance render of
2026-12-05 (the first object of `objects.json`, F's build, kind object, profile none) and its diff against
`submit.render` are `$TMPDIR/bet2428-impl/render-check-test.yaml` and `render-check-test.diff`.

`podReplacementPolicy: Failed` beside a `podFailurePolicy` (note 10): Kubernetes allows only `Failed` when a Job has a
`podFailurePolicy`, and the manager admitted the pair on 2026-12-05 in `builds-bet` (the build Job
`bet2428-bench-build-66799c56d6f7-9tclr` was created with both). No server dry run of a check Job has been made yet;
`ledger.py create` makes one before each create.

C3's node selector, `--instance-type`: it renders `node.kubernetes.io/instance-type: <type>` in the pod's
`nodeSelector`, the type being the one F's rows of the Job's objects ran on (`n2-highmem-80`; a render whose objects
include a row of type `unknown`, 13 of the 60, or two types, is refused). No dry run of this form has been made. The
manager's server dry run does not reach the worker, and running-heavy-jobs' `references/admission.md` says that GKE's
Warden webhook on a worker refuses `node.kubernetes.io/instance-type` as a node selector or a node affinity: a dry
run that passes on the manager does not show that the worker admits the Job. Render without `--instance-type` unless
the first Job with it is seen admitted on its worker; each run records its node and instance type either way.

**5.12, `job_deadline_for(runs)`**: 1,800 s plus each run's expected time, rounded up: ten times F's wall for an object
F accepts, at least 300 s; the time cap for one of the 15 (F's row at the cap), a declaration run (7,200 s) and a
rerun (`--rerun`), each alone in its Job. A planted deadline (`--planted-deadline S`) replaces it, with the label
`theorem.dev/planted: deadline`. The planted modes `deadline`, `cap` (`--planted-cap S`, a test cap of 1 to 19,779 s
for object runs) and `no-end` (the pod writes no `end.json`) each carry their label; `check_planted` refuses a mode
without its label, the label without its mode, an unknown value, or a value by any route but the label's downward API,
and argparse refuses two modes at once. D3 refuses the render for an object that F accepts with no F row, or with an F
wall that is not a positive int or float that a float holds as a finite value. A JSON integer beyond the float range
is such a wall.

**The bootstrap** (`render_job.BOOTSTRAP`, run after the cgroup prelude in the image's `python3 -I`) downloads the four
driver files of `BET2428_CONFIG` with the metadata server's token into `/tmp/bet2428-driver/`, three tries each:
`check_run.py` or `podreport.py` not downloaded exits 4, of another sha256 exits 5 (no record can be written without
them; no `end.json`, so the ledger charges the pod by P5); BET-1402's two files are kept as they came, with each answer
in `fetched.json`, for `check_run.py`'s driver row. Then `python3 -I check_run.py`.

**`check_run.py`** (pod side, standard library, Python 3.12; its module docstring is the contract). Its inputs are
`BET2428_CONFIG` (`parse_config`; another form exits 2 after `start.json`, with `end.json` naming `config`: config
format 2 gives each run its `sample`, never defaulted, which must be its run id's; format 1, every Job before the
sample index, gives none and its runs read as sample 1), `BET2428_PLANTED`, `BET2428_PROBE`, `NODE_NAME` and
`podreport`'s. Per run, 5.3's steps: earlier pods (step 1, over this run id's directory only: a record there of
another run id, so of another sample, refuses the run as `earlier pod unreadable`); the
gate `check_inputs` (5.2), whose refusals `record.json` keeps as `input_refused`: `image`, `driver: <file>: absent |
empty | sha256 | download | import`, `objects: absent | empty | sha256 | download`, `object`, `build: absent | empty |
sha256 | download`, `build: build.json: absent | empty | sha256 | download | commit`, `tree: absent | empty | sha256 |
download`, `kind`, `profile`, `declaration`, `caps`, `caps: f_rows.json: absent | empty | sha256 | download |
unreadable`, `run id`; then `setup_failed` for `child environment`, `rocq`, `build extraction`, `tree extraction`,
`cgroup: ...` (step 3) and `stack: ...` (step 4); then `rocq`. The run id is
`<12 hex of the build commit>-<object>-<kind>-<12 hex of the declaration's sha256, or none>-<profile>-cap<time cap>`,
then `-sample<N>` for sample 2 and above (none for sample 1; `run_id`, read by `read_run_id`, at most 200 bytes),
and the run directory `gs://theorem-build-io/results/BET-2428/bench/run-dirs/<run id>/<pod>/`, which receives, each
object create-only, the check file `bet1402_check.v`, `output.txt`, `pod.log`, `samples.jsonl` (with
`samples-<n>.jsonl` every 15 minutes during the run), `perf.data` and `perf-report.txt` for a perf run, `record.json`,
then `done.json` (`{format: 1, run_id, pod}`: its run id names the sample). `record.json` (`read_record` is its
reader) is format 3 and holds every key of `check_run.RECORD_KEYS`: the run id and its `sample`, pod, Job, intent,
object, kind, declaration and its probe run, profile and `perf`
(`{probe, used, report}`), `probe`, `planted`, the build commit, the sha256 of the build, tree, `objects.json`,
`f_rows.json` and the driver files, the image digest, caps, node, instance type (the metadata server's
`instance/machine-type`, or `not served`: the grade pods' metadata server serves no instance type, so `node_types.py`
reads it on the worker), `node_cpu` (`read_node_cpu`: `{model, cpus, mem_total_kb, errors}`, the first `model name` of
`/proc/cpuinfo`, `os.cpu_count()` and `MemTotal` of `/proc/meminfo`, read once a pod; each value that does not read
is null and `errors` names why, never a default; the architect's ruling,
dispatch://BET-2428/comment/d14334bd-abf8-4840-8592-59717c600ec8), the check file's sha256, `argv` and the
executable, `input_refused`, `setup_failed`, exit status, `time_cap`, `oom_killed`, wall and CPU seconds,
`memory_peak_bytes`, the raw facts, and the times. `read_record` reads format 1 too (`RECORD_KEYS_V1`, no
`node_cpu`: every run before 2026-12-06) and format 2 (`RECORD_KEYS_V2`, no `sample`: every run before the sample
index), each format with exactly its keys, and no other format; formats 1 and 2 mean sample 1, their bytes unchanged,
and the record `read_record` gives carries `sample` for all three. Every record's run id is of `run_id`'s form and
its sample is the run id's, else the record is refused. A record of a run that ran holds wall and CPU seconds of 0 or
more that a float holds as finite values. A JSON integer beyond the float range there does not read: step 1 gives
`earlier pod unreadable`, and the probe read of a declaration run is `unreadable`. A kind=declaration run passes only
for a declaration that a finished probe run of the same object at the same build, of any sample (a declaration of
sample 2 or 3 names the full-object probe of sample 1), names in a `decl-start` probe line (`BET2428-PROBE {"ev":
"decl-start", "name": ...}`), the probe directory's record being that probe run id's.

It reuses BET-1402's `runner` (loaded from the staged copy): `answer_check_file` and `compile_argv` for the command,
its GCS client (`_request`, `download`, `upload`), `_extract`, `_make_leaf`, `Child` (16 GiB stack, the leaf joined
before `exec`, `cgroup.kill` at the time cap), `_step_facts`, `stack_limits_kb`, `child_environ` with
`submit.HOSTS["H1"]`'s opam spec, and `setup_gate.local_oom_counts`; where its behaviour is not 5.3's (its `finished`
rule of step 1, its 6 upload tries, its per-run tree extraction, `install_metarocq`'s download that cannot tell a 404)
`check_run.py` says why in a comment. A failed beat write stops nothing (dispatch://BET-2428/comment/066ad4eb-dcb3-461d-b4fa-8612b74584f6);
a beat thread that ends stops the `rocq` child, leaves that run without `done.json`, runs no further run and exits 6
with `setup_error` `{step: beat}`. Exit codes: 0, 1 (`start.json` not written, or a run failed without its records),
2, 3 (an upload failed 3 times: the record is printed to the pod's log, no `done.json`), 4 (an earlier pod
unreadable), 6; with several, the first of 6, 3, 1, 4. It has no `TERM` handler: a pod deleted during a run leaves
no `end.json`, and the ledger charges its newest written beat plus 60 s (P3, P12).

**`f_rows.json`** (in the private fixture store) holds F's 60 rows in `objects.json`'s order: run id, Job, pod, F's
verdict (BET-1402's T1 over the record and the whole output), wall, CPU, `memory.peak`, caps, exit status,
`timer_fired`, node, instance type (BET-1402's Job record, `unknown` where null: 47 `n2-highmem-80`, 13 `unknown`),
the check file's sha256, the object's entry of `objects.json`, and the record's sha256. `make_f_rows.py` makes it from
the store's `f-runs/` and `f-jobs/` (sources in the store's `SOURCES.md`), byte for byte as from `gs://` itself. Its
format stays 1 (`check_run.FORMAT`, which `done.json` uses too), apart from the config's format (plan.md v23, note 1).

Departures from the plan's words, each to the implementer:

- The config carries the object's entry, and the pod also downloads `objects.json` (5.2's row) and `f_rows.json` (to
  read F's memory cap by the object's name); a config entry other than `objects.json`'s is refused `object`, an
  `f_rows.json` that does not read `caps: f_rows.json: <reason>`.
- A run with no usable run id, or of no `sample` or another than its run id's (plan.md v23, I5), stops the pod before
  any run (exit 2): no directory can hold its `run id` refusal, and a sample that is not its run id's names no one
  directory.
- A run directory's pod whose record is another run id's (another sample's, I12) refuses step 1 as `earlier pod
  unreadable` (exit 4) rather than ending or rerunning the run.
- A pod whose `runner.py` was refused writes each run's refusal through `podreport`'s client without step 1, which
  reads through `runner.py`: the refusal goes into the pod's own new directory, and no earlier pod's files change.
- A step-1 listing that fails is a run that failed without records (exit 1), not an earlier pod unreadable.
- The setup steps `child environment`, `rocq`, `build extraction` and `tree extraction` are `setup_failed` steps
  beside 5.3's `cgroup` and `stack`; the build and the tree are extracted once a Job.
- The perf wrapper's `perf` is run by its path on the child's `PATH` (`runner.Child` calls `execve`); `argv` records
  the plan's form.
- The image digest is the config's: the downward API does not expose a container's image, and the container runs H1's
  image by that digest.

Tests (the private fixture store, BET-1402's documents at `e68f6769c57e`, the fakes of `conftest.py` and of each test
file; no fork, cgroup, kill, bucket or cluster):

```sh
cd "$LEGION_WORKSPACE" && BET2428_GT_E68F=/legion/scratch/tmp/bet2428-impl/src/gt-e68f \
  uv run --with pytest --no-project pytest -p no:cacheprovider bench/test_check_run.py bench/test_render_job.py \
  bench/test_private_fixtures.py bench/test_node_types.py -q
```

## The nodes' instance types: `node_types.py`

The architect's ruling (dispatch://BET-2428/comment/d14334bd-abf8-4840-8592-59717c600ec8): each run records its
node's instance type and the CPU model beside its wall and CPU time. `check_run.py` records the CPU model
(`node_cpu`), but not the instance type: the grade pods' metadata server does not serve `instance/machine-type`, and a
pod has no Kubernetes token. The issue pod reads the node's label `node.kubernetes.io/instance-type` on the worker,
while the node exists (a worker scales a node away after its Job):

```sh
export PATH="$TMPDIR/gke/bin:$PATH"
python3 bench/node_types.py snapshot          # while the issue's Jobs run
python3 bench/node_types.py lookup <node> [<node> ...]
```

`snapshot` lists the pods labelled `theorem.dev/issue=BET-2428` in namespace `grade` of both grade workers
(`$TMPDIR/grade-kubeconfig`, contexts `gke_theorem-agent-infra_us-central1_theorem-us-central1` and
`gke_theorem-agent-infra_us-west1-b_grade-us-west1`) and in namespace `builds-bet` of the builds worker
(`$TMPDIR/central-kubeconfig`), reads each scheduled pod's node once (`grade_stage.kubectl`, each call bounded by
`grade_stage.READ_SECONDS`), and writes one JSON line per pod, `{format, time, context, namespace, job, pod, phase,
node, instance_type, error}`, to stdout and create-only to
`gs://theorem-build-io/results/BET-2428/bench/node-types/<YYYYmmddTHHMMSSZ>.jsonl`. A pod not yet scheduled has
`node` null; a node read that fails (a node already gone: `NotFound`) or a node without the label has
`instance_type` null and the read's message in `error`; a pod list that fails is one line of its worker with `error`.
Exit 0: written and every read answered; 1: written with a failed read, or refused. `lookup` reads that folder:
the `.jsonl` snapshots and the implementer's hand snapshot `node-types-20261206T0339Z.tsv` (tab-separated: context,
job, pod, phase, node, instance type). It refuses a node that no snapshot gives an instance type (naming the failed
reads, if any), two snapshots that give a node two types, and any object or line of another form. The fixtures are
real worker answers read 2026-12-06, the pods' env values removed (`fixtures/nodes/SOURCES.md`).

## The private fixture store: `private_fixtures.py`, `private_fixtures.lock`

This public repository holds none of the r188 answer's content: the push of 2026-12-06 was refused by the
repository's leak check on 441 lines of task data (the object entries, check files, run records and outputs of F's
60 runs, and test literals naming the answer's library and checked roots). The tests and the check Jobs read that
data from one tarball, `gs://theorem-build-io/results/BET-2428/bench/private-fixtures/<sha256>.tar.gz`, whose sha256
and object name `private_fixtures.lock` pins. It holds `f_rows.json` (F's 60 rows, `make_f_rows.py`), `f-runs/` (F's
60 run directories), `f-jobs/` (their 60 Job records, the image repository replaced), `forged/` (F's reads of the 111
forged cases on H1: `submit.py read`'s lines and each run's `record.json` and `pod.log`, which `x4_record.check_forged`
reads), `probe/first-run/` (T2's first probe run, cut; `test_probe_read.py`), `probe/schedule-v3/` (the real typed
native S-row and GC captures, their commands and provenance), `probe/preforce-v4/` (the real format-4 census capture
of the H1 build Job at DIAG: every file of `make -C bench/preforce_probe capture`, and a `SOURCES.md` that names the
Job, its intent and attempt, the commit and the capture command, and lists each file as `<sha256>  <name>`, as
`sha256sum` prints it; `test_preforce_read.py::test_preforce_fixture_inventory`), `v4-calibration/` (V4's real
same-day F controls and the historical fa22a71c DIAG runs of the three fast objects, copied from the bucket, with a
`SOURCES.md` of their Jobs, copy commands and file hashes; the same test), `probe/same-susp-gate/` (the step gate's
real inputs: the census long report's pinned `summary.json`, F's profile-v2 format-2 probe runs of the three long
objects and one V4 F probe run of a fast object, with a `SOURCES.md` of their sources, copy commands and file hashes;
`test_same_susp_gate.py::test_same_susp_gate_fixture_inventory`) and `SOURCES.md` (the commands and
sha256 of each copy). Each new store version keeps every older member's bytes. Objects, requires and declarations in
the tests are read from it, or from `objects.json` in `BET2428_GT_E68F`, never written as literals.
`test_private_fixtures.py::test_no_task_data_in_repo` rejects actual object names, answer libraries and qualified
checked roots in tracked bench files. It does not reject generic fragments that also occur in the public checker API,
such as the prefix of its `Checked_c` constructor.

```sh
python3 bench/private_fixtures.py fetch      # BET2428_GT_E68F set: gcloud storage cp of the pinned object, sha256
                                             # checked, extracted to $BET2428_PRIVATE_FIXTURES, default
                                             # $TMPDIR/bet2428-private-fixtures/<sha256>/
python3 bench/private_fixtures.py fetch --tarball <a local copy>
python3 bench/private_fixtures.py make <source directory> --out <tarball> [--write-lock]   # prints the upload command
```

`make` writes the tarball deterministically (members in name order, mode 0644, mtime 0, uid and gid 0, no owner names,
GNU tar, gzip with mtime 0 and no file name), so the same files give the same sha256; it prints the
`gcloud storage cp --if-generation-match=0` command that uploads it, and never runs it. `fetch` refuses a tarball of
another sha256, one with a member that is not a regular file at a relative path or that `make` would not write, and a
directory there already that holds other content; it writes a marker with the store's sha256 beside the files.
`private_fixtures.root()`, which the tests and `render_job.py` call, gives the extracted directory once its marker
names the locked store and its files are the store's; else it refuses, naming the fetch command, so a test run
without the store fails (it is never skipped).

## The probe build: `PROBE.md`, `../safechecker-plugin/probe_patch.py`

Plan.md v20, T2 and C1; plan v31, G1 census. The census branch `bet-2428/preforce-census` builds F with hooks that
only print and count, and only when `BET2428_PROBE=1` reaches the `rocq` process (`render_job.py --probe` sets it).
`safechecker-plugin/probe_patch.py` writes the hooks into F's extracted OCaml after extraction, and
`safechecker-plugin/clean_extraction.sh` runs it: each text it rewrites must be found exactly once, else the patch
refuses, writes no file, and the build stops. It also refuses a partly patched file or tree. The hooks change no Rocq
source and no proof: `git diff --exit-code 66799c56d6f73adcaef876c1328b96e2180c5837 <commit> -- safechecker/theories
pcuic common template-rocq template-pcuic utils safechecker-plugin/theories` prints nothing. The module the hooks call
is `safechecker-plugin/src/bet2428_probe.ml`; `PROBE.md` is the format of every line it prints: format 4, which is
format 2 with the pre-force census. Formats 2 and 3 keep their own specifications, linked from `PROBE.md`, and their
decoding in `probe_read.py`.

The census observer `bet2428_preforce_observe` is written into `pCUICCallByNeedEta.ml` next to F's `cbn_slot_same`,
its signature into `pCUICCallByNeedEta.mli`, and its one call into the unequal-address arm of `cbn_conv_slot`,
before that arm's unchanged tail call. With the probe off, the call costs one test. The observer counts, for each
such visit, the pair of cell kinds and, for two suspensions, one class: `shape_mismatch`, `unknown_code`,
`free_same_id`, `unknown_environment`, `invalid_environment` or `inspection_limit` (`PROBE.md`, "The pre-force
census"). `decl-end`, the `phase` end line, `convert` and `gc` carry the counts of the declaration, the running
conversion and the time outside a declaration in their `preforce` envelope.

`test_probe_patch.py` requires two real extractions, each file pinned by sha256, the `.mli` included:

- `BET2428_EXTRACTED_SRC`: the `src/` of F's `extracted-src.tar.gz`,
  `gs://theorem-build-io/results/BET-2428/bench/build-outputs/66799c56d6f73adcaef876c1328b96e2180c5837/extracted-src.tar.gz`.
- `BET2428_CANDIDATE_EXTRACTED_SRC`: the `src/` of the same-suspension candidate build's tarball,
  `gs://theorem-build-io/results/BET-2428/bench/build-outputs/010abe00e20ac01913321d9f2d02a14d1937e947-test-suite/attempts/14aad9e2f14948a1b3340f6ae1c29d2a/extracted-src.tar.gz`.

Missing variables or different bytes fail the module; it never skips. The tests run the census patch and
`clean_extraction.sh` over copies of F's files. They load PCAND's format-2 patch with
`git show 5838cecf2cc01b4ba8d502b9669a1aadb79df9c8:safechecker-plugin/probe_patch.py` (that commit must be
available locally), run it over both extractions, and check rewrite placement, top-level bracket depth and
second-run idempotence. The candidate's patched bytes must match `PCAND_PATCHED_SHA256`, taken from PCAND's
own build output; both tarballs' provenance and hashes are in the test module's docstring. The census patch
must refuse the candidate without writing, because its observer anchors on F's text.

From the repository root, with each extraction unpacked under a separate directory:

```sh
BET2428_EXTRACTED_SRC=/path/to/F/src \
BET2428_CANDIDATE_EXTRACTED_SRC=/path/to/candidate/src \
BET2428_GT_E68F=/path/to/grading-tools-e68f \
PYTHONDONTWRITEBYTECODE=1 UV_CACHE_DIR="$TMPDIR/uv-cache" \
uv run --with pytest --no-project pytest -q -p no:cacheprovider bench/test_probe_patch.py
```

The native census rows (`PROBE.md`, "Native census rows") are captured in the H1 build Job by `BET2428_PROBE=1 make
-C bench/preforce_probe capture`: the harness runs every row P1–P12 of the plan through the actual observer, `cbn_run`
or `convert`, and two actual `MetaRocq SafeCheck` controls, each with the probe on and off. `bench/schedule_probe/` is
the failed candidate's format-3 harness and does not build against F.
`test_preforce_probe.py::test_preforce_class_inventory` requires the real captures of every row in the private fixture
store's `probe/preforce-v4/` and fails, naming each missing capture, until they are there.

## The probe's reading: `probe_read.py`

`read_probe(output_text, samples_text, record)` reads a record-bound probe run (plan.md v20, 5.4, T4 and k1).
Its inputs are `output.txt`, the samples, and `record.json`, through `check_run.read_record`.
Samples can be `samples.jsonl` or the `samples-<n>.jsonl` parts joined in order.
The reader accepts historical probe wire format 2, the schedule's wire format 3 (plan.md v27) and the census's wire
format 4 (plan v31, G1 census; `PROBE.md`).
`_fold` binds the format of the first probe header once. Every event must match that format's keys and values.
Unsupported headers and mixed-format streams refuse with a line reason.
`_num` accepts numeric values that a float can hold as finite values.
It checks timestamps, CPU clocks, durations in both formats, and sample `seconds`.
A JSON integer beyond that range is refused with its line.
For an open declaration, the reader can compute elapsed time from a later `t` and `decl-start.t`.
It refuses an unrepresentable result and names both lines. It ignores a representable negative result.
`read_probe` also checks the slowest declaration's share of process wall time.
If that ratio is not finite, the refusal names the declaration's timing line.
`profile_md` refuses an unrepresentable percentage and names the run and declaration.
`_finite` applies `_num`'s rule to these three computed values: the elapsed time, the share and the percentage.
A zero run wall gives a null share.
**Probe wire format and check_run record format are separate numbers.**
The existing record formats 1, 2 and 3 keep their sample and identity rules.

Refusal precedence remains:

1. `_record` refuses diagnostic captures and absent or invalid records, including records where `rocq` did not run and records whose wall or CPU seconds no float holds.
2. `read_probe` checks output text and probe-line presence (`_probe_lines`, shared with `read_native_capture`), then the record's probe flag.
3. `_fold` binds the wire header's format, then checks each event's fields against it, the sequence numbers, and declaration/phase framing.

`_fold` is record-free and shared with `read_native_capture(stderr_text)`.
The standalone reader returns `format`, `declarations`, `phases`, `open_phases`, `gc_lines` and `lost_lines`, and for
format 4 the top-level `preforce` census object.
Declarations contain their conversions and last GC snapshot.
It returns no run id, sample, grade verdict, run directory, output location, or censoring judgment.
Native stdout and exits 0/124 remain separate capture facts.
Do not create a check_run record for native captures. `row17_evidence` rejects their folds as `no evidence`.
`read_or_refusal` remains the record-bound reader's read or `{"refused": <reason>}`.
BET-1402's `outcome.run_verdict` still owns verdict classification.

Wire format 2 retains its three stages, `machine_answer`, `machine_why`, `steps`, and historical read shape.
Its single machine has no recorded attempt budget. The reader does not invent one or rename it short/full.
Wire format 3 retains ordered attempts: syntactic, short-machine, oracle, and optionally full-machine.
Each attempt has exactly `stage`, `budget`, `answer`, `why`, `seconds` and `steps`.
Machine budgets are nonnegative integers, not bools. Other stages have null budgets and steps.
The decoder does not require the observed 1,000,000/4,000,000,000 budgets.
Positive answers stop the path. Oracle errors and fuel errors require the full pass.
Final result, fuel, heads and deciding stage must agree with the attempts.
The oracle attempt retains its original fuel site even when the full pass rescues it.
Known machine steps cannot exceed budget. `CbnWSteps` reports that budget.
Successful and NoRule attempts have known steps. Other machine failures have unknown steps.
Durations are finite and nonnegative: `_secs` adds the nonnegative rule to `_num`'s finite-number rule.
Total conversion seconds include every attempt, and machine seconds include both passes.
For a sum of `n` independently six-decimal-rounded terms, the tolerance is `(n + 1) * 0.5` microseconds plus 1 ns.
Copied syntactic/oracle and active-stage seconds must match their attempt exactly.

GC snapshots keep completed attempts and one `active_attempt`, whose answer and why are null.
Its seconds and steps describe only that attempt. `conv_steps` counts known completed machine steps plus active steps once.
`decl_steps` is already the writer's declaration total. The reader never adds `conv_steps` to it.
Machine aggregates can include an active machine whose answer returned before diagnostic construction.
The reader does not reconstruct an unrecorded `m_ran` value or replace unknown steps with an invented answer.
Without a conversion, attempts are empty and the active attempt and conversion fields are null.

Both readers retain each declaration's seconds, words, collections, heap, stack, stuck constants and conversions.
Only `read_probe` marks a cap-stopped declaration `censored`.
A declaration open at another ending gets the T1 verdict and first `Error:` message.
Open declarations take counters and stuck constants from their last GC snapshot.
Their timing ends at the last captured event: `gc.decl_s`, or the event's `t` minus `decl-start.t`.
No plugin-load time or unobserved tail is added.
`timing_basis`, `timing_line` and `timing_t` identify the observation.
Without one, `wall_s` stays null with basis `no usable timing observation`.
Completed declarations retain their `decl-end` measurements.
The record-bound read also gives the run's identity, sample, locations, slowest declaration and share, and stopping declaration.

`profile_md(reads)` renders record-bound reads of all three wire formats together; a format-4 read gives format 2's cells.
Each sample keeps its own row and titled section.
The cells use each aggregate's validated stage keys and the format's fixed execution order, including tie order.
Format 3 keeps short/full stages distinct and labels machine reasons and steps `(both machine passes)`.
An open conversion's format-3 sentence lists completed attempts and the active attempt's own budget, seconds and steps.
Wire-2 profile cells retain their historical labels and measurements.
A record-bound wire-3 read needs an actual candidate probe run with its own `record.json` in the private fixture store.
No test makes one. The mixed-format cell tests read real standalone wire-3 declarations, with no candidate grade identity.

### Format 4 and the census reading: `preforce_read.py`

Wire format 4 is format 2 with the census (plan v31, G1 census; `PROBE.md`, "The pre-force census").
`FORMATS` is `(2, 3, 4)`; format 4 keeps format 2's stages (`STAGES_BY_FORMAT[4]`), fields, seconds rule and meanings.
Its header adds `preforce_schema` (exactly 1), `preforce_env_limit` (exactly 256) and `preforce_counter_max` (a
positive whole number). The `decl-end`, `phase` end, `convert` and `gc` lines end with a `preforce` envelope of exactly
`declaration`, `conversion`, `outside`, `conversion_index` and `pending`.
The reader refuses, naming the line, an envelope or counter object of other keys and a count that is a bool, a
fraction, negative or above the header's maximum.
It also refuses a scope set or null against the event's table, a pending snapshot on a line other than `gc`, and a
conversion number that is not set exactly while a conversion runs.
A scope with no fault and no overflow must have its totals: `visits` the cell pairs' sum, and the classes' sum
`susp/susp`. A scope with a fault or an overflow is read as it is; it is invalid evidence, never refused or repaired.
One format-2 framing rule is relaxed for format 4 alone: a conversion of no declaration may come before the first
declaration, since the census counts the time outside a declaration from the `checking` phase's start.
Both readers return the top-level `preforce` object, exactly `schema`, `env_limit`, `counter_max` and `outside`.
`outside` is the last line made while no declaration was open (`{"line", "envelope"}`), or null.
Each declaration keeps under `preforce` its latest envelope that holds its counts (its end line, else its last
`convert` or `gc` line) and its line under `preforce_line`. Each printed conversion, `last_gc` and phase keeps its
line's envelope.
An envelope is the parsed object of its line, kept where its line is kept, never copied; two lines never share one.
A format-2 or format-3 read has none of these keys, so its bytes are unchanged.

`preforce_read.py` reads the counts (its docstring is the contract):

```sh
python3 bench/preforce_read.py --input "$PRIVATE_RUN_INDEX" --baseline "$F_RUN_INDEX" --out "$NEW_EVIDENCE_DIR"
```

An index of format 1 is `{"format": 1, "f_rows": <null or {"path", "sha256"}>, "runs": [...]}`. An index of format 2
adds `node_facts`, a list of `{"path", "sha256"}` node sources. Each format has exactly its keys.
An index lists every run explicitly, a missing one with its cause, so the command never takes a denominator from a
directory glob. Each run has a role:

- `probe`: a check run, `{"run_id", "sample", "dir", "files"}`. `files` maps `record.json`, `output.txt` and the
  samples to their sha256. Its read is `probe_read`'s; its record is also kept as `check_run.read_record` read it.
- `f_plain`: F's historical run, `{"f_run", "dir", "files"}`, its row from `f_rows`.
- `f_control` (format 2 only): a same-day run of F's build without the probe, `{"f_control_run", "sample", "dir",
  "files"}`, `files` exactly `record.json` and `output.txt`. Its missing form is `{"f_control_run", "sample",
  "missing"}`, also for two finished pods that are not settled.

A control's record is checked first: a JSON object of a format and key set of `check_run.RECORD_KEYS_BY_FORMAT`,
the index's run id, sample and pod, F's build and tarball, probe false, and no probe line in its output. A failure
refuses the index (C7). Then a wall that `check_run._number` does not take leaves the control unknown (C9). Then
`check_run.read_record` of the same bytes is its value, and its verdict is T1's. It is never read as a probe run.
The node sources are `node_types` JSONL snapshots or its hand TSV. Each is read by its sha256, and its syntax is
checked before any lookup. A malformed source, or two sources of one name with other bytes, refuses the command.
A file of another sha256, a file that does not read, or a run listed twice also refuses it.

`summary` (V5 to V10) gives one entry per run. It counts only valid snapshots and lists every other scope as unknown
with its cause. It lists the unknown classes and the abnormal cell pairs apart. A run's finding is `zero` only for a
complete, valid census. `compare_control` (V1 to V4) compares declarations complete in both runs on their logical
counters and lists coverage gaps with each run's captured prefix.

V4 (plan v35, "V4: same-day calibration"; owner `_v4`) has two parts. The output and verdict checks compare the DIAG
run with BET-1402's historical plain output and row. A failure there fails V4, with or without a timing control.
The timing compares the DIAG wall D with the wall C of each same-day F control. Every control in the baseline is
reported. A control is eligible only when:

- both arms ran, were accepted, had no cap and no OOM kill, and have a positive wall;
- they share the object, kind, check file, image, tree, `objects.json`, arguments, profile, caps and the four staged
  driver hashes;
- the DIAG run is a probe run of its own build, and the control is F's plain run;
- they ran on one known UTC date, start and end, and have the same known instance type, CPU model and CPU count.

Each rejection names its fact. Instance types come from the two indexes' node sources together, through
`node_types.lookup`. A node that no source names, or that two sources give two types, is unknown. Each source that
names a node is reported with its kind (snapshot or hand TSV), its time and whether it was taken before, during or
after the run.
For an eligible control, 0.9C <= D <= 1.1C passes, at both boundaries; D > 1.1C fails; D < 0.9C is unknown. The
recorded decimals are compared, not floats. Every eligible control must pass; none is chosen as first, best or
closest. Without an eligible control the wall is unknown and the run is held. The historical F wall is reported
beside it, under `historical`, and never enters the predicate.
`comparison.json` also gives `v4_objects`: each object that the input index names, in its order, with the V4 status
of each of its runs and its own (`pass`, `fail`, `missing` or `unknown`). It is a summary for the operator's
three-object preflight, not a gate.

| Rule | Test |
| --- | --- |
| Every case of P1–P12 replayed from its real capture through `read_native_capture` | `test_preforce_read.py::test_preforce_class_rows` |
| Scopes, numbers, resets, nulls, pending `gc`, no copies; each malformed census field refused | `test_preforce_protocol_rows` |
| Format-2 and format-3 results byte for byte the reader's before format 4; a format-4 read is format 2's plus the census | `test_preforce_legacy_reads`, and "Rebuilding profile inputs from local raw runs" |
| Older store members unchanged; the format-4 capture and the V4 calibration runs listed with their commands and hashes | `test_preforce_fixture_inventory` |
| V1–V4, the run index and the command; V4's calibration rows C1–C15 | `test_preforce_control_rows` |
| V5–V10 | `test_preforce_summary_rows` |
| Census counts change no row-17 decision; a format-4 native fold gives no evidence; diagnostic captures and Rocq errors keep their readers | `test_preforce_record_evidence` |
| Format-4 probe runs admit declaration runs at the same build and object only | `test_check_run.py::test_sample_probe_admission` |

### The step gate: `same_susp_gate.py`

Plan v38, G1 "a proved same-suspension rule", measurements 3 and 4: the candidate rule's step gate from the probes
alone, and the declaration A/B's targets (its docstring is the contract).

```sh
python3 bench/same_susp_gate.py --index "$GATE_INDEX" --out "$NEW_FILE"
```

The gate index is `{"format": 1, "census": {"path", "sha256"}, "builds": {"f", "candidate"}, "objects": [...]}`.
`builds` gives each arm's expected build, `{"build_commit", "build_sha256"}`, one for all objects (F's is its probe
build 5b1a7a05 of profile v2). Each object is `{"object", "f", "candidate"}`, and each of its two runs a probe-run
entry of `preforce_read`'s index (`{"run_id", "sample", "dir", "files"}`): F's profile-v2 format-2 probe run and the
candidate's. The index lists every object; every file is checked against its sha256 before it is parsed. The runs are
read by `preforce_read._probe_run` through `probe_read` (which refuses a record whose `probe` is not true), and must
be format-2 reads of the object the index names, of kind `object`, each record's `build_commit` and `build_sha256`
its arm's build; the two records of a pair must hold the same known `check_file_sha256`, `tree_sha256` and
`objects_sha256`. A run or pair that does not is refused with its reason.
The census classes come from the census record's pinned `summary.json` (`preforce_read.summary`'s document), whose
run of the object must be the only one and must name, at each position F's run holds, F's declaration.

A declaration's census class, from the summary's run of its object: `positive` when it lists the declaration among
its positives (a valid snapshot with `free_same_id` visits, also for the census run's open declaration); `unknown`
when it lists it as a scope without a valid snapshot, when the census run has no census read, when its (name,
position) is named twice, or when it lies at or past the census run's open declaration; `zero` otherwise, inside the
census run's completed prefix. A complete census run completed every declaration. An incomplete one bounds its prefix
only by exactly one open declaration and only when its summary gives no cause beyond the open phases, that
declaration and its unknown scopes; a sequence gap bounds nothing.

Over the declarations both runs completed (matched by name, position and occurrence, as V1 matches):

- zero-fire identity: on each `zero` declaration, the candidate's V1 counters equal F's;
- no step increase: on each, the candidate's machine steps sum and maximum are at most F's, its `CbnYes` count at
  least F's, and its refusal and fuel-refusal counts equal F's;
- primary measure: the candidate's machine steps over the `positive` declarations divided by F's, an exact fraction
  (also printed to 6 decimals), passes at most 9/10. An empty set (0/0) does not pass, with its reason.

Every difference is listed as a defect with its field and both values, and an object with one is `defect`. A
declaration complete in only one run is excluded from every rule, and one of `unknown` class from the zero-fire rule
and the measure (the no-step-increase rule still holds on it); each is listed. Each object also reports its census
classes, decisions per stage, `CbnWSteps` failures, oracle seconds, each run's captured prefix and its peak memory.
Only when no object has a defect and one passed, the targets are chosen: for each passing object, the common
completed declaration of largest step reduction (above 0) whose F wall is at most 6,000 s; then, while fewer than
three, the next largest of any passing object; ties by position, then name. Fewer than three eligible declarations
is reported as a shortfall.

The output is one JSON document, written create-only: the inputs with their sha256, each object's result, measure,
defects, exclusions and report, the gate's result and the targets; standard output has one line per object and one
for the gate. Exit 0 when the gate evaluated, 1 for a refused input, 2 for a usage error or an existing output.

| Rule | Test |
| --- | --- |
| A ratio of exactly 0.90 passes and one just above does not; 0/0 does not pass; a zero-fire counter difference, a step-sum or step-maximum increase, a lost `CbnYes` and a refusal or fuel-refusal difference are defects; a declaration complete in one run, a scope without a valid snapshot, a declaration past the census prefix or named twice are excluded and listed; a file of another sha256 and a summary of another object are refused | `test_same_susp_gate.py::test_step_gate_rows` |
| The largest eligible reduction; F's wall at 5,999, 6,000 and 6,001 s; fewer than three passing objects; fewer than three eligible declarations; no target with a defect or without a pass | `test_target_rows` |
| Each index form, missing or unread run, run of another object, of format 3 or 4, of kind `declaration`, without `probe` true, of another build commit or tarball than its arm's (a null one included), a pair of other or null input hashes, and a malformed summary refused | `test_input_refusals` |
| F's three long probe runs against themselves: ratio 1, no defect, not passed | `test_command_self_comparison` |
| The store's `probe/same-susp-gate/` listed with its sources and hashes | `test_same_susp_gate_fixture_inventory` |

### Schedule fixture and contract tests

Valid wire-3 inputs come only from `private_fixtures.root() / "probe/schedule-v3/"`.
Requests 23 and 25 contain all 18 S-row variants and tiny SafeCheck output, with commands, exits and probe-off parity.
Request 25 supplies complete/capped short/full GC snapshots. Request 26 supplies the corrected oracle snapshots.
Request 25's oracle files remain counterexamples: capped files have no GC event, and completed files first report full-machine.
`SOURCES.md`, per-folder raw/source hashes, and workbench exit records retain provenance.
The inventory checks the immutable writer digest recorded by H1 requests 23, 25 and 26, not current working-tree source bytes.
Later wire-compatible producer changes do not re-pin historical captures or change their provenance checks.
GC captures contain idle waits and runtime collections. Their durations are not benchmark measurements.

| Rule | Contract test |
| --- | --- |
| Historical header 2, both real S-row requests, tiny SafeCheck, capture commands/hashes/exits/framing, and all 12 accepted GC snapshots | `test_schedule_fixture_inventory` |
| Missing, empty, unreadable and wrong-shape captures refuse visibly | `test_schedule_fixture_inventory_refuses_unusable_captures` |
| S1–S7 decisions/order, observed budgets, original direct/nested fuel sites, rescues, all attempt seconds and both machine passes | `test_schedule_probe_table` |
| Complete/capped short/oracle/full snapshots, active attempts without invented answers, totals counted once | `test_schedule_probe_table_gc` |
| Unsupported/mixed versions, malformed fields/types/numbers/answers, impossible paths and contradictory totals/results/fuel/accounting | `test_schedule_probe_table_refuses_malformed_input` |
| A time, CPU clock, duration or sample `seconds` beyond the float range refuses with its line through both readers, never as an `OverflowError` | `test_schedule_probe_table_refuses_malformed_input`, `test_read_probe_refuses_a_number_beyond_the_float_range`, `test_read_samples_refuses_seconds_beyond_the_float_range` |
| A record's wall or CPU seconds beyond the float range is `no record` for `read_probe`, `unreadable` for the probe admission and `earlier pod unreadable` at step 1, never an `OverflowError` | `test_read_probe_row10_no_record_numeric_overflow`, `test_check_run.py::test_sample_probe_admission`, `test_check_run.py::test_step_failures`, `test_check_run.py::test_read_record_refuses` |
| Record and diagnostic refusal precede wire checks | `test_read_probe_refuses_its_record_before_reading_format_3_lines`, `test_diagnostic_capture_read_probe_refuses_before_format_3_checks` |
| Native folds cannot supply row-17 identity evidence | `test_row17_evidence_gives_no_evidence_for_a_standalone_native_fold` |
| Unchanged declaration admission reads real wire-3 decl-start lines | `test_schedule_probe_admission_reads_real_format_3_decl_start_lines` |
| Mixed-format summary cells and historical stage tie order after sorted JSON | `test_profile_cells_of_real_format_2_and_format_3_declarations`, `test_stage_of_preserves_historical_tie_order_after_sorted_json` |

Malformed wire-3 tests mutate copies of real raw captures in memory. They do not alter the private originals.
The historical `ProbeLines`, record/sample factories, and `test_schedule_record_evidence` sample tests remain separate compatibility cases.
`test_read_probe_on_the_first_real_probe_run` still reads T2's real wire-2 record, samples and cut output.
After a reader change, use "Rebuilding profile inputs from local raw runs" below.
Compare the rebuilt t4/t4d reads and markdown with an earlier rebuild from identical raw runs.

### Evidence and timing failure rules

| Rule | Failure input | Required result |
| --- | --- | --- |
| Evaluate the reported head run | successful local A supplied for a report naming failed B, even with the same basename | refuse the source mapping before evaluating an outcome |
| Bind returned provenance | returned run, answer/object, checker or checker commit differs; provenance is absent or malformed | refuse with the mismatched or missing field; retain the upstream failure row and reason when identity was unavailable |
| Execute the selected forged candidate | F substituted for the candidate across all 111 cases; wrong or missing candidate checker/immutable commit; non-F baseline | refuse provenance before command normalization; changed driver, issue and staging prefix remain allowed |
| Measure historical open declarations on one clock | plugin-load delay or a cap after the last captured event | use only elapsed time through the last captured event, never plugin-load time plus process wall |
| Distinguish missing timing from zero work | no usable observation after a declaration starts | keep its elapsed seconds unknown and state `no usable timing observation` |
| Preserve complete measurements | a declaration has its `decl-end` event | keep its measured wall and CPU seconds unchanged |

## The record: `x4_record.py`

Plan.md v20, 5.5 to 5.9, T9 and k3, k6, k7: pure functions over plain data, no command, bucket or cluster call.

- `l2_margin(cpu_seconds, censored)`: 6,603 s less the CPU seconds, exact; `at most` for a run at its cap. CPU seconds
  that are not `_number`'s (an int or a float, not a bool, 0 or more, that a float holds as a finite value, so no JSON
  integer beyond the float range) give `the row is not complete`.
- `packed_seconds(walls, expected_count, processes=16)`: longest-processing-time first over `{object: {wall_seconds,
  censored}}`; F's 45 accepted walls give 74.573 s, which BET-1402's record v12 gives as 74.6 s (section 6, line 1285).
  A wall that is not `_number`'s is refused, naming its object.
- `machine_note(f_row, head_row)`: `same`, `differs: <F's>, <head's>`, or `unknown` (`unknown`, `not served`, null).
- `diff_rules(diff_text)` over `git diff BASE..HEAD`: the added lines of `.v` files holding `Extract` or an
  `ExtrOcaml`/`ExtrOCaml` library (`added_extractions`; a directive inside a comment too), the added lines of `.v`
  files holding `Admitted`, `admit`, `Axiom(s)`, `Parameter(s)` or `Conjecture(s)`, each changed line and header line
  (rename, deletion, mode) of `template-rocq/src/quoter.ml`, and the files the diff adds; any line not of git's diff
  form is refused. `head_changes(diff_text)`, from the same reader of the diff: each file the head holds with its
  added lines and the head lines after which lines were removed (k3's touched-proof audit). `directive_refusals`
  holds 5.7 rows 18 and 19; `rocq_project_files` reads `_RocqProject.in`.
- `compare_assumptions(base_out, head_out)` over two `guard.sh` output folders (`print-assumptions.out`, `.exit`,
  `roots.txt`), read by BET-1402's `axioms.py`: the same roots and the same assumption names, or the names each lacks.
- `check_forged(inventory, f_reads, head_reads, *, expected_commit, expected_checker)`: the 111 H1 runs of
  `forged_cases.json` (`forged_inventory` checks its sha256), F's reads and the head's (`read_forged` over
  `submit.py read`'s line and the pod's `record.json` and `pod.log`). Both expected candidate fields are required;
  the commit is immutable (40 lowercase hex digits). Each F record must name checker F and F's pinned commit,
  and each candidate record must name the selected checker and candidate commit. These checks precede command
  normalization and verdict credit. The child commands come from `pod.log` (`runner.py:1293-1302`); `normalize_argv` maps only H1's Rocq,
  each `-Q`/`-R` directory and the file compiled below the staging root (`bet1402_staging_root`: BET-1402's runner's
  `<WORK>/runs/<run id>`; a head read names its own) to `<ROCQ>` and `<STAGING>/...`. Only BET-1402's `pod.log` form
  is read: a head read of BET-2432's drivers in another form is refused (row 10) until its first real read is a
  fixture (plan 6.2).
- `check_record(record, objects, *, object_outcome, outcome_inputs, drivers_hours, pre_drivers_hours, diff_text,
  rocq_project_files)`: every refusal of 5.7's rows 1 to 22 (empty: pass), including plan v40's cost fields.
  BET-2432's `goal.object_outcome` and the drivers' `submit.ledger_hours` are injected callables until BET-2432 merges
  (the module docstring gives their signatures). The record has exactly `RECORD_KEYS`:
  `format`, `head_commit`, `base_commit`, `sibling_merges`, `drivers_commit`, `print_assumptions`,
  `extraction_directives`, `pod_hours` and `objects`. Each object has exactly `OBJECT_KEYS`, and its run rows use
  `ROW_FIELDS`.
  The `pod_hours` mapping has exactly these seven required keys. No missing field receives a default.

  | Key | Meaning and rule |
  | --- | --- |
  | `drivers` | Actual total pod-hours. Must equal the live drivers' `submit.ledger_hours` over `results/BET-2428/jobs/`. |
  | `pre_drivers` | Pre-drivers pod-hours. Must equal `budget_snapshot`'s live spent hours over `results/BET-2428/pre-drivers/jobs/`. |
  | `pre_drivers_pods` | Nonnegative integer count of pre-drivers pods, not a bool. Allows one second per pod when comparing the two totals. |
  | `spec_estimate` | Spec v4's estimate. Must be a number numerically equal to `300`, not a bool. This is not the actual total. |
  | `projection` | The plan projection current when the record is written. Must be finite and nonnegative, not a bool. It is not pinned to `359.7`. |
  | `projection_reason` | Nonblank text explaining that projection. Plan v38 reserves at least `84.24` pod-hours for the same-suspension stage. |
  | `x4_price` | X4's price in pod-hours. Must be finite, nonnegative and numerically equal to `drivers`, not the estimate or projection. |

  `drivers`, `pre_drivers`, `spec_estimate`, `projection`, `x4_price` and each object's `price.agent_hours` use
  `_number`: an int or float, not a bool, finite and nonnegative. Integers beyond the float range refuse without
  `OverflowError`. Invalid actual totals give `no pod-hours`. Invalid cost fields name the field.
  An invalid object price gives row 4's refusal.
  A drivers' total below the pre-drivers total less one second per pre-drivers pod still refuses.
  The price must match the actual total exactly, with no tolerance. Thus `x4_price=300` passes only when the actual is `300`.
  Historical records remain unchanged. New records and callers must supply all seven pod-hour fields.

  `outcome_inputs[name]` has one mapping contract: `run_dir` is the selected local driver-read directory;
  `source_run_dir` is its original reported GCS directory; `expected_checker` is the selected checker identity.
  For a local reported directory, `source_run_dir` may be omitted and the resolved local paths must match.
  For a GCS report it is required, and the full bucket/key must match, not just a directory basename.
  Only the remaining driver arguments are forwarded to `object_outcome`. Its returned `evidence.run` must resolve
  to the local read, `evidence.subject` must name the answer and reported object, and `evidence.identity` must
  name the selected checker and report's `head_commit`. Missing identity refuses with the upstream row/reason
  when available; it never creates identity for a malformed or absent run. The pending upstream API does not
  return a download-origin attestation: the caller supplies the explicit local-to-GCS mapping from its download.
- `row17_evidence(object, final_row, probe_read, probe_build, base_commit, *, ancestry, forms)`: 5.5's rows 1 to 9,
  the evidence in BET-2432 plan v9's `special_evidence` shape (`base_commit`, `ancestry`, `operation_stop`, which
  also names the probe run's `run_id` and `sample`; a read whose run id is not of `run_id`'s form with its own sample
  gives `no evidence`). The
  BET-2433 ancestry command and its answer are data (`ancestry_answer`): `gh pr list ... --state merged --json
  mergeCommit` printing `[]` is no; `git merge-base --is-ancestor <merge> <base>` answers 0 yes, 1 no, and any other
  exit stops the record with git's message (`Stopped`). The operations are matched by the kernames
  `Corelib.Numbers.Cyclic.Int63.PrimInt63.compare`, `Corelib.Strings.PrimString.compare`, `.make`, `.sub`, not yet
  seen in a probe run: another spelling gives `stops for another cause`, never row 17.

Departures: `check_record` and `row17_evidence` take keyword arguments beyond plan 5.5's and 5.7's signatures (the
injected callables, the diff, `_RocqProject.in`, the ancestry answer, the three forms); `row17_evidence` gives `final
row <n> takes no row 17` for a final row of 10 or 12 to 16, which 5.5's table does not list; the diffs of
`fixtures/record/diffs/` were made in a scratch clone, not with `git -C "$LEGION_WORKSPACE"`.
`test_row17_evidence_reaches_object_outcome` is not written: it needs BET-2432's merged `goal.py`.

### Reader migration inventory

Source searches for `check_forged`, `check_record`, `outcome_inputs`, `_fake_outcome`, `_inputs`, `read_probe`,
`read_or_refusal`, `profile_md`, `slowest` and `wall_s` found:

| Changed interface/data | Readers and migration |
| --- | --- |
| Required forged candidate identity | `test_x4_record.py`: all direct `check_forged` calls and `_one` pass `expected_commit` and `expected_checker`; no production caller exists in this tree |
| Outcome local/source/checker mapping and returned provenance | `x4_record.check_record` consumes it; independent `_inputs`, `_source_runs`, `_source_outcome` and `_check` in `test_x4_record.py` replace the report-echo fixture; `test_capture_diagnostics.py` imports/calls the independent helpers |
| Nullable open `wall_s`, declaration `timing_basis`/`timing_line`/`timing_t` | `probe_read.read_probe` ranks only measured declarations; `profile_md` handles unknown values and labels captured bounds; `test_probe_read.py` covers both; completed `slowest` output retains its old fields |
| `stopped_in.timing_basis` | emitted by `read_probe`; `profile_md` reads declaration timing; `x4_record.row17_evidence` consumes only the unchanged stopped declaration/stuck/quoted fields; `test_x4_record.py` and `test_capture_diagnostics.py` retain those contracts |
| Unchanged raw records and probe bytes | `check_run.probe_declarations` and `CheckJob.probe_names` parse declaration names independently, not normalized times; `test_check_run.py` and `test_capture_diagnostics.py` also call `read_probe`, with no changed signature |
| Wire-3 attempt/event keys and four-stage aggregates | `probe_read._fold` binds the stream's format from its header and validates each event against it (`_parse_event`). `_fold` is shared by `read_probe` and `read_native_capture`; only the former adds record identity/verdict/censoring |
| Wire-2 versus wire-3 summary fields | `_stages`, `_stage_of`, `_whys`, `_steps_text` and `_in_progress` normalize summary access without inventing legacy attempts or budgets. `profile_md` uses those cells |
| Native wire-3 evidence | `x4_record.row17_evidence` stays unchanged: identity checks reject record-free folds. `object_outcome` remains in grading-tools |
| Real wire-3 declaration starts | `check_run.probe_declarations`, `CheckJob.probe_names` and `declaration_refusal` stay unchanged. They read declaration names and record identity, not conversion stages or probe versions |
| Wire-4 census header and envelopes (plan v31, G1 census) | `probe_read` reads them (`FORMATS`, `STAGES_BY_FORMAT`, `EVENT_KEYS[4]`, `_parse_event`, `_fold`) and adds `preforce` to format-4 reads only; `preforce_read` reads the counts. `check_run.probe_declarations`, `CheckJob.probe_names`, `declaration_refusal`, `x4_record.row17_evidence`, `capture_diagnostics.is_diagnostic_capture` and `error_messages` stay unchanged: they read declaration names, record identity, stop evidence and Rocq lines, never census counts. `test_probe_read.py`'s two refusals of other headers now name formats 2, 3 and 4 |
| Historical profile consumers outside this repo | regenerate the local `t4` and `t4d` reads and profile/cause tables from raw files below; do not load `reads.pkl` |
| A JSON integer beyond the float range in a record's wall or CPU seconds, an x4 figure, a ledger count of hours or F's wall | Each module's own predicate refuses it: `check_run._number` (through `read_record`, so `earlier_state`, `CheckJob.probe_names` and `probe_read._record`), `x4_record._number` (`_exact`, so `l2_margin` and `packed_seconds`; `check_record`), `ledger._hours_value` (`record_shape`, so `check_record` and the prior records of `hand_record_doc`) and `render_job.expected_seconds` (D3). Ledger deadlines and sums go through `ledger._deadline_hours`, `_sum_hours` and `_record_hours` (`unseen_pod`, `pod_hours`, `job_record`, `hand_record_doc`, `check_record`, `budget_snapshot`); `describe` is unchanged and prints a total only when `budget_snapshot` made a decision on a finite total |

### Rebuilding profile inputs from local raw runs

Run this against the fixed reader from the repository root, with `BET2428_PROFILE_RAW` naming the directory that
holds the existing `t4/` and `t4d/` trees. It writes only to a new `$TMPDIR` directory, reads all 15 full runs and all
15 declaration runs, and does not publish anything. It reads each original `record.json`, `output.txt` and the
consolidated samples, or numerically ordered sample parts when no consolidated file exists.

```sh
export BET2428_PROFILE_RAW=/path/to/local/profile-raw
export BET2428_GT_E68F=/path/to/pinned/gt-e68f
export PYTHONDONTWRITEBYTECODE=1
export PROFILE_REBUILT="$(mktemp -d "$TMPDIR/bet2428-profile-fixed.XXXXXX")"
uv run --no-project python - "$PROFILE_REBUILT" <<'PY'
import json
import os
import sys
from pathlib import Path

sys.path.insert(0, str(Path("bench").resolve()))
import probe_read

raw = Path(os.environ["BET2428_PROFILE_RAW"])
dest = Path(sys.argv[1])
for arm in ("t4", "t4d"):
    records = sorted((raw / arm).glob("*/*/record.json"))
    assert len(records) == 15, (arm, len(records))
    reads = []
    with (dest / f"{arm}.reads.jsonl").open("w", encoding="utf-8") as normalized:
        for record in records:
            folder = record.parent
            samples = folder / "samples.jsonl"
            if samples.is_file():
                sample_text = samples.read_text(encoding="utf-8")
            else:
                parts = sorted(folder.glob("samples-*.jsonl"), key=lambda p: int(p.stem.split("-")[-1]))
                sample_text = "".join(p.read_text(encoding="utf-8") for p in parts)
            read = probe_read.read_probe((folder / "output.txt").read_text(encoding="utf-8"),
                                         sample_text, record.read_bytes())
            json.dump(read, normalized, sort_keys=True)
            normalized.write("\n")
            reads.append(read)
    (dest / f"{arm}.reader.md").write_text(probe_read.profile_md(reads), encoding="utf-8")
    print(arm, len(reads), dest / f"{arm}.reads.jsonl")
print("Local regenerated inputs:", dest)
PY
```

Raw run wall/CPU/peak fields and completed `decl-end` measurements do not change. Open-declaration times and their
displayed shares now cover only the named captured observation; the unobserved tail remains unknown. The affected
censored figures must not support speed factors, subsystem shares, prefix ceilings or resource decisions. Recompute
the published profile and cause tables from these fresh reads, identify changed conclusions, and obtain gap review
of that exact corrected profile version. Do not treat a regenerated pickle or a pre-fix summary as raw evidence.

## The diagnostic captures: `capture_diagnostics.py`, `diagnostic_fuel.v`, `diagnostic_stack.v`, `DiagnosticPlugin/`

Plan.md v20, T3d and 5.10: two fixed captures of Rocq's own output, never comparison runs (the module docstring is
the contract). `diagnostic_spec(preset)`: `fuel` (16 GiB stack) and `stack` (1 MiB), each 60 s and 1 GiB, every other
preset refused before a Job.

```sh
python3 bench/capture_diagnostics.py render-plugin --commit <40 hex of bet-2428/probe> --session <id> [--stage] --out plugin.json
python3 bench/capture_diagnostics.py render --preset fuel|stack --build-tarball results/BET-1402/builds/H1-F/metarocq.tar.gz \
  --build-sha256 <sha256> --plugin-tarball <...-diagnostic-plugin/diagnostic-plugin.tar.gz> --plugin-sha256 <sha256> \
  --session <id> [--stage] --out job.json
```

The plugin's build Job (`builds-bet`, kind `bet2428-bench-diagnostic-build`, 2 CPUs, 8 GiB, 1,800 s) runs
build.sh's GCS block, `build/reports.sh` and `DiagnosticPlugin/build_job.sh`: `make` in `bench/DiagnosticPlugin` of
the commit's `git archive`, then `diagnostic-plugin.tar.gz`, its sha256, `build.log` and `plugin.json` into an immutable
attempt below `results/BET-2428/bench/build-outputs/<commit>-diagnostic-plugin/`, followed by its create-only reference.
The separate plugin renderer shares host operations through `host_ops`, not through `build/render_build.py`. The capture Job (`grade`, kind
`bet2428-bench-diagnostic`, `theorem.dev/planted: diagnostic`, deadline 1,860 s, `backoffLimit` 0) installs F's
build over `/`, runs `/bin/sh -c 'ulimit -s <stack> && ulimit -s > stack.txt && exec rocq compile -native-compiler no
-I <plugin>/src -Q <plugin>/theories BET2428.Diagnostic <file>'` in a leaf of 1 GiB under the 60 s cap (BET-1402's
`runner` through `check_run.PodHost`), and writes `output.txt` and `capture.json` (`purpose: diagnostic`), each
create-only, into `results/BET-2428/bench/diagnostics/<preset>/<pod>/`. The outcome is `fixture` only for exit status 1
and one `Error:` block whose message is the preset's expected text; any other output, the cap, an input of another
sha256 or a plugin that does not load is `failed`, the raw output kept. `is_diagnostic_capture` is the one test the
comparison readers (`read_probe`, `check_record`, `row17_evidence`) use to refuse a capture.

The Rocq and OCaml files are unbuilt: no Rocq build runs in the issue pod. `DiagnosticPlugin/` (a `rocq makefile`
project: `_RocqProject`, `src/g_bet2428_diagnostic.mlg`, its `.mlpack` and `META`, `theories/Loader.v`) follows
`safechecker-plugin` and `template-rocq`'s own code at F: `BET2428 Diagnostic Error <term>` normalizes the term,
decodes its MetaRocq bytestring by the constructors `metarocq.string.nil` and `metarocq.string.cons` registered in
`MetaRocq.Template.Constants`, and gives it to `CErrors.user_err`; `BET2428 Diagnostic Stack Overflow` recurses, not
in tail position. The expected `stack` text, `Stack overflow.`, is not yet seen from this plugin: the first capture
settles it, and until then a capture of another text fails and keeps its output.

Tests (the private fixture store; `BET2428_GT_E68F`; fakes of the bucket, the pod's host and its reporter):

```sh
cd "$LEGION_WORKSPACE" && BET2428_GT_E68F=/legion/scratch/tmp/bet2428-impl/src/gt-e68f \
  uv run --with pytest --no-project pytest -p no:cacheprovider bench/test_x4_record.py bench/test_probe_read.py \
  bench/test_capture_diagnostics.py -q
```
