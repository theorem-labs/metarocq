# bench/: BET-2428's tools (branch `bet-2428/probe`, never merged)

## The pre-drivers ledger: `podreport.py`, `ledger.py`, `bet1402.py`

Plan.md v20, section 5.11. Every bench Job of the issue is known by its intent id (12 hex, `ledger.new_intent_id()`),
on the label `theorem.dev/bench-intent` of the Job and its pod template. A report folder `<prefix>` is
`pre-drivers/` (before the cutover) or `bench/post-cutover/` (after it), below `gs://theorem-build-io/results/BET-2428/`;
it holds `intent/<id>.json`, `created/<id>.json`, `jobs/<id>.json`, `jobs/<id>/manager-final.json` and
`jobs/<id>/pods/<pod>/{start,beat,end}.json`. The create lock is `gs://theorem-build-io/in/bet/bet2428/lock`.

**`bet1402.py`** loads BET-1402's modules (`manifests`, `records`, `runner`, `pins`, `submit`, `grade_stage...`) from
the grading-tools checkout that `BET2428_GT_E68F` names, after checking it is at
`e68f6769c57e3d58ca22c2075f5f78eb5aec2145`; it refuses an unset variable, a path that is no directory, a failed git
call, another commit, and a second root in one process.

**`podreport.py`** (pod side, standard library, Python 3.12) writes the pod's three reports. Inputs: `BET2428_REPORTS`
(`results/BET-2428/pre-drivers/` or `results/BET-2428/bench/post-cutover/`), `BET2428_INTENT` and `BET2428_JOB_NAME`
(the downward API of the pod's labels `theorem.dev/bench-intent` and `batch.kubernetes.io/job-name`) and `HOSTNAME`;
an absent or other input stops it before any work (exit 2). `start.json` and `end.json` are create-only, `beat.json` is
rewritten; each write is tried for at most 20 s through the metadata server's token. `end.json` is BET-1402's exact
`runner.end_record` shape, with no intent. The `start` command keeps a local copy of `start.json` in
`/tmp/bet2428-podreport/`, from which `end` takes `started_at`.

```sh
python3 podreport.py start                  # before the first step; exit 1: stop before any work
python3 podreport.py beat-loop &            # every 30 s; exits 1 at its first failed write
python3 podreport.py end --exit-code N [--setup-error-step S --setup-error-message M]
```

From Python (`check_run.py`): `r = podreport.Reporter.from_environ(os.environ)`, `r.start()`,
`b = r.beater(on_exit=...)`, `b.start()`; `b.failure()` (or `b.exited`, or `on_exit(reason)`) tells the caller that
a beat failed or the loop ended; `b.stop()`; `r.end(exit_code, setup_error)`.

**`ledger.py`** (host side, Python 3.13) reads the bucket with `gcloud storage` (BET-1402's `submit.Bucket`) and the
MultiKueue manager with `kubectl` (`grade_stage.kubectl`): namespace `grade` through `$TMPDIR/grade-kubeconfig`,
namespace `builds-bet` through `$TMPDIR/multikueue-kubeconfig`, both with the context
`gke_theorem-agent-infra_us-central1_theorem-multikueue`; `gke-gcloud-auth-plugin` must be on `PATH`
(`$TMPDIR/gke/bin`). Each call has a timeout. Commands (`--help` of each):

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

Tests (fakes of the bucket, the metadata server and the manager in `conftest.py`; no test reaches gs:// or a cluster;
fixtures and their sources in `fixtures/ledger/SOURCES.md`):

```sh
cd "$LEGION_WORKSPACE" && BET2428_GT_E68F=/legion/scratch/tmp/bet2428-impl/src/gt-e68f \
  uv run --with pytest --no-project pytest bench/test_ledger.py bench/test_podreport.py -q
```

## The builds-bet Jobs: `build/`

Plan.md v20, T2 and 5.11. Three Jobs in namespace `builds-bet` on the MultiKueue manager, each rendered by
`build/render_build.py` (host side, Python 3.13) and submitted through `ledger.py create`:

| Job | `--` | Kind label | generateName | Script | Reads | Writes |
| --- | --- | --- | --- | --- | --- | --- |
| build of one commit | (default) | `bet2428-bench-build` | `bet2428-bench-build-<12 hex>-` | `reports.sh` + `build.sh` | `in/bet/bet2428/build-inputs/` | `results/BET-2428/bench/build-outputs/<commit>/` |
| guard-axiom read of a build | `--guard` | `bet2428-bench-guard` | `bet2428-bench-guard-<12 hex>-` | `reports.sh` + `guard.sh` | that build's folder | `results/BET-2428/bench/guard-axioms/<commit>/` |
| TERM test of the pod reports | `--test-build-end` | `bet2428-bench-build` | `bet2428-bench-build-end-test-` | build.sh's GCS block + `test_build_end.sh` | | its own pod reports |

`--with-test-suite` builds `all test-suite` into `build-outputs/<commit>-test-suite/` (and makes a guard read that
build into `guard-axioms/<commit>-test-suite/`). Each Job has the shape of BET-1402's (`w4-builds/jobs/H1-F.yaml`,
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
  [--with-test-suite] [--guard | --test-build-end] [--planted no-end] [--stage] --out job.json
```

It draws an intent id, stamps the manifest (`ledger.stamp_intent`), writes it as JSON to `--out` (never over a file:
a rendered manifest is never created twice), and prints its sha256 and the `ledger.py create` command. It never
submits. The source tarball of a commit is `git archive --format=tar.gz --prefix=metarocq/ <commit>` of this
repository, run with no system, global or `GIT_*` git configuration and git's own gzip; for F it is BET-1402's staged
tarball byte for byte (sha256 `7bf018a1…`), and its sha256 goes into the build's `INPUTS` beside BET-1402's other
three inputs, staged already. `--stage` first writes, create-only, the tarball to
`in/bet/bet2428/build-inputs/metarocq-<commit>.tar.gz` and `podreport.py` to `in/bet/bet2428/bench/<sha256>/podreport.py`
(through `ledger.GcloudBucket`, so `BET2428_GT_E68F` must be set); an object there with other bytes is refused. A
guard render reads the build's `build.json` (it must name the commit) and `metarocq.tar.gz.sha256` for `TARBALL_SHA`.

**`build.sh`** and **`guard.sh`** are BET-1402's `w4-builds/build.sh` and `guard.sh` with these changes: their input
and output folders come from the Job (`IN`, `DEST`, and `BUILD` for the guard); BET-1402's done check, `main` and
uploads run as the function `work`; with `WITH_TEST_SUITE=1` the build's compile line is
`make -j"$JOBS" all test-suite TIMED=1` (rocq makefile prints each file's time, the test-suite's too, into
`build.log`; it needs GNU time, else the build stops at exit 35), and the install loop keeps the seven directories;
the build uploads `extracted-src.tar.gz`, a tar of `safechecker-plugin/src/` after the build, on success (required)
and on failure. A build's `build.json` names checker `F` (BET-1402's `build_record.py` takes only its checkers), and
its `commit` is the commit built.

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
`sleep 3141` body in a child bash, waits for the body and `beat.json`, sends TERM, and passes when the child exits 143,
the body is gone, the child's log shows one `end.json` write, and the bucket holds this pod's `start.json`, `beat.json`
and `end.json` (`exit_code` 143, `setup_error` null, start ≤ beat ≤ end). The child's reports are the test pod's own;
the read-back after `end.json` takes seconds more of the pod.

Tests (BET-1402's Job specs and F's build outputs in `build/fixtures/`, sources in `build/fixtures/SOURCES.md`; the
real `git archive` of F; the fakes of `conftest.py`):

```sh
cd "$LEGION_WORKSPACE" && BET2428_GT_E68F=/legion/scratch/tmp/bet2428-impl/src/gt-e68f \
  uv run --with pytest --no-project pytest -p no:cacheprovider bench/build/test_render_build.py -q
```
