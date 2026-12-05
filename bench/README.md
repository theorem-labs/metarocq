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
