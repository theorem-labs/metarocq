# Fixtures of `bench/test_ledger.py` and `bench/test_podreport.py`

Each file below with its source, the command that made it, and its sha256 (`sha256sum`). Plan.md v20, section 5.11,
"Captures, before the code that reads them".

## Real captures, copied as they are

| File | sha256 | Source |
| --- | --- | --- |
| `manager-grade-empty.json` | `7a779468a2dde976a9b896541df1e4ef805e813093bd5edb40ef1a6eea588edf` | The manager's namespace `grade` read by the issue label at 2026-12-05T21:26:23Z, before any Job of the issue (`items: []`, row 1). Copied from `/legion/scratch/tmp/bet2428-impl/captures/manager-grade-empty.json`. The read for `grade` is `KUBECONFIG="$TMPDIR/grade-kubeconfig" kubectl --context gke_theorem-agent-infra_us-central1_theorem-multikueue -n grade get jobs -l theorem.dev/issue=BET-2428 -o json`. |
| `manager-builds-bet-empty.json` | `7a779468a2dde976a9b896541df1e4ef805e813093bd5edb40ef1a6eea588edf` | The manager's namespace `builds-bet` read the same way at the same time (`items: []`). Copied from `/legion/scratch/tmp/bet2428-impl/captures/manager-builds-bet-empty.json`. `grade-submit@` may not list `builds-bet`, so this read goes through `KUBECONFIG="$TMPDIR/multikueue-kubeconfig" kubectl --context gke_theorem-agent-infra_us-central1_theorem-multikueue -n builds-bet get jobs -l theorem.dev/issue=BET-2428 -o json` (CONTEXT.md). The capture directory does not record the exact command the capture ran. |
| `bet1402-job.json` | `a1588ccafee47f03bac67c42cb028697e46e6b29036a548ad5654e1bd3b215e6` | BET-1402's Job record: `gcloud storage cp gs://theorem-build-io/results/BET-1402/jobs/bet1402-batch-f-h0f-35d459.json "$D/job.json"` (2026-12-05). |
| `bet1402-end.json` | `dbd9049b3f8cec94651f0fa4514cdf35f5ea131ba15b7c2c7897e38afb88b56c` | One pod's `end.json` of that Job: `gcloud storage cp gs://theorem-build-io/results/BET-1402/jobs/bet1402-batch-f-h0f-35d459/pods/bet1402-batch-f-h0f-35d459-lns6c/end.json "$D/end.json"` (2026-12-05). |

The empty manager reads are the text the fake manager prints for an empty namespace (`World.empty_captures` for rows
1 and 13 and the stray object; `builds-bet` for row 15). `bet1402-job.json` is the record form that
`test_ledger_round_trip` converts this issue's records into before BET-1402's `manifests.spent_pod_hours` reads them;
`bet1402-end.json` is compared with the `end.json` that `podreport` writes
(`test_end_has_the_form_of_bet1402s_real_end_json`).

## Built from real Kubernetes shapes, until the first real capture replaces them

No Job of the issue exists yet, so the first T2 build (`builds-bet`) and the first T3 run (`grade`) have no capture.
The first four files below are grading-tools' grade-client captures at `e68f6769c57e3d58ca22c2075f5f78eb5aec2145`
(`$BET2428_GT_E68F/grade-client/tests/fixtures/k8s/`), each with the fields of a manager Job of this issue
changed: namespace, name, `generateName`, UID, the labels `theorem.dev/issue: BET-2428`,
`theorem.dev/bench-intent` and `theorem.dev/kind` on the Job and its pod template, `spec.managedBy:
kueue.x-k8s.io/multikueue`, `activeDeadlineSeconds`, and on the Workload its owner, its `kueue.x-k8s.io/job-uid` label
and `status.clusterName` (a manager Workload names its worker there; the worker-side captures have none). The other
fields, status and conditions included, are the capture's. The build Job has no queue label: the build queue policy
writes it, and its value is not known before the first build. **Each file is replaced by the first real capture of its
shape** (its create read-back, the manager's Job and Workload reads that `record-job` takes), with the command and
sha256 here.

| File | sha256 | Source (grade-client capture, its sha256) |
| --- | --- | --- |
| `manager-job-build.json` | `3870dd14032f47b04833bc32ea8f31617a3305f7eb8eab6ee0213b596e1695f6` | `podsready-largest-shape-completed--job-t1-podsready.json` (`ad3469947301432985dc1ba807b4cfaf861722dcc8a6c12c13e3ce7e24139c75`): a Job that ended `Complete`, `succeeded: 1`. |
| `manager-workload-build.json` | `b9f4a547352e344f8e7c33b0fcb5c7a8d3e93abd1da7d27b68ed91e72cd4254e` | `podsready-largest-shape-completed--workload-job-t1-podsready-5a2fc.json` (`43dd330a07701cd6fccb4e5ae8677fb89abea6d59e117d89549d06d2a0e93cd9`). |
| `manager-job-check.json` | `09f8c80823a03564df88158d66e6d8693fa12363efabf29825bed2d70a255ea7` | `deadline-exceeded--job-t1-end-deadline.json` (`37a4480df7fb09e22ee1a5cd0f9016ccddbe440cdb45aaeae5a4a22dcd74e9bc`): a Job that ended `Failed` (`DeadlineExceeded`), `failed: 1`. |
| `manager-workload-check.json` | `f7163574ab27a1297a2fafced73504a9995e60a8bc34fe183790dd7382d50d96` | `deadline-exceeded--workload-job-t1-end-deadline-5bfc4.json` (`c0e618d3f77089ae7403a89058a87b894ce1169c59da0b9cb47322cf83706e12`). |
| `created-check.json` | `d2fbbdbb894a048f0ab0f08f0560ddc8c59db1b954f4f253eef60966f23702c8` | `manager-job-check.json` as a create's read-back: `jq '.status = {} \| .spec.suspend = true' manager-job-check.json`. `test_budget_snapshot_table[row 4]` reads it as the read-back; `World.job` writes the other tests' read-backs as their manager Job with an empty status. |

The commands, run in this directory with `K=$BET2428_GT_E68F/grade-client/tests/fixtures/k8s`:

```sh
RELABEL='def relabel: del(.["grade-run"], .lane) | .["theorem.dev/issue"]="BET-2428" | .["theorem.dev/bench-intent"]=$intent | .["theorem.dev/kind"]=$kind;'
JOBF="$RELABEL"' del(._source) | .metadata.namespace=$ns | .metadata.name=$name | .metadata.generateName=$gen | .metadata.uid=$uid | .metadata.labels |= relabel | .spec.managedBy="kueue.x-k8s.io/multikueue" | .spec.activeDeadlineSeconds=$deadline | .spec.selector.matchLabels["batch.kubernetes.io/controller-uid"]=$uid | .spec.template.metadata.labels |= (relabel | .["batch.kubernetes.io/controller-uid"]=$uid | .["controller-uid"]=$uid | .["batch.kubernetes.io/job-name"]=$name | .["job-name"]=$name)'
WLF='del(._source) | .metadata.namespace=$ns | .metadata.labels["kueue.x-k8s.io/job-uid"]=$uid | .metadata.ownerReferences[0].name=$name | .metadata.ownerReferences[0].uid=$uid | .status.clusterName=$cluster'
jq --arg ns builds-bet --arg name bet2428-bench-build-66799c56d6f7-q7x2m --arg gen bet2428-bench-build-66799c56d6f7- --arg uid 5f0c1d2e-3a4b-4c5d-8e6f-7a8b9c0d1e2f --arg intent b1d5a7e0c3f2 --arg kind bet2428-bench-build --argjson deadline 7200 "$JOBF"' | del(.metadata.labels["kueue.x-k8s.io/queue-name"])' $K/podsready-largest-shape-completed--job-t1-podsready.json > manager-job-build.json
jq --arg ns builds-bet --arg name bet2428-bench-build-66799c56d6f7-q7x2m --arg uid 5f0c1d2e-3a4b-4c5d-8e6f-7a8b9c0d1e2f --arg cluster theorem-us-central1 "$WLF" $K/podsready-largest-shape-completed--workload-job-t1-podsready-5a2fc.json > manager-workload-build.json
jq --arg ns grade --arg name bet2428-bench-check-66799c56d6f7-r4t8w --arg gen bet2428-bench-check-66799c56d6f7- --arg uid 9a8b7c6d-5e4f-4a3b-9c2d-1e0f2a3b4c5d --arg intent c2e6b8f1d4a3 --arg kind bet2428-bench-check --argjson deadline 3600 "$JOBF" $K/deadline-exceeded--job-t1-end-deadline.json > manager-job-check.json
jq --arg ns grade --arg name bet2428-bench-check-66799c56d6f7-r4t8w --arg uid 9a8b7c6d-5e4f-4a3b-9c2d-1e0f2a3b4c5d --arg cluster theorem-us-central1 "$WLF" $K/deadline-exceeded--workload-job-t1-end-deadline-5bfc4.json > manager-workload-check.json
jq '.status = {} | .spec.suspend = true' manager-job-check.json > created-check.json
```

The kept `theorem.dev/omp-session` label is the capture's own (another issue's session); no rule reads it.

## Read in place, not copied

- `spot-preemption-disruptiontarget-other-lane--job-s4-bet980-sgg-356c6280-python-n6tw4.json`
  (`719c85ba126b89ea861708bbd87bc7cc77e3d84195f7220fb7dffb927b26def0`): the status of a Job whose pod Spot reclaimed
  and that left no report (`failed: 1`), for the unseen pod of P5 (`test_record_job_table[S6 unseen pod (P5)]`,
  `test_budget_snapshot_table[row 3 unseen pod]`).
- `deadline-exceeded--job-t1-end-deadline.json` (`37a4480df7fb09e22ee1a5cd0f9016ccddbe440cdb45aaeae5a4a22dcd74e9bc`):
  a Job labelled `theorem.dev/issue: BET-983`, for row 15.

Both under `$BET2428_GT_E68F/grade-client/tests/fixtures/k8s/`, read by `grade_client()` of `test_ledger.py`, as
BET-2432's plan v9 fixture K2 reads them.

## Written by the real writers in each test

The pod reports (`start.json`, `beats/<seq>.json`, `end.json`) are written by `podreport.Reporter` through the fake
transport of `conftest.py`; intents by `ledger.intent_doc`; Job records by `ledger.record_job` and `ledger.hand_record`.
The legacy rewritten `beat.json` that the first two Jobs left in the bucket
(`results/BET-2428/pre-drivers/jobs/288cf6cbf394/pods/*/beat.json` and `.../74b4aa05b1f1/pods/*/beat.json`) is
written in `test_the_legacy_beat_json_of_the_first_two_jobs` with `podreport.beat_doc` and `podreport.dumps`, its
body's own writer; the captures are not copied (their `end.json` messages hold a service account's address). The
first T3 run gives the first real pod reports of the new layout; keep one pod's reports here when they exist.
