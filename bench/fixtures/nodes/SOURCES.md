# Sources of `bench/fixtures/nodes/`

The workers' answers that `node_types.py` reads, captured read-only in BET-2428's issue pod on 2026-12-06 at about
03:45Z, while the issue's check Jobs ran (`export PATH="$TMPDIR/gke/bin:$PATH"` first), and one later snapshot of
2026-12-07 (`20261207T130723Z.jsonl`, below). `test_node_types.py` reads them in place. None holds task data: the
pods' env values (the check Jobs' `BET2428_CONFIG` holds the runs' object entries) are removed, and a snapshot line
names only a Job, a pod, a node and its type.

| File | sha256 | Command, and what was changed |
| --- | --- | --- |
| `pods-grade-theorem-us-central1.json` | `4c750b24249a8fd7677637a473f5d327e73f14bcd9b66661f913b1922a961ffa` | `KUBECONFIG=$TMPDIR/grade-kubeconfig kubectl --context gke_theorem-agent-infra_us-central1_theorem-us-central1 -n grade get pods -l theorem.dev/issue=BET-2428 -o json` (15 pods); 4 of them kept (below), each container env entry's `value` removed, the image repository replaced (below) |
| `pods-grade-us-west1.json` | `7a779468a2dde976a9b896541df1e4ef805e813093bd5edb40ef1a6eea588edf` | the same with `--context gke_theorem-agent-infra_us-west1-b_grade-us-west1` (`items: []`), unchanged |
| `pods-builds-bet.json` | `847921c7d698699e6e801efbce47bdb40e786383be0e164543ea82ee10db3f72` | `KUBECONFIG=$TMPDIR/central-kubeconfig kubectl -n builds-bet get pods -l theorem.dev/issue=BET-2428 -o json` (3 failed pods of one build Job on one node); the first kept, env values removed, image replaced |
| `node-grade-ondemand.json` | `1e0c997477995cedc3272d32df0bded64b9ad9a041d09b51fc3ae65f66c7eaea` | `KUBECONFIG=$TMPDIR/grade-kubeconfig kubectl --context gke_theorem-agent-infra_us-central1_theorem-us-central1 get node gke-theorem-us-central-grade-ondemand-2065fe1f-dhfb -o json`; `status.images` emptied, the annotation `csi.volume.kubernetes.io/nodeid` removed |
| `node-grade-n2-pd.json` | `e2356cb03584f9fbec4a2518cacb647c4f251578ee7a63e52653fb41dcf0f602` | the same for `gke-theorem-us-central1-grade-n2-pd-fedeb732-zcnw`, the same changes |
| `node-builds-bet.json` | `da28d15a5237c4186aade62ea7e967b7c34c2348deed0ae1d9309ceab6a191d2` | `KUBECONFIG=$TMPDIR/central-kubeconfig kubectl get node gk3-theorem-us-centr-nap-e2-standard--aa7f68fa-tr97 -o json`, the same changes |
| `node-missing.stderr` | `18444730893e0ce7ccafc9f04daeda6a243bfb77a07e871125cc0bad4cd63650` | stderr of `KUBECONFIG=$TMPDIR/grade-kubeconfig kubectl --context gke_theorem-agent-infra_us-central1_theorem-us-central1 get node gke-no-such-node-xyz -o json` (exit 1), a node that is not there |
| `node-types-20261206T0339Z.tsv` | `b3d890d1b2033dddc35115b5dfa4422d1fdda5bf2a570e583922f9c2156bba67` | `gcloud storage cp gs://theorem-build-io/results/BET-2428/bench/node-types/node-types-20261206T0339Z.tsv .`, the implementer's hand snapshot (context, job, pod, phase, node, instance type), unchanged |
| `20261207T130723Z.jsonl` | `0a46667c4f39811a9fecc0397bbce07d11f4dbe79b9e1a60dbdbd20ce6cbdf98` | `gcloud storage cp gs://theorem-build-io/results/BET-2428/bench/node-types/20261207T130723Z.jsonl .` (copied 2026-12-07, read-only), the snapshot `node_types.py snapshot` wrote at 2026-12-07T13:07:23Z while the F control Job `bet2428-bench-check-44459ae8c61f` waited (its pod Pending on `...ondemand-4df521ba-x8mp`, `n2-highmem-80`; a builds-bet workbench pod on an `e2-standard-32` node), unchanged. `test_preforce_read.py::test_preforce_control_rows` reads it as a V4 node source |

The 4 grade pods kept: `bet2428-bench-check-0737340dd6c6-45f2h` (Pending on `...n2-pd-fedeb732-zjtc`, whose node
has no capture here: the test reads it as a node that is gone), `bet2428-bench-check-927c4f06afe3-85chs` and
`bet2428-bench-check-c9f646cdb17e-kqflv` (Running on one node, `...n2-pd-fedeb732-zcnw`, read once), and
`bet2428-bench-check-f57aaf7c337b-dmjkn` (Running on `...ondemand-2065fe1f-dhfb`).

The commands that made the kept copies, run in this directory with `C` the directory of the raw captures:

```sh
REPO=<the H1 image's repository, bench/h1.py>; PH=registry.invalid/bet2428/h1-image
PODF='walk(if type=="string" then (split($repo) | join($ph)) else . end) | .items |= map(.spec.containers |= map(if .env then .env |= map(del(.value)) else . end))'
jq --indent 2 --arg repo $REPO --arg ph $PH "$PODF"' | .items |= map(select(.metadata.name == ("bet2428-bench-check-f57aaf7c337b-dmjkn", "bet2428-bench-check-927c4f06afe3-85chs", "bet2428-bench-check-c9f646cdb17e-kqflv", "bet2428-bench-check-0737340dd6c6-45f2h")))' $C/pods-gke_theorem-agent-infra_us-central1_theorem-us-central1.json > pods-grade-theorem-us-central1.json
jq --indent 2 --arg repo $REPO --arg ph $PH "$PODF"' | .items |= map(select(.metadata.name == "bet2428-bench-build-cd5d0867a126-lcw62-7lh9c"))' $C/pods-builds.json > pods-builds-bet.json
NODEF='walk(if type=="string" then (split($repo) | join($ph)) else . end) | .status.images = [] | del(.metadata.annotations["csi.volume.kubernetes.io/nodeid"])'
jq --indent 2 --arg repo $REPO --arg ph $PH "$NODEF" $C/node-<name>.json > node-<kind>.json
```

`status.images` lists every image cached on the node, other projects' among them; no reader reads it.
