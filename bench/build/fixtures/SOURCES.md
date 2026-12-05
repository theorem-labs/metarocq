# Sources of `bench/build/fixtures/`

Each file is a copy of a BET-1402 record, read on 2026-12-05 in BET-2428's issue pod; `test_render_build.py` reads
them in place.

| File | sha256 | Source, and the command that made the copy |
| --- | --- | --- |
| `bet1402-H1-F.json` | `58582bf3484b47213dc62cc69ff167d899819e1596ae296ec7ecaeec32ee2c90` | BET-1402's build Job of F on H1, `w4-builds/jobs/H1-F.yaml` (sha256 `e5233fc8eb695eac77e5e1812bc07b0a2a71e1c59f8ba7190b63e8a015545bad`) of `/legion/scratch/tmp/bet2428-impl/jobscripts/bet1402-job-scripts/`: `yq -o=json 'explode(.)' jobs/H1-F.yaml`, then its image's repository replaced (below) |
| `bet1402-guard-F-H1-r2.json` | `d18377d6cefdb5ad7a075324537e871d3255678d54372375b538079a0eea42f6` | BET-1402's guard-axiom read of F's build, `w4-builds/jobs/guard-F-H1-r2.yaml` (sha256 `a54271921df36847c346541f8f392c2af9fad1070752d966486183f3e8bfc559`), same directory: `yq -o=json 'explode(.)' jobs/guard-F-H1-r2.yaml`, then its image's repository replaced (below) |
| `bet1402-H1-F-build.json` | `25c7fe0dbc67fa76678e9ad222f567bb1510c15833dabed1446b4689a7ebf553` | `gcloud storage cat gs://theorem-build-io/results/BET-1402/builds/H1-F/build.json` |
| `bet1402-H1-F-metarocq.tar.gz.sha256` | `620b44563d047fbf5518c4f1557b3604093c581dc6fa2492aa685939bdc0e2a1` | `gcloud storage cat gs://theorem-build-io/results/BET-1402/builds/H1-F/metarocq.tar.gz.sha256` |

The two Job files hold BET-1402's own `build.sh` and `guard.sh` as their container's script; the renderer's Jobs
replace that script, and the tests compare every other field.

In both Job files the image's repository is replaced by `registry.invalid/bet2428/h1-image`, with the digest kept:
the real name holds a word this public repository's push check refuses (`bench/h1.py`). The tests render with that
same placeholder in `BET2428_H1_IMAGE_REPO` (`conftest.py`), so the image field still compares.
