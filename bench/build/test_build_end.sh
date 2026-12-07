# BET-2428's TERM test of the pod reports of its shell Jobs (plan.md v20, 5.11). It sends signals, so it RUNS IN A
# builds-bet JOB ONLY, never in the issue pod. `render_build.py --test-build-end` renders that Job: its script is
# build.sh's GCS client block (it writes /scratch/gcs.py) followed by this file, and BET2428_REPORTS_SH holds reports.sh.
#
# It runs reports.sh in a child bash as build.sh runs it (reports_begin, then reports_run of the work), with a sleep
# body as the work; waits until the body runs and this pod's first beat (beats/000001.json, or beats/000002.json if the
# first write failed) is in the bucket; sends TERM to the child; and checks that the child exits 143, that the sleep
# body is gone, that the child's log shows one end.json written, and that the bucket holds this pod's start.json, its
# newest beat (the largest <seq> present among 1 to BEATS_MAX - 1: a failed beat write leaves a gap, never a reuse)
# and end.json, with end.json's exit_code 143, setup_error null and started_at that of start.json, and
# start <= newest beat <= end. The child's reports are this pod's own (its HOSTNAME): the Job's ledger record reads
# them. The read-back after end.json takes seconds more of this pod.
# Exit 0: every check passed; 1: a check failed (the line FAIL says which).
set -uo pipefail
umask 022
: "${BET2428_REPORTS_SH:?}" "${PODREPORT:?}" "${PODREPORT_SHA256:?}"
T=/scratch/term-test
BODY="sleep 3141"   # the work: a process found afterwards by this command line
mkdir -p "$T" || exit 1
fail() { echo "FAIL: $*"; echo "--- child log"; cat "$T/child.log"; exit 1; }

{
  printf '%s\n' 'set -uo pipefail' 'umask 022'
  printf '%s\n' "$BET2428_REPORTS_SH"
  printf '%s\n' "body() { echo 'body: $BODY'; $BODY; }" 'reports_begin' 'reports_run body'
} > "$T/child.sh"
bash "$T/child.sh" > "$T/child.log" 2>&1 &
child=$!
echo "child $child: $T/child.sh"

# The bucket object of this pod's report (`reports start.json`) or beat (`reports 3`: beats/000003.json), named by
# podreport.py itself (downloaded and checked by the child).
reports() {
  python3 - "$1" <<'PY'
import os, sys
sys.path.insert(0, "/scratch")
import podreport
pod = podreport.pod_from_environ(os.environ)
name = podreport.beat_name(int(sys.argv[1])) if sys.argv[1].isdigit() else sys.argv[1]
print(f"gs://{podreport.BUCKET}/{pod.object(name)}")
PY
}

# present URL: 0 when the object is there, 1 when it is not; any other answer of the bucket fails the test.
present() {
  local rc
  python3 /scratch/gcs.py exists "$1"; rc=$?
  case $rc in
    0|1) return "$rc" ;;
    *) fail "the bucket did not answer for $1 (gcs.py exists exit $rc)" ;;
  esac
}

# The test runs about 3 minutes at most (120 s of waiting, then TERM), one beat every 30 s: fewer than BEATS_MAX beats.
BEATS_MAX=20
found=
for _ in $(seq 60); do
  kill -0 "$child" 2>/dev/null || fail "the child ended before TERM"
  if grep -q "^body: $BODY\$" "$T/child.log" && [ -f /scratch/podreport.py ]; then
    for n in 1 2; do
      url=$(reports "$n") || fail "podreport.py did not name beat $n"
      if present "$url"; then found=1; break 2; fi
    done
  fi
  sleep 2
done
[ -n "$found" ] || fail "no body line and beats/000001.json or beats/000002.json within 120 s"

echo "TERM to the child $child at $(date -u +%FT%TZ)"
kill -TERM "$child"
wait "$child"; rc=$?
echo "--- child log"; cat "$T/child.log"
[ "$rc" = 143 ] || fail "the child exited $rc, not 143"

for f in /proc/[0-9]*/cmdline; do
  [ "$(tr '\0' ' ' < "$f" 2> /dev/null)" != "$BODY " ] || fail "the body ($BODY, ${f%/cmdline}) still runs after the child ended"
done
n=$(grep -c '^podreport: wrote .*/end\.json: ' "$T/child.log")
[ "$n" = 1 ] || fail "the child's log shows $n end.json writes, not 1"
! grep -q '^podreport: end: ' "$T/child.log" || fail "the child's log shows a failed end.json write"

newest=
for n in $(seq "$BEATS_MAX"); do
  url=$(reports "$n") || fail "podreport.py did not name beat $n"
  if present "$url"; then newest=$n; fi
done
[ -n "$newest" ] || fail "no beat of this pod was read back"
[ "$newest" != "$BEATS_MAX" ] || fail "beat $BEATS_MAX exists: more beats than the test's bound, so the newest is not known"
echo "the newest beat: $(reports "$newest")"
python3 /scratch/gcs.py get "$(reports "$newest")" "$T/beat.json" || fail "beat $newest was not read back"
for r in start end; do
  python3 /scratch/gcs.py get "$(reports "$r.json")" "$T/$r.json" || fail "$r.json was not read back"
done
python3 - "$T" <<'PY' || fail "the reports read back are not the reports of a TERM"
import json, os, sys
sys.path.insert(0, "/scratch")
import podreport
pod = podreport.pod_from_environ(os.environ)
start, beat, end = (json.load(open(os.path.join(sys.argv[1], f"{r}.json"))) for r in ("start", "beat", "end"))
checks = [
    ("start.json keys", set(start) == podreport.START_KEYS),
    ("newest beat keys", set(beat) == podreport.BEAT_KEYS),
    ("end.json keys", set(end) == podreport.END_KEYS),
    ("start.json is this pod's", (start["job"], start["pod"], start["intent"]) == (pod.job, pod.pod, pod.intent)),
    ("newest beat is this pod's", (beat["job"], beat["pod"], beat["intent"]) == (pod.job, pod.pod, pod.intent)),
    ("end.json is this pod's", (end["job"], end["pod"]) == (pod.job, pod.pod)),
    ("end.json exit_code 143", end["exit_code"] == 143 and not isinstance(end["exit_code"], bool)),
    ("end.json setup_error null", end["setup_error"] is None),
    ("end.json started_at is start.json's", end["started_at"] == start["started_at"]),
    ("start <= newest beat <= end", start["started_at"] <= beat["at"] <= end["ended_at"]),
]
for what, ok in checks:
    print(f"{'ok' if ok else 'NOT'}: {what}")
for r, doc in (("start.json", start), ("newest beat", beat), ("end.json", end)):
    print(f"{r}: {json.dumps(doc, sort_keys=True)}")
sys.exit(0 if all(ok for _, ok in checks) else 1)
PY
echo "PASS"
