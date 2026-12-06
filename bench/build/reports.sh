# BET-2428's pod time reports for its shell Jobs (plan.md v20, 5.11, "Pod time reports"): the copies build.sh and
# guard.sh, and the child of test_build_end.sh. Definitions only: render_build.py puts this file first in the
# container's script; the script calls `reports_begin` once /scratch/gcs.py is written, and `reports_run <work>` last.
#
# Inputs: PODREPORT (the gs:// URL of podreport.py, staged by render_build.py --stage) and PODREPORT_SHA256;
# podreport.py's own BET2428_REPORTS, BET2428_INTENT, BET2428_JOB_NAME and HOSTNAME (it refuses an absent or other
# one before any work); BET2428_PLANTED, absent or `no-end` (the Job then carries `theorem.dev/planted: no-end`): the
# pod writes no end.json (plan Section 9). Needs bash 5.1 for `wait -n -p`.
#
# reports_begin, before any work: podreport.py downloaded and its sha256 checked, start.json written, the traps set,
# and `podreport.py beat-loop` started in the background. A pod that cannot do these stops: exit 2 for an input
# refused, 1 for start.json not written.
# reports_run WORK: WORK runs in the background, in a process group of its own, beside the beat loop. Whichever ends
# first decides:
# - WORK ends with status N: the beat loop is stopped, end.json is written with exit_code N, and the pod exits N;
# - the beat loop ends (podreport.py beat-loop ends only when its process dies: a failed beat write is logged and the
#   loop goes on, dispatch://BET-2428/comment/066ad4eb-dcb3-461d-b4fa-8612b74584f6): WORK's group gets TERM, end.json
#   is written with exit_code 6 and setup_error {step: beat, message: the loop's exit and its last line}, and the pod
#   exits 6.
# TERM (the pod is deleted or preempted): WORK's group gets TERM and is waited for, end.json is written with
# exit_code 143, and the pod exits 143. Any other exit of the script after the traps are set writes end.json with
# that status and setup_error {step: exit}. end.json is create-only and tried once: a flag file stops a second try.

REPORTS_PY=/scratch/podreport.py
REPORTS_STATE=/scratch/bet2428-reports
REPORTS_READY=
REPORTS_WORK=
REPORTS_BEAT=

reports_say() { echo "reports: $*"; }

reports_begin() {
  local rc
  if (( BASH_VERSINFO[0] < 5 || (BASH_VERSINFO[0] == 5 && BASH_VERSINFO[1] < 1) )); then
    reports_say "bash $BASH_VERSION has no wait -n -p (bash 5.1): stopping before any work"; exit 2
  fi
  if [ -n "${BET2428_PLANTED+set}" ] && [ "$BET2428_PLANTED" != no-end ]; then
    reports_say "BET2428_PLANTED is '$BET2428_PLANTED', not no-end: stopping before any work"; exit 2
  fi
  if [ -z "${PODREPORT:-}" ] || [ -z "${PODREPORT_SHA256:-}" ]; then
    reports_say "PODREPORT and PODREPORT_SHA256 are not both set: stopping before any work"; exit 2
  fi
  mkdir -p "$REPORTS_STATE" || { reports_say "$REPORTS_STATE was not made: stopping before any work"; exit 2; }
  trap reports_on_term TERM
  trap reports_on_exit EXIT
  python3 /scratch/gcs.py get "$PODREPORT" "$REPORTS_PY" \
    || { reports_say "podreport.py was not downloaded: stopping before any work"; exit 1; }
  echo "$PODREPORT_SHA256  $REPORTS_PY" | sha256sum -c - \
    || { reports_say "podreport.py is not sha256 $PODREPORT_SHA256: stopping before any work"; exit 1; }
  REPORTS_READY=1
  python3 "$REPORTS_PY" start || { rc=$?; reports_say "start.json was not written (podreport.py exit $rc): stopping before any work"; exit "$rc"; }
  python3 "$REPORTS_PY" beat-loop 2> "$REPORTS_STATE/beat.err" &
  REPORTS_BEAT=$!
}

reports_run() {
  local ended='' rc cause
  set -m
  ( set +m; "$@" ) &
  REPORTS_WORK=$!
  set +m
  wait -n -p ended "$REPORTS_WORK" "$REPORTS_BEAT"; rc=$?
  if [ "$ended" = "$REPORTS_WORK" ]; then
    REPORTS_WORK=
    reports_finish "$rc"
  elif [ "$ended" = "$REPORTS_BEAT" ]; then
    REPORTS_BEAT=
    cat "$REPORTS_STATE/beat.err"
    cause=$(tail -n 1 "$REPORTS_STATE/beat.err")
    reports_say "the beat loop ended with exit $rc: stopping the work"
    reports_stop_work
    reports_finish 6 beat "the beat loop ended with exit $rc (${cause:-no message}); the work was stopped"
  else
    reports_say "wait -n ended with $rc and named neither the work nor the beat loop: stopping both"
    reports_stop_work
    reports_finish 6 wait "wait -n ended with $rc and named neither the work nor the beat loop; the work was stopped"
  fi
}

reports_stop_work() {
  [ -n "$REPORTS_WORK" ] || return 0
  kill -TERM -- "-$REPORTS_WORK" 2>/dev/null || kill -TERM "$REPORTS_WORK" 2>/dev/null
  wait "$REPORTS_WORK"
  reports_say "the work ended with exit $? after TERM"
  REPORTS_WORK=
}

reports_stop_beat() {
  [ -n "$REPORTS_BEAT" ] || return 0
  kill -TERM "$REPORTS_BEAT" 2>/dev/null
  wait "$REPORTS_BEAT" 2>/dev/null
  REPORTS_BEAT=
}

# reports_end CODE [STEP MESSAGE]: end.json with exit_code CODE (and setup_error {STEP, MESSAGE}), tried once.
reports_end() {
  [ ! -e "$REPORTS_STATE/end-tried" ] || return 0
  : > "$REPORTS_STATE/end-tried"
  if [ "${BET2428_PLANTED:-}" = no-end ]; then
    reports_say "planted no-end: no end.json (exit $1)"; return 0
  fi
  if [ "$REPORTS_READY" != 1 ]; then
    reports_say "podreport.py is not checked: no end.json (exit $1)"; return 0
  fi
  if [ $# -ge 3 ]; then
    python3 "$REPORTS_PY" end --exit-code "$1" --setup-error-step "$2" --setup-error-message "$3"
  else
    python3 "$REPORTS_PY" end --exit-code "$1"
  fi || reports_say "end.json was not written (exit $1)"
}

# reports_finish CODE [STEP MESSAGE]: the beat loop stopped, end.json, exit CODE.
reports_finish() {
  reports_stop_beat
  reports_end "$@"
  exit "$1"
}

reports_on_term() {
  trap '' TERM
  reports_say "TERM: stopping the work"
  reports_stop_work
  reports_finish 143
}

reports_on_exit() {
  local code=$?
  [ ! -e "$REPORTS_STATE/end-tried" ] || return 0
  reports_stop_work
  reports_stop_beat
  reports_end "$code" exit "the script exited $code before it wrote end.json"
}
