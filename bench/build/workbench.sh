# BET-2428's workbench Job (plan.md v23, G1, development tooling for T5 and T6): one builds-bet pod on H1's image that
# builds a MetaRocq tree once and then compiles, one at a time, the file sets a proof worker sends it with
# bench/workbench.py, and returns each log. render_build.py --workbench renders it: reports.sh, then this file with its
# GCS marker line (below `umask`) replaced by build.sh's block that writes /scratch/gcs.py. It runs only in its Job.
#
# Inputs (the Job's env): HOST, CHECKER, COMMIT (the tree built), IMAGE_DIGEST, INPUTS, JOBS, NODE_NAME and IN as
# build.sh's; WB_IN (gs://theorem-build-io/in/bet/bet2428/workbench) and WB_OUT
# (gs://theorem-build-io/results/BET-2428/bench/workbench); WB_SECONDS, the loop's own stop in seconds after the
# script starts (900 s before the Job's deadline), and WB_POLL, the seconds between two polls of WB_IN; BET2428_INTENT,
# the Job's intent id, names this Job's folders. An input absent, or WB_SECONDS or WB_POLL not a positive whole
# number, stops the script before any work (exit 2).
#
# The work (run by reports_run, as build.sh's):
# 0. core: `ulimit -c 0` first, so RLIMIT_CORE is 0, soft and hard, for every process the work starts (prepare's,
#    base's and each request's compilers and their children): none writes a core file to the pod's disk. The limit a
#    child reads is printed (`workbench core-file limit of a child: soft 0 hard 0`, also base/log.txt's first line);
#    a limit that cannot be set so ends the work before prepare, exit 15.
# 1. prepare: build.sh's phases start, inputs, env, deps-check, extlib, equations and configure, with the same
#    commands and exit codes (TIMED=1 needs GNU time, so its check is not tied to a test-suite build here); the
#    extracted tree is copied to /scratch/pristine (`cp -a`) before configure.
# 2. base: `make -j"$JOBS" $TARGETS TIMED=1` in the tree (build.sh's seven TARGETS: at F the root `all` fails in
#    erasure/, which no target of the checker needs: workbench da8f74685bed's base log), its output
#    to the pod log and to base/log.txt; then base/exit.json
#    {exit, seconds, commit} and the line `workbench base exit <rc> seconds <s>`. A failed base build ends the work
#    with exit 33.
# 3. the loop, n = 1, 2, ...: WB_IN/<intent>/stop there: `workbench stop`, exit 0. Past WB_SECONDS: `workbench out of
#    time`, exit 0 (a request is not started then: its command would have no time left). WB_IN/<intent>/<n>.tar.gz
#    there: request n is processed (4.), then n + 1. Else `workbench idle <UTC time>` at most once a minute, and
#    WB_POLL seconds of sleep. Three polls in a row with a failed bucket read (an existence check, or the download of
#    a request) end the work with exit 70.
# 4. request n: the download (its sha256 printed), extracted to /scratch/wb/<n>/; the disk measured (6.) and the
#    core-file limit a child reads printed; the sync (5.); then its cmd run in the tree with
#    `timeout <L> bash -c "$(cat cmd)"`, L = 10,800 s or the seconds left before WB_SECONDS when fewer; then the disk
#    measured again, whatever came before. The output of each to the pod log and to the request's log. A disk total
#    above WB_DISK_LIMIT or unknown, or a child's core-file limit other than 0 soft and hard, refuses the request
#    before its sync: its cmd does not run. Then, each create-only: <n>/log.txt, <n>/outputs.tar.gz (when the request
#    lists outputs and its cmd ran), <n>/exit.json last {n, exit, seconds, tarball_sha256, cmd}; then the line
#    `workbench <n> exit <rc> seconds <s>`; then the request's own files below /scratch/wb are removed: <n>/,
#    <n>.tar.gz, <n>.log, <n>.outputs.tar.gz and <n>.exit.json, nothing else (the tree, the pristine copy, state.json
#    and other requests' files stay). A failed upload keeps them all. <rc> is the cmd's exit (124: its time ran out),
#    or, when it did not run, tar's exit for a tarball that does not extract, 1 (the request refused by the disk
#    guard, the core-file check or the sync, the reason in the log), or the sync's 2 (a write of it failed).
# 5. the sync (/scratch/wb-helper.py, the staged workbench_sync.py module verified by sha256:
#    bench/workbench.py imports its path rule directly): for each path of the previous request, or given or deleted by
#    this one, the tree gets the request's file, else nothing when the request deletes it, else the pristine tree's
#    file, else nothing. A file is written only where its bytes differ (an unchanged file keeps its mtime, so make
#    rebuilds only what changed), each written or removed path is printed, and /scratch/wb/state.json keeps the
#    request's paths for the next one.
# 6. the disk guard (the helper's disk): `du -sbx` of the Job's emptyDir (WB_SCRATCH, /scratch) and of each writable
#    working directory, HOME, TMPDIR (/tmp when unset) and the opam root (`opam var root`); a root that another
#    counts (the same real directory, or one below it on that one's file system) is counted there, once. -x keeps du
#    on each root's file system, so a HOME of / reads neither /proc nor the emptyDir. One line `disk <when>: <JSON>`
#    in the request's log gives each root's bytes, the total and the limit, or the error. A total above
#    WB_DISK_LIMIT (34,359,738,368 bytes, 32 GiB) refuses the request, a total at it does not; a root absent, empty or
#    not a directory, or a du that fails, prints a message or prints another shape, leaves the total unknown, which
#    refuses it too.
#
# Objects. Read, below WB_IN/<intent>/: <n>.tar.gz and stop (bench/workbench.py writes them). Written, below
# WB_OUT/<intent>/: base/log.txt, base/exit.json, <n>/log.txt, <n>/outputs.tar.gz, <n>/exit.json.
# A request tarball holds: cmd (bash text, required); files/<path> (the whole content of each file that differs from
# COMMIT, the path relative to the repository); deleted (optional: one path a line, the files absent in the request);
# outputs (optional: one path a line, the files or directories to return: outputs.tar.gz holds those there, by their
# path, a directory with its tree, and a member missing that names the others, one a line). The sync refuses (exit 1,
# writing nothing) a path that is empty, absolute, holds a '..', '.' or empty segment, or is below .git/, a path both
# given and deleted, an outputs line `missing`, a member other than these four, a cmd absent or empty, and a list file
# that is empty, not UTF-8, or does not end with a newline.
#
# Exit codes of the work: 0 stop, or out of time; build.sh's 10 (a download failed), 11 (an input of another sha256),
# 12 (the source tarball does not extract), 13 (opam env failed), 20 to 23 (ExtLib or Equations), 30 (no tree),
# 32 (configure failed), 35 (no GNU time); 14 (the copy to /scratch/pristine failed); 33 (the base build failed);
# 15 (the core-file limit is not 0); 4 (an upload failed); 5 (a step on the pod's own disk failed, a request's
# removal included); 70 (three polls in a row with a failed read).
set -uo pipefail
umask 022
# BET2428-GCS-BLOCK
for v in HOST CHECKER COMMIT IMAGE_DIGEST INPUTS JOBS IN WB_IN WB_OUT WB_SECONDS WB_POLL BET2428_INTENT; do
  [ -n "${!v:-}" ] || { echo "$v is not set; refusing"; exit 2; }
done
for v in WB_SECONDS WB_POLL; do
  case ${!v} in
    *[!0-9]* | 0*) echo "$v is '${!v}', not a positive whole number of seconds; refusing"; exit 2 ;;
  esac
done
OUT=/scratch/out SRC=/scratch/src PRISTINE=/scratch/pristine WB_DIR=/scratch/wb
WB_GCS=/scratch/gcs.py WB_HELPER=/scratch/wb-helper.py WB_CMD_SECONDS=10800 WB_T0=$(date +%s)
# The disk guard's emptyDir (render_build.py's volume scratch) and its limit in bytes (6.), 32 GiB.
WB_SCRATCH=/scratch WB_DISK_LIMIT=34359738368
mkdir -p "$OUT" "$SRC" "$WB_DIR" /scratch/in /scratch/cache
export XDG_CACHE_HOME=/scratch/cache DUNE_CACHE=disabled

python3 "$WB_GCS" get "$WORKBENCH_SYNC" "$WB_HELPER" || exit 2
echo "$WORKBENCH_SYNC_SHA256  $WB_HELPER" | sha256sum -c - || exit 2

phase() { echo "phase $1 $(date -u +%FT%TZ)"; }

put() { python3 "$WB_GCS" put "$1" "$2"; }

# wb_exists URL: 0 there, 3 absent; any other status is a failed read (python3 exits 1 on an error of its own).
wb_exists() { python3 "$WB_HELPER" exists "$WB_GCS" "$1"; }

# core_limit: RLIMIT_CORE as a child of this shell reads it, `soft <s> hard <h>` (ulimit's figures, or unlimited).
core_limit() { bash -c 'echo "soft $(ulimit -Sc) hard $(ulimit -Hc)"'; }

# core_zero: RLIMIT_CORE 0, soft and hard, for this shell and so for every process it starts, with what a child reads
# printed. 15: a child reads another limit.
core_zero() {
  local core
  ulimit -c 0 || echo "workbench: ulimit -c 0 failed"
  core=$(core_limit)
  echo "workbench core-file limit of a child: $core"
  [ "$core" = "soft 0 hard 0" ] || { echo "workbench: the core-file limit is not 0: stopping before any work"; return 15; }
}

# disk_use N WHEN: the disk guard (6.) into request N's log, WHEN before or after its work. The helper's exit: 0 for a
# total known and at most WB_DISK_LIMIT, 3 for one above it; any other leaves the total unknown.
disk_use() {
  local opam_root
  opam_root=$(opam var root 2> /dev/null) || opam_root=
  python3 "$WB_HELPER" disk --when "$2" --limit "$WB_DISK_LIMIT" --root "scratch=$WB_SCRATCH" --root "HOME=${HOME-}" \
    --root "TMPDIR=${TMPDIR:-/tmp}" --root "opam-root=$opam_root" 2>&1 | tee -a "$WB_DIR/$1.log"
  return "${PIPESTATUS[0]}"
}

# cleanup N: request N's own files below WB_DIR, once its log, outputs and exit.json are uploaded: its folder, tarball,
# log, outputs tarball and exit.json, and nothing else. 5: a removal failed, or N is not a request number.
cleanup() {
  case $1 in
    '' | 0* | *[!0-9]*) echo "workbench: '$1' is not a request number: nothing removed"; return 5 ;;
  esac
  rm -rf -- "$WB_DIR/$1" && rm -f -- "$WB_DIR/$1.tar.gz" "$WB_DIR/$1.log" "$WB_DIR/$1.outputs.tar.gz" \
    "$WB_DIR/$1.exit.json" || { echo "workbench $1: its local files were not all removed"; return 5; }
}

# build.sh's main up to configure, with its commands and exit codes; the tree is copied to $PRISTINE before configure.
prepare() {
  phase start
  echo "pod=$HOSTNAME node=${NODE_NAME:-unknown} host=$HOST checker=$CHECKER commit=$COMMIT image_digest=$IMAGE_DIGEST jobs=$JOBS"
  ulimit -s unlimited || echo "ulimit -s unlimited refused"
  echo "stack soft=$(ulimit -Ss) hard=$(ulimit -Hs)"
  echo "cgroup memory.max=$(cat /sys/fs/cgroup/memory.max 2>/dev/null) cpu.max=$(cat /sys/fs/cgroup/cpu.max 2>/dev/null) nproc=$(nproc)"

  phase inputs
  while read -r sha name; do
    [ -n "$name" ] || continue
    python3 /scratch/gcs.py get "$IN/$name" "/scratch/in/$name" || { echo "download $name failed"; return 10; }
    echo "$sha  /scratch/in/$name" | sha256sum -c - || return 11
  done <<< "$INPUTS"
  tar -xzf "/scratch/in/metarocq-$COMMIT.tar.gz" -C "$SRC" || return 12
  cp -a "$SRC/metarocq" "$PRISTINE" || { echo "the copy of $SRC/metarocq to $PRISTINE failed"; return 14; }

  phase env
  export OPAMROOT=/opt/opam-root
  eval "$(opam env --root=/opt/opam-root --switch=harness --set-switch)" || return 13
  export COQBIN=/opt/opam-root/harness/bin/ PATH=/opt/opam-root/harness/bin:$PATH COQEXTRAFLAGS='-native-compiler no'
  {
    echo "rocq --version:"; rocq --version
    echo "rocq c -where: $(rocq c -where)"
    echo "ocamlfind ocamlopt -version: $(ocamlfind ocamlopt -version)"
    echo "dune: $(command -v dune) $(dune --version 2>&1)"
    echo "git: $(git --version 2>&1)"
    echo "python3: $(python3 --version 2>&1)"
    echo "/etc/bet-toolchain-fingerprint.json:"; cat /etc/bet-toolchain-fingerprint.json 2>&1
  } 2>&1 | tee "$OUT/host-facts.txt"
  COQLIB=$(rocq c -where)
  if ! command time -f '' true > /dev/null 2>&1; then
    echo "TIMED=1 needs GNU time: rocq makefile times each file with 'command time -f'"; return 35
  fi

  phase deps-check
  find /opt/opam-root -name 'Equations*' -o -name 'ExtLib*' > "$OUT/deps-find.txt" 2>&1
  echo "find /opt/opam-root -name 'Equations*' -o -name 'ExtLib*': $(wc -l < "$OUT/deps-find.txt") paths"
  head -40 "$OUT/deps-find.txt"
  need_extlib=1; grep -q '/user-contrib/ExtLib$' "$OUT/deps-find.txt" && need_extlib=0
  need_eq=1; grep -q '/user-contrib/Equations$' "$OUT/deps-find.txt" && need_eq=0
  echo "need_extlib=$need_extlib need_equations=$need_eq (COQLIB $COQLIB)"

  if [ "$need_extlib" = 1 ]; then
    phase extlib
    tar -xzf /scratch/in/ext-lib-*.tar.gz -C "$SRC" || return 20
    ( cd "$SRC/extlib" && make -j"$JOBS" theories && make install ) || return 21
  fi
  if [ "$need_eq" = 1 ]; then
    phase equations
    tar -xzf /scratch/in/equations-*.tar.gz -C "$SRC" || return 22
    ( cd "$SRC/equations" && ./configure.sh && make -j"$JOBS" && dune install rocq-equations --prefix=/opt/opam-root/harness ) || return 23
  fi

  phase configure
  cd "$SRC/metarocq" || return 30
  ./configure.sh local || return 32
}

# build.sh's TARGETS: the checker and its plugin, without erasure/ (it does not build at F on H1).
TARGETS="utils common template-rocq pcuic safechecker template-pcuic safechecker-plugin"

base() {
  local start rc seconds
  phase base
  start=$(date +%s)
  echo "workbench core-file limit of a child: $(core_limit)" | tee "$OUT/base.log"
  ( cd "$SRC/metarocq" && make -j"$JOBS" $TARGETS TIMED=1 ) 2>&1 | tee -a "$OUT/base.log"; rc=${PIPESTATUS[0]}
  seconds=$(( $(date +%s) - start ))
  put "$OUT/base.log" "$WB_OUT/$BET2428_INTENT/base/log.txt" || return 4
  python3 "$WB_HELPER" base-record --exit "$rc" --seconds "$seconds" --commit "$COMMIT" --out "$OUT/base-exit.json" || return 5
  put "$OUT/base-exit.json" "$WB_OUT/$BET2428_INTENT/base/exit.json" || return 4
  echo "workbench base exit $rc seconds $seconds"
  [ "$rc" = 0 ] || return 33
}

# request N LIMIT: request N, its cmd bounded by LIMIT seconds. 0: done, its exit.json written and then its own files
# removed; 10: the download failed, nothing else done; 4: an upload failed (its files are kept); 5: a step on the pod's
# disk failed (the removal too, after the end line).
request() {
  local n=$1 limit=$2 dir=$WB_DIR/$1 tarball=$WB_DIR/$1.tar.gz log=$WB_DIR/$1.log dest=$WB_OUT/$BET2428_INTENT/$1
  local start rc sha seconds disk core ran=0
  start=$(date +%s)
  python3 "$WB_GCS" get "$WB_IN/$BET2428_INTENT/$n.tar.gz" "$tarball" || { echo "workbench $n: the download failed"; return 10; }
  sha=$(sha256sum "$tarball") || return 5
  sha=${sha%% *}
  echo "workbench $n tarball sha256 $sha"
  mkdir "$dir" && : > "$log" || return 5
  tar -xzf "$tarball" -C "$dir" --no-same-owner 2>&1 | tee -a "$log"; rc=${PIPESTATUS[0]}
  if [ "$rc" != 0 ]; then
    echo "workbench $n: the tarball does not extract (tar exit $rc)" | tee -a "$log"
  fi
  disk_use "$n" before; disk=$?
  if [ "$rc" = 0 ] && [ "$disk" != 0 ]; then
    rc=1
    if [ "$disk" = 3 ]; then
      echo "workbench $n: refused: the disk holds more than $WB_DISK_LIMIT bytes (disk before)" | tee -a "$log"
    else
      echo "workbench $n: refused: the disk use is unknown (disk before, exit $disk)" | tee -a "$log"
    fi
  fi
  if [ "$rc" = 0 ]; then
    core=$(core_limit)
    echo "workbench $n core-file limit of a child: $core" | tee -a "$log"
    if [ "$core" != "soft 0 hard 0" ]; then
      rc=1
      echo "workbench $n: refused: the core-file limit is not 0" | tee -a "$log"
    fi
  fi
  if [ "$rc" = 0 ]; then
    python3 "$WB_HELPER" sync --request "$dir" --tree "$SRC/metarocq" --pristine "$PRISTINE" --state "$WB_DIR/state.json" 2>&1 | tee -a "$log"; rc=${PIPESTATUS[0]}
  fi
  if [ "$rc" = 0 ]; then
    ran=1
    echo "workbench $n cmd, at most $limit s" | tee -a "$log"
    ( cd "$SRC/metarocq" && timeout "$limit" bash -c "$(cat "$dir/cmd")" < /dev/null ) 2>&1 | tee -a "$log"; rc=${PIPESTATUS[0]}
  fi
  seconds=$(( $(date +%s) - start ))
  disk_use "$n" after
  put "$log" "$dest/log.txt" || return 4
  if [ "$ran" = 1 ] && [ -e "$dir/outputs" ]; then
    python3 "$WB_HELPER" outputs --request "$dir" --tree "$SRC/metarocq" --out "$WB_DIR/$n.outputs.tar.gz" || return 5
    put "$WB_DIR/$n.outputs.tar.gz" "$dest/outputs.tar.gz" || return 4
  fi
  python3 "$WB_HELPER" request-record --n "$n" --exit "$rc" --seconds "$seconds" --tarball-sha256 "$sha" \
    --request "$dir" --out "$WB_DIR/$n.exit.json" || return 5
  put "$WB_DIR/$n.exit.json" "$dest/exit.json" || return 4
  echo "workbench $n exit $rc seconds $seconds"
  cleanup "$n"
}

loop() {
  local n=1 failed=0 idle_at=0 rc now left
  while :; do
    wb_exists "$WB_IN/$BET2428_INTENT/stop"; rc=$?
    if [ "$rc" = 0 ]; then echo "workbench stop"; return 0; fi
    now=$(date +%s); left=$(( WB_SECONDS - (now - WB_T0) ))
    if [ "$rc" = 3 ]; then
      if [ "$left" -le 0 ]; then echo "workbench out of time"; return 0; fi
      wb_exists "$WB_IN/$BET2428_INTENT/$n.tar.gz"; rc=$?
    fi
    case $rc in
      0)
        request "$n" $(( left < WB_CMD_SECONDS ? left : WB_CMD_SECONDS )); rc=$?
        case $rc in
          0) n=$((n + 1)); failed=0 ;;
          10) failed=$((failed + 1)) ;;
          *) return "$rc" ;;
        esac ;;
      3)
        failed=0
        if (( now - idle_at >= 60 )); then echo "workbench idle $(date -u +%FT%TZ)"; idle_at=$now; fi ;;
      *) failed=$((failed + 1)) ;;
    esac
    if [ "$failed" -ge 3 ]; then
      echo "workbench: three polls in a row with a failed bucket read (request $n): stopping"; return 70
    fi
    [ "$rc" = 0 ] && [ "$failed" = 0 ] || sleep "$WB_POLL"
  done
}

# The pod's work, which reports_run runs in the background beside the beat loop.
work() {
  core_zero || exit
  prepare || exit
  base || exit
  python3 "$WB_HELPER" init --state "$WB_DIR/state.json" || exit 5
  loop
  exit
}

reports_begin
reports_run work
