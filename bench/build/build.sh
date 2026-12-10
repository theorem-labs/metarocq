# BET-2428's build Job (plan.md v20, T2): BET-1402's w4-builds/build.sh with these changes only. Inputs from $IN
# (in/bet/bet2428/build-inputs) and outputs to $DEST (results/BET-2428/bench/build-outputs/<commit>, or
# <commit>-test-suite), both given by render_build.py. With WITH_TEST_SUITE=1 the build is k3's build of one tree
# (Verification document v4, k3; plan.md v25, T6; k3_build below): the eight required targets, then erasure,
# erasure-plugin, the test-suite, its checks and the added tests (ADDED_TESTS) keep-going, each with its own log and
# exit, and k3-inventory.json; the install loop keeps the seven TARGETS. extracted-src.tar.gz (safechecker-plugin/src
# after the build) is uploaded on success and on failure. The pod's time reports come from reports.sh, which
# render_build.py puts before this file: start.json before any work, the work (the done check, main and the uploads)
# in the background beside the beat loop, end.json once.
# P2_CAPTURE=1 uses all eight targets, C's digest-pinned clean extraction reference and the digest-staged
# BASE..C changed-path list. It retains exact comparison evidence and format-6 portfolio/GC captures separately
# from P1's historical recovery; pack, smoke, build records and immutable publication remain the ordinary build's.
# After that publication its guarded native rows (p2_native_rows), then the optional Timeout rows, run, each in main's
# harness environment (harness_env); neither changes the Job's exit.
set -uo pipefail
umask 022
: "${HOST:?}" "${CHECKER:?}" "${COMMIT:?}" "${IMAGE_DIGEST:?}" "${PATCH:?}" "${INPUTS:?}" "${JOBS:?}" "${IN:?}" "${DEST:?}" "${WITH_TEST_SUITE:?}"
case $WITH_TEST_SUITE in
  0 | 1) ;;
  *) echo "WITH_TEST_SUITE is '$WITH_TEST_SUITE', neither 0 nor 1; refusing"; exit 2 ;;
esac
if [ "${SCHEDULE_CAPTURE+set}" = set ] && [ "$SCHEDULE_CAPTURE" != 1 ]; then
  echo "SCHEDULE_CAPTURE is '$SCHEDULE_CAPTURE', not 1; leave it unset for an ordinary build"; exit 2
fi
if [ "${P2_CAPTURE+set}" = set ] && [ "$P2_CAPTURE" != 1 ]; then
  echo "P2_CAPTURE is '$P2_CAPTURE', not 1; leave it unset for an ordinary build"; exit 2
fi
if [ "${P2_CAPTURE-}" = 1 ] && [ "${SCHEDULE_CAPTURE-}" = 1 ]; then
  echo "P2_CAPTURE and SCHEDULE_CAPTURE are mutually exclusive"; exit 2
fi
TARGETS="utils common template-rocq pcuic safechecker template-pcuic safechecker-plugin"
OUT=/scratch/out SRC=/scratch/src
mkdir -p "$OUT" "$SRC" /scratch/in /scratch/cache
export XDG_CACHE_HOME=/scratch/cache DUNE_CACHE=disabled

# GCS through the metadata server's token, standard library only (the host image has no gcloud).
# No shell tracing anywhere in this script: the token must not reach the log.
cat > /scratch/gcs.py <<'PY'
import http.client, json, os, sys, urllib.error, urllib.parse, urllib.request
MD = "http://metadata.google.internal/computeMetadata/v1/instance/service-accounts/default/token"
def token():
    req = urllib.request.Request(MD, headers={"Metadata-Flavor": "Google"})
    with urllib.request.urlopen(req, timeout=30) as r:
        return json.load(r)["access_token"]
def split(url):
    assert url.startswith("gs://"), url
    bucket, _, name = url[5:].partition("/")
    return bucket, urllib.parse.quote(name, safe="")
def exists(url):
    b, o = split(url)
    req = urllib.request.Request(f"https://storage.googleapis.com/storage/v1/b/{b}/o/{o}", headers={"Authorization": "Bearer " + token()})
    try:
        with urllib.request.urlopen(req, timeout=60):
            return 0
    except urllib.error.HTTPError as e:
        if e.code == 404:
            return 1
        print(f"gcs exists {url}: HTTP {e.code}", file=sys.stderr)
        return 2
def read(url):
    b, o = split(url)
    req = urllib.request.Request(f"https://storage.googleapis.com/storage/v1/b/{b}/o/{o}?alt=media", headers={"Authorization": "Bearer " + token()})
    try:
        with urllib.request.urlopen(req, timeout=600) as r:
            return r.read()
    except urllib.error.HTTPError as e:
        if e.code == 404:
            return None
        raise RuntimeError(f"gcs get {url}: HTTP {e.code}") from None
def get(url, dest):
    b, o = split(url)
    req = urllib.request.Request(f"https://storage.googleapis.com/storage/v1/b/{b}/o/{o}?alt=media", headers={"Authorization": "Bearer " + token()})
    try:
        with urllib.request.urlopen(req, timeout=600) as r, open(dest, "wb") as f:
            while True:
                chunk = r.read(1 << 20)
                if not chunk:
                    break
                f.write(chunk)
    except urllib.error.HTTPError as e:
        print(f"gcs get {url}: HTTP {e.code}", file=sys.stderr)
        return 1
    print(f"downloaded {url} ({os.path.getsize(dest)} bytes)")
    return 0
def put(src, url, *, conflict=False):
    b, o = split(url)
    size = os.path.getsize(src)
    conn = http.client.HTTPSConnection("storage.googleapis.com", timeout=900, blocksize=1 << 20)
    path = f"/upload/storage/v1/b/{b}/o?uploadType=media&ifGenerationMatch=0&name={o}"
    with open(src, "rb") as f:
        conn.request("POST", path, body=f, headers={"Authorization": "Bearer " + token(), "Content-Type": "application/octet-stream", "Content-Length": str(size)})
        r = conn.getresponse()
        body = r.read()
    if r.status != 200:
        print(f"gcs put {url}: HTTP {r.status} {body[:300]!r}", file=sys.stderr)
        return 3 if conflict and r.status == 412 else 1
    print(f"uploaded {url} ({size} bytes)")
    return 0
if __name__ == "__main__":
    cmd = sys.argv[1]
    sys.exit({"exists": lambda: exists(sys.argv[2]), "get": lambda: get(sys.argv[2], sys.argv[3]), "put": lambda: put(sys.argv[2], sys.argv[3])}[cmd]())
PY

python3 /scratch/gcs.py get "$PUBLICATION" /scratch/publication.py || exit 2
echo "$PUBLICATION_SHA256  /scratch/publication.py" | sha256sum -c - || exit 2

# The comparison helper is from the renderer checkout, independently digest-staged.
if [ "${SCHEDULE_CAPTURE-}" = 1 ] || [ "${P2_CAPTURE-}" = 1 ]; then
  python3 /scratch/gcs.py get "$EXTRACTION_COMPARE" /scratch/extraction_compare.py || exit 2
  echo "$EXTRACTION_COMPARE_SHA256  /scratch/extraction_compare.py" | sha256sum -c - || exit 2
fi

# k3's inventory helper is the same ordinary module the host imports, staged by content digest.
if [ "$WITH_TEST_SUITE" = 1 ]; then
  [ "${ADDED_TESTS+set}" = set ] || { echo "ADDED_TESTS is unset: a build with the test-suite takes it (empty for none); refusing"; exit 2; }
  python3 /scratch/gcs.py get "$K3_INVENTORY" /scratch/k3-inventory.py || exit 2
  echo "$K3_INVENTORY_SHA256  /scratch/k3-inventory.py" | sha256sum -c - || exit 2
  python3 /scratch/k3-inventory.py targets -- "$ADDED_TESTS" || exit 2
elif [ "${ADDED_TESTS+set}" = set ]; then
  echo "ADDED_TESTS is given to a build without the test-suite; refusing"; exit 2
fi

phase() { echo "phase $1 $(date -u +%FT%TZ)"; }

cpu_usec() { awk '$1 == "usage_usec" {print $2}' /sys/fs/cgroup/cpu.stat 2>/dev/null; }

# harness_env: the environment main's compile and capture steps run in, entered in the calling shell: no stack limit,
# the harness switch's opam env, its bin first on PATH, COQBIN, and COQEXTRAFLAGS without the native compiler. main
# enters it at its env phase; p2_native_rows and optional_timeout_capture run after main's subshell has ended, so each
# enters it again in the subshell of its make. A refused stack limit is reported, as main always did, and is no
# failure; when opam cannot give the switch's environment it says why and returns 1.
harness_env() {
  local opam_env
  ulimit -s unlimited || echo "ulimit -s unlimited refused"
  export OPAMROOT=/opt/opam-root
  opam_env=$(opam env --root=/opt/opam-root --switch=harness --set-switch) || {
    echo "no harness environment: opam env for switch harness exited $?"; return 1
  }
  eval "$opam_env" || { echo "no harness environment: the output of opam env failed"; return 1; }
  export COQBIN=/opt/opam-root/harness/bin/ PATH=/opt/opam-root/harness/bin:$PATH COQEXTRAFLAGS='-native-compiler no'
}

# k3 (Verification document v4; plan.md v25, T6; the architect's target set,
# dispatch://BET-2428/comment/38c670de-5bfb-492d-ac43-d1fc05db8500): these eight targets must build; erasure,
# erasure-plugin and the test-suite are built keep-going, and bench/k3.py compares their inventory BASE to head.
K3_REQUIRED="utils common template-rocq pcuic safechecker template-pcuic safechecker-plugin quotation"
if [ "${SCHEDULE_CAPTURE-}" = 1 ]; then TARGETS=$K3_REQUIRED; fi
if [ "${P2_CAPTURE-}" = 1 ]; then TARGETS=$K3_REQUIRED; fi
# test-suite/Makefile's checks at F, each run alone in test-suite/ in this order: the recipe lines of `bugs` but its
# suite make, then `all`'s plugin-demo ($(MAKE) -C plugin-demo). test_render_build.py holds this list equal to F's
# Makefile read by the inventory helper's makefile_checks, which records each tree's own list for k3.py too.
K3_CHECKS=(
  "bash check_fail_messages.sh nested_positivity.v"
  "bash check_fail_messages.sh positivity_red.v"
  "bash check_fail_messages.sh template_partial.v"
  "bash check_fail_messages.sh prim_ops.v"
  "bash check_assumptions.sh prim_ops_instance.v"
  "bash check_fail_messages.sh coind_case.v"
  "bash check_fail_messages.sh eta_f1.v"
  "bash check_opaque_unreadable.sh"
  "make -C plugin-demo"
)

# k3_run NAME DIR COMMAND...: COMMAND run in the tree's DIR, its whole output in $K3/NAME.log, which starts with the
# OCAMLPATH it runs with and the command; its exit in K3_RC, in $K3/commands.tsv and in build.log. A command that
# fails does not stop k3_build.
k3_run() {
  local name=$1 dir=$2
  shift 2
  { echo "OCAMLPATH=$OCAMLPATH"; echo "+ cd $dir && $*"; } > "$K3/$name.log"
  ( cd "$TREE/$dir" && "$@" ) >> "$K3/$name.log" 2>&1
  K3_RC=$?
  printf '%s\t%s\t%s\t%s\n' "$name" "$dir" "$K3_RC" "$*" >> "$K3/commands.tsv"
  echo "k3 $name exit $K3_RC (log k3/$name.log)"
}

# k3_build: k3's commands in this tree after configure, then its inventory, in a subshell: the OCAMLPATH it exports
# ends with it, so install, pack, cmxs and smoke run as in the plain build. OCAMLPATH: this tree's template-rocq,
# safechecker-plugin/src and erasure-plugin/src, then the toolchain's inherited OCAMLPATH, set from that value alone.
# Returns 36 when the eight targets fail (nothing more runs), 37 when the inventory is not written.
k3_build() (
  K3=$OUT/k3 TREE=$SRC/metarocq
  mkdir -p "$K3" && : > "$K3/commands.tsv" || return 37
  inherited=() shown=unset
  if [ "${OCAMLPATH+set}" = set ]; then inherited=("--inherited=$OCAMLPATH") shown=$OCAMLPATH; fi
  export OCAMLPATH="$TREE/template-rocq/:$TREE/safechecker-plugin/src:$TREE/erasure-plugin/src:${OCAMLPATH-}"
  echo "k3 OCAMLPATH=$OCAMLPATH (inherited: $shown)"
  k3_run required . $TIMEV make -j"$JOBS" $K3_REQUIRED TIMED=1
  [ "$K3_RC" = 0 ] || return 36
  k3_run erasure . make -k -j"$JOBS" -C erasure TIMED=1
  k3_run erasure-plugin . make -k -j"$JOBS" -C erasure-plugin TIMED=1
  k3_run test-suite-makefile . make -C test-suite Makefile.rocq
  k3_run test-suite . make -k -j"$JOBS" -C test-suite -f Makefile.rocq TIMED=1
  i=0
  for check in "${K3_CHECKS[@]}"; do
    i=$((i + 1))
    k3_run "check-$i" test-suite $check
  done
  i=0
  for target in $ADDED_TESTS; do
    i=$((i + 1))
    k3_run "added-$i" . make -C test-suite -f Makefile.rocq TIMED=1 "$target"
  done
  python3 /scratch/k3-inventory.py write --tree="$TREE" --logs="$K3" --commit="$COMMIT" --ocamlpath="$OCAMLPATH" \
    "${inherited[@]}" --added-tests="$ADDED_TESTS" --out="$OUT/k3-inventory.json" || return 37
)

# P1 receipts use actual command output and exits. A failed required target blocks the remaining targets.
p1_run() {
  local name=$1
  shift
  printf '+ %s\n' "$*" > "$OUT/p1-checks/$name.log"
  "$@" >> "$OUT/p1-checks/$name.log" 2>&1
  P1_RC=$?
  echo "$P1_RC" > "$OUT/p1-checks/$name.exit"
  printf '%s\t%s\t%s\n' "$name" "$P1_RC" "$*" >> "$OUT/p1-checks/commands.tsv"
  cat "$OUT/p1-checks/$name.log"
}

p1_compile() {
  mkdir -p "$OUT/p1-checks" && : > "$OUT/p1-checks/commands.tsv" || return 38
  local target failed=0 command
  for target in $K3_REQUIRED; do
    if [ "$failed" = 0 ]; then
      p1_run "required-$target" $TIMEV make -j"$JOBS" "$target"
      [ "$P1_RC" = 0 ] || failed=1
    else
      command="$TIMEV make -j$JOBS $target"
      echo "blocked by an earlier required target failure" > "$OUT/p1-checks/required-$target.log"
      echo blocked > "$OUT/p1-checks/required-$target.exit"
      printf '%s\tblocked\t%s\n' "required-$target" "$command" >> "$OUT/p1-checks/commands.tsv"
    fi
  done
  [ "$failed" = 0 ] || return 33
}

# P1's historical replay needs real commit/tree/blob objects, not the build's source archive.
# Keep these checks inside main so ordinary download/restore failures retain their receipts.
p1_checkpoint() (
  if [ -z "${GT_CHECKPOINT-}" ] || [ -z "${GT_CHECKPOINT_SHA256-}" ] || [ -z "${GT_CHECKPOINT_COMMIT-}" ] \
    || [ -z "${GT_CHECKPOINT_HELPER-}" ] || [ -z "${GT_CHECKPOINT_HELPER_SHA256-}" ]; then
    echo "P1 requires the staged grading-tools checkpoint and helper with their hashes"; return 2
  fi
  python3 /scratch/gcs.py get "$GT_CHECKPOINT_HELPER" /scratch/gt_checkpoint.py || return 10
  echo "$GT_CHECKPOINT_HELPER_SHA256  /scratch/gt_checkpoint.py" | sha256sum -c - || return 11
  python3 /scratch/gcs.py get "$GT_CHECKPOINT" /scratch/in/gt-checkpoint.tar || return 10
  python3 /scratch/gt_checkpoint.py restore --archive /scratch/in/gt-checkpoint.tar \
    --sha256 "$GT_CHECKPOINT_SHA256" --commit "$GT_CHECKPOINT_COMMIT" --out "$BET2428_GT_E68F" || return 38
)

main() {
  phase start
  echo "pod=$HOSTNAME node=${NODE_NAME:-unknown} host=$HOST checker=$CHECKER commit=$COMMIT patch=$PATCH image_digest=$IMAGE_DIGEST jobs=$JOBS"
  ulimit -c 0 || return 38
  echo "effective core limit blocks=$(ulimit -c)"
  ulimit -s unlimited || echo "ulimit -s unlimited refused"
  echo "stack soft=$(ulimit -Ss) hard=$(ulimit -Hs)"
  echo "cgroup memory.max=$(cat /sys/fs/cgroup/memory.max 2>/dev/null) cpu.max=$(cat /sys/fs/cgroup/cpu.max 2>/dev/null) nproc=$(nproc)"
  start_s=$(date +%s); start_cpu=$(cpu_usec)

  phase inputs
  if [ "${SCHEDULE_CAPTURE-}" = 1 ]; then
    mkdir -p "$OUT/gt-checkpoint" || return 38
    printf 'GT_CHECKPOINT=%s\nGT_CHECKPOINT_SHA256=%s\nGT_CHECKPOINT_COMMIT=%s\nGT_CHECKPOINT_HELPER=%s\nGT_CHECKPOINT_HELPER_SHA256=%s\n' \
      "${GT_CHECKPOINT-}" "${GT_CHECKPOINT_SHA256-}" "${GT_CHECKPOINT_COMMIT-}" \
      "${GT_CHECKPOINT_HELPER-}" "${GT_CHECKPOINT_HELPER_SHA256-}" > "$OUT/gt-checkpoint/inputs.txt"
    export BET2428_GT_E68F=/scratch/grading-tools
    p1_checkpoint > "$OUT/gt-checkpoint/restore.log" 2>&1
    checkpoint_rc=$?
    echo "$checkpoint_rc" > "$OUT/gt-checkpoint/restore.exit"
    cat "$OUT/gt-checkpoint/restore.log"
    [ "$checkpoint_rc" = 0 ] || return "$checkpoint_rc"
    { command -v uv && uv --version; } > "$OUT/python-tooling.log" 2>&1
    tooling_rc=$?
    echo "$tooling_rc" > "$OUT/python-tooling.exit"
    cat "$OUT/python-tooling.log"
    [ "$tooling_rc" = 0 ] || { echo "P1 requires uv before compilation"; return 38; }
  elif [ "${P2_CAPTURE-}" = 1 ]; then
    mkdir -p "$OUT/gt-checkpoint" || return 38
    printf 'GT_CHECKPOINT=%s\nGT_CHECKPOINT_SHA256=%s\nGT_CHECKPOINT_COMMIT=%s\nGT_CHECKPOINT_HELPER=%s\nGT_CHECKPOINT_HELPER_SHA256=%s\n' \
      "${GT_CHECKPOINT-}" "${GT_CHECKPOINT_SHA256-}" "${GT_CHECKPOINT_COMMIT-}" \
      "${GT_CHECKPOINT_HELPER-}" "${GT_CHECKPOINT_HELPER_SHA256-}" > "$OUT/gt-checkpoint/inputs.txt"
    export BET2428_GT_E68F=/scratch/grading-tools
    p1_checkpoint > "$OUT/gt-checkpoint/restore.log" 2>&1
    checkpoint_rc=$?
    echo "$checkpoint_rc" > "$OUT/gt-checkpoint/restore.exit"
    cat "$OUT/gt-checkpoint/restore.log"
    [ "$checkpoint_rc" = 0 ] || return "$checkpoint_rc"
    { command -v uv && uv --version; } > "$OUT/python-tooling.log" 2>&1
    tooling_rc=$?
    echo "$tooling_rc" > "$OUT/python-tooling.exit"
    cat "$OUT/python-tooling.log"
    [ "$tooling_rc" = 0 ] || { echo "P2 requires uv before compilation"; return 38; }
  fi
  while read -r sha name; do
    [ -n "$name" ] || continue
    python3 /scratch/gcs.py get "$IN/$name" "/scratch/in/$name" || { echo "download $name failed"; return 10; }
    echo "$sha  /scratch/in/$name" | sha256sum -c - || return 11
  done <<< "$INPUTS"
  if [ "${SCHEDULE_CAPTURE-}" = 1 ]; then
    {
      printf 'BASE_ARCHIVE=%s\nBASE_ARCHIVE_SHA256=%s\nBASE_ARCHIVE_NAME=%s\n' \
        "$BASE_ARCHIVE" "$BASE_ARCHIVE_SHA256" "$BASE_ARCHIVE_NAME"
      printf 'BASE_PATCH=%s\nBASE_PATCH_SHA256=%s\nBASE_PATCH_NAME=%s\n' \
        "$BASE_PATCH" "$BASE_PATCH_SHA256" "$BASE_PATCH_NAME"
      printf 'EXTRACTION_COMPARE=%s\nEXTRACTION_COMPARE_SHA256=%s\n' \
        "$EXTRACTION_COMPARE" "$EXTRACTION_COMPARE_SHA256"
      printf 'PRIVATE_FIXTURES_ARCHIVE=%s\nPRIVATE_FIXTURES_SHA256=%s\nPRIVATE_FIXTURES_NAME=%s\nPRIVATE_FIXTURES_LOCK_SHA256=%s\n' \
        "$PRIVATE_FIXTURES_ARCHIVE" "$PRIVATE_FIXTURES_SHA256" "$PRIVATE_FIXTURES_NAME" "$PRIVATE_FIXTURES_LOCK_SHA256"
    } > "$OUT/extraction-inputs.txt"
    python3 /scratch/gcs.py get "$BASE_ARCHIVE" "/scratch/in/$BASE_ARCHIVE_NAME" || return 10
    echo "$BASE_ARCHIVE_SHA256  /scratch/in/$BASE_ARCHIVE_NAME" | sha256sum -c - || return 11
    python3 /scratch/gcs.py get "$BASE_PATCH" "/scratch/in/$BASE_PATCH_NAME" || return 10
    echo "$BASE_PATCH_SHA256  /scratch/in/$BASE_PATCH_NAME" | sha256sum -c - || return 11
    python3 /scratch/extraction_compare.py recover --archive "/scratch/in/$BASE_ARCHIVE_NAME" \
      --patch-table "/scratch/in/$BASE_PATCH_NAME" --out "$OUT/baseline-clean" > "$OUT/baseline-recovery.log" 2>&1
    recovery_rc=$?
    echo "$recovery_rc" > "$OUT/baseline-recovery.exit"
    cat "$OUT/baseline-recovery.log"
    [ "$recovery_rc" = 0 ] || return 38
  elif [ "${P2_CAPTURE-}" = 1 ]; then
    {
      printf 'CLEAN_REF_ARCHIVE=%s\nCLEAN_REF_SHA256=%s\nCHANGED_FILES=%s\nCHANGED_FILES_SHA256=%s\n' \
        "$CLEAN_REF_ARCHIVE" "$CLEAN_REF_SHA256" "$CHANGED_FILES" "$CHANGED_FILES_SHA256"
      printf 'EXTRACTION_COMPARE=%s\nEXTRACTION_COMPARE_SHA256=%s\n' \
        "$EXTRACTION_COMPARE" "$EXTRACTION_COMPARE_SHA256"
      printf 'PRIVATE_FIXTURES_ARCHIVE=%s\nPRIVATE_FIXTURES_SHA256=%s\nPRIVATE_FIXTURES_NAME=%s\nPRIVATE_FIXTURES_LOCK_SHA256=%s\n' \
        "$PRIVATE_FIXTURES_ARCHIVE" "$PRIVATE_FIXTURES_SHA256" "$PRIVATE_FIXTURES_NAME" "$PRIVATE_FIXTURES_LOCK_SHA256"
    } > "$OUT/extraction-inputs.txt"
    python3 /scratch/gcs.py get "$CLEAN_REF_ARCHIVE" /scratch/in/c-extracted-src.tar.gz || return 10
    echo "$CLEAN_REF_SHA256  /scratch/in/c-extracted-src.tar.gz" | sha256sum -c - || return 11
    python3 /scratch/gcs.py get "$CHANGED_FILES" /scratch/in/changed-files.txt || return 10
    echo "$CHANGED_FILES_SHA256  /scratch/in/changed-files.txt" | sha256sum -c - || return 11
    cp /scratch/in/changed-files.txt "$OUT/changed-files.txt" || return 38
  fi
  tar -xzf "/scratch/in/metarocq-$COMMIT.tar.gz" -C "$SRC" || return 12
  if [ "${SCHEDULE_CAPTURE-}" = 1 ] || [ "${P2_CAPTURE-}" = 1 ]; then
    echo "$PRIVATE_FIXTURES_LOCK_SHA256  $SRC/metarocq/bench/private_fixtures.lock" | sha256sum -c - || return 11
    cp "$SRC/metarocq/bench/private_fixtures.lock" "$OUT/private-fixtures.lock" || return 38
    python3 /scratch/gcs.py get "$PRIVATE_FIXTURES_ARCHIVE" "/scratch/in/$PRIVATE_FIXTURES_NAME" || return 10
    echo "$PRIVATE_FIXTURES_SHA256  /scratch/in/$PRIVATE_FIXTURES_NAME" | sha256sum -c - || return 11
    export BET2428_PRIVATE_FIXTURES="/scratch/private-fixtures/$PRIVATE_FIXTURES_SHA256"
    python3 "$SRC/metarocq/bench/private_fixtures.py" fetch --tarball "/scratch/in/$PRIVATE_FIXTURES_NAME" \
      > "$OUT/private-fixtures.log" 2>&1
    fixtures_rc=$?
    echo "$fixtures_rc" > "$OUT/private-fixtures.exit"
    cat "$OUT/private-fixtures.log"
    [ "$fixtures_rc" = 0 ] || return 38
    PYTHONPATH="$SRC/metarocq/bench" python3 -c 'import bet1402; print(bet1402.load("records").__file__)' \
      > "$OUT/gt-checkpoint/load.log" 2>&1
    checkpoint_rc=$?
    echo "$checkpoint_rc" > "$OUT/gt-checkpoint/load.exit"
    cat "$OUT/gt-checkpoint/load.log"
    [ "$checkpoint_rc" = 0 ] || return 38
  fi

  phase env
  harness_env || return 13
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
  if [ "$WITH_TEST_SUITE" = 1 ] && ! command time -f '' true > /dev/null 2>&1; then
    echo "TIMED=1 needs GNU time: rocq makefile times each file with 'command time -f'"; return 35
  fi

  phase deps-check
  find /opt/opam-root -name 'Equations*' -o -name 'ExtLib*' > "$OUT/deps-find.txt" 2>&1
  echo "find /opt/opam-root -name 'Equations*' -o -name 'ExtLib*': $(wc -l < "$OUT/deps-find.txt") paths"
  head -40 "$OUT/deps-find.txt"
  need_extlib=1; grep -q '/user-contrib/ExtLib$' "$OUT/deps-find.txt" && need_extlib=0
  need_eq=1; grep -q '/user-contrib/Equations$' "$OUT/deps-find.txt" && need_eq=0
  echo "need_extlib=$need_extlib need_equations=$need_eq (COQLIB $COQLIB)"

  phase snapshot
  find /opt/opam-root -xdev -printf '%y %p\n' | LC_ALL=C sort > "$OUT/before.lst"
  touch /scratch/stamp; sleep 1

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

  phase patch
  cd "$SRC/metarocq" || return 30
  if [ "$PATCH" != none ]; then
    git apply --check -v "/scratch/in/$PATCH" && git apply -v "/scratch/in/$PATCH" || return 31
  fi

  if [ "${SCHEDULE_CAPTURE-}" = 1 ] || [ "${P2_CAPTURE-}" = 1 ]; then
    export BET2428_CLEAN_SNAPSHOT="$OUT/extraction-clean"
  fi

  phase configure
  ./configure.sh local || return 32

  phase compile
  TIMEV=; [ -x /usr/bin/time ] && TIMEV="/usr/bin/time -v"
  if [ "${SCHEDULE_CAPTURE-}" = 1 ] || [ "${P2_CAPTURE-}" = 1 ]; then
    p1_compile || return $?
    if [ "$WITH_TEST_SUITE" = 1 ]; then k3_build || return $?; fi
  elif [ "$WITH_TEST_SUITE" = 1 ]; then
    # k3's full build is not used to obtain P1's eight targets.
    k3_build || return $?
  else
    $TIMEV make -j"$JOBS" $TARGETS || return 33
  fi

  phase install
  for d in $TARGETS; do
    make -C "$d" install || { echo "install $d failed"; return 34; }
  done

  if [ "${SCHEDULE_CAPTURE-}" = 1 ] || [ "${P2_CAPTURE-}" = 1 ]; then
    phase clean-comparison
    if [ "${P2_CAPTURE-}" = 1 ]; then
      python3 /scratch/extraction_compare.py compare-exact \
        --c-archive /scratch/in/c-extracted-src.tar.gz \
        --c-archive-sha256 "$CLEAN_REF_SHA256" \
        --d-clean "$BET2428_CLEAN_SNAPSHOT" \
        --changed-files /scratch/in/changed-files.txt \
        --out "$OUT/extraction-comparison.json" \
        > "$OUT/extraction-comparison.log" 2>&1
    else
      python3 /scratch/extraction_compare.py compare --baseline "$OUT/baseline-clean" \
        --candidate "$BET2428_CLEAN_SNAPSHOT" --out "$OUT/extraction-comparison.json" \
        > "$OUT/extraction-comparison.log" 2>&1
    fi
    comparison_rc=$?
    echo "$comparison_rc" > "$OUT/extraction-comparison.exit"
    cat "$OUT/extraction-comparison.log"
    [ "$comparison_rc" = 0 ] || return 38

    phase named-checks
    p1_run test-suite-makefile make -C test-suite Makefile.rocq
    [ "$P1_RC" = 0 ] || return 38
    checks_failed=0
    named_targets="eta_fuel.vo eta_f1.vo"
    if [ "${P2_CAPTURE-}" = 1 ]; then named_targets+=" eta_cbn_portfolio.vo"; fi
    for target in $named_targets; do
      p1_run "$target" make -C test-suite -f Makefile.rocq "$target"
      [ "$P1_RC" = 0 ] || checks_failed=1
    done
    [ "$checks_failed" = 0 ] || return 38

    phase schedule-capture
    mkdir -p "$OUT/schedule-probe" "$OUT/schedule-probe-gc" || return 38
    BET2428_PROBE=1 BET2428_PROBE_ALL=1 make -C bench/schedule_probe capture CAPTURE_DIR=/scratch/out/schedule-probe \
      > "$OUT/schedule-probe/capture.log" 2>&1
    capture_rc=$?
    echo "$capture_rc" > "$OUT/schedule-probe/capture.exit"
    cat "$OUT/schedule-probe/capture.log"
    [ "$capture_rc" = 0 ] || { echo "schedule capture exit $capture_rc"; return 38; }
    BET2428_PROBE=1 BET2428_PROBE_ALL=1 make -C bench/schedule_probe capture-gc GC_CAPTURE_DIR=/scratch/out/schedule-probe-gc \
      > "$OUT/schedule-probe-gc/capture.log" 2>&1
    capture_rc=$?
    echo "$capture_rc" > "$OUT/schedule-probe-gc/capture.exit"
    cat "$OUT/schedule-probe-gc/capture.log"
    [ "$capture_rc" = 0 ] || { echo "schedule GC capture exit $capture_rc"; return 38; }

    phase python-checks
    if [ "${P2_CAPTURE-}" = 1 ]; then
      # test_format6_capture_limits reads both folders this build just captured, at these paths.
      BET2428_FORMAT6_CAPTURE="$OUT/schedule-probe" \
      BET2428_FORMAT6_GC_CAPTURE="$OUT/schedule-probe-gc" \
      p1_run python-checks uv run --with pytest --no-project pytest -p no:cacheprovider \
        bench/test_probe_read.py::test_portfolio_fuel_entry_rows \
        bench/test_probe_read.py::test_format6_capture_limits \
        bench/test_p2_measure.py::test_inventory_rows \
        bench/test_p2_measure.py::test_preflight_rows \
        bench/test_p2_measure.py::test_outcome_rows \
        bench/test_extraction_compare.py::test_compare_exact_rows
      [ "$P1_RC" = 0 ] || return 38
      # The core's stack-cut record, $OUT/stack-cuts.json (probe_read.write_stack_cuts; a core artifact through
      # p1_artifacts): every stack cut of both folders by name, each also a `stack cut: <folder> <stem>` report-trigger
      # line here in build.log. A stack cut does not fail the build; a list the reader refuses does.
      PYTHONPATH="$PWD/bench" p1_run stack-cuts uv run --no-project python -c \
        'import sys, probe_read; probe_read.write_stack_cuts(sys.argv[1])' "$OUT"
    else
    BET2428_BASE_ARCHIVE="/scratch/in/$BASE_ARCHIVE_NAME" \
    BET2428_BASE_PATCH="/scratch/in/$BASE_PATCH_NAME" \
    BET2428_BASE_CLEAN="$OUT/baseline-clean" \
    BET2428_FORMAT5_CAPTURE="$OUT/schedule-probe" \
    BET2428_FORMAT5_GC_CAPTURE="$OUT/schedule-probe-gc" \
    p1_run python-checks uv run --with pytest --no-project pytest -p no:cacheprovider \
      bench/test_probe_read.py::test_format5_capture_rows \
      bench/test_m2_shadow.py::test_decision_rows \
      bench/test_extraction_compare.py::test_recovery_round_trip \
      bench/test_extraction_compare.py::test_clean_comparison_rows
    fi
    [ "$P1_RC" = 0 ] || return 38
  fi

  phase pack
  find /opt/opam-root -xdev -printf '%y %p\n' | LC_ALL=C sort > "$OUT/after.lst"
  LC_ALL=C comm -13 "$OUT/before.lst" "$OUT/after.lst" > "$OUT/added.lst"
  cut -d' ' -f2- "$OUT/added.lst" | LC_ALL=C sort > /scratch/added.paths
  find /opt/opam-root -xdev -newer /scratch/stamp ! -type d -printf '%p\n' | LC_ALL=C sort > /scratch/newer.paths
  LC_ALL=C comm -23 /scratch/newer.paths /scratch/added.paths > "$OUT/modified.lst"
  echo "added entries: $(wc -l < "$OUT/added.lst") (by type: $(cut -c1 "$OUT/added.lst" | sort | uniq -c | tr '\n' ' '))"
  echo "pre-existing files changed by the install: $(wc -l < "$OUT/modified.lst")"; head -20 "$OUT/modified.lst"
  echo "added top-level dirs:"; sed 's|^/opt/opam-root/harness/||' /scratch/added.paths | cut -d/ -f1-3 | sort | uniq -c | sort -rn | head -20
  cat /scratch/added.paths "$OUT/modified.lst" | sed 's|^/||' > /scratch/pack.paths
  tar -C / --no-recursion -czf /scratch/metarocq.tar.gz -T /scratch/pack.paths || return 40
  ( cd /scratch && sha256sum metarocq.tar.gz ) > "$OUT/metarocq.tar.gz.sha256"
  echo "tarball: $(stat -c %s /scratch/metarocq.tar.gz) bytes, $(tar -tzf /scratch/metarocq.tar.gz | wc -l) members, sha256 $(cut -d' ' -f1 "$OUT/metarocq.tar.gz.sha256")"

  phase cmxs
  grep '/metarocq_safechecker_plugin\.cmxs$' /scratch/added.paths | while read -r p; do sha256sum "$p"; done > "$OUT/cmxs.txt"
  cat "$OUT/cmxs.txt"
  pkg=$(ocamlfind query rocq-metarocq-safechecker.plugin 2>/dev/null || true)
  CMXS=
  [ -n "$pkg" ] && [ -f "$pkg/metarocq_safechecker_plugin.cmxs" ] && CMXS="$pkg/metarocq_safechecker_plugin.cmxs"
  [ -n "$CMXS" ] || CMXS=$(head -1 "$OUT/cmxs.txt" | awk '{print $2}')
  echo "ocamlfind query rocq-metarocq-safechecker.plugin: ${pkg:-none}; cmxs for build.json: ${CMXS:-none}"
  [ -n "$CMXS" ] || return 41

  phase smoke
  mkdir -p /scratch/smoke && cd /scratch/smoke || return 50
  printf '%s\n' 'From MetaRocq.SafeCheckerPlugin Require Import Loader.' 'Definition two := 2.' 'MetaRocq SafeCheck two.' > smoke.v
  rocq compile -native-compiler no smoke.v > "$OUT/smoke.out" 2>&1; smoke_rc=$?
  echo "$smoke_rc" > "$OUT/smoke.exit"
  echo "smoke.v:"; cat smoke.v; echo "smoke output:"; cat "$OUT/smoke.out"; echo "smoke exit $smoke_rc"

  phase record
  patch_sha=none
  [ "$PATCH" != none ] && patch_sha=$(sha256sum "/scratch/in/$PATCH" | cut -d' ' -f1)
  python3 /scratch/in/build_record.py --checker "$CHECKER" --commit "$COMMIT" --patch-sha256 "$patch_sha" \
    --host-image-digest "$IMAGE_DIGEST" --cmxs "$CMXS" --targets "${TARGETS// /,}" --tarball metarocq.tar.gz \
    --out "$OUT/build.json" || return 51
  cat "$OUT/build.json"; echo

  phase measure
  end_s=$(date +%s); end_cpu=$(cpu_usec)
  {
    echo "wall_seconds $((end_s - start_s))"
    echo "cpu_seconds $(( (end_cpu - start_cpu) / 1000000 ))"
    echo "mean_cores $(awk -v c=$((end_cpu - start_cpu)) -v w=$((end_s - start_s)) 'BEGIN {printf "%.2f", c / 1e6 / w}')"
    echo "memory_peak_bytes $(cat /sys/fs/cgroup/memory.peak 2>/dev/null)"
    echo "memory_max $(cat /sys/fs/cgroup/memory.max 2>/dev/null)"
    echo "scratch_du $(du -sb /scratch 2>/dev/null | cut -f1)"
    echo "src_du $(du -sb "$SRC" 2>/dev/null | cut -f1)"
    echo "added_file_bytes $(grep '^f ' "$OUT/added.lst" | cut -d' ' -f2- | tr '\n' '\0' | du -cb --files0-from=- 2>/dev/null | tail -1 | cut -f1)"
    echo "opam_root_du $(du -sb /opt/opam-root 2>/dev/null | cut -f1)"
    df -B1 /scratch / 2>/dev/null
  } | tee "$OUT/measure.txt"

  [ "$smoke_rc" = 0 ] || { echo "smoke compile exit $smoke_rc"; return 60; }
  grep -q 'Environment is well-formed' "$OUT/smoke.out" || { echo "smoke output lacks 'Environment is well-formed'"; return 61; }
  touch "$OUT/ok"
  phase built
}

# P2's six guarded native rows, only after core publication: the archive and every earlier capture are already
# published with their hashes (core-sha256.txt), and the time left once they end is spent on these rows, not on the
# core's own steps and uploads. A cut, unrun or unexpected row is a report trigger; it never changes the Job's exit.
p2_native_rows() {
  local capture="$OUT/schedule-probe-native" capture_rc f prefix
  phase native-rows
  mkdir -p "$capture" || return 0
  prefix="$DEST/native-captures/$HOSTNAME"
  export BET2428_NATIVE_UPLOAD_PREFIX="$prefix"
  export BET2428_NATIVE_CORE_REFERENCE="$DEST/complete.json"
  export BET2428_NATIVE_EXPECTED_COMMIT="$COMMIT"
  export BET2428_NATIVE_STACK_CUTS="$OUT/stack-cuts.json"
  export BET2428_NATIVE_READBACK_URI="gs://theorem-build-io/${BET2428_REPORTS}created/${BET2428_INTENT}.json"
  timeout --foreground --kill-after=5 25 python3 /scratch/gcs.py get "$BET2428_NATIVE_READBACK_URI" "$capture/job-created.json" \
    > "$capture/readback.log" 2>&1 || : > "$capture/job-created.json"
  (
    cd "$SRC/metarocq" || exit 38
    harness_env || exit 13
    BET2428_PROBE=1 BET2428_PROBE_ALL=1 make -C bench/schedule_probe capture-guarded CAPTURE_DIR=/scratch/out/schedule-probe-native
  ) > "$capture/capture.log" 2>&1
  capture_rc=$?
  echo "$capture_rc" > "$capture/capture.exit"
  for f in "$capture"/capture.{log,exit} "$capture"/readback.log; do
    if [ -f "$f" ]; then sha256sum "$f"; fi
  done > "$capture/post-sha256.txt"
  for f in "$capture"/capture.{log,exit} "$capture"/readback.log "$capture"/post-sha256.txt; do
    if [ -f "$f" ]; then
      timeout --foreground --kill-after=5 25 python3 /scratch/gcs.py put "$f" "$prefix/${f#"$capture"/}" || echo "native upload failed: $f"
    fi
  done
  echo "guarded native rows exit $capture_rc; core already complete"
  return 0
}

# Optional evidence runs only after core publication; it cannot change core success.
optional_timeout_capture() {
  local capture="$OUT/schedule-probe-timeout" capture_rc check_rc f prefix
  phase optional-timeout-capture
  mkdir -p "$capture" || return 0
  prefix="$DEST/timeout-captures/$HOSTNAME"
  export BET2428_TIMEOUT_UPLOAD_PREFIX="$prefix"
  export BET2428_TIMEOUT_CORE_REFERENCE="$DEST/complete.json"
  export BET2428_TIMEOUT_READBACK_URI="gs://theorem-build-io/${BET2428_REPORTS}created/${BET2428_INTENT}.json"
  timeout --foreground --kill-after=5 25 python3 /scratch/gcs.py get "$BET2428_TIMEOUT_READBACK_URI" "$capture/job-created.json" \
    > "$capture/readback.log" 2>&1 || : > "$capture/job-created.json"
  (
    cd "$SRC/metarocq" || exit 38
    harness_env || exit 13
    BET2428_PROBE=1 BET2428_PROBE_ALL=1 make -C bench/schedule_probe capture-timeout TIMEOUT_CAPTURE_DIR=/scratch/out/schedule-probe-timeout
  ) > "$capture/capture.log" 2>&1
  capture_rc=$?
  echo "$capture_rc" > "$capture/capture.exit"
  (
    cd "$SRC/metarocq" || exit 38
    BET2428_TIMEOUT_CAPTURE="$capture" timeout --foreground --kill-after=5 115 uv run --with pytest --no-project pytest -p no:cacheprovider \
      bench/test_timeout_path.py::test_timeout_capture
  ) > "$capture/python-checks.log" 2>&1
  check_rc=$?
  echo "$check_rc" > "$capture/python-checks.exit"
  for f in "$capture"/capture.{log,exit} "$capture"/python-checks.{log,exit} "$capture"/readback.log "$capture"/report/*; do
    if [ -f "$f" ]; then sha256sum "$f"; fi
  done > "$capture/post-sha256.txt"
  for f in "$capture"/capture.{log,exit} "$capture"/python-checks.{log,exit} "$capture"/readback.log \
    "$capture"/report/* "$capture"/post-sha256.txt; do
    if [ -f "$f" ]; then
      timeout --foreground --kill-after=5 25 python3 /scratch/gcs.py put "$f" "$prefix/${f#"$capture"/}" || echo "optional upload failed: $f"
    fi
  done
  echo "optional Timeout target exit $capture_rc; reader test exit $check_rc; core already complete"
  return 0
}

# The pod's work, which reports_run runs in the background beside the beat loop: BET-1402's done check, main and
# uploads.
work() {
  # A final reference resolves one complete attempt; historical build.json still marks a direct-layout build.
  finished=$(python3 /scratch/publication.py resolve "$DEST" build.json "$COMMIT"); rc=$?
  case $rc in
    0) echo "already built: $finished/build.json"; exit 0 ;;
    1) ;;
    *) echo "cannot read $DEST (rc $rc); refusing"; exit 3 ;;
  esac

  ( main ) 2>&1 | tee -a "$OUT/build.log"; rc=${PIPESTATUS[0]}
  echo "main exit $rc"
  echo "$rc" > "$OUT/build.exit"
  [ "$PATCH" != none ] && cp "/scratch/in/$PATCH" "$OUT/" 2>/dev/null
  # The extracted OCaml that the plugin was built from, kept on success and on failure.
  if [ -d "$SRC/metarocq/safechecker-plugin/src" ]; then
    tar -czf "$OUT/extracted-src.tar.gz" -C "$SRC/metarocq/safechecker-plugin" src \
      || { echo "the tar of safechecker-plugin/src failed"; rm -f "$OUT/extracted-src.tar.gz"; }
  else
    echo "no $SRC/metarocq/safechecker-plugin/src: no extracted-src.tar.gz"
  fi
  if { [ "${SCHEDULE_CAPTURE-}" = 1 ] || [ "${P2_CAPTURE-}" = 1 ]; } && [ -d "$OUT/extraction-clean" ]; then
    tar -czf "$OUT/extraction-clean.tar.gz" -C "$OUT" extraction-clean || {
      echo "the tar of extraction-clean failed"
      rm -f "$OUT/extraction-clean.tar.gz"
    }
  fi
  put() { python3 /scratch/gcs.py put "$1" "$2"; }
  p1_artifacts() {
    local f
    for f in "$OUT"/schedule-probe/* "$OUT"/schedule-probe-gc/* "$OUT"/stack-cuts.json "$OUT"/p1-checks/* \
      "$OUT"/baseline-clean/* "$OUT"/extraction-clean/* "$OUT"/extraction-clean.tar.gz \
      "$OUT"/extraction-inputs.txt "$OUT"/baseline-recovery.* "$OUT"/extraction-comparison.* \
      "$OUT"/changed-files.txt \
      "$OUT"/python-tooling.* "$OUT"/private-fixtures.* "$OUT"/gt-checkpoint/*; do
      [ -f "$f" ] && printf '%s\n' "${f#"$OUT"/}"
    done
    return 0
  }
  retain_failure() {
    local prefix=$1 f failed=0
    for f in build.log build.exit smoke.out smoke.exit host-facts.txt deps-find.txt cmxs.txt measure.txt extracted-src.tar.gz; do
      if [ -f "$OUT/$f" ]; then put "$OUT/$f" "$prefix/$f" || failed=1; fi
    done
    if [ "$WITH_TEST_SUITE" = 1 ]; then
      if [ -f "$OUT/k3-inventory.json" ]; then put "$OUT/k3-inventory.json" "$prefix/k3-inventory.json" || failed=1; fi
      for f in "$OUT"/k3/*; do
        if [ -f "$f" ]; then put "$f" "$prefix/k3/${f##*/}" || failed=1; fi
      done
    fi
    if [ "${SCHEDULE_CAPTURE-}" = 1 ] || [ "${P2_CAPTURE-}" = 1 ]; then
      while IFS= read -r f; do put "$OUT/$f" "$prefix/$f" || failed=1; done < <(p1_artifacts)
    fi
    [ "$failed" = 0 ]
  }
  if [ "$rc" = 0 ] && [ -f "$OUT/ok" ]; then
    phase upload
    if [ ! -f "$OUT/extracted-src.tar.gz" ] || {
      { [ "${SCHEDULE_CAPTURE-}" = 1 ] || [ "${P2_CAPTURE-}" = 1 ]; } && [ ! -f "$OUT/extraction-clean.tar.gz" ];
    }; then
      echo "a required extraction archive was not made"
      retain_failure "$DEST/failed/$HOSTNAME"
      exit 4
    fi
    artifacts=("metarocq.tar.gz=/scratch/metarocq.tar.gz")
    for f in metarocq.tar.gz.sha256 build.log build.exit smoke.out smoke.exit host-facts.txt deps-find.txt added.lst modified.lst cmxs.txt measure.txt extracted-src.tar.gz $([ "$PATCH" != none ] && echo "$PATCH"); do
      artifacts+=("$f=$OUT/$f")
    done
    if [ "$WITH_TEST_SUITE" = 1 ]; then
      artifacts+=("k3-inventory.json=$OUT/k3-inventory.json")
      for f in "$OUT"/k3/*; do
        artifacts+=("k3/${f##*/}=$f")
      done
    fi
    if [ "${SCHEDULE_CAPTURE-}" = 1 ] || [ "${P2_CAPTURE-}" = 1 ]; then
      while IFS= read -r f; do artifacts+=("$f=$OUT/$f"); done < <(p1_artifacts)
    fi
    if [ "${P2_CAPTURE-}" = 1 ]; then
      for f in "${artifacts[@]}" "build.json=$OUT/build.json"; do
        # A file of this pod's own output that does not hash is no transient fault: keep the evidence, then exit 38,
        # which render_build.BUILD_DETERMINISTIC_EXITS fails at once (no new pod).
        sha256sum "${f#*=}" || { retain_failure "$DEST/failed/$HOSTNAME" >&2; exit 38; }
      done > "$OUT/core-sha256.txt"
      artifacts+=("core-sha256.txt=$OUT/core-sha256.txt")
    fi
    artifacts+=("build.json=$OUT/build.json")
    python3 /scratch/publication.py publish "$DEST" build.json "$COMMIT" "${artifacts[@]}" || {
      retain_failure "$DEST/failed/$HOSTNAME"
      exit 4
    }
    if [ "${P2_CAPTURE-}" = 1 ]; then p2_native_rows; optional_timeout_capture; fi
    phase done
    exit 0
  fi
  phase upload-failed
  retain_failure "$DEST/failed/$HOSTNAME" || exit 4
  exit "$rc"
}

reports_begin
reports_run work
