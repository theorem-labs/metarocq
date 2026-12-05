# BET-2428's build Job (plan.md v20, T2): BET-1402's w4-builds/build.sh with these changes only. Inputs from $IN
# (in/bet/bet2428/build-inputs) and outputs to $DEST (results/BET-2428/bench/build-outputs/<commit>, or
# <commit>-test-suite), both given by render_build.py. With WITH_TEST_SUITE=1 the compile line is
# `make -j"$JOBS" all test-suite TIMED=1` (each file's time in build.log), and the install loop keeps the seven
# TARGETS. extracted-src.tar.gz (safechecker-plugin/src after the build) is uploaded on success and on failure. The
# pod's time reports come from reports.sh, which render_build.py puts before this file: start.json before any work,
# the work (the done check, main and the uploads) in the background beside the beat loop, end.json once.
set -uo pipefail
umask 022
: "${HOST:?}" "${CHECKER:?}" "${COMMIT:?}" "${IMAGE_DIGEST:?}" "${PATCH:?}" "${INPUTS:?}" "${JOBS:?}" "${IN:?}" "${DEST:?}" "${WITH_TEST_SUITE:?}"
case $WITH_TEST_SUITE in
  0 | 1) ;;
  *) echo "WITH_TEST_SUITE is '$WITH_TEST_SUITE', neither 0 nor 1; refusing"; exit 2 ;;
esac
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
def put(src, url):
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
        return 1
    print(f"uploaded {url} ({size} bytes)")
    return 0
cmd = sys.argv[1]
sys.exit({"exists": lambda: exists(sys.argv[2]), "get": lambda: get(sys.argv[2], sys.argv[3]), "put": lambda: put(sys.argv[2], sys.argv[3])}[cmd]())
PY

phase() { echo "phase $1 $(date -u +%FT%TZ)"; }

cpu_usec() { awk '$1 == "usage_usec" {print $2}' /sys/fs/cgroup/cpu.stat 2>/dev/null; }

main() {
  phase start
  echo "pod=$HOSTNAME node=${NODE_NAME:-unknown} host=$HOST checker=$CHECKER commit=$COMMIT patch=$PATCH image_digest=$IMAGE_DIGEST jobs=$JOBS"
  ulimit -s unlimited || echo "ulimit -s unlimited refused"
  echo "stack soft=$(ulimit -Ss) hard=$(ulimit -Hs)"
  echo "cgroup memory.max=$(cat /sys/fs/cgroup/memory.max 2>/dev/null) cpu.max=$(cat /sys/fs/cgroup/cpu.max 2>/dev/null) nproc=$(nproc)"
  start_s=$(date +%s); start_cpu=$(cpu_usec)

  phase inputs
  while read -r sha name; do
    [ -n "$name" ] || continue
    python3 /scratch/gcs.py get "$IN/$name" "/scratch/in/$name" || { echo "download $name failed"; return 10; }
    echo "$sha  /scratch/in/$name" | sha256sum -c - || return 11
  done <<< "$INPUTS"
  tar -xzf "/scratch/in/metarocq-$COMMIT.tar.gz" -C "$SRC" || return 12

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

  phase configure
  ./configure.sh local || return 32

  phase compile
  TIMEV=; [ -x /usr/bin/time ] && TIMEV="/usr/bin/time -v"
  if [ "$WITH_TEST_SUITE" = 1 ]; then
    # plan.md v20 T2: only this line changes for a build with the test-suite (never TARGETS="all test-suite": those
    # are make targets, and the install loop below keeps the seven directories). TIMED=1 prints each file's time.
    $TIMEV make -j"$JOBS" all test-suite TIMED=1 || return 33
  else
    $TIMEV make -j"$JOBS" $TARGETS || return 33
  fi

  phase install
  for d in $TARGETS; do
    make -C "$d" install || { echo "install $d failed"; return 34; }
  done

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

# The pod's work, which reports_run runs in the background beside the beat loop: BET-1402's done check, main and
# uploads.
work() {
  # A build whose build.json is uploaded is done (build.json is the last object written).
  python3 /scratch/gcs.py exists "$DEST/build.json"; rc=$?
  case $rc in
    0) echo "already built: $DEST/build.json"; exit 0 ;;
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
  put() { python3 /scratch/gcs.py put "$1" "$2"; }
  if [ "$rc" = 0 ] && [ -f "$OUT/ok" ]; then
    phase upload
    [ -f "$OUT/extracted-src.tar.gz" ] || { echo "extracted-src.tar.gz was not made"; exit 4; }
    put /scratch/metarocq.tar.gz "$DEST/metarocq.tar.gz" || exit 4
    for f in metarocq.tar.gz.sha256 build.log build.exit smoke.out smoke.exit host-facts.txt deps-find.txt added.lst modified.lst cmxs.txt measure.txt extracted-src.tar.gz $([ "$PATCH" != none ] && echo "$PATCH"); do
      put "$OUT/$f" "$DEST/$f" || exit 4
    done
    put "$OUT/build.json" "$DEST/build.json" || exit 4
    phase done
    exit 0
  fi
  phase upload-failed
  for f in build.log build.exit smoke.out smoke.exit host-facts.txt deps-find.txt cmxs.txt measure.txt extracted-src.tar.gz; do
    [ -f "$OUT/$f" ] && put "$OUT/$f" "$DEST/failed/$HOSTNAME/$f"
  done
  exit "$rc"
}

reports_begin
reports_run work
