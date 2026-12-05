# BET-2428's guard-axiom read of a build (plan.md v20, T2): BET-1402's w4-builds/guard.sh with these changes only. The
# source tarball from $IN (in/bet/bet2428/build-inputs), the build from $BUILD
# (results/BET-2428/bench/build-outputs/<commit>, or <commit>-test-suite), the outputs to $DEST
# (results/BET-2428/bench/guard-axioms/<commit>, or <commit>-test-suite), each given by render_build.py. The pod's
# time reports come from reports.sh, which render_build.py puts before this file: start.json before any work, the
# work (the done check, main and the uploads) in the background beside the beat loop, end.json once.
set -uo pipefail
umask 022
: "${HOST:?}" "${CHECKER:?}" "${COMMIT:?}" "${IMAGE_DIGEST:?}" "${SRC_SHA:?}" "${TARBALL_SHA:?}" "${IN:?}" "${BUILD:?}" "${DEST:?}"
OUT=/scratch/out
mkdir -p "$OUT" /scratch/in /scratch/src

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

cat > /scratch/roots.py <<'PY'
"""Reads Extraction.v: prints its Require sentences (requires.txt) and the qualids its Extraction commands name
(tokens.txt). Comments are dropped (nested), string literals kept whole; a sentence ends at a '.' before
white space or the end of the file."""
import re, sys
src = open(sys.argv[1]).read()
out, i, depth = [], 0, 0
while i < len(src):
    if src.startswith("(*", i):
        depth += 1; i += 2; continue
    if depth and src.startswith("*)", i):
        depth -= 1; i += 2; continue
    if depth == 0 and src[i] == '"':
        j = src.index('"', i + 1)
        out.append(src[i:j + 1]); i = j + 1; continue
    if depth == 0:
        out.append(src[i])
    i += 1
text = "".join(out)
sentences = [" ".join(s.split()) for s in re.split(r"\.(?=\s|$)", text) if s.strip()]
requires, commands, tokens = [], [], []
skip = ("Inline", "NoInline", "Blacklist", "Language", "Implicit", "Library", "TestCompile", "Output", "Flag", "Reset")
for s in sentences:
    if re.match(r"(From\s+\S+\s+)?Require\b", s):
        requires.append(s + ".")
        continue
    m = re.match(r"(Separate\s+Extraction|Recursive\s+Extraction|Extraction)\s+(.*)$", s)
    if m and not m.group(2).split()[0] in skip:
        commands.append(s + ".")
        rest = re.sub(r'^"[^"]*"\s*', "", m.group(2))
        tokens += re.findall(r"[A-Za-z_][\w.']*", rest)
open(sys.argv[2], "w").write("\n".join(requires) + "\n")
open(sys.argv[3], "w").write("\n".join(tokens) + "\n")
open(sys.argv[4], "w").write("\n".join(commands) + "\n")
print(f"{len(requires)} Require sentences, {len(commands)} extraction commands, {len(tokens)} qualids")
PY

main() {
  phase start
  echo "pod=$HOSTNAME node=${NODE_NAME:-unknown} job=${JOB_NAME:-unknown} host=$HOST checker=$CHECKER commit=$COMMIT image_digest=$IMAGE_DIGEST"
  ulimit -s unlimited || echo "ulimit -s unlimited refused"
  echo "stack soft=$(ulimit -Ss) hard=$(ulimit -Hs)"

  phase inputs
  python3 /scratch/gcs.py get "$IN/metarocq-$COMMIT.tar.gz" /scratch/in/src.tar.gz || return 10
  echo "$SRC_SHA  /scratch/in/src.tar.gz" | sha256sum -c - || return 11
  python3 /scratch/gcs.py get "$BUILD/metarocq.tar.gz" /scratch/in/metarocq.tar.gz || return 12
  echo "$TARBALL_SHA  /scratch/in/metarocq.tar.gz" | sha256sum -c - || return 13
  python3 /scratch/gcs.py get "$BUILD/build.json" /scratch/in/build.json || return 14
  cat /scratch/in/build.json; echo

  phase install
  tar -xzf /scratch/in/metarocq.tar.gz -C / || return 15
  cmxs=/opt/opam-root/harness/lib/rocq-metarocq-safechecker/metarocq_safechecker_plugin.cmxs
  have=$(sha256sum "$cmxs" | cut -d' ' -f1)
  want=$(python3 -c 'import json; print(json.load(open("/scratch/in/build.json"))["cmxs_sha256"])')
  echo "cmxs sha256 $have, build.json $want"
  [ "$have" = "$want" ] || return 16
  tar -xzf /scratch/in/src.tar.gz -C /scratch/src || return 17

  phase env
  export OPAMROOT=/opt/opam-root
  eval "$(opam env --root=/opt/opam-root --switch=harness --set-switch)" || return 18
  export PATH=/opt/opam-root/harness/bin:$PATH
  rocq --version

  phase roots
  ex=/scratch/src/metarocq/safechecker-plugin/theories/Extraction.v
  sha256sum "$ex" | tee "$OUT/extraction-v.sha256"
  python3 /scratch/roots.py "$ex" /scratch/requires.txt "$OUT/extraction-qualids.txt" "$OUT/extraction-commands.txt" || return 20
  echo "Require sentences:"; cat /scratch/requires.txt
  echo "extraction commands:"; cat "$OUT/extraction-commands.txt"
  mkdir -p /scratch/work && cd /scratch/work || return 21
  {
    cat /scratch/requires.txt
    echo "Require Import MetaRocq.SafeCheckerPlugin.Extraction."
    n=0
    while read -r q; do
      [ -n "$q" ] || continue
      n=$((n + 1)); echo "Redirect \"loc-$n\" Locate $q."
    done < "$OUT/extraction-qualids.txt"
  } > locate.v
  cp locate.v "$OUT/locate.v"
  rocq compile -native-compiler no locate.v > "$OUT/locate.out" 2>&1; lrc=$?
  echo "locate.v exit $lrc"; cat "$OUT/locate.out"
  [ "$lrc" = 0 ] || return 22
  # Extraction's own rule (plugins/extraction/extract_env.ml, locate_ref): a qualid that names a module is
  # extracted as that module, even when it also names an object (then it warns); otherwise as the object.
  # Locate lists the term matches first, then module types, then modules; the printer may wrap a long name
  # onto the line after its kind word, so entries are read across line breaks.
  for f in loc-*.out; do { echo "=== $f"; cat "$f"; echo; } >> "$OUT/locate-results.txt"; done
  python3 - "$OUT/extraction-qualids.txt" "$OUT/roots.txt" /scratch/roots.lst <<'PY' || return 24
import re, sys
qualids = [q for q in open(sys.argv[1]).read().split() if q]
kinds = r"(Constant|Inductive|Constructor|Notation|Abbreviation|Module Type|Module|Library|Ltac2|Ltac)"
rows, roots = [], []
for n, q in enumerate(qualids, 1):
    text = open(f"loc-{n}.out").read()
    entries = re.findall(r"^" + kinds + r"\s+(\S+)", text, re.M)
    modules = [name for kind, name in entries if kind == "Module"]
    if modules:
        rows.append((q, "module", modules[0]))
    elif entries and entries[0][0] in ("Constant", "Inductive", "Constructor"):
        rows.append((q, entries[0][0].lower(), entries[0][1]))
        roots.append(entries[0][1])
    else:
        rows.append((q, "unresolved", " ".join(text.split())))
open(sys.argv[2], "w").write("".join("\t".join(r) + "\n" for r in rows))
open(sys.argv[3], "w").write("".join(r + "\n" for r in roots))
PY
  echo "roots:"; cat "$OUT/roots.txt"
  [ -s /scratch/roots.lst ] || return 23

  phase print-assumptions
  CHECK=guard_axioms_$CHECKER.v
  {
    cat /scratch/requires.txt
    echo "Require Import MetaRocq.SafeCheckerPlugin.Extraction."
    while read -r r; do echo "Locate $r."; echo "Print Assumptions $r."; done < /scratch/roots.lst
  } > "$CHECK"
  cp "$CHECK" "$OUT/$CHECK"
  echo "cd /scratch/work && rocq compile -native-compiler no $CHECK" > "$OUT/command.txt"
  cat "$OUT/$CHECK"
  TIMEV=; [ -x /usr/bin/time ] && TIMEV="/usr/bin/time -v -o $OUT/time.txt"
  s=$(date +%s)
  $TIMEV rocq compile -native-compiler no "$CHECK" > "$OUT/print-assumptions.out" 2>&1; prc=$?
  echo "$prc" > "$OUT/print-assumptions.exit"
  echo "print-assumptions exit $prc wall $(( $(date +%s) - s )) s"
  cat "$OUT/print-assumptions.out"

  phase axiom-lines
  ( cd /scratch/src/metarocq && grep -rnI -E '^[[:space:]]*(Axiom|Parameter|Conjecture)|Admitted\.' . ; echo "grep exit $?" >&2 ) 2> /scratch/grep.err \
    | sed 's|^\./||' | LC_ALL=C sort > "$OUT/axiom-lines.txt"
  cat /scratch/grep.err
  echo "axiom-lines: $(wc -l < "$OUT/axiom-lines.txt") lines; of them holding 'guard' (any case): $(grep -ci guard "$OUT/axiom-lines.txt")"
  grep -i guard "$OUT/axiom-lines.txt"

  phase facts
  {
    echo "pod $HOSTNAME"; echo "node ${NODE_NAME:-unknown}"; echo "job ${JOB_NAME:-unknown}"
    echo "host $HOST"; echo "image_digest $IMAGE_DIGEST"; echo "checker $CHECKER"; echo "commit $COMMIT"
    echo "source_tarball $IN/metarocq-$COMMIT.tar.gz sha256 $SRC_SHA"
    echo "metarocq_tarball $BUILD/metarocq.tar.gz sha256 $TARBALL_SHA"
    echo "cmxs_sha256 $have"
    echo "rocq $(rocq --version | head -1)"
    echo "stack soft=$(ulimit -Ss) hard=$(ulimit -Hs)"
    echo "locate_exit $lrc"; echo "print_assumptions_exit $prc"
    echo "memory_peak_bytes $(cat /sys/fs/cgroup/memory.peak 2>/dev/null)"
    echo "started_at $START_AT"; echo "ended_at $(date -u +%FT%TZ)"
  } > "$OUT/pod-facts.txt"
  cat "$OUT/pod-facts.txt"
  [ "$prc" = 0 ] || return 7
  touch "$OUT/ok"
  phase checked
}

# The pod's work, which reports_run runs in the background beside the beat loop: BET-1402's done check, main and
# uploads.
work() {
  # A run whose pod-facts.txt is uploaded is done (pod-facts.txt is the last object written).
  python3 /scratch/gcs.py exists "$DEST/pod-facts.txt"; rc=$?
  case $rc in
    0) echo "already done: $DEST/pod-facts.txt"; exit 0 ;;
    1) ;;
    *) echo "cannot read $DEST (rc $rc); refusing"; exit 3 ;;
  esac

  START_AT=$(date -u +%FT%TZ)
  ( main ) 2>&1 | tee -a "$OUT/job.log"; rc=${PIPESTATUS[0]}
  echo "main exit $rc"
  put() { python3 /scratch/gcs.py put "$1" "$2"; }
  FILES="guard_axioms_$CHECKER.v command.txt print-assumptions.out print-assumptions.exit time.txt axiom-lines.txt roots.txt extraction-qualids.txt extraction-commands.txt extraction-v.sha256 locate.v locate.out locate-results.txt job.log"
  if [ "$rc" = 0 ] && [ -f "$OUT/ok" ]; then
    phase upload
    for f in $FILES; do
      [ -f "$OUT/$f" ] || continue
      put "$OUT/$f" "$DEST/$f" || exit 4
    done
    put "$OUT/pod-facts.txt" "$DEST/pod-facts.txt" || exit 4
    phase done
    exit 0
  fi
  phase upload-failed
  for f in $FILES pod-facts.txt; do
    [ -f "$OUT/$f" ] && put "$OUT/$f" "$DEST/failed/$HOSTNAME/$f"
  done
  # 7: this run failed; the Job's podFailurePolicy fails the Job on it rather than rerun the same input.
  exit 7
}

reports_begin
reports_run work
