# BET-2428's build of the diagnostic-only plugin (plan.md v20, T3d), in a builds-bet Job on H1's image. The container's
# script is build.sh's GCS client block, then ../build/reports.sh, then this file (capture_diagnostics.py
# render-plugin). Inputs: SOURCE (the git archive of a bet-2428/probe commit, staged under
# in/bet/bet2428/build-inputs/), SOURCE_SHA256, COMMIT, IMAGE_DIGEST, DEST (results/BET-2428/bench/build-outputs/
# <commit>-diagnostic-plugin). Outputs, each create-only in a fresh immutable attempt: diagnostic-plugin.tar.gz
# (bench/DiagnosticPlugin after make, its src/ and theories/), its sha256, build.log and plugin.json; then the final
# completion reference. On failure, build.log under failed/<pod>/. The pod's time reports come from reports.sh.
set -uo pipefail
umask 022
: "${COMMIT:?}" "${SOURCE:?}" "${SOURCE_SHA256:?}" "${DEST:?}" "${IMAGE_DIGEST:?}"
OUT=/scratch/out SRC=/scratch/src
mkdir -p "$OUT" "$SRC"
python3 /scratch/gcs.py get "$PUBLICATION" /scratch/publication.py || exit 2
echo "$PUBLICATION_SHA256  /scratch/publication.py" | sha256sum -c - || exit 2

main() {
  echo "pod=$HOSTNAME node=${NODE_NAME:-unknown} commit=$COMMIT image_digest=$IMAGE_DIGEST"
  python3 /scratch/gcs.py get "$SOURCE" /scratch/source.tar.gz || return 10
  echo "$SOURCE_SHA256  /scratch/source.tar.gz" | sha256sum -c - || return 11
  tar -xzf /scratch/source.tar.gz -C "$SRC" || return 12
  export OPAMROOT=/opt/opam-root
  eval "$(opam env --root=/opt/opam-root --switch=harness --set-switch)" || return 13
  export PATH=/opt/opam-root/harness/bin:$PATH
  rocq --version || return 14
  cd "$SRC/metarocq/bench/DiagnosticPlugin" || return 20
  make || return 21
  [ -f src/bet2428_diagnostic_plugin.cmxs ] && [ -f theories/Loader.vo ] || { echo "make left no cmxs or Loader.vo"; return 22; }
  tar -czf /scratch/diagnostic-plugin.tar.gz -C "$SRC/metarocq/bench" DiagnosticPlugin || return 30
  ( cd /scratch && sha256sum diagnostic-plugin.tar.gz ) > "$OUT/diagnostic-plugin.tar.gz.sha256" || return 31
  sha=$(cut -d' ' -f1 "$OUT/diagnostic-plugin.tar.gz.sha256")
  printf '{"format": 1, "commit": "%s", "host_image_digest": "%s", "tarball": "diagnostic-plugin.tar.gz", "sha256": "%s"}\n' \
    "$COMMIT" "$IMAGE_DIGEST" "$sha" > "$OUT/plugin.json" || return 32
  cat "$OUT/plugin.json"
  touch "$OUT/ok"
}

work() {
  finished=$(python3 /scratch/publication.py resolve "$DEST" plugin.json "$COMMIT"); rc=$?
  case $rc in
    0) echo "already built: $finished/plugin.json"; exit 0 ;;
    1) ;;
    *) echo "cannot read $DEST (rc $rc); refusing"; exit 3 ;;
  esac
  ( main ) 2>&1 | tee -a "$OUT/build.log"; rc=${PIPESTATUS[0]}
  echo "main exit $rc"
  put() { python3 /scratch/gcs.py put "$1" "$2"; }
  if [ "$rc" = 0 ] && [ -f "$OUT/ok" ]; then
    python3 /scratch/publication.py publish "$DEST" plugin.json "$COMMIT" \
      "diagnostic-plugin.tar.gz=/scratch/diagnostic-plugin.tar.gz" \
      "diagnostic-plugin.tar.gz.sha256=$OUT/diagnostic-plugin.tar.gz.sha256" \
      "build.log=$OUT/build.log" "plugin.json=$OUT/plugin.json" || exit 4
    exit 0
  fi
  put "$OUT/build.log" "$DEST/failed/$HOSTNAME/build.log"
  exit "$rc"
}

reports_begin
reports_run work
