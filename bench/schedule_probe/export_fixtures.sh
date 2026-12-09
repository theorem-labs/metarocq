#!/usr/bin/env bash
# H1 build/workbench only, after the local plugin build:
#   make -C bench/schedule_probe fixture-export
# Make passes the complete prerequisite list for the retained input hashes.

if [[ ${HOST-} != H1 || -z ${IMAGE_DIGEST-} || ( -z ${DEST-} && -z ${WB_OUT-} ) ]]; then
  echo "Fixture export requires the authorized H1 build/workbench environment" >&2
  exit 2
fi
if [[ $# == 0 || ! -f FixtureExport.v || ! -f export_fixtures.sh ]]; then
  echo "Run make fixture-export from bench/schedule_probe, with its input inventory" >&2
  exit 2
fi
probe_dir=$(pwd -P) || exit $?
case "$probe_dir" in
  /scratch/*/bench/schedule_probe) ;;
  *) echo "Fixture export outputs must stay in the H1 /scratch checkout" >&2; exit 2 ;;
esac
root=$(realpath ../..) || exit $?
export_dir="$probe_dir/fixture-export"
raw="$export_dir/raw"
native="$export_dir/native"
mkdir -p "$export_dir/runs" || exit $?
run_dir=$(mktemp -d "$export_dir/runs/run.XXXXXX") || exit $?

# Keep tool scratch, user configuration and caches off the container's real home.
export LC_ALL=C
export HOME="$export_dir/home" TMPDIR="$export_dir/tmp" XDG_CACHE_HOME="$export_dir/cache"
export DUNE_CACHE=disabled
export OCAMLPATH="$root/template-rocq:$root/safechecker-plugin/src:${OCAMLPATH-}"
ocamlfind=${OCAMLFIND:-ocamlfind}
mkdir -p "$HOME" "$TMPDIR" "$XDG_CACHE_HOME" || exit $?
shopt -s nullglob

run() {
  local label=$1
  shift
  printf '%q ' "$@" >> "$run_dir/commands.txt"
  printf '\n' >> "$run_dir/commands.txt"
  "$@" > "$run_dir/$label.stdout" 2> "$run_dir/$label.stderr"
  local rc=$?
  printf '%s\n' "$rc" > "$run_dir/$label.exit"
  cat "$run_dir/$label.stdout"
  cat "$run_dir/$label.stderr" >&2
  if [[ $rc != 0 ]]; then
    printf 'Fixture export failed at %s (exit %s); retained %s\n' "$label" "$rc" "$run_dir" >&2
  fi
  return "$rc"
}

finish() {
  local rc=$?
  trap - EXIT
  local raw_files=("$raw"/*.ml "$raw"/*.mli)
  local native_files=("$native"/*.ml "$native"/*.mli "$native"/*.cmi "$native"/*.cmx "$native"/*.o)
  if (( ${#raw_files[@]} )); then
    sha256sum "${raw_files[@]}" > "$run_dir/raw-sha256.txt" || rc=1
  fi
  if (( ${#native_files[@]} )); then
    sha256sum "${native_files[@]}" > "$run_dir/native-sha256.txt" || rc=1
  fi
  if [[ $rc == 0 ]]; then
    cp "$run_dir/source-sha256.stdout" "$export_dir/source-sha256.txt" || rc=1
    cp "$run_dir/raw-sha256.txt" "$export_dir/raw-sha256.txt" || rc=1
    cp "$run_dir/native-sha256.txt" "$export_dir/native-sha256.txt" || rc=1
  fi
  printf '%s\n' "$rc" > "$run_dir/export.exit"
  if [[ $rc == 0 ]]; then
    printf 'run=%s\n' "$run_dir" > "$export_dir/export.ok" || exit $?
    printf 'Fixture export retained in %s (interfaces in %s)\n' "$run_dir" "$native"
  fi
  exit "$rc"
}
trap finish EXIT

# A failed rebuild must not leave an old successful unit available to Make.
# Retain previous outputs rather than deleting evidence or accepting stale files.
for output in raw native export.ok; do
  if [[ -e "$export_dir/$output" ]]; then
    mv "$export_dir/$output" "$run_dir/previous-$output" || exit $?
  fi
done
mkdir -p "$raw" "$native" || exit $?
printf 'HOST=%s\nIMAGE_DIGEST=%s\ncheckout=%s\nOCAMLPATH=%s\n' \
  "$HOST" "$IMAGE_DIGEST" "$root" "$OCAMLPATH" > "$run_dir/environment.txt"
run source-sha256 sha256sum "$@" || exit $?
# Put .vo/.glob/.aux and any compiler side products under fixture-export too.
cp FixtureExport.v "$run_dir/FixtureExport.v" || exit $?
run rocq rocq compile -q -native-compiler no \
  -R "$root/utils/theories" MetaRocq.Utils \
  -R "$root/common/theories" MetaRocq.Common \
  -R "$root/template-rocq/theories" MetaRocq.Template \
  -R "$root/pcuic/theories" MetaRocq.PCUIC \
  -R "$root/template-pcuic/theories" MetaRocq.TemplatePCUIC \
  -R "$root/safechecker/theories" MetaRocq.SafeChecker \
  -R "$root/safechecker-plugin/theories" MetaRocq.SafeCheckerPlugin \
  -R "$root/test-suite" MetaRocq.TestSuite \
  -I "$root/template-rocq" -I "$root/safechecker-plugin/src" \
  "$run_dir/FixtureExport.v" || exit $?

# Match clean_extraction.sh: lowercase only the first filename character.
# Do not stage any other Separate Extraction output, even if it would fix a link.
for unit in Eta_cbn_portfolio FixtureExport; do
  normalized=${unit,}
  for extension in ml mli; do
    source="$raw/$unit.$extension"
    if [[ ! -f "$source" ]]; then
      source="$raw/$normalized.$extension"
    fi
    if [[ ! -f "$source" ]]; then
      echo "Missing generated fixture unit: $unit.$extension (see $run_dir/rocq.stderr)" >&2
      exit 1
    fi
    cp "$source" "$native/$normalized.$extension" || exit $?
  done
done

# raw/ is deliberately absent from every include path. The two existing packs
# supply all shared dependencies; a missing symbol is an error, not a fallback.
printf 'cd %q\n' "$native" >> "$run_dir/commands.txt"
cd "$native" || exit $?
flags=(-thread -rectypes -package rocq-metarocq-template-ocaml.plugin,rocq-metarocq-safechecker.plugin,unix
  -open Metarocq_template_plugin -open Metarocq_safechecker_plugin -I "$native")
for unit in eta_cbn_portfolio fixtureExport; do
  run "$unit-mli" "$ocamlfind" ocamlc "${flags[@]}" -c "$unit.mli" || exit $?
  run "$unit-ml" "$ocamlfind" ocamlopt "${flags[@]}" -c "$unit.ml" || exit $?
done
