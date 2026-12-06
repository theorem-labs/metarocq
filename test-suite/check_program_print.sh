#!/usr/bin/env bash
# SafeCheck's program file, byte for byte (dispatch://BET-2429, requirement
# r8), for two programs:
# - compiling safechecker_program_print.v writes program_print_head.txt with
#   [MetaRocq SafeCheck Program] for
#   MetaRocq.TestSuite.safechecker_program_print_lib.print_root, a program
#   with no sealed module.  program_print_66799c56.txt (sha256
#   05856f2f908ef5898f4da07c697a959a91c9ced1b32cd8d03a68bd6a56f90121) is the
#   file that BET-2430's patch of the SafeCheck plugin (theorem-labs/grading-tools,
#   scripts/safecheck_join/patches/metarocq-66799c56-program-record.patch,
#   sha256 d902f1a816a3fb2d11df34688a14debcd4388fb114f34945b6de1ca0b9ac0d54)
#   wrote at commit 66799c56 for the same root, in Job bet2429-dev-h1-djmnn
#   (gs://theorem-build-io/results/BET-2429/print-F/v1/program_print_66799c56.txt).
# - compiling safechecker_program_print_sealed.v writes
#   program_print_sealed_head.txt for its Row17ProgramPrint.client, a
#   program with a sealed module whose renamed copies are one with a body and
#   one without.  program_print_sealed.txt (sha256
#   67ac093ab696053d6b24e12f1ed012cba9b02a4d4e46bcc4e8171553bc4c01da) is the
#   file that SafeCheck at the head of dispatch://BET-2429 that adds it wrote
#   for that root, in Job bet2429-dev-h1-ck4bg, and that was read by hand,
#   line by line, against the program: each copy is listed once, under its
#   original's name and with its original's body flag, and no check
#   declaration and no name with an [@] is listed.
# Usage: check_program_print.sh   (run in test-suite/, after `make` compiled
# safechecker_program_print.v and safechecker_program_print_sealed.v)
# Exit 0 when each written file equals its fixture; 1 otherwise, with their
# diff.
set -u
status=0
compare() {
  local head=$1 fixture=$2 source=$3
  if [ ! -f "$head" ]; then
    echo "MISMATCH: $head is missing (compile $source first)"
    status=1
  elif cmp -s "$fixture" "$head"; then
    echo "ok: $head is byte for byte $fixture"
  else
    echo "MISMATCH: $head differs from $fixture:"
    diff "$fixture" "$head"
    status=1
  fi
}
compare program_print_head.txt program_print_66799c56.txt safechecker_program_print.v
compare program_print_sealed_head.txt program_print_sealed.txt safechecker_program_print_sealed.v
exit $status
