#!/usr/bin/env bash
# SafeCheck's program file, byte for byte (dispatch://BET-2429, requirement
# r8): compiling safechecker_program_print.v writes program_print_head.txt
# with [MetaRocq SafeCheck Program] for
# MetaRocq.TestSuite.safechecker_program_print_lib.print_root, a program with
# no sealed module.  program_print_66799c56.txt (sha256
# 05856f2f908ef5898f4da07c697a959a91c9ced1b32cd8d03a68bd6a56f90121) is the file
# that BET-2430's patch of the SafeCheck plugin (theorem-labs/grading-tools,
# scripts/safecheck_join/patches/metarocq-66799c56-program-record.patch,
# sha256 d902f1a816a3fb2d11df34688a14debcd4388fb114f34945b6de1ca0b9ac0d54)
# wrote at commit 66799c56 for the same root, in Job bet2429-dev-h1-djmnn
# (gs://theorem-build-io/results/BET-2429/print-F/v1/program_print_66799c56.txt).
# Usage: check_program_print.sh   (run in test-suite/, after `make` compiled
# safechecker_program_print.v)
# Exit 0 when the two files are equal; 1 otherwise, with their diff.
set -u
head=program_print_head.txt
fixture=program_print_66799c56.txt
[ -f "$head" ] || { echo "MISMATCH: $head is missing (compile safechecker_program_print.v first)"; exit 1; }
if cmp -s "$fixture" "$head"; then
  echo "ok: $head is byte for byte $fixture"
else
  echo "MISMATCH: $head differs from $fixture:"
  diff "$fixture" "$head"
  exit 1
fi
