# H1 build Job only, after safechecker-plugin has been built and installed.
# Use this tree's findlib packages, including the native .a archives, rather than an older
# installed plugin. The package names and template dependency are the plugin project's.
export OCAMLPATH := $(abspath ../../template-rocq):$(abspath ../../safechecker-plugin/src):$(OCAMLPATH)
OCAMLFIND ?= ocamlfind
CAPTURE_DIR ?= /scratch/out/schedule-probe
override CAPTURE_DIR := $(abspath $(CAPTURE_DIR))
ROWS = S1 S2 S3 S4 S5 S6-direct S6-nested S7-direct S7-nested
# The sources whose sha256 each capture records in source-sha256.txt.
CAPTURE_SOURCES = schedule_probe.ml Makefile ../../safechecker-plugin/src/pCUICTypeCheckerEta.ml \
  ../../safechecker-plugin/src/pCUICCallByNeedEta.ml ../../safechecker-plugin/src/bet2428_probe.ml
# The sha256 of every raw output of `capture` that exists, written to raw-sha256.txt: after the
# tiny SafeCheck alone when it fails, and after the S rows otherwise.
CAPTURE_RAW_SHA256 = sha256sum "$(CAPTURE_DIR)"/*.stdout "$(CAPTURE_DIR)"/*.stderr "$(CAPTURE_DIR)"/*.exit \
  "$(CAPTURE_DIR)/tiny.v" "$(CAPTURE_DIR)/commands.txt" "$(CAPTURE_DIR)/source-sha256.txt" \
  > "$(CAPTURE_DIR)/raw-sha256.txt"
# GC-only capture (bench/PROBE.md, "GC capture"): each mode of GC_RUNS (mode:cap) runs once to
# its end, at most GC_LIMIT s (exit 0), and once under its cap, in seconds after the launch:
# after the gc line expected about 31 s after the launch and before its attempt ends
# (timeout's exit 124).
GC_CAPTURE_DIR ?= /scratch/out/schedule-probe-gc
override GC_CAPTURE_DIR := $(abspath $(GC_CAPTURE_DIR))
GC_RUNS = gc-short:31.6 gc-oracle:36 gc-full:33
GC_LIMIT = 120

.PHONY: capture capture-gc

schedule_probe.exe: schedule_probe.ml ../../safechecker-plugin/src/metarocq_safechecker_plugin.cmxa
	$(OCAMLFIND) ocamlopt -thread -rectypes -linkpkg -package rocq-metarocq-safechecker.plugin,unix -o $@ $<

capture: schedule_probe.exe
	@test "$$BET2428_PROBE" = 1 && test "$$BET2428_PROBE_ALL" = 1
	@mkdir -p "$(CAPTURE_DIR)"
	@sha256sum $(CAPTURE_SOURCES) > "$(CAPTURE_DIR)/source-sha256.txt"
	@printf '%s\n' 'From MetaRocq.SafeCheckerPlugin Require Import Loader.' \
	  'Definition bet2428_schedule_tiny := (fun x : nat => x) 0.' \
	  'MetaRocq SafeCheck bet2428_schedule_tiny.' > "$(CAPTURE_DIR)/tiny.v"
	@cmd="env -u BET2428_PROBE_ALL rocq compile -native-compiler no tiny.v"; \
	  printf '%s\n' "$$cmd" > "$(CAPTURE_DIR)/commands.txt"; \
	  cd "$(CAPTURE_DIR)" && $$cmd > tiny.stdout 2> tiny.stderr; \
	  rc=$$?; echo $$rc > "$(CAPTURE_DIR)/tiny.exit"; \
	  test $$rc = 0 || { $(CAPTURE_RAW_SHA256); exit 1; }
	@failed=0; for row in $(ROWS); do for pb in Conv Cumul; do \
	  stem="$(CAPTURE_DIR)/$$row-$$pb"; \
	  cmd="./schedule_probe.exe $$row $$pb"; \
	  printf '%s\n' "$$cmd" >> "$(CAPTURE_DIR)/commands.txt"; \
	  $$cmd > "$$stem.stdout" 2> "$$stem.stderr"; \
	  rc=$$?; echo $$rc > "$$stem.exit"; test $$rc = 0 || failed=1; \
	  cmd="env -u BET2428_PROBE -u BET2428_PROBE_ALL ./schedule_probe.exe $$row $$pb"; \
	  printf '%s\n' "$$cmd" >> "$(CAPTURE_DIR)/commands.txt"; \
	  $$cmd > "$$stem.off.stdout" 2> "$$stem.off.stderr"; \
	  rc=$$?; echo $$rc > "$$stem.off.exit"; test $$rc = 0 || failed=1; \
	  cmp "$$stem.stdout" "$$stem.off.stdout" || failed=1; \
	  test ! -s "$$stem.off.stderr" || failed=1; \
	done; done; \
	$(CAPTURE_RAW_SHA256); hashes=$$?; \
	test $$failed = 0 && test $$hashes = 0

capture-gc: schedule_probe.exe
	@test "$$BET2428_PROBE" = 1 && test "$$BET2428_PROBE_ALL" = 1
	@mkdir -p "$(GC_CAPTURE_DIR)"
	@sha256sum $(CAPTURE_SOURCES) > "$(GC_CAPTURE_DIR)/source-sha256.txt"
	@: > "$(GC_CAPTURE_DIR)/commands.txt"; failed=0; \
	for spec in $(GC_RUNS); do mode=$${spec%%:*}; cap=$${spec#*:}; for pb in Conv Cumul; do \
	  for run in end cap; do \
	    if [ $$run = end ]; then limit=$(GC_LIMIT); want=0; else limit=$$cap; want=124; fi; \
	    stem="$(GC_CAPTURE_DIR)/$$mode-$$pb.$$run"; \
	    cmd="timeout --foreground --kill-after=5 $$limit ./schedule_probe.exe $$mode $$pb"; \
	    printf '%s\n' "$$cmd" >> "$(GC_CAPTURE_DIR)/commands.txt"; \
	    $$cmd > "$$stem.stdout" 2> "$$stem.stderr"; \
	    rc=$$?; echo $$rc > "$$stem.exit"; test $$rc = $$want || failed=1; \
	  done; done; done; \
	sha256sum "$(GC_CAPTURE_DIR)"/*.stdout "$(GC_CAPTURE_DIR)"/*.stderr "$(GC_CAPTURE_DIR)"/*.exit \
	  "$(GC_CAPTURE_DIR)/commands.txt" "$(GC_CAPTURE_DIR)/source-sha256.txt" \
	  > "$(GC_CAPTURE_DIR)/raw-sha256.txt"; hashes=$$?; \
	test $$failed = 0 && test $$hashes = 0
