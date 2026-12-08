# H1 build Job only, after safechecker-plugin has been built and installed.
# Use this tree's findlib packages, including the native .a archives, rather than an older
# installed plugin. The package names and template dependency are the plugin project's.
export OCAMLPATH := $(abspath ../../template-rocq):$(abspath ../../safechecker-plugin/src):$(OCAMLPATH)
OCAMLFIND ?= ocamlfind
CAPTURE_DIR ?= /scratch/out/schedule-probe
override CAPTURE_DIR := $(abspath $(CAPTURE_DIR))
ROWS = S1 S2 S3 S4 S5 S6-direct S6-nested S7-direct S7-nested
# The sources whose sha256 each capture records in source-sha256.txt.
CAPTURE_SOURCES = schedule_probe.ml Makefile ../../safechecker-plugin/probe_patch.py \
  ../../safechecker/theories/PCUICTypeCheckerEta.v \
  ../../safechecker-plugin/src/pCUICTypeCheckerEta.ml ../../safechecker-plugin/src/pCUICCallByNeedEta.ml \
  ../../safechecker-plugin/src/pCUICSafeConversionEta.ml ../../safechecker-plugin/src/pCUICSafeConversionEta.mli \
  ../../safechecker-plugin/src/pCUICSafeReduceEta.ml ../../safechecker-plugin/src/pCUICSafeReduceEta.mli \
  ../../safechecker-plugin/src/pCUICFuelEta.ml ../../safechecker-plugin/src/bet2428_probe.ml \
  ../../safechecker-plugin/src/bet2428_probe.mli
CAPTURE_ENV = env -u BET2428_ORACLE_CUT -u BET2428_CAPTURE_SHORT_STEPS \
  -u BET2428_CAPTURE_SHADOW_THRESHOLD -u BET2428_CAPTURE_SHADOW_CUT BET2428_CAPTURE=1
PRODUCTION_ENV = env -u BET2428_PROBE_ALL -u BET2428_CAPTURE -u BET2428_ORACLE_CUT \
  -u BET2428_CAPTURE_SHORT_STEPS -u BET2428_CAPTURE_SHADOW_THRESHOLD \
  -u BET2428_CAPTURE_SHADOW_CUT BET2428_PROBE=1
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
GC_RUNS = gc-short:31.6 gc-oracle:36 gc-full:33 gc-shadow:36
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
	@cmd="$(PRODUCTION_ENV) rocq compile -native-compiler no tiny.v"; \
	  printf '%s\n' "$$cmd" > "$(CAPTURE_DIR)/commands.txt"; \
	  cd "$(CAPTURE_DIR)" && $$cmd > tiny.stdout 2> tiny.stderr; \
	  rc=$$?; echo $$rc > "$(CAPTURE_DIR)/tiny.exit"; \
	  test $$rc = 0 || { $(CAPTURE_RAW_SHA256); exit 1; }
	@failed=0; for row in $(ROWS); do for pb in Conv Cumul; do \
	  stem="$(CAPTURE_DIR)/$$row-$$pb"; \
	  cmd="$(CAPTURE_ENV) BET2428_CAPTURE_SHORT_STEPS=1000000 ./schedule_probe.exe $$row $$pb"; \
	  printf '%s\n' "$$cmd" >> "$(CAPTURE_DIR)/commands.txt"; \
	  $$cmd > "$$stem.stdout" 2> "$$stem.stderr"; \
	  rc=$$?; echo $$rc > "$$stem.exit"; test $$rc = 0 || failed=1; \
	  cmd="$(CAPTURE_ENV) BET2428_CAPTURE_SHORT_STEPS=1000000 env -u BET2428_PROBE -u BET2428_PROBE_ALL ./schedule_probe.exe $$row $$pb"; \
	  printf '%s\n' "$$cmd" >> "$(CAPTURE_DIR)/commands.txt"; \
	  $$cmd > "$$stem.off.stdout" 2> "$$stem.off.stderr"; \
	  rc=$$?; echo $$rc > "$$stem.off.exit"; test $$rc = 0 || failed=1; \
	  cmp "$$stem.stdout" "$$stem.off.stdout" || failed=1; \
	  test ! -s "$$stem.off.stderr" || failed=1; \
	done; done; \
	for row in F1 F2 F3 F4 F5; do for pb in Conv Cumul; do \
	  controls="BET2428_CAPTURE_SHADOW_THRESHOLD=0"; \
	  if [ $$row = F3 ]; then controls="$$controls BET2428_CAPTURE_SHADOW_CUT=0"; fi; \
	  if [ $$row = F4 ]; then controls="$$controls BET2428_CAPTURE_SHORT_STEPS=0 BET2428_ORACLE_CUT=0"; fi; \
	  stem="$(CAPTURE_DIR)/$$row-$$pb"; \
	  cmd="$(CAPTURE_ENV) $$controls ./schedule_probe.exe $$row $$pb"; \
	  printf '%s\n' "$$cmd" >> "$(CAPTURE_DIR)/commands.txt"; \
	  $$cmd > "$$stem.stdout" 2> "$$stem.stderr"; \
	  rc=$$?; echo $$rc > "$$stem.exit"; test $$rc = 0 || failed=1; \
	  if [ $$row != F5 ]; then \
	    cmd="$(CAPTURE_ENV) $$controls env -u BET2428_PROBE -u BET2428_PROBE_ALL ./schedule_probe.exe $$row $$pb"; \
	    printf '%s\n' "$$cmd" >> "$(CAPTURE_DIR)/commands.txt"; \
	    $$cmd > "$$stem.off.stdout" 2> "$$stem.off.stderr"; \
	    rc=$$?; echo $$rc > "$$stem.off.exit"; test $$rc = 0 || failed=1; \
	    cmp "$$stem.stdout" "$$stem.off.stdout" || failed=1; \
	    test ! -s "$$stem.off.stderr" || failed=1; \
	  fi; \
	done; done; \
	for setting in unset empty zero positive negative nan infinite malformed; do for pb in Conv Cumul; do \
	  case $$setting in \
	    unset) control=""; want=0;; empty) control="BET2428_ORACLE_CUT="; want=1;; \
	    zero) control="BET2428_ORACLE_CUT=0"; want=0;; positive) control="BET2428_ORACLE_CUT=2.5"; want=0;; \
	    negative) control="BET2428_ORACLE_CUT=-1"; want=1;; nan) control="BET2428_ORACLE_CUT=nan"; want=1;; \
	    infinite) control="BET2428_ORACLE_CUT=infinity"; want=1;; \
	    malformed) control="BET2428_ORACLE_CUT=oops"; want=1;; \
	  esac; \
	  stem="$(CAPTURE_DIR)/F7-$$setting-$$pb"; \
	  cmd="$(CAPTURE_ENV) $$control ./schedule_probe.exe F7 $$pb"; \
	  printf '%s\n' "$$cmd" >> "$(CAPTURE_DIR)/commands.txt"; \
	  $$cmd > "$$stem.stdout" 2> "$$stem.stderr"; \
	  rc=$$?; echo $$rc > "$$stem.exit"; \
	  if [ $$want = 0 ]; then test $$rc = 0 || failed=1; \
	  else test $$rc != 0 && test ! -s "$$stem.stdout" || failed=1; fi; \
	done; done; \
	for pb in Conv Cumul; do \
	  stem="$(CAPTURE_DIR)/identity-$$pb"; \
	  cmd="$(CAPTURE_ENV) BET2428_CAPTURE_SHADOW_THRESHOLD=0 env -u BET2428_PROBE_ALL ./schedule_probe.exe identity $$pb"; \
	  printf '%s\n' "$$cmd" >> "$(CAPTURE_DIR)/commands.txt"; \
	  $$cmd > "$$stem.stdout" 2> "$$stem.stderr"; \
	  rc=$$?; echo $$rc > "$$stem.exit"; test $$rc = 0 || failed=1; \
	done; \
	for setting in small precise; do for pb in Conv Cumul; do \
	  case $$setting in small) value=0.0000001;; precise) value=2.1234567890123457;; esac; \
	  for mode in verdict shadow plain; do \
	    stem="$(CAPTURE_DIR)/precision-$$setting-$$mode-$$pb"; \
	    case $$mode in \
	      verdict) cmd="$(CAPTURE_ENV) BET2428_CAPTURE_SHORT_STEPS=0 BET2428_ORACLE_CUT=$$value BET2428_CAPTURE_SHADOW_THRESHOLD=$$value BET2428_CAPTURE_SHADOW_CUT=$$value ./schedule_probe.exe F7 $$pb";; \
	      shadow) cmd="$(CAPTURE_ENV) BET2428_ORACLE_CUT=$$value BET2428_CAPTURE_SHADOW_THRESHOLD=0 BET2428_CAPTURE_SHADOW_CUT=$$value ./schedule_probe.exe F7 $$pb";; \
	      plain) cmd="$(PRODUCTION_ENV) BET2428_PROBE_ALL=1 BET2428_ORACLE_CUT=$$value ./schedule_probe.exe F7 $$pb";; \
	    esac; \
	    printf '%s\n' "$$cmd" >> "$(CAPTURE_DIR)/commands.txt"; \
	    $$cmd > "$$stem.stdout" 2> "$$stem.stderr"; \
	    rc=$$?; echo $$rc > "$$stem.exit"; test $$rc = 0 || failed=1; \
	  done; \
	done; done; \
	for pb in Conv Cumul; do \
	  stem="$(CAPTURE_DIR)/precision-zero-plain-$$pb"; \
	  cmd="$(PRODUCTION_ENV) BET2428_ORACLE_CUT=0 ./schedule_probe.exe F7 $$pb"; \
	  printf '%s\n' "$$cmd" >> "$(CAPTURE_DIR)/commands.txt"; \
	  $$cmd > "$$stem.stdout" 2> "$$stem.stderr"; \
	  rc=$$?; echo $$rc > "$$stem.exit"; test $$rc != 0 && test ! -s "$$stem.stdout" || failed=1; \
	done; \
	for row in sampling-ok sampling-fail; do for pb in Conv Cumul; do \
	  controls=""; if [ $$row = sampling-fail ]; then controls="BET2428_CAPTURE_SHORT_STEPS=0"; fi; \
	  stem="$(CAPTURE_DIR)/$$row-$$pb"; \
	  cmd="$(CAPTURE_ENV) $$controls ./schedule_probe.exe $$row $$pb"; \
	  printf '%s\n' "$$cmd" >> "$(CAPTURE_DIR)/commands.txt"; \
	  $$cmd > "$$stem.stdout" 2> "$$stem.stderr"; \
	  rc=$$?; echo $$rc > "$$stem.exit"; test $$rc = 0 || failed=1; \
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
	    controls="BET2428_CAPTURE_SHORT_STEPS=1000000"; \
	    if [ $$mode = gc-shadow ]; then controls="BET2428_CAPTURE_SHADOW_THRESHOLD=0"; fi; \
	    cmd="$(CAPTURE_ENV) $$controls timeout --foreground --kill-after=5 $$limit ./schedule_probe.exe $$mode $$pb"; \
	    printf '%s\n' "$$cmd" >> "$(GC_CAPTURE_DIR)/commands.txt"; \
	    $$cmd > "$$stem.stdout" 2> "$$stem.stderr"; \
	    rc=$$?; echo $$rc > "$$stem.exit"; test $$rc = $$want || failed=1; \
	  done; done; done; \
	sha256sum "$(GC_CAPTURE_DIR)"/*.stdout "$(GC_CAPTURE_DIR)"/*.stderr "$(GC_CAPTURE_DIR)"/*.exit \
	  "$(GC_CAPTURE_DIR)/commands.txt" "$(GC_CAPTURE_DIR)/source-sha256.txt" \
	  > "$(GC_CAPTURE_DIR)/raw-sha256.txt"; hashes=$$?; \
	test $$failed = 0 && test $$hashes = 0
