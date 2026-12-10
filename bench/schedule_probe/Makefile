# Install as bench/schedule_probe/Makefile in D; H1 build Job only, after plugin installation.
# Use this tree's findlib packages, including the native .a archives, rather than an older
# installed plugin. The package names and template dependency are the plugin project's.
export OCAMLPATH := $(abspath ../../template-rocq):$(abspath ../../safechecker-plugin/src):$(OCAMLPATH)
OCAMLFIND ?= ocamlfind

# Only these two fixture-side units may be compiled outside the production packs.
FIXTURE_NATIVE_DIR := fixture-export/native
FIXTURE_STEMS := eta_cbn_portfolio fixtureExport
FIXTURE_UNITS := $(addprefix $(FIXTURE_NATIVE_DIR)/,$(addsuffix .cmx,$(FIXTURE_STEMS)))
FIXTURE_OUTPUTS := fixture-export/export.ok fixture-export/source-sha256.txt \
  fixture-export/raw-sha256.txt fixture-export/native-sha256.txt \
  $(foreach unit,$(FIXTURE_STEMS),$(addprefix $(FIXTURE_NATIVE_DIR)/$(unit).,ml mli cmi cmx o))
FIXTURE_THEORY_SOURCES := ../../safechecker-plugin/theories/Extraction.v \
  ../../safechecker/theories/PCUICWfEnvImplEta.v \
  ../../pcuic/theories/PCUICCumulativitySpecEtaClosureInstances.v \
  ../../pcuic/theories/PCUICInversionEtaInstances.v \
  ../../pcuic/theories/PCUICFirstorderEtaInstances.v \
  ../../pcuic/theories/PCUICEtaPrimOpInstance.v
FIXTURE_THEORY_OBJECTS := $(FIXTURE_THEORY_SOURCES:.v=.vo)
# Native code must rebuild after either pack or a generated interface changes,
# including an implementation-only mutation with an unchanged .mli.
FIXTURE_PLUGIN_INPUTS := ../../template-rocq/META.rocq-metarocq-template-ocaml \
  ../../safechecker-plugin/src/META.rocq-metarocq-safechecker \
  $(addprefix ../../template-rocq/gen-src/metarocq_template_plugin.,cmi cmx cmxa a) \
  $(addprefix ../../safechecker-plugin/src/metarocq_safechecker_plugin.,cmi cmx cmxa a) \
  $(wildcard ../../template-rocq/gen-src/*.mli ../../safechecker-plugin/src/*.mli)
FIXTURE_INPUTS := FixtureExport.v export_fixtures.sh Makefile \
  ../../test-suite/eta_cbn_portfolio.v ../../test-suite/eta_cbn_portfolio.vo \
  $(FIXTURE_THEORY_SOURCES) $(FIXTURE_THEORY_OBJECTS) $(FIXTURE_PLUGIN_INPUTS)
CAPTURE_DIR ?= /scratch/out/schedule-probe
override CAPTURE_DIR := $(abspath $(CAPTURE_DIR))
ROWS = P2-R1 P2-R2 P2-R3 P2-R4a P2-R4b-direct P2-R4b-nested P2-R5 P2-R6 P2-R7-direct P2-R7-nested P2-R9
# These rows call the real oracle_conv_bounded directly, not the convert schedule.
BOUNDED_ENTRY_ROWS = P2-R5-bounded P2-R8 B01 B02 B03 B04 B05 B06 B07 B08 B09 B10 B11 B12 B13 B14
# Every command of these rows, including search/parity/mutant reruns, uses native_capture.py through
# capture-guarded; `capture` leaves them out, and its exit covers only its own rows, controls and raw hashes.
GUARDED_ROWS = P2-R5 P2-R5-bounded P2-R8 P2-R9 B09 B10
# The sources whose sha256 each capture records in source-sha256.txt.
CAPTURE_SOURCES = schedule_probe.ml FixtureExport.v export_fixtures.sh Makefile native_capture.py ../timeout_path.py ../probe_read.py ../publication.py \
  ../../test-suite/eta_cbn_portfolio.v \
  $(foreach unit,$(FIXTURE_STEMS),$(addprefix $(FIXTURE_NATIVE_DIR)/$(unit).,ml mli)) \
  ../../safechecker-plugin/probe_patch.py \
  ../../safechecker/theories/PCUICTypeCheckerEta.v \
  ../../safechecker/theories/SafeTemplateCheckerEtaConv.v \
  ../../safechecker-plugin/src/pCUICTypeCheckerEta.ml ../../safechecker-plugin/src/pCUICTypeCheckerEta.mli \
  ../../safechecker-plugin/src/pCUICCallByNeedEta.ml ../../safechecker-plugin/src/pCUICCallByNeedEta.mli \
  ../../safechecker-plugin/src/pCUICSafeConversionEta.ml ../../safechecker-plugin/src/pCUICSafeConversionEta.mli \
  ../../safechecker-plugin/src/pCUICSafeReduceEta.ml ../../safechecker-plugin/src/pCUICSafeReduceEta.mli \
  ../../safechecker-plugin/src/pCUICSafeReduceEtaBridge.ml ../../safechecker-plugin/src/pCUICSafeReduceEtaBridge.mli \
  ../../safechecker-plugin/src/safeTemplateCheckerEtaConv.ml ../../safechecker-plugin/src/safeTemplateCheckerEtaConv.mli \
  ../../safechecker-plugin/src/pCUICFuelEta.ml ../../safechecker-plugin/src/pCUICFuelEta.mli \
  ../../safechecker-plugin/src/bet2428_probe.ml ../../safechecker-plugin/src/bet2428_probe.mli
CAPTURE_ENV = env -u BET2428_CAPTURE_SHORT_STEPS BET2428_CAPTURE=1
PRODUCTION_ENV = env -u BET2428_PROBE_ALL -u BET2428_CAPTURE -u BET2428_CAPTURE_SHORT_STEPS BET2428_PROBE=1
# The sha256 of every raw output of `capture` that exists, written to raw-sha256.txt: after the
# tiny SafeCheck alone when it fails, and after all portfolio and control rows otherwise, with
# each native command's limits file, the argument (none exists before the rows), and the
# stack-cut list (empty before the rows).
CAPTURE_RAW_SHA256 = sha256sum "$(CAPTURE_DIR)"/*.stdout "$(CAPTURE_DIR)"/*.stderr "$(CAPTURE_DIR)"/*.exit $(1) \
  "$(CAPTURE_DIR)/stack-cuts.txt" "$(CAPTURE_DIR)/tiny.v" "$(CAPTURE_DIR)/commands.txt" \
  "$(CAPTURE_DIR)/source-sha256.txt" > "$(CAPTURE_DIR)/raw-sha256.txt"
# GC-only capture (bench/PROBE.md, format 6): each mode of GC_RUNS (mode:cap) runs once to
# its end, at most GC_LIMIT s (exit 0), and once under its cap, in seconds after the launch:
# after the gc line expected about 31 s after the launch and before its attempt ends
# (timeout's exit 124). Both oracle stages and the full fallback path are captured.
GC_CAPTURE_DIR ?= /scratch/out/schedule-probe-gc
override GC_CAPTURE_DIR := $(abspath $(GC_CAPTURE_DIR))
GC_RUNS = gc-short:31.6 gc-bounded-oracle:36 gc-full:33 gc-full-oracle:36
GC_LIMIT = 120

# Timeout path captures use only the installed plugin, never schedule_probe.exe.
TIMEOUT_CAPTURE_DIR ?= /scratch/out/schedule-probe-timeout
override TIMEOUT_CAPTURE_DIR := $(abspath $(TIMEOUT_CAPTURE_DIR))

# The stack of every ./schedule_probe.exe command of `capture` and `capture-gc`: the grade runner's, soft = hard =
# 16 GiB (BET-59's condition 2), native_capture.STACK_BYTES, to which probe_read.read_capture_limits holds each
# recorded limits file. make, the compile and link of schedule_probe.exe and tiny.v's rocq compile keep the stack
# they inherit (build.sh's harness_env: unlimited), as capture-timeout's rows do.
NATIVE_STACK_BYTES = 17179869184

# OCaml's line for an uncaught Stack_overflow, probe_read.STACK_OVERFLOW_LINE, which test_probe_read holds equal to
# this. A ./schedule_probe.exe command of `capture` or `capture-gc` that exits nonzero with it as a whole line of its
# stderr is a stack cut (option A under plan v70): no witness and no failure of the recipe, listed in stack-cuts.txt.
STACK_OVERFLOW_LINE = Fatal error: exception Stack overflow

# Each recipe keeps its command text and expected-exit policy at the call site.
# rc is the executed command's status; failed stays sticky across all rows.
# capture_command STEM DIR runs $cmd in DIR: tiny.v's rocq compile. capture_native STEM runs $cmd, a
# ./schedule_probe.exe command, under prlimit at NATIVE_STACK_BYTES soft and hard; the shell between them
# (native_stack) writes its effective soft and hard stack to STEM.limits.txt before it executes $cmd.
# commands.txt holds each command as it runs, capture_native's wrapper included.
# capture_native sets cut to 1 for a stack cut, whose stem it appends to $cuts (the folder's stack-cuts.txt, one
# stem per line), and to 0 otherwise; each call site skips its expected-exit policy for a cut only.
# capture_parity STEM ON_CUT OFF_CUT compares the stdout of STEM and its off twin only when neither is cut (a cut
# has no witness to compare), and requires the twin's empty stderr unless the twin is cut.
define CAPTURE_SHELL_HELPERS
native_stack='printf "stack_soft_bytes=%s\nstack_hard_bytes=%s\n" "$$(prlimit --pid $$$$ --stack --noheadings --raw --output SOFT)" "$$(prlimit --pid $$$$ --stack --noheadings --raw --output HARD)" > "$$1" && shift && exec "$$@"'; \
capture_command() { \
  printf '%s\n' "$$cmd" >> "$$commands"; \
  cd "$$2" && $$cmd > "$$1.stdout" 2> "$$1.stderr"; \
  rc=$$?; echo $$rc > "$$1.exit"; \
}; \
capture_native() { \
  printf "prlimit --stack=%s:%s bash -c '%s' native-stack %s %s\n" $(NATIVE_STACK_BYTES) $(NATIVE_STACK_BYTES) \
    "$$native_stack" "$$1.limits.txt" "$$cmd" >> "$$commands"; \
  prlimit --stack=$(NATIVE_STACK_BYTES):$(NATIVE_STACK_BYTES) bash -c "$$native_stack" native-stack "$$1.limits.txt" \
    $$cmd > "$$1.stdout" 2> "$$1.stderr"; \
  rc=$$?; echo $$rc > "$$1.exit"; cut=0; \
  if [ $$rc != 0 ] && LC_ALL=C grep -qaxF -e '$(STACK_OVERFLOW_LINE)' "$$1.stderr"; then \
    cut=1; printf '%s\n' "$${1##*/}" >> "$$cuts"; \
  fi; \
}; \
capture_parity() { \
  if [ "$$2$$3" = 00 ]; then cmp "$$1.stdout" "$$1.off.stdout" || failed=1; fi; \
  test "$$3" = 1 || test ! -s "$$1.off.stderr" || failed=1; \
}
endef

.PHONY: capture capture-guarded capture-gc capture-timeout fixture-export

# Debug information belongs only to the capture harness's controlled exception origin.
schedule_probe.exe: schedule_probe.ml Makefile ../../safechecker-plugin/src/metarocq_safechecker_plugin.cmxa fixture-export/export.ok $(FIXTURE_UNITS)
	$(OCAMLFIND) ocamlopt -g -thread -rectypes -linkpkg -package rocq-metarocq-template-ocaml.plugin,rocq-metarocq-safechecker.plugin,unix -I "$(FIXTURE_NATIVE_DIR)" -o $@ $(FIXTURE_UNITS) $<

fixture-export: $(FIXTURE_OUTPUTS)

# Grouped outputs prevent parallel extraction/compilation of the same fixture.
# The receipt is written only after all four native compile commands succeed.
$(FIXTURE_OUTPUTS) &: $(FIXTURE_INPUTS)
	OCAMLFIND="$(OCAMLFIND)" bash export_fixtures.sh $^

../../test-suite/eta_cbn_portfolio.vo: ../../test-suite/eta_cbn_portfolio.v $(FIXTURE_THEORY_OBJECTS)
	$(MAKE) -C ../../test-suite -f Makefile.rocq eta_cbn_portfolio.vo

capture: schedule_probe.exe
	@test "$$BET2428_PROBE" = 1 && test "$$BET2428_PROBE_ALL" = 1
	@mkdir -p "$(CAPTURE_DIR)"
	@sha256sum $(CAPTURE_SOURCES) > "$(CAPTURE_DIR)/source-sha256.txt"
	@printf '%s\n' 'From MetaRocq.SafeCheckerPlugin Require Import Loader.' \
	  'Definition bet2428_schedule_tiny := (fun x : nat => x) 0.' \
	  'MetaRocq SafeCheck bet2428_schedule_tiny.' > "$(CAPTURE_DIR)/tiny.v"
	@commands="$(CAPTURE_DIR)/commands.txt"; : > "$$commands"; : > "$(CAPTURE_DIR)/stack-cuts.txt"; \
	  $(CAPTURE_SHELL_HELPERS); \
	  cmd="$(PRODUCTION_ENV) rocq compile -native-compiler no tiny.v"; \
	  capture_command "$(CAPTURE_DIR)/tiny" "$(CAPTURE_DIR)"; \
	  test $$rc = 0 || { $(call CAPTURE_RAW_SHA256); exit 1; }
	@commands="$(CAPTURE_DIR)/commands.txt"; cuts="$(CAPTURE_DIR)/stack-cuts.txt"; $(CAPTURE_SHELL_HELPERS); \
	failed=0; for row in $(filter-out $(GUARDED_ROWS),$(ROWS) $(BOUNDED_ENTRY_ROWS)); do for pb in Conv Cumul; do \
	  stem="$(CAPTURE_DIR)/$$row-$$pb"; \
	  cmd="$(CAPTURE_ENV) BET2428_CAPTURE_SHORT_STEPS=1000000 ./schedule_probe.exe $$row $$pb"; \
	  capture_native "$$stem"; on_cut=$$cut; test $$cut = 1 || test $$rc = 0 || failed=1; \
	  cmd="$(CAPTURE_ENV) BET2428_CAPTURE_SHORT_STEPS=1000000 env -u BET2428_PROBE -u BET2428_PROBE_ALL ./schedule_probe.exe $$row $$pb"; \
	  capture_native "$$stem.off"; test $$cut = 1 || test $$rc = 0 || failed=1; \
	  capture_parity "$$stem" $$on_cut $$cut; \
	done; done; \
	for mode in capture without-capture; do \
	  for setting in unset empty zero positive negative minus-zero fractional nan infinite malformed overflow; do \
	    case $$setting in \
	      unset) control=""; want=0;; empty) control="BET2428_CAPTURE_SHORT_STEPS="; want=1;; \
	      zero) control="BET2428_CAPTURE_SHORT_STEPS=0"; want=0;; \
	      positive) control="BET2428_CAPTURE_SHORT_STEPS=1000000"; want=0;; \
	      negative) control="BET2428_CAPTURE_SHORT_STEPS=-1"; want=1;; \
	      minus-zero) control="BET2428_CAPTURE_SHORT_STEPS=-0"; want=1;; \
	      fractional) control="BET2428_CAPTURE_SHORT_STEPS=2.5"; want=1;; \
	      nan) control="BET2428_CAPTURE_SHORT_STEPS=nan"; want=1;; \
	      infinite) control="BET2428_CAPTURE_SHORT_STEPS=infinity"; want=1;; \
	      malformed) control="BET2428_CAPTURE_SHORT_STEPS=oops"; want=1;; \
	      overflow) control="BET2428_CAPTURE_SHORT_STEPS=999999999999999999999999999999999999"; want=1;; \
	    esac; \
	    if [ $$mode = capture ]; then base="$(CAPTURE_ENV)"; \
	    else base="env -u BET2428_CAPTURE -u BET2428_CAPTURE_SHORT_STEPS"; \
	      if [ $$setting != unset ]; then want=1; fi; \
	    fi; \
	    for pb in Conv Cumul; do for observation in on off; do \
	      stem="$(CAPTURE_DIR)/short-steps-$$mode-$$setting-$$pb"; probe_env=""; \
	      if [ $$observation = off ]; then \
	        stem="$$stem.off"; probe_env="env -u BET2428_PROBE -u BET2428_PROBE_ALL"; \
	      fi; \
	      cmd="$$base $$control $$probe_env ./schedule_probe.exe P2-R1 $$pb"; \
	      capture_native "$$stem"; \
	      if [ $$cut = 1 ]; then :; \
	      elif [ $$want = 0 ]; then test $$rc = 0 || failed=1; \
	      else test $$rc != 0 && test ! -s "$$stem.stdout" || failed=1; fi; \
	    done; done; \
	  done; \
	done; \
	for pb in Conv Cumul; do \
	  stem="$(CAPTURE_DIR)/identity-$$pb"; \
	  cmd="$(CAPTURE_ENV) env -u BET2428_PROBE_ALL ./schedule_probe.exe identity $$pb"; \
	  capture_native "$$stem"; test $$cut = 1 || test $$rc = 0 || failed=1; \
	done; \
	for row in sampling-ok sampling-fail; do for pb in Conv Cumul; do \
	  controls=""; if [ $$row = sampling-fail ]; then controls="BET2428_CAPTURE_SHORT_STEPS=0"; fi; \
	  stem="$(CAPTURE_DIR)/$$row-$$pb"; \
	  cmd="$(CAPTURE_ENV) $$controls ./schedule_probe.exe $$row $$pb"; \
	  capture_native "$$stem"; test $$cut = 1 || test $$rc = 0 || failed=1; \
	done; done; \
	$(call CAPTURE_RAW_SHA256,"$(CAPTURE_DIR)"/*.limits.txt); hashes=$$?; \
	test $$failed = 0 && test $$hashes = 0

# The single entry for the guarded rows and their parity/mutant reruns, each into a fresh immutable
# capture/upload directory. build.sh's p2_native_rows runs it only after core publication, and
# native_capture.checkpoint records that published attempt before P2-R5 can start.
capture-guarded: schedule_probe.exe
	@PYTHONPATH="$(abspath ..)" python3 -c \
	  'import os; from pathlib import Path; from schedule_probe.native_capture import capture_guarded; raise SystemExit(capture_guarded(Path("$(abspath ../..)"), Path("$(CAPTURE_DIR)"), os.environ))'

capture-gc: schedule_probe.exe
	@test "$$BET2428_PROBE" = 1 && test "$$BET2428_PROBE_ALL" = 1
	@mkdir -p "$(GC_CAPTURE_DIR)"
	@sha256sum $(CAPTURE_SOURCES) > "$(GC_CAPTURE_DIR)/source-sha256.txt"
	@commands="$(GC_CAPTURE_DIR)/commands.txt"; : > "$$commands"; \
	cuts="$(GC_CAPTURE_DIR)/stack-cuts.txt"; : > "$$cuts"; \
	$(CAPTURE_SHELL_HELPERS); failed=0; \
	for spec in $(GC_RUNS); do mode=$${spec%%:*}; cap=$${spec#*:}; for pb in Conv Cumul; do \
	  for run in end cap; do \
	    if [ $$run = end ]; then limit=$(GC_LIMIT); want=0; else limit=$$cap; want=124; fi; \
	    stem="$(GC_CAPTURE_DIR)/$$mode-$$pb.$$run"; \
	    cmd="$(CAPTURE_ENV) BET2428_CAPTURE_SHORT_STEPS=1000000 timeout --foreground --kill-after=5 $$limit ./schedule_probe.exe $$mode $$pb"; \
	    capture_native "$$stem"; test $$cut = 1 || test $$rc = $$want || failed=1; \
	  done; done; done; \
	sha256sum "$(GC_CAPTURE_DIR)"/*.stdout "$(GC_CAPTURE_DIR)"/*.stderr "$(GC_CAPTURE_DIR)"/*.exit "$(GC_CAPTURE_DIR)"/*.limits.txt \
	  "$(GC_CAPTURE_DIR)/stack-cuts.txt" "$(GC_CAPTURE_DIR)/commands.txt" "$(GC_CAPTURE_DIR)/source-sha256.txt" \
	  > "$(GC_CAPTURE_DIR)/raw-sha256.txt"; hashes=$$?; \
	test $$failed = 0 && test $$hashes = 0

# H1 only, after immutable core publication. Missing clocks leave explicit unrun rows.
# The runner uploads each row before considering the next; core completion is independent.
capture-timeout:
	@test "$$BET2428_PROBE" = 1 && test "$$BET2428_PROBE_ALL" = 1
	@PYTHONPATH="$(abspath ..)" python3 -c 'import os; from pathlib import Path; from timeout_path import capture_timeout; raise SystemExit(capture_timeout(Path("$(abspath ../..)"), Path("$(TIMEOUT_CAPTURE_DIR)"), os.environ))'
