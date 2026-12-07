# H1 build Job only (bench/build/build.sh), after safechecker-plugin has been built and installed:
#   BET2428_PROBE=1 make -C bench/preforce_probe capture
# The native rows and the SafeCheck controls of the pre-force census (bench/PROBE.md, "Native
# census rows"). This tree's findlib packages, as in bench/schedule_probe: the native .a archives
# of this build, not an older installed plugin.
export OCAMLPATH := $(abspath ../../template-rocq):$(abspath ../../safechecker-plugin/src):$(OCAMLPATH)
OCAMLFIND ?= ocamlfind
CAPTURE_DIR ?= /scratch/out/preforce-probe
override CAPTURE_DIR := $(abspath $(CAPTURE_DIR))
# One process of preforce_probe.exe each (PROBE.md, "Native census rows").
ROWS = P1 P2 P3 P4 P5 P6 P7 P8 P9 P10 P11 P12-fault P12-critical P12-overflow P12-pending \
  PROTO-scopes PROTO-gc
# One rocq compile each, with the probe on and then off.
CONTROLS = control_positive control_blind
PLUGIN_SRC = ../../safechecker-plugin/src
# The sources whose sha256 the capture records in source-sha256.txt, before any run.
CAPTURE_SOURCES = Makefile preforce_probe.ml preforce_support.mli preforce_support.ml \
  $(addsuffix .v,$(CONTROLS)) ../../safechecker-plugin/probe_patch.py \
  $(PLUGIN_SRC)/pCUICCallByNeedEta.ml $(PLUGIN_SRC)/pCUICCallByNeedEta.mli \
  $(PLUGIN_SRC)/bet2428_probe.ml $(PLUGIN_SRC)/bet2428_probe.mli
# The sha256 of every raw output of `capture`, written to raw-sha256.txt after the last run.
CAPTURE_RAW_SHA256 = sha256sum "$(CAPTURE_DIR)"/*.stdout "$(CAPTURE_DIR)"/*.stderr "$(CAPTURE_DIR)"/*.exit \
  "$(CAPTURE_DIR)"/*.v "$(CAPTURE_DIR)/commands.txt" "$(CAPTURE_DIR)/source-sha256.txt" \
  > "$(CAPTURE_DIR)/raw-sha256.txt"

.PHONY: capture

preforce_probe.exe: preforce_support.mli preforce_support.ml preforce_probe.ml \
    $(PLUGIN_SRC)/metarocq_safechecker_plugin.cmxa
	$(OCAMLFIND) ocamlopt -thread -rectypes -linkpkg -package rocq-metarocq-safechecker.plugin,unix \
	  -o $@ preforce_support.mli preforce_support.ml preforce_probe.ml

# Each row runs with the probe on, then off: the same exit 0 and stdout, and no stderr off. The
# P12-pending row must hold a snapshot taken during the observer's update. Each control runs
# with the probe on, then off: the same exit 0 and stdout, and the same stderr once the probe
# lines are removed; the positive control's declaration must count a free_same_id visit, or the
# control is to be replaced (PROBE.md). Every file is kept; the target fails (make's exit 2) when
# any of these does not hold or a hash cannot be written.
capture: preforce_probe.exe
	@test "$$BET2428_PROBE" = 1 || { echo "capture: BET2428_PROBE must be 1"; exit 1; }
	@mkdir -p "$(CAPTURE_DIR)"
	@sha256sum $(CAPTURE_SOURCES) > "$(CAPTURE_DIR)/source-sha256.txt"
	@: > "$(CAPTURE_DIR)/commands.txt"; failed=0; \
	for row in $(ROWS); do \
	  stem="$(CAPTURE_DIR)/$$row"; \
	  cmd="./preforce_probe.exe $$row"; \
	  printf '%s\n' "$$cmd" >> "$(CAPTURE_DIR)/commands.txt"; \
	  $$cmd > "$$stem.stdout" 2> "$$stem.stderr"; \
	  rc=$$?; echo $$rc > "$$stem.exit"; \
	  test $$rc = 0 || { echo "$$row: exit $$rc"; failed=1; }; \
	  grep -q '^BET2428-PROBE {"ev":"probe",' "$$stem.stderr" || { echo "$$row: no probe header"; failed=1; }; \
	  cmd="env -u BET2428_PROBE ./preforce_probe.exe $$row"; \
	  printf '%s\n' "$$cmd" >> "$(CAPTURE_DIR)/commands.txt"; \
	  $$cmd > "$$stem.off.stdout" 2> "$$stem.off.stderr"; \
	  rc=$$?; echo $$rc > "$$stem.off.exit"; \
	  test $$rc = 0 || { echo "$$row, probe off: exit $$rc"; failed=1; }; \
	  cmp -s "$$stem.stdout" "$$stem.off.stdout" || { echo "$$row: stdout differs with the probe off"; failed=1; }; \
	  test ! -s "$$stem.off.stderr" || { echo "$$row: stderr with the probe off"; failed=1; }; \
	done; \
	grep -q '"pending":true' "$(CAPTURE_DIR)/P12-pending.stderr" \
	  || { echo "P12-pending: no snapshot during the observer's update"; failed=1; }; \
	for control in $(CONTROLS); do \
	  stem="$(CAPTURE_DIR)/$$control"; \
	  cp "$$control.v" "$$stem.v"; \
	  cmd="rocq compile -native-compiler no $$control.v"; \
	  printf '%s\n' "$$cmd" >> "$(CAPTURE_DIR)/commands.txt"; \
	  ( cd "$(CAPTURE_DIR)" && $$cmd ) > "$$stem.stdout" 2> "$$stem.stderr"; \
	  rc=$$?; echo $$rc > "$$stem.exit"; \
	  test $$rc = 0 || { echo "$$control: exit $$rc"; failed=1; }; \
	  cmd="env -u BET2428_PROBE rocq compile -native-compiler no $$control.v"; \
	  printf '%s\n' "$$cmd" >> "$(CAPTURE_DIR)/commands.txt"; \
	  ( cd "$(CAPTURE_DIR)" && $$cmd ) > "$$stem.off.stdout" 2> "$$stem.off.stderr"; \
	  rc=$$?; echo $$rc > "$$stem.off.exit"; \
	  test $$rc = 0 || { echo "$$control, probe off: exit $$rc"; failed=1; }; \
	  cmp -s "$$stem.stdout" "$$stem.off.stdout" || { echo "$$control: stdout differs with the probe off"; failed=1; }; \
	  grep -v '^BET2428-PROBE ' "$$stem.stderr" | cmp -s - "$$stem.off.stderr" \
	    || { echo "$$control: stderr without the probe lines differs with the probe off"; failed=1; }; \
	  rm -f "$$stem.vo" "$$stem.vok" "$$stem.vos" "$$stem.glob" "$(CAPTURE_DIR)/.$$control.aux"; \
	done; \
	grep '^BET2428-PROBE {"ev":"decl-end",' "$(CAPTURE_DIR)/control_positive.stderr" \
	  | grep '"name":"control_positive.bet2428_positive"' | grep -q '"free_same_id":[1-9]' \
	  || { echo "control_positive: no free_same_id visit in bet2428_positive; replace the control (PROBE.md)"; failed=1; }; \
	$(CAPTURE_RAW_SHA256); hashes=$$?; \
	test $$failed = 0 && test $$hashes = 0
