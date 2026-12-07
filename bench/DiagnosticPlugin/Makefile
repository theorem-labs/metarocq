# BET-2428's diagnostic-only plugin (plan.md v20, T3d): built by its own builds-bet Job
# (capture_diagnostics.py render-plugin, build_job.sh) with H1's Rocq, never in the issue pod.
# The ML code first, as safechecker-plugin/Makefile builds it before the .v that loads it.
all: Makefile.rocq
	$(MAKE) -f Makefile.rocq src/bet2428_diagnostic_plugin.cmxs
	$(MAKE) -f Makefile.rocq

Makefile.rocq: _RocqProject
	rocq makefile -f _RocqProject -o Makefile.rocq

clean: Makefile.rocq
	$(MAKE) -f Makefile.rocq clean
	rm -f Makefile.rocq Makefile.rocq.conf

.PHONY: all clean
