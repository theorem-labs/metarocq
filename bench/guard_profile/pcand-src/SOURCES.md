# PCAND's extracted machine, the input of `guard_profile_patch.py`

`pCUICCallByNeedEta.ml` and `pCUICCallByNeedEta.mli` are copied unchanged from the `src/` of PCAND's published
extraction (commit `5838cecf2cc01b4ba8d502b9669a1aadb79df9c8`, after its format-2 `probe_patch.py`). The existing
resolver names that build's one complete attempt (read 2026-12-08 in the issue pod; `complete.json` names attempt
`4eb64ed1bc094c3b8f86356de74aad49` and `extracted-src.tar.gz` among its files):

```sh
cd bench && BET2428_GT_E68F=<grading-tools checkout> python3 -c "import host_ops, ledger; print(host_ops.resolve_output(
  ledger.GcloudBucket(), 'results/BET-2428/bench/build-outputs/5838cecf2cc01b4ba8d502b9669a1aadb79df9c8/', 'build.json'))"
# results/BET-2428/bench/build-outputs/5838cecf2cc01b4ba8d502b9669a1aadb79df9c8/attempts/4eb64ed1bc094c3b8f86356de74aad49
gcloud storage cp gs://theorem-build-io/results/BET-2428/bench/build-outputs/5838cecf2cc01b4ba8d502b9669a1aadb79df9c8/attempts/4eb64ed1bc094c3b8f86356de74aad49/extracted-src.tar.gz .
sha256sum extracted-src.tar.gz   # 759a6b62e97f6fa2c31cdca762f9612fa72631482fb5f17096b61b80826cd157
tar -xzf extracted-src.tar.gz src/pCUICCallByNeedEta.ml src/pCUICCallByNeedEta.mli
```

```
1a3af9642c0e931ed9a2d122b5137fa3ceff18dba5c47af8f951ff88fb3af5fc  pCUICCallByNeedEta.ml
605533a72a348afe83c857967fe3984abb2e197af4c0f5e3add2db1d57537132  pCUICCallByNeedEta.mli
```

`safechecker-plugin/guard_profile_patch.py` pins both sha256 (`PINNED`). The rejected guard `cbn_susp_same` is at
`pCUICCallByNeedEta.ml:3060-3078`, its one caller in `cbn_conv_slot` at line 3098. The same tarball's other probe-patched
files, which the G11 pipeline row takes from the workbench tree and checks against these sha256:

```
a52682a6b8d544ecdf7f64ee4ac03a8da49b96a63989215229a7505ac69cc72c  safeTemplateCheckerEta.ml
a20ecadc3ecffc11f939c379429b6ab044ccc5fb6acc5e20e06332fa1c1b2b73  pCUICSafeCheckerEta.ml
9215876deb04a4c854867955211e70a301564e80ff9239bc44b7cb4c42800c3b  pCUICTypeCheckerEta.ml
fad81eb02d5255b110aeec4746c670412f99926fcc77328d70da5b67e1eaaa84  pCUICSafeReduceEta.ml
```

They are kept here because the workbench receives no file below `bench/` but the commit's own (`workbench.py send`
excludes `bench/`): `test_guard_profile.py::test_guard_profile_patch_rows` and the G11 row of
`bench/guard_profile/Makefile` read them from this directory.
