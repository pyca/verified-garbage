---
name: cpu-feature-tests
description: "Use when adding or changing an implementation chosen by CPU features, its tests, or ci/rust_matrix.toml and the test groups in ci/cpu_tests.py: how each VG_CPU_FEATURES configuration is tested end to end in CI."
---

# Testing CPU-feature configurations

A primitive with implementations for different CPU features is tested and
benchmarked end to end in each configuration, never through a special API: with
the `cpu-features-env` Cargo feature, `VG_CPU_FEATURES` restricts the features
detected (`crates/verified-garbage-cpu/src/detect.rs`). To test the baseline:

```sh
VG_CPU_FEATURES=none WYCHEPROOF_ROOT=/path/to/wycheproof cargo test --features cpu-features-env
```

* It cannot turn off features the compilation target enables (`-C
  target-cpu=…`, Apple's AArch64 baseline): test the baseline on a target that
  enables none.
* It may name a microarchitecture (`zen5`) on any CPU, since no code needs one,
  so any runner can test that choice.

In CI, `ci/rust_matrix.toml` lists the CPUs (runners' own, or ones Intel SDE
emulates) and, for each, lines `<VG_CPU_FEATURES> | <groups>`:

* The `rust` job already runs every test with its runner's features, so a
  native CPU's lines only restrict them, and run only the groups whose
  implementation the restriction changes. SDE is slow: run there only the tests
  that need its features.
* A new configuration is a line, never a step or job of its own, with one line
  per CPU and value of `VG_CPU_FEATURES`: add groups to the line that exists.
* A new test of a primitive that varies by CPU feature goes into its group in
  `ci/cpu_tests.py` by its path, or CI does not run it in those configurations.
* When a CPU's lines take too long, raise its `shards` rather than splitting
  lines by hand.
