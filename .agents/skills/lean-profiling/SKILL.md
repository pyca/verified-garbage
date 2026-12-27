---
name: lean-profiling
description: "Use when making Lean proofs or the CI Lean build faster, choosing what to optimize, or measuring a proof-performance change: the build's recorded profile, ci/lean_profile.py, ci/lean_closure.py, perf instruction counts and heartbeat profiles."
---

# Finding what to optimize

Start from the profile CI's build recorded, not from a profiling build.
Restore the cache with its logs (`ci/lean_cache.py unpack --logs`, see
`lean/README.md`), then, from the repository root:

```sh
python3 ci/lean_closure.py rank             # modules by what CI spends building them (--by decl: declarations)
python3 ci/lean_profile.py                  # the costliest declarations of one build (--by module, --sort kernel)
python3 ci/lit_imports.py                   # checks evaluating code without its literal
```

* Prefer `rank` for choosing: a proof's own time is not what CI spends on it,
  since shards that share a module each build it, and one that many changes
  reach is rebuilt by each run.
* `kernel` time (large proof terms, `decide +kernel`, `taint_decide`,
  `lit_decide`) and `elab` time (tactics, `simp`, `omega`, instances) point at
  different patterns of the `proof-performance` skill. `blocked` is time spent
  waiting for another declaration: look at that one.
* These are wall-clock times of one build. Rank by them, never measure a change
  by them. Modules you rebuild locally record your machine's times instead.
* Judge a cut of imports by `ci/lean_closure.py score`, not by the closure's
  size: what a target drags in is often built in its shard anyway.
* Build with `--log-level=warning`, or Lake prints each built module's recorded
  profile again.

## Studying one declaration

From `lean/`, profile its file:

```sh
lake env lean -DElab.async=false -Dtrace.profiler=true -Dtrace.profiler.threshold=1000 \
  VerifiedGarbage/Proof/….lean
```

`set_option diagnostics true in` before a slow theorem lists what its
elaboration unfolds; `#count_heartbeats in` (from Mathlib, imported only while
measuring) gives its heartbeats.

## Measuring a change

Count instructions, which do not depend on the machine's load, with the
lakefile's options but not its profiler:

```sh
lake setup-file --log-level=warning VerifiedGarbage/Proof/….lean > .lake/setup.json
opts=$(grep -oE "^weak\.[A-Za-z_.]+ = (true|false)" lakefile.toml | sed -E 's/ = /=/; s/^/-D/' | tr '\n' ' ')
perf stat -e instructions:u -x, lake env lean --setup .lake/setup.json $opts -Dprofiler=false VerifiedGarbage/Proof/….lean
perf stat -e instructions:u -x, lake env true   # Lake's own startup: subtract it
```

`--setup` loads the precompiled tactics as `lake build` does; without it they
are interpreted, many times slower. The setup file serves edited copies of the
module too.

Where `perf` is not available, compare heartbeats, with the same setup file:

```sh
lake env lean --setup .lake/setup.json \
  -j1 -DElab.async=false -Dtrace.profiler=true \
  -Dtrace.profiler.useHeartbeats=true -Dtrace.profiler.threshold=1000000000 \
  -Dtrace.Elab.command=true -Dtrace.Kernel=true \
  VerifiedGarbage/Proof/….lean
```

Traces are inclusive: report command and kernel counts separately, not added
up.

Compare several representative callers of a shared helper, not one, on the same
revision, toolchain, hardware and cache state. Back a claim of an overall
speedup with a clean full build. Don't change the build's thread and worker
counts, or turn back on the linters the lakefile turns off, without a
controlled comparison on CI's runner.
