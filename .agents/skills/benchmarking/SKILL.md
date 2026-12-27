---
name: benchmarking
description: "Use before optimizing code, when a change could make code slower or claims to make it faster, or when running benchmarks or the Benchmarks workflow: how to measure only what the change affects, locally and with a scoped manual workflow run."
---

# Measuring a change's speed

## Measure before proving

Measure any code whose speed is in doubt before proving it. On a `bench/`
branch, write the candidate by hand (`asm!`, intrinsics, edits to the generated
crates: anything goes there), run the Benchmarks workflow on it against
`main`, and prove it only once it is fast enough. Such a branch is never opened
as a PR, and is deleted once measured.

* When making code faster, look in the vendor's manual for instructions that
  do the hot operations better, including ones the ISA model lacks. If one
  measures faster, open a TCB PR that adds it alone, linking the run with its
  numbers; the implementation follows once the model merges.
* To find where an existing cost comes from, measure the generated code with
  that part replaced by `nop`s of the same length, so that nothing else moves.

## Measure only what the change affects

The workflow's runners are the ones CI waits for. Never run every benchmark
unless the change truly needs it (one to the benchmarks' shared code or
dependencies), never run one for a change that cannot affect speed, and never
rerun one to get a better number.

`python3 ci/bench_arches.py --choices` lists the architectures, their
`VG_CPU_FEATURES` configurations and the modules. Locally, for features this
CPU has:

```sh
VG_CPU_FEATURES=avx,avx2 python3 ci/bench_compare.py --modules chacha20 path/to/main-checkout .
(cd bench && VG_CPU_FEATURES=none VG_BENCH_MODULES=chacha20 cargo bench -- '^chacha20/verified-garbage/')
```

For anything else, run the workflow by hand on the pushed branch. First ask
which jobs the change needs, then pass those values, one run per architecture
where they differ:

```sh
git diff --name-only origin/main HEAD | python3 ci/bench_arches.py --base origin/main
gh workflow run bench.yml --ref my-branch -f base_commit=$(git rev-parse origin/main) \
  -f arches=x86_64 -f cpu_features='- avx,avx2' -f modules=aes_gcm \
  -f groups='aes-(128|256)-gcm-tls-(seal|open)'
```

* The workflow file documents each input. Always name `modules` and `arches`:
  empty means every one. `groups` narrows a module with many benchmarks
  further.
* A job over the time budget fails before measuring: narrow it or split it,
  never raise the budget or trim a benchmark's sizes to fit.
* Leave `openssl` off when comparing two commits: it only costs time.
* To measure a commit that is no branch's tip, push a `bench/` branch at it
  and delete it after.
* Code that reads a table of hundreds of kilobytes gets several percent faster
  or slower with the physical pages each binary happens to get. Add its groups
  to `FRESH_COPIES` in `ci/bench_compare.py`, which then compares several
  copies of each binary.

Results are in each job's summary and in the run's `benchmarks.html`.
`ci/bench_report.py` charts results files. For numbers to publish against
OpenSSL and aws-lc-rs, see [Publishing benchmarks](publishing.md).
