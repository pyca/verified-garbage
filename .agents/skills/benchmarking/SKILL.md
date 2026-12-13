---
name: benchmarking
description: "Use before optimizing code, when a change could make code slower or claims to make it faster, or when running benchmarks or the Benchmarks workflow: how to measure only what the change affects, locally and with a scoped manual workflow run."
---

# Measuring a change's speed

When making code faster, look in the vendor's manual for instructions that
do the hot operations better, including ones the target's ISA model lacks.
Measure such an instruction before modelling it: on a `bench/` branch,
write the code using it by hand (`asm!`, intrinsics, edits to the generated
crates: anything goes there) and run the Benchmarks workflow on it against
`main`. If it is faster, open a TCB PR that adds the instruction alone,
explaining why it is wanted and linking that run with its numbers, then
delete the branch. The verified implementation follows once the model merges.

The same goes for any code whose speed is in doubt: measure it before
proving it, rather than proving something that turns out too slow. On a
`bench/` branch, write the candidate by hand, for example a new layout, a
smaller wipe, or a different loop, and benchmark it against `main`. Prove
it only once it is fast enough. To find where an existing cost comes from,
measure the generated code with that part edited out: replace it with
`nop`s of the same length so that nothing else moves, and compare it with
the unedited branch. Each such branch is only a measurement: it is never
opened as a PR, and it is deleted once measured.

Measure only what the change affects. `python3 ci/bench_arches.py --choices`
lists the architectures, each one's `VG_CPU_FEATURES` configurations and the
features `crates/verified-garbage-cpu/src/detect.rs` detects there, and the library modules with the
benchmarks that use each (a benchmark's `USES`). On this machine, for the
features its CPU has (`/proc/cpuinfo`):

```sh
VG_CPU_FEATURES=avx,avx2 python3 ci/bench_compare.py --modules chacha20 path/to/main-checkout .
(cd bench && VG_CPU_FEATURES=none VG_BENCH_MODULES=chacha20 cargo bench -- '^chacha20/verified-garbage/')
```

A benchmark whose code reads a comb's table of hundreds of kilobytes
(P-521's) is up to about 7% faster or slower depending on which physical
pages the kernel gives the table when it first reads the binary, a draw
fixed for each binary file: comparing one run of each side compares two
draws, not the code. So `ci/bench_compare.py` runs those groups
(`FRESH_COPIES`) from `--copies` fresh copies of each side's binary and
compares the fastest of each; add a group there when its code reads such a
table.

Where the code lands moves its speed too, by a few percent for identical
code, on some CPUs: on the riscv64 runner, moving the whole library by 8
bytes moved ECDH by 2–4.5% (functions were not aligned there), and on the
Thumb runner adding an unrelated module to the generated crate, which
reshuffles its codegen units, moved brainpool ECDH by up to 6%. A change
that only deletes code moves every function after it. So one build of each
side compares two placements as much as the code. The workflow's `layouts`
input (`bench_compare.py --layouts`) builds each side in several layouts,
each `N` (N bytes ahead of the library) or `dK` (K unrelated modules added
to its crate), e.g. `0 4 8 12 d1 d3`, runs every selected group from fresh
copies of each build, and reports each row's median over the layouts, which
the threshold applies to, and its worst layout. Judge a change by the
median wherever placement moves the rows (an A/A run, base and head the same
commit, shows whether it does), and show the worst too.

A runner label is a pool of machines, not one CPU: x86's has served an
Intel Xeon 8573C and 6973P-C and AMD EPYC 7763, 9V74 and 9V45 (Zen 3, 4 and
5), each with its own costs (one change was 0.1% slower on Zen 4 and 1.4% on
Zen 5). The report's CPU (the job log's `/proc/cpuinfo`) says which
measured it; a change that is close to the threshold on one is measured on
the others before it is judged.

To chart results (a chart for each benchmark, of every library, side and
`VG_CPU_FEATURES` configuration measured, on each machine, as throughput
relative to OpenSSL, or what else was measured first; charts dropped onto
each other combine), write them as a results file and open
`ci/bench_report.html` on it: `bench_compare.py --json results.json` writes
one, and after a plain `cargo bench`, `python3 ci/bench_report.py collect`
reads Criterion's directory into one. `python3 ci/bench_report.py html
results*.json -o report.html` builds them into one page to share; each
`--chart` (the workflow's `charts` input, separated by `;`) is a chart it
starts with, of the groups (or `group/size`s) that its regular expressions
match, e.g. `--chart 'ecdh_p(256|384|521) ecdsa_p(256_sha256|384_sha384|521_sha512)_sign/64'`.

For numbers to publish, which compare this library with OpenSSL and
aws-lc-rs, run `ci/bench_publish.py` on a machine doing nothing else: it
measures every library alike (each benchmark's median over fresh copies of
the binary), runs the rustls provider's benchmarks, and writes the results,
the versions measured and the report. Everything it measures and charts is
an argument; the published run, with the latest OpenSSL built with its
default configuration in `~/openssl`, is:

```sh
OPENSSL_DIR=$HOME/openssl OPENSSL_STATIC=1 python3 ci/bench_publish.py results --cpu 4 \
  --features openssl-mldsa,openssl-mlkem \
  mlkem768 mlkem1024 mldsa44 mldsa65 mldsa87 x25519 ecdh_p256 ecdh_p384 ecdh_p521 \
  'ecdsa_p256=^ecdsa_p256_sha256_(sign|verify)/[^/]+/64$' \
  'ecdsa_p384=^ecdsa_p384_sha384_(sign|verify)/[^/]+/64$' \
  'ecdsa_p521=^ecdsa_p521_sha512_(sign|verify)/[^/]+/64$' \
  rsa_pkcs1_sig 'rsa_pss=^rsa_pss_sha(256|384|512)_mgf1_sha(256|384|512)_(sign|verify)/' \
  sha256 hmac_sha256 chacha20poly1305 aes_gcm rustls \
  --rename 'chacha20poly1305/(.*)=chacha20poly1305-encrypt/\1' \
  --rename 'rustls-handshakes-TLSv1_3-(\w+)-TLS13_AES_128_GCM_SHA256-(client|server)-server-auth/no-resume=rustls-tls-1.3-handshake-\2/\1' \
  --rename 'rustls-bulk-TLSv1_3-TLS13_(\w+)_SHA256-(send|recv)/default=rustls-tls-1.3-bulk-\2/\1' \
  --chart 'mlkem768_(keygen|encaps|decaps) mlkem1024_(keygen|encaps|decaps)' \
  --chart 'mldsa(44|65|87)_(keygen|sign|verify)' \
  --chart 'x25519 ecdh_p(256|384|521)' \
  --chart 'ecdsa_p\d+_sha\d+_sign ecdsa_p\d+_sha\d+_verify' \
  --chart 'rsa_pkcs1_sign rsa_pkcs1_verify' \
  --chart 'rsa_pss_sha256_mgf1_sha256_sign rsa_pss_sha256_mgf1_sha256_verify' \
  --chart 'aes-128-gcm-encrypt aes-128-gcm-decrypt' \
  --chart 'aes-128-gcm-tls-seal aes-128-gcm-tls-open' \
  --chart 'aes-256-gcm-tls-seal aes-256-gcm-tls-open' \
  --chart 'chacha20poly1305-encrypt/(16|64|256|1024|16384) chacha20poly1305-decrypt/(16|64|256|1024|16384)' \
  --chart 'sha256/(32|64|128|256|1024|16384)' --chart 'hmac-sha256' \
  --chart 'rustls-tls-1\.3-handshake-(client|server)' --chart 'rustls-tls-1\.3-bulk-(send|recv)'
```

`bench_compare.py --reference-copies` only makes a comparison's reference
times as favourable as head's.

For another architecture, or features this CPU lacks, run the Benchmarks
workflow by hand: it never runs on its own (not on pull requests, not on
`main`). Its runners are the ones CI waits for, so scope every run as
narrowly as the change allows. First ask which jobs the change needs:

```sh
git diff --name-only origin/main HEAD | python3 ci/bench_arches.py --base origin/main
```

prints a JSON list, one entry per job, each with its `arch`, `cpu-features`
and `modules` (empty: every benchmark; such architectures it leaves out,
naming them on stderr). Then run the workflow on the pushed branch with
those values, one run per architecture when they differ between
architectures:

```sh
gh workflow run bench.yml --ref my-branch -f base_commit=$(git rev-parse origin/main) \
  -f arches=aarch64 -f cpu_features='- none sha3' -f modules=ecdsa_p256
```

A module with many benchmarks is narrowed further to the groups the change
affects (`<primitive>` in `<primitive>/verified-garbage/<size>`; the
binary's `--list` names them), with `groups`, space-separated regular
expressions each matching a whole name:

```sh
gh workflow run bench.yml --ref my-branch -f base_commit=$(git rev-parse origin/main) \
  -f arches=x86_64 -f modules=aes_gcm -f groups='aes-(128|256)-gcm-tls-(seal|open)'
```

A job that would measure for longer than `bench_compare.py`'s budget (20
minutes, by `SECONDS_PER_RUN` for each run of each benchmark) fails before
measuring, naming its largest groups: every AES-GCM benchmark at once is
over it. Narrow the run with `groups`, or split it into several runs; never
raise the budget or trim a benchmark's sizes to fit.

`--ref` is the branch (or tag) measured, at its tip; `base_commit` is any
commit to compare it with, as a full or abbreviated SHA, a branch or a tag,
which the workflow resolves to the full SHA (empty to run the branch alone,
next to OpenSSL and aws-lc-rs). `arches`, `cpu_features` (space-separated configurations,
`-` for none; empty for those choosing among the modules' implementations)
and `modules` narrow the run (`python3 ci/bench_arches.py --choices` lists
their values); `openssl=true` adds OpenSSL's and aws-lc-rs's times to a
comparison, which only costs time: leave it off. To measure a commit that
is no branch's tip, push a branch at it
(`git push origin <sha>:refs/heads/bench/<name>`) and delete it after. The
results are in each job's summary, and all of them in the run's
`benchmarks.html` artifact, the page with every job's results built in.

Never run every benchmark (`modules` empty: leaving `arches`,
`cpu_features` and `modules` all empty runs every benchmark of every
architecture in about thirty jobs, and `arches` alone every benchmark of
that architecture) unless the change truly needs it and cannot be measured
otherwise: a change to the benchmarks' shared code or `bench/Cargo.lock`,
whose architectures `bench_arches.py` names on stderr. Even then, run only
the architectures it names, and prefer a module or two that show the
change's effect over all of them. Never rerun a benchmark to get a better
number, and never run one for a change that cannot affect speed (Lean
proofs that leave the generated crates as they were, tests, docs, CI).
