#!/usr/bin/env python3
"""The Rust jobs a CI run starts: the entries of ci/rust_matrix.toml's
matrices for the architectures it tests (see `rust-arches` in ci.yml).

The verified functions of each architecture are its own crate of generated
code, `crates/verified-garbage-asm-<target>/`, which only that architecture compiles, and the Lean
proofs reach the Rust code only through them (CI checks that they are what
the emitter writes). So a pull request runs the Rust jobs of an
architecture only when it changes that architecture's files or anything else
that can change what the tests do (the shared Rust code, the tests, their
vectors, Cargo's files, the Rust jobs' workflow, matrices and scripts):
every path but those of one architecture and those in `NOT_RUST`. Each
architecture's jobs cover every line it builds (ci/merge_rust_coverage.py),
so a pull request's coverage is checked for those it tests. The merge queue
runs every job, and a push to main builds without tests, for main's caches:
every job of `rust` and `thumb`, and of `cpu`, whose jobs all build the same
tests into one cache per platform, the first entry of each (see `cache_of`).

  rust_arches.py pull_request < PATHS
      the jobs of the architectures the changed paths (one per line) reach
  rust_arches.py merge_group
      every job
  rust_arches.py push
      one job per cache, with `tests` false

It prints, for $GITHUB_OUTPUT, `arches=<JSON list>` (those tested),
`all=true` or `all=false` (whether that is every architecture), and each
job's matrix (`rust=`, `thumb=`, `cpu=`): the JSON list of its entries,
each with `tests`, and each CPU with shards as one entry per shard. Each
`rust` entry also has `bench`: whether the Benchmarks workflow measures its
architecture (ci/bench_arches.py's `PLATFORMS`) on the platform the entry
runs on, for which a push to main caches the benchmarks' dependencies; an
entry under QEMU (`qemu`) does not, and `bench_cache=` is the JSON list of
the platforms of `PLATFORMS` that a push to main caches them on instead
(the `bench-cache` job; empty unless on a push). `lint=` is the JSON list of the targets
`rust-lint` lints (ci/rust_lint.py): those of the architectures tested, or
every one when the benchmarks changed, or on a push to main (for its
caches). `provider=` is whether the `rustls-provider` job runs: when
x86-64's tests run (a change to the provider, whose tests are the `rust`
jobs', is one that reaches every architecture), and on a push to main (for
its cache). `go=` is whether the `go` job runs: when a pull request changes
what it builds, tests or checks it with (`go_reaches`), and in the merge
queue; not on a push to main, the commit the merge queue tested, as the job
saves no cache.
"""

import json
import re
from pathlib import Path
import sys
import tomllib

import asm_layout
import bench_arches

MATRIX = Path(__file__).resolve().parent / "rust_matrix.toml"
JOBS = ("rust", "thumb", "cpu")

# The target of a crate of generated code, `crates/verified-garbage-asm-<target>/`,
# and the architecture (`target_arch`) it is compiled for.
ARCHES = {
    "aarch64": "aarch64",
    "arm": "arm",
    "powerpc64le": "powerpc64",
    "riscv64": "riscv64",
    "x86": "x86",
    "x86_64": "x86_64",
}

# Paths that no Rust test reads or runs: the Lean sources (whose output is
# the crates of generated code), the benchmarks (a crate of their own, which only `rust-lint`
# builds, for every target: see `output`), documentation (agents' skills
# too), the website, the workflows and actions of the Lean build and the
# benchmarks, and the workflow that comments on conflicting pull requests.
NOT_RUST_PREFIXES = (
    "lean/",
    "go/",
    "bench/",
    "docs/",
    ".agents/",
    ".claude/",
    "website/",
    ".github/actions/lean-",
)
NOT_RUST_FILES = {
    "AGENTS.md",
    "CLAUDE.md",
    "README.md",
    "LICENSE",
    "LICENSE.APACHE",
    "LICENSE.BSD",
    "LICENSE.BSD-1-CLAUSE",
    "logo.svg",
    "logo-dark.svg",
    ".github/workflows/bench.yml",
    ".github/workflows/conflicts.yml",
    ".github/workflows/lean-cache.yml",
    ".github/workflows/release.yml",
}

# The scripts under ci/ that the Rust jobs run (or build their images from);
# every other one is the Lean build's, the benchmarks' or a static check's.
# ci/test_check_rust_arches.py checks that ci.yml's Rust jobs use no other.
RUST_CI = {
    "ci/arm32-run",
    "ci/bench_cache_key.sh",
    "ci/cpu_shards.py",
    "ci/cpu_tests.py",
    "ci/export_rust_coverage.py",
    "ci/github_release.py",
    "ci/merge_rust_coverage.py",
    "ci/qemu.toml",
    "ci/qemu_fetch.py",
    "ci/requirements-coverage.txt",
    "ci/runner.Dockerfile",
    "ci/rust_arches.py",
    "ci/rust_lint.py",
    "ci/rust_matrix.toml",
    "ci/rust_test_timing.sh",
    "ci/rustdoc_timing.sh",
    "ci/rustdoc_timing.cmd",
}


# What the `go` job reads: the Go module, the vectors its tests read but
# Wycheproof's (a checkout of its own), the SDE download and patch, and the
# workflow. ci/test_check_rust_arches.py checks that its scripts are here.
GO_PREFIXES = ("go/", "vectors/nist-cavp/ecc-cdh/", ".github/actions/checkout/",
               ".github/actions/sde/")
GO_FILES = {".github/workflows/ci.yml", "ci/sde/futex.S", "ci/sde/index.S", "ci/sde/patch.py",
            "ci/sde/ternary.S"}


def go_reaches(path):
    """Whether a change to `path` can change what the `go` job does."""
    return path.startswith(GO_PREFIXES) or path in GO_FILES


def arches_of(path):
    """The architectures whose tests a change to `path` runs."""
    # A target's crate of generated code (`asm_layout`), its manifest too.
    if m := re.match(rf"{asm_layout.CRATES}/{asm_layout.PREFIX}([a-z0-9_]+)/", path):
        return {ARCHES[m[1]]} if m[1] in ARCHES else set(ARCHES.values())
    if path.startswith(NOT_RUST_PREFIXES) or path in NOT_RUST_FILES:
        return set()
    if path.startswith("ci/") and path.count("/") == 1 and path not in RUST_CI:
        return set()
    return set(ARCHES.values())


def arches(paths):
    out = set()
    for path in paths:
        out |= arches_of(path)
    return sorted(out)


def entries(matrix, job):
    """The matrix's entries of `job`, a CPU with shards once per shard."""
    out = []
    for entry in matrix[job]:
        entry = dict(entry)
        n = entry.pop("shards", None)
        if n is None:
            out.append(entry)
        else:
            out += [dict(entry, shard=f"{i}/{n}") for i in range(1, n + 1)]
    return out


def arch_of(entry):
    return entry.get("arch", "x86_64")  # the SDE chips'


def cache_of(entry):
    """What a `cpu` job's cache entry depends on but for what every one
    shares. Swatinem/rust-cache keys it by the job's `shared-key`, the
    runner's OS and architecture, the compiler's version (which the
    container's sets: the x86 image's is i686's) and the environment's
    CARGO*/RUST*/CC* variables (the same for every entry), and the
    lockfiles."""
    runner = entry.get("runner") or entry.get("os") or "ubuntu-26.04"
    return (runner.endswith("-arm"), json.dumps(entry.get("container"), sort_keys=True))


def bench_cache(matrix):
    """The platforms on which a push to main caches the benchmarks'
    dependencies outside the `rust` job: those of the architectures that
    ci/bench_arches.py measures natively but whose `rust` entries run under
    QEMU, each with its `arch` and the `asm` of its sparse checkout."""
    emulated = {arch_of(e) for e in matrix["rust"] if "qemu" in e}
    native = {arch_of(e) for e in matrix["rust"] if "qemu" not in e}
    return [dict(arch=arch, asm=bench_arches.ASM_DIRS.get(arch, arch), **platform)
            for arch, platform in bench_arches.PLATFORMS.items()
            if arch in emulated - native]


def output(matrix, selected, tests=True, bench=False, go=True):
    """The outputs of a run testing the architectures `selected` (or, without
    `tests`, building one job per cache), whose changes reach the benchmarks
    if `bench`, and the Go module if `go` (never without `tests`: it saves no
    cache)."""
    everything = sorted(set(ARCHES.values()))
    lines = [
        f"arches={json.dumps(selected if tests else [])}",
        f"all={str(tests and selected == everything).lower()}",
    ]
    for job in JOBS:
        keep = [dict(e, tests=tests) for e in entries(matrix, job)
                if not tests or arch_of(e) in selected]
        if job == "rust":
            keep = [dict(e, bench=arch_of(e) in bench_arches.PLATFORMS and "qemu" not in e)
                    for e in keep]
        if not tests and job == "cpu":
            first = {}
            for e in keep:
                first.setdefault(cache_of(e), e)
            keep = list(first.values())
        lines.append(f"{job}={json.dumps(keep, separators=(',', ':'))}")
    lines.append(f"bench_cache={json.dumps([] if tests else bench_cache(matrix), separators=(',', ':'))}")
    lint = [e for e in matrix["lint"] if bench or not tests or e["arch"] in selected]
    lines.append(f"lint={json.dumps(lint, separators=(',', ':'))}")
    lines.append(f"provider={str(not tests or 'x86_64' in selected).lower()}")
    lines.append(f"go={str(tests and go).lower()}")
    return "".join(line + "\n" for line in lines)


def main(argv):
    matrix = tomllib.loads(MATRIX.read_text())
    everything = sorted(set(ARCHES.values()))
    if argv == ["pull_request"]:
        paths = [line.strip() for line in sys.stdin if line.strip()]
        out = output(matrix, arches(paths), bench=any(p.startswith("bench/") for p in paths),
                     go=any(go_reaches(p) for p in paths))
    elif argv == ["merge_group"]:
        out = output(matrix, everything)
    elif argv == ["push"]:
        out = output(matrix, everything, tests=False)
    else:
        sys.exit(__doc__)
    sys.stdout.write(out)


if __name__ == "__main__":
    main(sys.argv[1:])
