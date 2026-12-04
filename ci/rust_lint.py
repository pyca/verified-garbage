#!/usr/bin/env python3
"""rustfmt, Clippy and a release build for every target of the Rust jobs, from one x86-64
Linux runner, in the lint image (`rust-lint` in ci.yml, ci/runner.Dockerfile).
`LINT` is the JSON list of the targets to lint, ci/rust_matrix.toml's `lint`
entries that ci/rust_arches.py keeps. Clippy only checks, so a target needs
its standard library and no linker. The library is linted for every target,
with each set of features its users build (`FEATURES`), all targets in one
run of Cargo, in parallel; the benchmarks for the targets with `bench`, whose
C cross compiler and OpenSSL the image has for the build scripts of AWS-LC
and OpenSSL's bindings, one target at a time: in one run, Cargo would enable
the features of a dependency for one target (aws-lc-sys's `all-bindings`, on
x86-64 and AArch64) on every target it builds. The rustls provider
(`crates/rustls-verified-garbage/`, a member of the workspace that the
library's runs do not build) for x86-64 Linux, in the `rustls-provider` job,
which tests it there.

The library is also built in release for every target, in one run of Cargo:
Clippy and the tests build it unoptimized, and an optimized build with
several codegen units is where rustc has assembled naked functions without
the target's features (RISC-V's M extension, which `Rust.funcOptions` in
lean/VerifiedGarbage/TCB/Rust.lean now enables). `--lib` builds an rlib,
which needs no linker either. And its documentation is built for every target,
as docs.rs builds it, as the provider's is: a broken link fails
(`RUSTDOCFLAGS`, which ci.yml's jobs set). The crates of generated code's is
not: their contracts' text is not written for rustdoc. And the published crates
are packaged, and built from their packages, so that a change that breaks
publishing fails here rather than at a release.

  rust_lint.py targets library|benchmarks
      the crate's targets, comma-separated, for rustup
  rust_lint.py run library|benchmarks|provider
      check the crate's formatting, then lint it for its targets
"""

import json
import os
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parent.parent

# The library's features, as its users enable them: the default (`std` and
# `getrandom`), `alloc` without `std`, for `no_std` users, with and without
# `getrandom`, and `cpu-features-env`, which also enables `std`.
FEATURES = ([], ["--no-default-features", "--features", "alloc,getrandom"],
            ["--no-default-features", "--features", "alloc"], ["--features", "cpu-features-env"])


def entries(crate):
    lint = json.loads(os.environ["LINT"])
    if crate == "library":
        return lint
    if crate == "benchmarks":
        return [e for e in lint if e.get("bench")]
    sys.exit(__doc__)


def cargo(args, cwd):
    print("+ cargo " + " ".join(args), flush=True)
    subprocess.run(["cargo", *args], cwd=cwd, check=True)


def run(crate):
    if crate == "provider":
        package = ["-p", "rustls-verified-garbage"]
        cargo(["fmt", "--check", *package], ROOT)
        cargo(["clippy", "--all-targets", "--locked", *package], ROOT)
        # The library alone, as its users build it: with the tests, Cargo
        # also enables the features of the development dependencies
        # (rustls's defaults, `std`), which hid a missing `rustls/std`.
        cargo(["clippy", "--lib", "--locked", *package], ROOT)
        cargo(["clippy", "--lib", "--locked", "--no-default-features", *package], ROOT)
        cargo(["doc", "--no-deps", "--locked", *package], ROOT)
        return
    if crate == "library":
        targets = [arg for e in entries(crate) for arg in ("--target", e["target"])]
        cargo(["fmt", "--check"], ROOT)
        for features in FEATURES:
            cargo(["clippy", "--all-targets", "--locked", *targets, *features], ROOT)
        cargo(["build", "--release", "--lib", "--locked", *targets], ROOT)
        cargo(["doc", "--no-deps", "--locked", "-p", "verified-garbage", "-p", "verified-garbage-cpu",
               *targets], ROOT)
        cargo(["package", "--workspace", "--exclude", "verified-garbage-test-vectors", "--locked",
               "--allow-dirty"], ROOT)
        return
    cargo(["fmt", "--check"], ROOT / "bench")
    for e in entries(crate):
        cargo(["clippy", "--all-targets", "--locked", "--target", e["target"]], ROOT / "bench")


def main(argv):
    if len(argv) == 2 and argv[0] == "targets":
        print(",".join(e["target"] for e in entries(argv[1])))
    elif len(argv) == 2 and argv[0] == "run":
        run(argv[1])
    else:
        sys.exit(__doc__)


if __name__ == "__main__":
    main(sys.argv[1:])
