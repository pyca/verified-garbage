# Guidance for agents working on this repository

This library is written entirely by LLMs, so these rules are what keep it
trustworthy. Read `lean/README.md` first: it has the layout, the pipeline
from spec to emitted code, and what has to be trusted.

These files state rules and the reasons for them. How a script, tactic or
framework module works is in its own docstring: read it there, and don't
copy it (or measurements, PR numbers, or lists of files) here.

## Hard rules

* **All assembly comes from Lean.** Never write `asm!`, `naked_asm!`,
  `global_asm!`, naked functions, `extern` blocks or a `build.rs` by hand, and
  never edit generated code by hand (the `crates/verified-garbage-asm-*`
  crates, `go/internal/generated/`): change a registration file under
  `lean/VerifiedGarbage/Artifacts/` and run the emitter.
  The one exception is a prototype that only measures speed (the
  `benchmarking` skill). It lives only on a `bench/` branch, is never opened
  as a PR, and is deleted once measured.
* **The cryptography is in the verified code, never in Rust.** The Rust
  around a verified function is tested, not proven, so it does only what
  cannot be verified: it checks the API's arguments, lays out buffers and
  state, calls the dispatcher (`<function>_auto`), serves entropy and maps
  results to errors. Everything else is verified code with a contract in
  `Spec/`: padding, partial blocks and segments, the order of absorb, pad and
  squeeze, constants, rejection sampling, retry and outer loops, comparing
  tags, wiping output on failure, and the layout of a secret result (written
  where the Rust code returns it, with zeros after a result shorter than its
  buffer, so that Rust at most truncates over zeros). Rust never moves secret
  bytes or grows a buffer that holds them, which leaves copies the caller
  cannot wipe.
  When the verified functions cannot do what the API needs, never fill the
  gap in Rust, even "for now" or on only some targets: add the verified
  function first, in its own spec PR. If you find cryptography in Rust, do not
  extend or copy it: move it into verified code. Nothing checks this
  automatically: list any that is left in the README's
  [What is not verified](README.md#what-is-not-verified), and keep that list
  shrinking.
* **No unverified shortcuts in proofs.** No `sorry`, `admit`, `native_decide`,
  `bv_decide` or new `axiom`s in anything an artifact depends on. The build
  and the emitter enforce this; never work around it.
* **Changes to `lean/VerifiedGarbage/TCB/` or `Spec/` are trust changes.**
  Keep them minimal (adding an instruction for a measured speedup is fine),
  call them out explicitly in the PR description, and justify each change of
  ISA semantics by citing the vendor manual. Never weaken a model, contract or
  `Verified` to make a proof go through: fix the proof or the code. An
  instruction outside the target's baseline ISA lists the CPU features it
  needs in the model's `requires`, citing the manual.
* **One kind of change per PR.** New specs (`Spec/`), additions to the TCB
  (`TCB/`), and new implementations (`Impl/` + `Proof/` + the registration
  file) are never in the same PR: an implementation is only ever proven
  against a spec and TCB that have already been reviewed and merged.
* **100% test coverage** of the Rust code, merged across platforms and for
  each architecture alone. Add tests or delete dead code; only exclude lines
  that genuinely cannot run, between `// NO-COVERAGE-START` and
  `// NO-COVERAGE-END`, with a comment saying why. A branch that only one
  pointer width or architecture takes is a `cfg`, not a test at run time, and
  a test helper only some architectures call is built only for them.
* **Known-answer tests need clear provenance.** Never type test vectors into
  a test. Use Wycheproof, or vendor the published files byte for byte under
  `vectors/`, with a `vectors/sources/<name>.toml` saying where they came
  from. A file too large to vendor may be a filtered copy, made reproducibly
  by the script in `ci/` for that.
  Tests check published vectors, never a reference implementation written in
  the tests. To reach the code's other paths, use the vectors in other ways
  (truncated, split at every point, at unaligned offsets), or check the API
  against itself (decryption undoes encryption; a batch gives what the same
  blocks give one at a time).
* **Every public API has a benchmark** next to OpenSSL's equivalent, and
  aws-lc-rs's if it has one. A change that could make code slower, or claims
  to make it faster, is measured by a manual run of the Benchmarks workflow
  scoped to what it changed (the `benchmarking` skill), and its PR links the
  run.
* **An optimized implementation reaches everything built on it.** An
  implementation of a function for particular CPUs is a *variant*:
  `<function>_<suffix>` (`_avx2`), with the same signature and contract. The
  variants of a function that others call are one list, best first
  (`Proof/Variants/<Iface>/<Target>.lean`), and every caller is generic over
  that list: never add one that calls only the baseline. Rust calls only the
  generated dispatchers, names no variant and chooses nothing.
  A variant is chosen by the CPU's features. Only where no feature tells
  apart the CPUs it is faster on may the choice also depend on the compilation
  target (`Registration.vendor`) or on the microarchitecture. A
  microarchitecture bit names cores (`zen5`), never a property they are
  thought to share, and only vetoes (`Registration.notWith`), on the strength
  of a measurement on those cores. Never use an unrelated instruction set
  feature as a stand-in for one.
* **Functions return without secret residue.** Every artifact proves its
  ISA's `NoResidue` as part of what its registration proves. The cleanup is
  part of the function's code in `Impl/`, one theorem in `Proof/` is about
  that definition, and the registration file only binds the two.
* **The compiled code the emitter runs is what the kernel checked.** Nothing
  in `lean/VerifiedGarbage/` may override it (`implemented_by`, `extern`,
  `export`, `csimp`, `wf_preprocess`, `initialize`, names of the compiler's
  own), and only `Spec/` declares definitions in `VG.Spec`. The emitter
  refuses both from records each module writes when it is built, so never
  build a module without the lakefile's `plugins`.
* **No operand-dependent timing.** Never add such an instruction (e.g. `div`)
  to an ISA model. On x86 and x86-64, instructions on Intel's MCDT list may
  only take secret operands while MXCSR holds the value Intel gives; the
  generated dispatchers arrange that on x86-64. See "MCDT" in the ISA models
  before using one.
* `TCB/` holds definitions only and imports only Lean core; lemmas go in
  `Proof/`. `Spec/` and `Impl/` never import `Proof/`.
* **Keep the README's algorithm tables current.** They are generated by
  `python3 ci/algorithms_table.py` from the code and `docs/algorithms/`: rerun
  it when support for an algorithm, an architecture or a variant changes, and
  instead of resolving a conflict in them. Never describe an implementation's
  techniques there, or anywhere else that is not its code and proofs.

## Skills

Guidance for particular tasks is in skills, `.agents/skills/<name>/SKILL.md`
(`.claude/skills` links to the same directory). Before starting one of these
tasks, read its skill, whether or not your tool loads it for you:

* `adding-a-primitive`: before adding a primitive, a new target for one, a
  CPU-feature variant, or a file under `Artifacts/` or `Proof/Variants/`.
* `proof-performance`: before writing or editing a proof, or when one is
  slow.
* `lean-profiling`: before making proofs or the CI Lean build faster, or
  measuring such a change.
* `lean-modules`: before adding a Lean module or changing imports, or when
  one of the import checks reports something.
* `benchmarking`: before measuring a change's speed, locally or with the
  Benchmarks workflow.
* `cpu-feature-tests`: before changing what CPU features choose, or how CI
  tests it.
* `ci-metrics`: when asked to check or analyze CI.

## Building and iterating

Restore CI's prebuilt cache before compiling proofs
([Restoring the CI build cache](lean/README.md#restoring-the-ci-build-cache));
building everything from scratch takes far longer. After every rebase onto
`main`, look at what it changed under `lean/` before building: restore the
cache again if it changed the toolchain, a dependency, the lakefile, `TCB/`,
`Spec/`, `Proof/Framework/`, or more than a handful of modules. If the
published cache does not include that change yet, wait for it rather than
building.

While developing, never run a bare `lake build` or the full emitter, which
build every module. From `lean/`, build the module you're working on, then
emit only its registration file:

```sh
lake build --log-level=warning +VerifiedGarbage.Proof.Rc2.AArch64.Cipher
lake lean EmitOne.lean -- --run EmitOne.lean Rc2.AArch64   # --check to compare only
```

The filename is given twice on purpose: Lake prepares the first, Lean runs
the second.

## Keeping proofs fast

Lean's kernel re-checks every proof term, and it is a slow evaluator. Every
declaration must elaborate and pass the kernel within Lean's default limits:
never set `maxHeartbeats`, `maxRecDepth` or another resource limit, in a source
file or the lakefile. A proof that hits one is too slow, so make it faster.
The `proof-performance` skill says how, and which of this project's tactics
and lemmas to use; `ci/check_lean_speed.py` enforces what can be checked
without building.

## Keeping parallel PRs from conflicting

Many PRs are in flight at once, so adding an algorithm or an architecture
should add files, not edit lists that every other PR edits too. (A new variant
is the exception: it goes into its interface's list, where it ranks.)

* A Rust module states the architectures it supports in its own file, as an
  inner `#![cfg(...)]`; the parent only says `mod <name>;`. Tests and
  benchmarks are gated on exactly the architectures of the modules they use.
* Import verified functions from `crate::arch::<module>` once for every
  architecture, not with a `use` per architecture.
* Anything that multiplies gets a file per instance, everywhere (Lean, Rust,
  tests, benchmarks, `docs/algorithms/`): each mode of a block cipher, each
  hash of a construction over hashes, each algorithm's tests. Follow the names
  of the existing ones; each type still has one public path.

## Stacking PRs

PRs are squash-merged, so once the PR below a stacked branch merges, never
`git rebase origin/main`: it replays the merged PR's commits onto their own
squash. Restack only the branch's own commits:

```sh
git fetch origin main +pull/<N>/head:stack-base   # <N>: the merged PR
git rebase --onto origin/main stack-base          # --update-refs for taller stacks
```

Keep stacks linear (never merge `main` into them) and their branches in this
repository, as GitHub's stacked PRs require. When a generated file conflicts,
take `main`'s side (`git checkout --ours`) and regenerate it after the rebase.

## Checks to run before pushing

Run every step of the `Static checks` job in `.github/workflows/ci.yml`: they
take seconds and need no build. Read the list there; locally, give
`check_lean_single_importer.py` `--base origin/main`. Then, as a change needs
them:

```sh
(cd lean && lake build --log-level=warning && lake lean Emit.lean -- --run Emit.lean --check)
python3 ci/check_lean_headers.py && python3 ci/audit_base.py check   # after changing imports
git diff --name-only origin/main -- lean/VerifiedGarbage | sed -n 's#^lean/\(.*\)\.lean$#\1#p' | tr / . \
  | xargs -r python3 ci/check_lean_public_imports.py --base origin/main -m   # after building them; --fix applies it
cargo fmt --check && cargo clippy --all-targets -- -D warnings
WYCHEPROOF_ROOT=/path/to/wycheproof cargo test
VG_CPU_FEATURES=none WYCHEPROOF_ROOT=/path/to/wycheproof cargo test --features cpu-features-env   # the baseline ISA
```

CI does not run `check_lean_public_imports.py`, which needs the edited
modules built: it is yours to run. To measure coverage locally, export an
instrumented test run with `ci/export_rust_coverage.py` (its docstring has the
commands), then `python3 ci/merge_rust_coverage.py .` reports it.
