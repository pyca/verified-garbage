# The Go module

The verified functions for Go, on amd64 and arm64: the same code, with the
same proofs, as the Rust crates' x86-64 and AArch64 functions, with stubs for
Go's ABI0.

What is generated and what is written by hand are told apart by directory:

* `internal/generated/`: every file is generated. `lean/Emit.lean` writes
  them, from the Go targets' registration files
  (`lean/VerifiedGarbage/Artifacts/Go/X86_64Go.lean` and `AArch64Go.lean`),
  and CI fails if one is out of date, or is not the emitter's. Never edit
  them, or add a file there. `lean/VerifiedGarbage/TCB/Go.lean` says what
  they hold. Each algorithm's functions are a package of their own, as in
  Go's `crypto/internal/fips140/`: the NIST curves' are
  `internal/generated/nistec`, ML-KEM's (amd64 only) `internal/generated/mlkem`,
  ML-DSA's (amd64 only) `internal/generated/mldsa`. A package exports each
  function's dispatcher (`ECDHP384Auto`, `MLKEM768EncapsAuto`,
  `MLDSA65SignMessageAuto`). Which package an algorithm's functions are in is
  `packages` in `TCB/Go.lean`: a function of an algorithm it does not name
  is refused, so a new algorithm adds its package there.

## Indirect calls and `-spectre=ret`

Some functions call others through a register or memory (`CALL R11`,
`CALL 16(SP)`), which the emitter writes as Go's instructions, so that the
toolchain sees them. With `-spectre=ret` (`-asmflags=all=-spectre=ret`), Go's
assembler makes each `CALL reg` a call of a retpoline thunk, and refuses
`CALL mem` ("non-retpoline-compatible"). ML-DSA's amd64 functions call
through memory, so `internal/generated/mldsa` does not build with it;
`nistec` and `mlkem` make no indirect call.
* Everywhere else, every file is written by hand: `internal/deps`, which the
  generated packages import, and the tests, `tests/`.

## Using a generated package in another tree

A generated package imports one package, `internal/deps`, and only on an
architecture where an implementation requires a CPU feature. So a copy of
its directory in another tree (Go's standard library keeps such code under
`crypto/internal/fips140/`) differs from this one in that import's path
alone, and a later version replaces it file for file.

`deps` is what depends on the tree, which the other tree writes for itself:

* In `deps_<goarch>.go`, `<CPU>Has<FEATURE>` (`deps.X86HasAVX2`), a `bool`
  for each CPU feature an implementation requires: whether the CPU has it,
  named as Go's `crypto/internal/fips140deps/cpu` names its own
  (`cpu.X86HasAVX2`). The generated package does not build until each one it
  names is defined.
* In `deps.go`, `Register(pkg, name string, available *bool)`, called as
  Go's packages call `crypto/internal/impl.Register`, once for each
  implementation the dispatchers choose by a feature, so that tests can run
  each. Here it keeps the list the tests choose from; in Go's tree it is that
  call.
