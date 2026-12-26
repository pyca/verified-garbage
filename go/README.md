# The Go module

The verified functions for Go, on amd64 and arm64: the same code, with the
same proofs, as the Rust crates' x86-64 and AArch64 functions, with stubs for
Go's ABI0.

What is generated and what is written by hand are told apart by directory:

* `internal/generated/`: every file is generated. `lean/Emit.lean` writes
  them, from the Go targets' registration files
  (`lean/VerifiedGarbage/Artifacts/Go/X86_64Go.lean` and `AArch64Go.lean`),
  and CI fails if one is out of date, or is not the emitter's. Go's
  assembler encodes the instructions printed in its syntax, and is trusted
  to, as LLVM is for the text the Rust crates leave to it ("What Go's
  assembler is trusted with" in `lean/VerifiedGarbage/TCB/Go.lean`). Never edit
  them, or add a file there. `lean/VerifiedGarbage/TCB/Go.lean` says what
  they hold. Each algorithm's functions are a package of their own, as in
  Go's `crypto/internal/fips140/`: the NIST curves' are
  `internal/generated/nistec`, ML-KEM's `internal/generated/mlkem`,
  ML-DSA's `internal/generated/mldsa`. A package exports each
  function's dispatcher (`ECDHP384Auto`, `MLKEM768EncapsAuto`,
  `MLDSA65SignMessageAuto`). Which package an algorithm's functions are in is
  `packages` in `TCB/Go.lean`: a function of an algorithm it does not name
  is refused, so a new algorithm adds its package there.

* Everywhere else, every file is written by hand: `internal/deps`, which the
  generated packages import, and the tests, `tests/`.

## The stack

The functions Go code calls are declared as Go's own assembly declares them,
with a frame size and without `NOSPLIT`, so that Go's assembler writes the
prologue that grows the goroutine's stack. The functions they call are
`NOSPLIT`: they take their arguments in registers, which growing the stack
would lose. Go's linker and the emitter check that those use no more than the
800 bytes a prologue leaves below its frame ("The stack" in
`lean/VerifiedGarbage/TCB/Go.lean`). There are no stack probes: a goroutine's
stack has no guard page.

## Timing modes: DIT and MCDT

Some of the code's instructions take a time independent of their data only in
a mode of the CPU, which is Go's to set around the calls it wants it for:

* on arm64, with PSTATE.DIT on, as `crypto/subtle.WithDataIndependentTiming`
  turns it on;
* on amd64, on the Intel processors that MXCSR-configuration-dependent timing
  (MCDT) affects, the vector multiplies on Intel's list ("MCDT Data Operand
  Independent Timing Instructions"), with MXCSR holding `0x1FBF`, loaded
  before the call and followed by an `LFENCE`. Go 1.27 does not do this:
  `WithDataIndependentTiming` has no effect on amd64.

Nothing here sets, checks or saves either: the verified functions return with
PSTATE.DIT and MXCSR as they were called with them, which is proven
("The timing modes are Go's" in `lean/VerifiedGarbage/TCB/Go.lean`).

## Indirect calls and `-spectre=ret`

Some functions call others through a register (`CALL R11` on amd64,
`CALL (R16)` on arm64), which the emitter writes as Go's instructions, so
that the toolchain sees them; it refuses a call through memory, which Go's
assembler cannot make a retpoline. So on amd64 the whole module builds with
`-spectre=ret` (`-asmflags=all=-spectre=ret -gcflags=all=-spectre=ret`), with
which Go's assembler makes each `CALL reg` a call of a retpoline thunk, as CI
checks (`Lint` in the Go job). Go has no `-spectre=ret` on arm64.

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
