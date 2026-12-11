# The Go module

The verified functions for Go, on amd64 and arm64: the same code, with the
same proofs, as the Rust crates' x86-64 and AArch64 functions, with stubs for
Go's ABI0.

* The files named `vg_*` are generated: `lean/Emit.lean` writes them, from
  the Go targets' registration files
  (`lean/VerifiedGarbage/Artifacts/<Alg>/X86_64Go.lean` and `AArch64Go.lean`),
  and CI fails if they are out of date. Never edit them.
  `lean/VerifiedGarbage/TCB/Go.lean` says what they hold.
* Every other file is written by hand: the tests and benchmarks, `impl/`, and
  each package's `deps_<goarch>.go`.

## Using the generated files in another tree

The generated files import no package, so they are the same files wherever
their package is: copying them into another tree (Go's standard library keeps
such code under `crypto/internal/fips140/`) changes none of them, and a later
version replaces them file for file.

What depends on the tree is in one hand-written file of the package,
`deps_<goarch>.go`, which the other tree writes for itself. It defines what
the generated code names and does not declare:

* `vgHas<FEATURE>`, a `bool` for each CPU feature an implementation requires:
  whether the CPU has it. The package does not build until each one the
  generated code names is defined.
* `vgRegister(function, implementation string, available *bool)`, called once
  for each implementation a dispatcher chooses by a feature, so that tests can
  run each (here `impl.Register`, which has the API of Go's
  `crypto/internal/impl`).

An architecture whose implementations require no feature needs no such file.
