// Package deps is what the generated packages (internal/generated, which
// lean/Emit.lean writes) need of the tree they are in: the CPU's features
// (deps_<goarch>.go) and the registration of their implementations, for
// tests. A copy of a generated package in another tree imports that tree's own
// package in this one's place (lean/VerifiedGarbage/TCB/Go.lean says what it
// must define).
package deps

// Implementation is an implementation the dispatchers choose by the CPU's
// features: the package whose dispatchers choose it, its name, whether the CPU
// can run it, and the variable the dispatchers read, which a test sets to
// choose it or not.
type Implementation struct {
	Package   string
	Name      string
	Available bool
	Toggle    *bool
}

// Implementations is every implementation the generated code registered, for
// the tests to choose each. In Go's tree, crypto/internal/impl keeps this list.
var Implementations []Implementation

// Register registers the implementation name of the package pkg, which its
// dispatchers run while *available is true. The generated code calls it as
// Go's packages call crypto/internal/impl.Register, with its package's name.
func Register(pkg, name string, available *bool) {
	Implementations = append(Implementations, Implementation{pkg, name, *available, available})
}
