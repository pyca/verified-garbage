// Package impl registers the implementations the generated dispatchers
// choose between, so that tests can choose each, with the API of Go's
// crypto/internal/impl, which a copy of the generated code in Go's standard
// library would register them with instead (nistec/deps_amd64.go).
package impl

type implementation struct {
	name      string
	available bool
	toggle    *bool
}

var (
	all  = map[string][]implementation{}
	pkgs []string
)

// Register registers the implementation name of pkg, which runs while
// *available is true; its value now is whether the CPU can run it.
func Register(pkg, name string, available *bool) {
	if all[pkg] == nil {
		pkgs = append(pkgs, pkg)
	}
	all[pkg] = append(all[pkg], implementation{name, *available, available})
}

// Packages returns the packages that registered implementations, in the
// order they first did.
func Packages() []string {
	return pkgs
}

// List returns the names of pkg's implementations, in the order registered.
func List(pkg string) []string {
	var names []string
	for _, i := range all[pkg] {
		names = append(names, i.name)
	}
	return names
}

// Select allows only the implementation name of pkg, or, if name is "",
// none of them, so that its base runs. It returns false, and changes
// nothing, if the CPU cannot run that implementation.
func Select(pkg, name string) bool {
	for _, i := range all[pkg] {
		if i.name == name && !i.available {
			return false
		}
	}
	for _, i := range all[pkg] {
		*i.toggle = i.name == name
	}
	return true
}

// Reset allows each of pkg's implementations the CPU can run again.
func Reset(pkg string) {
	for _, i := range all[pkg] {
		*i.toggle = i.available
	}
}
