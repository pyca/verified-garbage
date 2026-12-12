package deps

import "testing"

// TestRegister checks that Register records an implementation with the
// variable the dispatchers read, on every architecture: the generated code
// calls it only where an implementation requires a CPU feature.
func TestRegister(t *testing.T) {
	saved := Implementations
	defer func() { Implementations = saved }()
	use := true
	Register("nistec", "TEST", &use)
	got := Implementations[len(Implementations)-1]
	if len(Implementations) != len(saved)+1 || got.Package != "nistec" || got.Name != "TEST" || !got.Available || got.Toggle != &use {
		t.Fatalf("Register recorded %+v", got)
	}
}
