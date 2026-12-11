// Package cpuenv restricts the CPU features the generated dispatchers test
// (generated/cpu) to those VG_CPU_FEATURES names, as the Rust crate's
// cpu-features-env feature does, so that the tests run each implementation
// on a CPU that has the features of a better one. Only the tests use it.
package cpuenv

import (
	"fmt"
	"strings"
)

// Apply restricts features, by name, to those s names (restrict).
func Apply(features map[string]*bool, s string) error {
	has := map[string]bool{}
	for n, p := range features {
		has[n] = *p
	}
	kept, err := restrict(has, s)
	if err != nil {
		return fmt.Errorf("VG_CPU_FEATURES: %w", err)
	}
	for n, p := range features {
		*p = kept[n]
	}
	return nil
}

// restrict returns the features of has, by name, that s, a comma-separated
// list of names or "none", names; an error if s names one has does not
// know.
func restrict(has map[string]bool, s string) (map[string]bool, error) {
	kept := map[string]bool{}
	for n := range has {
		kept[n] = false
	}
	if s == "none" {
		return kept, nil
	}
	for _, n := range strings.Split(s, ",") {
		h, ok := has[n]
		if !ok {
			return nil, fmt.Errorf("unknown feature %q", n)
		}
		kept[n] = h
	}
	return kept, nil
}
