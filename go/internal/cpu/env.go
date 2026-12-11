//go:build vg_cpu_features_env

package cpu

import (
	"fmt"
	"os"
	"strings"
)

// With the build tag vg_cpu_features_env, VG_CPU_FEATURES restricts the
// features reported to those it names, comma-separated (or "none"), as
// the Rust crate's cpu-features-env feature does: so that the tests run each
// implementation on a CPU that has the features of a better one.
func init() {
	s, ok := os.LookupEnv("VG_CPU_FEATURES")
	if !ok {
		return
	}
	has := map[string]bool{}
	for n, p := range features {
		has[n] = *p
	}
	kept, err := restrict(has, s)
	if err != nil {
		// A test of it would end the process before its tests run (restrict's
		// error is TestRestrict's).
		// NO-COVERAGE-START
		panic("VG_CPU_FEATURES: " + err.Error())
		// NO-COVERAGE-END
	}
	for n, p := range features {
		*p = kept[n]
	}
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
