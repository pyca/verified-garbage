//go:build vg_cpu_features_env && !purego

package nistec

import (
	"flag"
	"fmt"
	"os"
	"os/exec"
	"testing"
)

// TestMain runs the tests, and then, unless VG_CPU_FEATURES already
// restricts the CPU's features or with -short (under Intel SDE, where a
// child process would not run under it), runs them again restricted to
// each value of restrictions (vg_amd64_cpu_test.go, generated with the
// dispatchers), so that every dispatcher makes each choice this CPU allows.
// The children take the same flags, so they write their coverage where the
// parent does.
func TestMain(m *testing.M) {
	code := m.Run()
	if _, ok := os.LookupEnv("VG_CPU_FEATURES"); ok || !flag.Parsed() || testing.Short() {
		os.Exit(code)
	}
	for _, r := range restrictions() {
		fmt.Printf("== VG_CPU_FEATURES=%s\n", r)
		cmd := exec.Command(os.Args[0], os.Args[1:]...)
		cmd.Env = append(os.Environ(), "VG_CPU_FEATURES="+r)
		cmd.Stdout, cmd.Stderr = os.Stdout, os.Stderr
		if err := cmd.Run(); err != nil {
			fmt.Printf("== VG_CPU_FEATURES=%s: %v\n", r, err)
			code = 1
		}
	}
	os.Exit(code)
}
