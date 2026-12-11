//go:build !purego

package nistec_test

import (
	"flag"
	"fmt"
	"os"
	"os/exec"
	"testing"

	"github.com/pyca/verified-garbage/go/cpuenv"
	"github.com/pyca/verified-garbage/go/generated/cpu"
	"github.com/pyca/verified-garbage/go/generated/nistec"
)

// TestMain restricts the CPU's features the dispatchers test to those
// VG_CPU_FEATURES names, if it is set (cpuenv), and runs the tests; and then,
// unless it is set or with -short (under Intel SDE, where a child process
// would not run under it), runs them again with it set to each value of
// nistec.Restrictions (generated with the dispatchers), so that every
// dispatcher makes each choice this CPU allows.
// The children take the same flags, so they write their coverage where the
// parent does.
func TestMain(m *testing.M) {
	s, set := os.LookupEnv("VG_CPU_FEATURES")
	if set {
		if err := cpuenv.Apply(cpu.Features, s); err != nil {
			fmt.Fprintln(os.Stderr, err)
			os.Exit(2)
		}
	}
	// Before m.Run, which writes the coverage of what has run.
	rs := nistec.Restrictions()
	code := m.Run()
	if set || !flag.Parsed() || testing.Short() {
		os.Exit(code)
	}
	for _, r := range rs {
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
