package tests

import (
	"os"
	"strconv"
	"testing"
)

// TestMain writes the tests' exit code to the file VG_TEST_EXIT_CODE names,
// if it is set, before exiting: ci/sde_exec.sh, which runs the tests under
// Intel SDE, reports it if SDE does not end the process (a deadlock in SDE
// that any Go program can hit as it exits).
func TestMain(m *testing.M) {
	code := m.Run()
	if p := os.Getenv("VG_TEST_EXIT_CODE"); p != "" {
		if err := os.WriteFile(p, []byte(strconv.Itoa(code)), 0o644); err != nil {
			panic(err)
		}
	}
	os.Exit(code)
}
