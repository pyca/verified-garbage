package tests

import (
	"os"
	"strconv"
	"testing"
)

// TestMain, when VG_TEST_EXIT_CODE names a file, writes the tests' exit code
// there and ends the process with SIGKILL instead of exiting: ci/sde_exec.sh
// runs the tests under Intel SDE, which sometimes deadlocks in its handling of
// a Go process's exit, and exits with that code.
func TestMain(m *testing.M) {
	code := m.Run()
	if p := os.Getenv("VG_TEST_EXIT_CODE"); p != "" {
		if err := os.WriteFile(p, []byte(strconv.Itoa(code)), 0o644); err != nil {
			panic(err)
		}
		self, err := os.FindProcess(os.Getpid())
		if err != nil {
			panic(err)
		}
		if err := self.Kill(); err != nil {
			panic(err)
		}
	}
	os.Exit(code)
}
