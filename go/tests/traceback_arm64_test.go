//go:build arm64 && !purego

package tests

import (
	"os"
	"os/exec"
	"path/filepath"
	"runtime/pprof"
	"strings"
	"testing"
	"time"
)

// profiledCheckEk is the Go caller TestTraceback looks for.
//
//go:noinline
func profiledCheckEk(k kem, ek []byte, d time.Duration) {
	for start := time.Now(); time.Since(start) < d; {
		for range 1000 {
			k.checkEk(ek)
		}
	}
}

// TestTraceback checks that a CPU profile's samples in a verified function
// that calls nothing have its Go callers: vg_mlkem768_check_ek, which the
// emitter does not mark TOPFRAME, called by its stub, called by Go. The
// samples in the stub itself have them too.
func TestTraceback(t *testing.T) {
	path := filepath.Join(t.TempDir(), "cpu.pprof")
	f, err := os.Create(path)
	if err != nil {
		t.Fatal(err)
	}
	defer f.Close()
	if err := pprof.StartCPUProfile(f); err != nil {
		t.Skip("the CPU profiler is in use:", err)
	}
	k := mlkem768()
	profiledCheckEk(k, make([]byte, k.ek), time.Second)
	pprof.StopCPUProfile()

	// Each sample's functions, the innermost first, between lines of dashes.
	out, err := exec.Command("go", "tool", "pprof", "-symbolize=none", "-traces", path).Output()
	if err != nil {
		t.Fatal("go tool pprof: ", err)
	}
	var in, stub int
	for _, s := range strings.Split(string(out), "-----------+") {
		code, vg := strings.Index(s, "vg_mlkem768_check_ek"), strings.Index(s, "vgMLKEM768CheckEk")
		if code < 0 && vg < 0 {
			continue
		}
		if caller := strings.Index(s, "profiledCheckEk"); vg < 0 || code > vg || caller < vg {
			t.Errorf("a sample without the verified function's callers:\n%s", s)
		}
		if code >= 0 {
			in++
		} else {
			stub++
		}
	}
	if in == 0 {
		t.Errorf("no sample in the verified function:\n%s", out)
	}
	t.Logf("%d stacks in the function, %d in its stub", in, stub)
}
