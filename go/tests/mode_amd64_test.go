//go:build !purego

package tests

import (
	"testing"

	"github.com/pyca/verified-garbage/go/internal/generated/nistec"
)

// TestCheckMode runs the one path of the generated code that no call of a
// verified function takes: a stub that does not run its function, which
// happens only if the mode is not the one Go code leaves it in.
func TestCheckMode(t *testing.T) {
	nistec.CheckMode(true)
	defer func() {
		if recover() == nil {
			t.Fatal("nistec.CheckMode(false) did not panic")
		}
	}()
	nistec.CheckMode(false)
}
