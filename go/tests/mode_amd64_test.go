//go:build !purego

package tests

import (
	"testing"

	"github.com/pyca/verified-garbage/go/internal/generated/mldsa"
	"github.com/pyca/verified-garbage/go/internal/generated/mlkem"
	"github.com/pyca/verified-garbage/go/internal/generated/nistec"
)

// TestCheckMode runs the one path of each generated package's code that no
// call of a verified function takes: a stub that does not run its function,
// which happens only if the mode is not the one Go code leaves it in.
func TestCheckMode(t *testing.T) {
	for name, check := range map[string]func(bool){
		"nistec": nistec.CheckMode, "mlkem": mlkem.CheckMode, "mldsa": mldsa.CheckMode,
	} {
		check(true)
		func() {
			defer func() {
				if recover() == nil {
					t.Errorf("%s.CheckMode(false) did not panic", name)
				}
			}()
			check(false)
		}()
	}
}
