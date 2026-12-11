//go:build !purego

package nistec

import (
	"github.com/pyca/verified-garbage/go/impl"
	"golang.org/x/sys/cpu"
)

// The generated code (vg_amd64.go, which lean/EmitGo.lean writes) imports no
// package: this file gives it what depends on where the package is, so that
// a copy of the generated files in another tree needs only its own file in
// this one's place (lean/VerifiedGarbage/TCB/Go.lean says what it must
// define). A feature the generated code tests that has no variable here
// fails the build.

// Whether the CPU has each feature the implementations require.
var (
	vgHasADX        = cpu.X86.HasADX
	vgHasAVX        = cpu.X86.HasAVX
	vgHasAVX2       = cpu.X86.HasAVX2
	vgHasAVX512BW   = cpu.X86.HasAVX512BW
	vgHasAVX512F    = cpu.X86.HasAVX512F
	vgHasAVX512IFMA = cpu.X86.HasAVX512IFMA
	vgHasAVX512VL   = cpu.X86.HasAVX512VL
	vgHasBMI2       = cpu.X86.HasBMI2
)

// vgRegister registers the implementation name of function, which its
// dispatcher runs while *available is true, so that tests can choose each.
func vgRegister(function, name string, available *bool) {
	impl.Register(function, name, available)
}
