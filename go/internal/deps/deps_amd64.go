//go:build !purego

package deps

import "golang.org/x/sys/cpu"

// Whether the CPU has each feature the implementations require. A feature the
// generated code tests that has no variable here fails its build.
var (
	X86HasADX         = cpu.X86.HasADX
	X86HasAVX         = cpu.X86.HasAVX
	X86HasAVX2        = cpu.X86.HasAVX2
	X86HasAVX512BW    = cpu.X86.HasAVX512BW
	X86HasAVX512F     = cpu.X86.HasAVX512F
	X86HasAVX512IFMA  = cpu.X86.HasAVX512IFMA
	X86HasAVX512VBMI2 = cpu.X86.HasAVX512VBMI2
	X86HasAVX512VL    = cpu.X86.HasAVX512VL
	X86HasBMI1        = cpu.X86.HasBMI1
	X86HasBMI2        = cpu.X86.HasBMI2
	X86HasPOPCNT      = cpu.X86.HasPOPCNT
)
