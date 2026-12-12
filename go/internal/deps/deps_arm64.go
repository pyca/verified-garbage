//go:build !purego

package deps

import "golang.org/x/sys/cpu"

// Whether the CPU has each feature the implementations require. A feature the
// generated code tests that has no variable here fails its build.
var (
	ARM64HasSHA3 = cpu.ARM64.HasSHA3
)
