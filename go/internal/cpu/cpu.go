// Package cpu reports the CPU features the dispatchers of the package
// nistec test, under the names Go's standard library gives them
// (crypto/internal/fips140deps/cpu), so that the generated code
// (vg_amd64.go) is the same in both but for its import of this package.
// Its variables, those features, are generated with nistec
// (vg_features.go, by lean/EmitGo.lean), from golang.org/x/sys/cpu.
package cpu
