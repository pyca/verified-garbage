//go:build (amd64 || arm64) && !purego

package tests

import (
	"bytes"
	"encoding/json"
	"fmt"
	"os"
	"path/filepath"
	"testing"

	"github.com/pyca/verified-garbage/go/internal/generated/mlkem"
)

// The tests run each ML-KEM function's dispatcher, and so, choosing each
// (allImplementations), every implementation this CPU has, on published
// vectors: NIST's ACVP vectors of FIPS 203 (vectors/nist-acvp/) and
// Wycheproof's, from the checkout that WYCHEPROOF_ROOT names, as the Rust
// tests do; and check the functions against each other (decapsulation undoes
// encapsulation, with or without the matrix key generation keeps).

// kem is one ML-KEM parameter set's functions, each its dispatcher over
// slices of its lengths, and those lengths.
type kem struct {
	name string // ACVP's parameterSet: "ML-KEM-768"
	n    string // Wycheproof's file names: "768"
	// The lengths of an encapsulation key, a ciphertext, a decapsulation key,
	// and of the decapsulation key followed by the matrix and its flag, which
	// keygen writes and decaps reads.
	ek, ct, dk, dkMatrix int
	checkEk              func(ek []byte) uint32
	keygen               func(seed, ek, dk []byte) uint32
	encaps               func(ek, m, key, ct []byte) uint32
	encapsH              func(ek, h, m, key, ct []byte) uint32
	decaps               func(dk, ct, key []byte) uint32
}

func mlkem768() kem {
	return kem{
		name: "ML-KEM-768", n: "768", ek: 1184, ct: 1088, dk: 2400, dkMatrix: 7016,
		checkEk: func(ek []byte) uint32 { return mlkem.MLKEM768CheckEkAuto((*[1184]byte)(ek)) },
		keygen: func(seed, ek, dk []byte) uint32 {
			var s [4096]uint64
			return mlkem.MLKEM768KeygenMatrixAuto((*[64]byte)(seed), (*[1184]byte)(ek), (*[7016]byte)(dk), &s)
		},
		encaps: func(ek, m, key, ct []byte) uint32 {
			var s [4096]uint64
			return mlkem.MLKEM768EncapsAuto((*[1184]byte)(ek), (*[32]byte)(m), (*[32]byte)(key), (*[1088]byte)(ct), &s)
		},
		encapsH: func(ek, h, m, key, ct []byte) uint32 {
			var s [4096]uint64
			return mlkem.MLKEM768EncapsHAuto((*[1184]byte)(ek), (*[32]byte)(h), (*[32]byte)(m), (*[32]byte)(key), (*[1088]byte)(ct), &s)
		},
		decaps: func(dk, ct, key []byte) uint32 {
			var s [4096]uint64
			return mlkem.MLKEM768DecapsMatrixAuto((*[7016]byte)(dk), (*[1088]byte)(ct), (*[32]byte)(key), &s)
		},
	}
}

func mlkem1024() kem {
	return kem{
		name: "ML-KEM-1024", n: "1024", ek: 1568, ct: 1568, dk: 3168, dkMatrix: 11368,
		checkEk: func(ek []byte) uint32 { return mlkem.MLKEM1024CheckEkAuto((*[1568]byte)(ek)) },
		keygen: func(seed, ek, dk []byte) uint32 {
			var s [6144]uint64
			return mlkem.MLKEM1024KeygenMatrixAuto((*[64]byte)(seed), (*[1568]byte)(ek), (*[11368]byte)(dk), &s)
		},
		encaps: func(ek, m, key, ct []byte) uint32 {
			var s [6144]uint64
			return mlkem.MLKEM1024EncapsAuto((*[1568]byte)(ek), (*[32]byte)(m), (*[32]byte)(key), (*[1568]byte)(ct), &s)
		},
		encapsH: func(ek, h, m, key, ct []byte) uint32 {
			var s [6144]uint64
			return mlkem.MLKEM1024EncapsHAuto((*[1568]byte)(ek), (*[32]byte)(h), (*[32]byte)(m), (*[32]byte)(key), (*[1568]byte)(ct), &s)
		},
		decaps: func(dk, ct, key []byte) uint32 {
			var s [6144]uint64
			return mlkem.MLKEM1024DecapsMatrixAuto((*[11368]byte)(dk), (*[1568]byte)(ct), (*[32]byte)(key), &s)
		},
	}
}

func kems() []kem { return []kem{mlkem768(), mlkem1024()} }

// generate is the key pair of the seed d ‖ z: the encapsulation key, and the
// decapsulation key followed by what keygen leaves after it (the matrix and
// the flag 1, or the flag 0 it was given).
func (k kem) generate(t testing.TB, seed []byte) (ek, dk []byte) {
	ek, dk = make([]byte, k.ek), make([]byte, k.dkMatrix)
	if r := k.keygen(seed, ek, dk); r != 1 {
		t.Fatalf("%s keygen: %d", k.name, r)
	}
	return ek, dk
}

// h is H(ek), which the decapsulation key dk holds before z (FIPS 203
// Algorithm 16).
func (k kem) h(dk []byte) []byte { return dk[k.dk-64 : k.dk-32] }

// z is the implicit rejection value, the last 32 bytes of the decapsulation
// key dk.
func (k kem) z(dk []byte) []byte { return dk[k.dk-32 : k.dk] }

// withoutMatrix is the decapsulation key of dk followed by no matrix: the
// flag 0, which decaps reads as the matrix not being there.
func (k kem) withoutMatrix(dk []byte) []byte {
	return append(bytes.Clone(dk[:k.dk]), make([]byte, k.dkMatrix-k.dk)...)
}

// acvpGroups reads the test groups of the ACVP file `name` (under
// vectors/nist-acvp/) of the parameter set `set` and, if not "", the function
// `function`, and appends their tests to *tests.
func acvpTests[T any](t testing.TB, name, set, function string, tests *[]T) {
	b, err := os.ReadFile(filepath.Join(root, "vectors/nist-acvp", name, "internalProjection.json"))
	if err != nil {
		t.Fatal(err)
	}
	var file struct {
		TestGroups []struct {
			ParameterSet string
			Function     string
			Tests        []T
		}
	}
	if err := json.Unmarshal(b, &file); err != nil {
		t.Fatal(err)
	}
	for _, g := range file.TestGroups {
		if g.ParameterSet == set && g.Function == function {
			*tests = append(*tests, g.Tests...)
		}
	}
}

type acvpKeyGen struct{ D, Z, Ek, Dk hexBytes }

func acvpKeyGens(t testing.TB, k kem) []acvpKeyGen {
	var vs []acvpKeyGen
	acvpTests(t, "ML-KEM-keyGen-FIPS203", k.name, "", &vs)
	if len(vs) != 25 {
		t.Fatalf("%s: %d key generation vectors, not 25", k.name, len(vs))
	}
	return vs
}

type acvpEncapDecap struct {
	Ek, Dk, M, C, K hexBytes
	TestPassed      *bool
}

func acvpEncapDecaps(t testing.TB, k kem, function string, n int) []acvpEncapDecap {
	var vs []acvpEncapDecap
	acvpTests(t, "ML-KEM-encapDecap-FIPS203", k.name, function, &vs)
	if len(vs) != n {
		t.Fatalf("%s %s: %d vectors, not %d", k.name, function, len(vs), n)
	}
	return vs
}

// TestMLKEMKeyGen checks every implementation of key generation on the ACVP
// vectors: the encapsulation key and the decapsulation key of each seed.
func TestMLKEMKeyGen(t *testing.T) { allImplementations(t, "mlkem", testMLKEMKeyGen) }

func testMLKEMKeyGen(t *testing.T) {
	for _, k := range kems() {
		for i, v := range acvpKeyGens(t, k) {
			ek, dk := k.generate(t, append(bytes.Clone(v.D), v.Z...))
			if !bytes.Equal(ek, v.Ek) || !bytes.Equal(dk[:k.dk], v.Dk) {
				t.Errorf("%s keygen %d: wrong keys", k.name, i)
			}
		}
	}
}

// TestMLKEMEncaps checks every implementation of encapsulation on the ACVP
// vectors, of the key's bytes (which hashes the key) and with H(ek), which
// the vectors' decapsulation key holds; and that each key passes the check.
func TestMLKEMEncaps(t *testing.T) { allImplementations(t, "mlkem", testMLKEMEncaps) }

func testMLKEMEncaps(t *testing.T) {
	for _, k := range kems() {
		for i, v := range acvpEncapDecaps(t, k, "encapsulation", 25) {
			if r := k.checkEk(v.Ek); r != 1 {
				t.Errorf("%s check of encapsulation key %d: %d", k.name, i, r)
			}
			key, ct := make([]byte, 32), make([]byte, k.ct)
			if r := k.encaps(v.Ek, v.M, key, ct); r != 1 || !bytes.Equal(key, v.K) || !bytes.Equal(ct, v.C) {
				t.Errorf("%s encaps %d: %d %x", k.name, i, r, key)
			}
			key, ct = make([]byte, 32), make([]byte, k.ct)
			if r := k.encapsH(v.Ek, k.h(v.Dk), v.M, key, ct); r != 1 || !bytes.Equal(key, v.K) || !bytes.Equal(ct, v.C) {
				t.Errorf("%s encaps with H(ek) %d: %d %x", k.name, i, r, key)
			}
		}
	}
}

// TestMLKEMDecaps checks every implementation of decapsulation on the ACVP
// vectors, of their expanded decapsulation keys, without the matrix: valid
// ciphertexts, and ciphertexts it must reject implicitly.
func TestMLKEMDecaps(t *testing.T) { allImplementations(t, "mlkem", testMLKEMDecaps) }

func testMLKEMDecaps(t *testing.T) {
	for _, k := range kems() {
		for i, v := range acvpEncapDecaps(t, k, "decapsulation", 10) {
			key := make([]byte, 32)
			if r := k.decaps(k.withoutMatrix(v.Dk), v.C, key); r != 1 || !bytes.Equal(key, v.K) {
				t.Errorf("%s decaps %d: %d %x, want %x", k.name, i, r, key, v.K)
			}
		}
	}
}

// TestMLKEMEncapsulationKeyCheck checks every implementation of the
// encapsulation key check of FIPS 203 §7.2 on the ACVP vectors.
func TestMLKEMEncapsulationKeyCheck(t *testing.T) {
	allImplementations(t, "mlkem", testMLKEMEncapsulationKeyCheck)
}

func testMLKEMEncapsulationKeyCheck(t *testing.T) {
	for _, k := range kems() {
		passed, failed := 0, 0
		for i, v := range acvpEncapDecaps(t, k, "encapsulationKeyCheck", 10) {
			want := uint32(0)
			if *v.TestPassed {
				want = 1
				passed++
			} else {
				failed++
			}
			if r := k.checkEk(v.Ek); r != want {
				t.Errorf("%s check %d: %d, want %d", k.name, i, r, want)
			}
		}
		if passed == 0 || failed == 0 {
			t.Errorf("%s: %d keys pass and %d fail", k.name, passed, failed)
		}
	}
}

// TestMLKEMRoundTrip checks the functions of every implementation against
// each other, with the keys of the ACVP key generation vectors and the
// randomness of the encapsulation vectors: encapsulation of the key's bytes
// and with H(ek) give the same; decapsulation, with the matrix key generation
// kept and without it, gives the key encapsulation gave; and of the
// ciphertext with a bit changed, the same implicit rejection key with and
// without the matrix, which is not the key.
func TestMLKEMRoundTrip(t *testing.T) { allImplementations(t, "mlkem", testMLKEMRoundTrip) }

func testMLKEMRoundTrip(t *testing.T) {
	for _, k := range kems() {
		encaps := acvpEncapDecaps(t, k, "encapsulation", 25)
		for i, v := range acvpKeyGens(t, k) {
			ek, dk := k.generate(t, append(bytes.Clone(v.D), v.Z...))
			m := encaps[i].M
			key, ct := make([]byte, 32), make([]byte, k.ct)
			if r := k.encapsH(ek, k.h(dk), m, key, ct); r != 1 {
				t.Fatalf("%s encaps with H(ek) %d: %d", k.name, i, r)
			}
			key2, ct2 := make([]byte, 32), make([]byte, k.ct)
			if r := k.encaps(ek, m, key2, ct2); r != 1 || !bytes.Equal(key, key2) || !bytes.Equal(ct, ct2) {
				t.Errorf("%s encaps %d: %d, not as with H(ek)", k.name, i, r)
			}
			for _, d := range [][]byte{dk, k.withoutMatrix(dk)} {
				got := make([]byte, 32)
				if r := k.decaps(d, ct, got); r != 1 || !bytes.Equal(got, key) {
					t.Errorf("%s decaps %d: %d %x, want %x", k.name, i, r, got, key)
				}
			}
			for _, j := range []int{0, 500, k.ct - 1} {
				bad := bytes.Clone(ct)
				bad[j] ^= 1 << (j % 8)
				rej, rej2 := make([]byte, 32), make([]byte, 32)
				r := k.decaps(dk, bad, rej)
				r2 := k.decaps(k.withoutMatrix(dk), bad, rej2)
				if r != 1 || r2 != 1 || !bytes.Equal(rej, rej2) || bytes.Equal(rej, key) {
					t.Errorf("%s decaps %d of a ciphertext changed at %d: %d %d %x %x", k.name, i, j, r, r2, rej, rej2)
				}
			}
		}
	}
}

// TestWycheproofMLKEMKeyGen checks every implementation of key generation on
// Wycheproof's MLKEMKeyGen vectors: the keys of each seed.
func TestWycheproofMLKEMKeyGen(t *testing.T) {
	allImplementations(t, "mlkem", testWycheproofMLKEMKeyGen)
}

func testWycheproofMLKEMKeyGen(t *testing.T) {
	for _, k := range kems() {
		var file struct {
			TestGroups []struct {
				ParameterSet string
				Tests        []struct {
					TcID         int
					Seed, Ek, Dk hexBytes
					Result       string
				}
			}
		}
		wycheproof(t, fmt.Sprintf("mlkem_%s_keygen_seed_test.json", k.n), &file)
		n := 0
		for _, g := range file.TestGroups {
			if g.ParameterSet != k.name {
				t.Fatalf("%s: parameter set %s", k.name, g.ParameterSet)
			}
			for _, tc := range g.Tests {
				if tc.Result != "valid" || len(tc.Seed) != 64 {
					t.Fatalf("%s tcId %d: a %s seed of %d bytes", k.name, tc.TcID, tc.Result, len(tc.Seed))
				}
				ek, dk := k.generate(t, tc.Seed)
				if !bytes.Equal(ek, tc.Ek) || !bytes.Equal(dk[:k.dk], tc.Dk) {
					t.Errorf("%s keygen tcId %d: wrong keys", k.name, tc.TcID)
				}
				n++
			}
		}
		if n == 0 {
			t.Errorf("%s: no vectors", k.name)
		}
	}
}

// TestWycheproofMLKEMEncaps checks every implementation of encapsulation on
// Wycheproof's MLKEMEncapsTest vectors: of a valid vector's key, which passes
// the check, the key and ciphertext; an invalid vector's key fails the check
// of FIPS 203 §7.2, or is of a length that cannot be passed.
func TestWycheproofMLKEMEncaps(t *testing.T) {
	allImplementations(t, "mlkem", testWycheproofMLKEMEncaps)
}

func testWycheproofMLKEMEncaps(t *testing.T) {
	for _, k := range kems() {
		var file struct {
			TestGroups []struct {
				ParameterSet string
				Tests        []struct {
					TcID        int
					M, Ek, C, K hexBytes
					Result      string
				}
			}
		}
		wycheproof(t, fmt.Sprintf("mlkem_%s_encaps_test.json", k.n), &file)
		valid, refused := 0, 0
		for _, g := range file.TestGroups {
			if g.ParameterSet != k.name {
				t.Fatalf("%s: parameter set %s", k.name, g.ParameterSet)
			}
			for _, tc := range g.Tests {
				if len(tc.Ek) != k.ek {
					if tc.Result == "valid" {
						t.Errorf("%s tcId %d: a valid key of %d bytes", k.name, tc.TcID, len(tc.Ek))
					}
					continue
				}
				r := k.checkEk(tc.Ek)
				if tc.Result != "valid" {
					if r != 0 {
						t.Errorf("%s tcId %d: an invalid key passes the check", k.name, tc.TcID)
					}
					refused++
					continue
				}
				key, ct := make([]byte, 32), make([]byte, k.ct)
				if r != 1 {
					t.Errorf("%s tcId %d: a valid key fails the check", k.name, tc.TcID)
				} else if r := k.encaps(tc.Ek, tc.M, key, ct); r != 1 || !bytes.Equal(key, tc.K) || !bytes.Equal(ct, tc.C) {
					t.Errorf("%s encaps tcId %d: %d %x, want %x", k.name, tc.TcID, r, key, tc.K)
				}
				valid++
			}
		}
		if valid == 0 || refused == 0 {
			t.Errorf("%s: %d valid and %d refused vectors", k.name, valid, refused)
		}
	}
}

// TestWycheproofMLKEMDecaps checks every implementation of key generation and
// decapsulation on Wycheproof's MLKEMTest vectors: of a valid vector's seed,
// the encapsulation key, and the shared key of its ciphertext (valid or
// rejected implicitly); an invalid vector's seed or ciphertext is of a length
// that cannot be passed.
func TestWycheproofMLKEMDecaps(t *testing.T) {
	allImplementations(t, "mlkem", testWycheproofMLKEMDecaps)
}

func testWycheproofMLKEMDecaps(t *testing.T) {
	for _, k := range kems() {
		var file struct {
			TestGroups []struct {
				ParameterSet string
				Tests        []struct {
					TcID           int
					Seed, Ek, C, K hexBytes
					Result         string
				}
			}
		}
		wycheproof(t, fmt.Sprintf("mlkem_%s_test.json", k.n), &file)
		valid, invalid := 0, 0
		for _, g := range file.TestGroups {
			if g.ParameterSet != k.name {
				t.Fatalf("%s: parameter set %s", k.name, g.ParameterSet)
			}
			for _, tc := range g.Tests {
				if len(tc.Seed) != 64 || len(tc.C) != k.ct {
					if tc.Result != "invalid" {
						t.Errorf("%s tcId %d: a %s seed of %d bytes and ciphertext of %d", k.name, tc.TcID, tc.Result, len(tc.Seed), len(tc.C))
					}
					invalid++
					continue
				}
				if tc.Result != "valid" {
					t.Errorf("%s tcId %d: an invalid vector of a seed and a ciphertext", k.name, tc.TcID)
					continue
				}
				ek, dk := k.generate(t, tc.Seed)
				key := make([]byte, 32)
				if !bytes.Equal(ek, tc.Ek) {
					t.Errorf("%s keygen tcId %d: wrong encapsulation key", k.name, tc.TcID)
				} else if r := k.decaps(dk, tc.C, key); r != 1 || !bytes.Equal(key, tc.K) {
					t.Errorf("%s decaps tcId %d: %d %x, want %x", k.name, tc.TcID, r, key, tc.K)
				}
				valid++
			}
		}
		if valid == 0 || invalid == 0 {
			t.Errorf("%s: %d valid and %d invalid vectors", k.name, valid, invalid)
		}
	}
}

// mlkemRuns is key generation, encapsulation and decapsulation of each
// parameter set on its first ACVP vectors, for the tests of what Go's ABI asks
// of the code (TestCPUProfile, …).
func mlkemRuns(t testing.TB) []run {
	var rs []run
	for _, k := range kems() {
		v := acvpKeyGens(t, k)[0]
		e := acvpEncapDecaps(t, k, "encapsulation", 25)[0]
		d := acvpEncapDecaps(t, k, "decapsulation", 10)[0]
		seed := append(bytes.Clone(v.D), v.Z...)
		dk := k.withoutMatrix(d.Dk)
		rs = append(rs, run{k.name + " keygen", func() string {
			ek, dk := make([]byte, k.ek), make([]byte, k.dkMatrix)
			if r := k.keygen(seed, ek, dk); r != 1 || !bytes.Equal(ek, v.Ek) || !bytes.Equal(dk[:k.dk], v.Dk) {
				return "wrong keys"
			}
			return ""
		}}, run{k.name + " encaps", func() string {
			key, ct := make([]byte, 32), make([]byte, k.ct)
			if r := k.encaps(e.Ek, e.M, key, ct); r != 1 || !bytes.Equal(key, e.K) || !bytes.Equal(ct, e.C) {
				return "wrong key or ciphertext"
			}
			return ""
		}}, run{k.name + " decaps", func() string {
			key := make([]byte, 32)
			if r := k.decaps(dk, d.C, key); r != 1 || !bytes.Equal(key, d.K) {
				return "wrong key"
			}
			return ""
		}})
	}
	return rs
}

// TestMLKEMCPUProfile is TestCPUProfile of the ML-KEM functions.
func TestMLKEMCPUProfile(t *testing.T) {
	allImplementations(t, "mlkem", func(t *testing.T) { testCPUProfile(t, mlkemRuns) })
}

// TestMLKEMConcurrentGC is TestConcurrentGC of the ML-KEM functions.
func TestMLKEMConcurrentGC(t *testing.T) {
	allImplementations(t, "mlkem", func(t *testing.T) { testConcurrentGC(t, mlkemRuns) })
}

// TestMLKEMStackDepth is TestStackDepth of the ML-KEM functions.
func TestMLKEMStackDepth(t *testing.T) {
	allImplementations(t, "mlkem", func(t *testing.T) { testStackDepth(t, mlkemRuns) })
}
