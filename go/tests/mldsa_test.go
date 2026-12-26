//go:build (amd64 || arm64) && !purego

package tests

import (
	"bytes"
	"crypto/sha3"
	"encoding/json"
	"fmt"
	"os"
	"path/filepath"
	"testing"

	"github.com/pyca/verified-garbage/go/internal/generated/mldsa"
)

// The tests run each ML-DSA function's dispatcher, and so, choosing each
// (allImplementations), every implementation this CPU has, on published
// vectors: NIST's ACVP vectors of FIPS 204 (vectors/nist-acvp/) and
// Wycheproof's, from the checkout that WYCHEPROOF_ROOT names, as the Rust
// tests do; and check the functions against each other (a prepared key signs
// and verifies as the key it was prepared from, and verification accepts
// what signing gives). HashML-DSA (ACVP's preHash groups) is not provided.

// dsa is one ML-DSA parameter set's functions, each its dispatcher over
// slices of its lengths, and those lengths.
type dsa struct {
	name string // ACVP's parameterSet: "ML-DSA-44"
	n    string // Wycheproof's file names: "44"
	// The lengths of a public key, a private key and a signature in bytes, and
	// of the prepared public and private keys in 64-bit words.
	pk, sk, sig, ppk, psk int
	keygen                func(seed, pk, sk []byte) uint32
	pkTr                  func(pk, tr []byte)
	preparePk             func(pk []byte, ppk []uint64)
	prepareSk             func(sk []byte, psk []uint64)
	sign                  func(sk, mu, rnd, sig []byte) uint32
	signPrepared          func(psk []uint64, mu, rnd, sig []byte) uint32
	signMessage           func(sk, msg, ctx, rnd, sig []byte) uint32
	signMessagePrepared   func(psk []uint64, msg, ctx, rnd, sig []byte) uint32
	verify                func(pk, mu, sig []byte) uint32
	verifyPrepared        func(ppk []uint64, mu, sig []byte) uint32
	verifyMessage         func(pk, msg, ctx, sig, tr []byte) uint32
	verifyMessagePrepared func(ppk []uint64, msg, ctx, sig, tr []byte) uint32
}

func mldsa44() dsa {
	return dsa{
		name: "ML-DSA-44", n: "44", pk: 1312, sk: 2560, sig: 2420, ppk: 2728, psk: 2888,
		keygen: func(seed, pk, sk []byte) uint32 {
			var s [5376]uint64
			return mldsa.MLDSA44KeygenAuto((*[32]byte)(seed), (*[1312]byte)(pk), (*[2560]byte)(sk), &s)
		},
		pkTr: func(pk, tr []byte) {
			var s [176]uint64
			mldsa.MLDSA44PkTrAuto((*[1312]byte)(pk), (*[64]byte)(tr), &s)
		},
		preparePk: func(pk []byte, ppk []uint64) {
			var s [1664]uint64
			mldsa.MLDSA44PrepareVerifyingKeyMatrixAuto((*[1312]byte)(pk), (*[2728]uint64)(ppk), &s)
		},
		prepareSk: func(sk []byte, psk []uint64) {
			var s [1664]uint64
			mldsa.MLDSA44PrepareSigningKeyMatrixAuto((*[2560]byte)(sk), (*[2888]uint64)(psk), &s)
		},
		sign: func(sk, mu, rnd, sig []byte) uint32 {
			var s [7936]uint64
			return mldsa.MLDSA44SignAuto((*[2560]byte)(sk), (*[64]byte)(mu), (*[32]byte)(rnd), (*[2420]byte)(sig), &s)
		},
		signPrepared: func(psk []uint64, mu, rnd, sig []byte) uint32 {
			var s [7936]uint64
			return mldsa.MLDSA44SignPreparedMatrixAuto((*[2888]uint64)(psk), (*[64]byte)(mu), (*[32]byte)(rnd), (*[2420]byte)(sig), &s)
		},
		signMessage: func(sk, msg, ctx, rnd, sig []byte) uint32 {
			var s [8064]uint64
			return mldsa.MLDSA44SignMessageAuto((*[2560]byte)(sk), msg, ctx, (*[32]byte)(rnd), (*[2420]byte)(sig), &s)
		},
		signMessagePrepared: func(psk []uint64, msg, ctx, rnd, sig []byte) uint32 {
			var s [8064]uint64
			return mldsa.MLDSA44SignMessagePreparedMatrixAuto((*[2888]uint64)(psk), msg, ctx, (*[32]byte)(rnd), (*[2420]byte)(sig), &s)
		},
		verify: func(pk, mu, sig []byte) uint32 {
			var s [5760]uint64
			return mldsa.MLDSA44VerifyAuto((*[1312]byte)(pk), (*[64]byte)(mu), (*[2420]byte)(sig), &s)
		},
		verifyPrepared: func(ppk []uint64, mu, sig []byte) uint32 {
			var s [5760]uint64
			return mldsa.MLDSA44VerifyPreparedMatrixAuto((*[2728]uint64)(ppk), (*[64]byte)(mu), (*[2420]byte)(sig), &s)
		},
		verifyMessage: func(pk, msg, ctx, sig, tr []byte) uint32 {
			var s [5888]uint64
			return mldsa.MLDSA44VerifyMessageCachedAuto((*[1312]byte)(pk), msg, ctx, (*[2420]byte)(sig), &s, (*[64]byte)(tr))
		},
		verifyMessagePrepared: func(ppk []uint64, msg, ctx, sig, tr []byte) uint32 {
			var s [5888]uint64
			return mldsa.MLDSA44VerifyMessagePreparedMatrixAuto((*[2728]uint64)(ppk), msg, ctx, (*[2420]byte)(sig), &s, (*[64]byte)(tr))
		},
	}
}

func mldsa65() dsa {
	return dsa{
		name: "ML-DSA-65", n: "65", pk: 1952, sk: 4032, sig: 3309, ppk: 4856, psk: 5120,
		keygen: func(seed, pk, sk []byte) uint32 {
			var s [7552]uint64
			return mldsa.MLDSA65KeygenAuto((*[32]byte)(seed), (*[1952]byte)(pk), (*[4032]byte)(sk), &s)
		},
		pkTr: func(pk, tr []byte) {
			var s [176]uint64
			mldsa.MLDSA65PkTrAuto((*[1952]byte)(pk), (*[64]byte)(tr), &s)
		},
		preparePk: func(pk []byte, ppk []uint64) {
			var s [1664]uint64
			mldsa.MLDSA65PrepareVerifyingKeyMatrixAuto((*[1952]byte)(pk), (*[4856]uint64)(ppk), &s)
		},
		prepareSk: func(sk []byte, psk []uint64) {
			var s [1664]uint64
			mldsa.MLDSA65PrepareSigningKeyMatrixAuto((*[4032]byte)(sk), (*[5120]uint64)(psk), &s)
		},
		sign: func(sk, mu, rnd, sig []byte) uint32 {
			var s [11136]uint64
			return mldsa.MLDSA65SignAuto((*[4032]byte)(sk), (*[64]byte)(mu), (*[32]byte)(rnd), (*[3309]byte)(sig), &s)
		},
		signPrepared: func(psk []uint64, mu, rnd, sig []byte) uint32 {
			var s [11136]uint64
			return mldsa.MLDSA65SignPreparedMatrixAuto((*[5120]uint64)(psk), (*[64]byte)(mu), (*[32]byte)(rnd), (*[3309]byte)(sig), &s)
		},
		signMessage: func(sk, msg, ctx, rnd, sig []byte) uint32 {
			var s [11264]uint64
			return mldsa.MLDSA65SignMessageAuto((*[4032]byte)(sk), msg, ctx, (*[32]byte)(rnd), (*[3309]byte)(sig), &s)
		},
		signMessagePrepared: func(psk []uint64, msg, ctx, rnd, sig []byte) uint32 {
			var s [11264]uint64
			return mldsa.MLDSA65SignMessagePreparedMatrixAuto((*[5120]uint64)(psk), msg, ctx, (*[32]byte)(rnd), (*[3309]byte)(sig), &s)
		},
		verify: func(pk, mu, sig []byte) uint32 {
			var s [6144]uint64
			return mldsa.MLDSA65VerifyAuto((*[1952]byte)(pk), (*[64]byte)(mu), (*[3309]byte)(sig), &s)
		},
		verifyPrepared: func(ppk []uint64, mu, sig []byte) uint32 {
			var s [6144]uint64
			return mldsa.MLDSA65VerifyPreparedMatrixAuto((*[4856]uint64)(ppk), (*[64]byte)(mu), (*[3309]byte)(sig), &s)
		},
		verifyMessage: func(pk, msg, ctx, sig, tr []byte) uint32 {
			var s [6272]uint64
			return mldsa.MLDSA65VerifyMessageCachedAuto((*[1952]byte)(pk), msg, ctx, (*[3309]byte)(sig), &s, (*[64]byte)(tr))
		},
		verifyMessagePrepared: func(ppk []uint64, msg, ctx, sig, tr []byte) uint32 {
			var s [6272]uint64
			return mldsa.MLDSA65VerifyMessagePreparedMatrixAuto((*[4856]uint64)(ppk), msg, ctx, (*[3309]byte)(sig), &s, (*[64]byte)(tr))
		},
	}
}

func mldsa87() dsa {
	return dsa{
		name: "ML-DSA-87", n: "87", pk: 2592, sk: 4896, sig: 4627, ppk: 8520, psk: 8808,
		keygen: func(seed, pk, sk []byte) uint32 {
			var s [11392]uint64
			return mldsa.MLDSA87KeygenAuto((*[32]byte)(seed), (*[2592]byte)(pk), (*[4896]byte)(sk), &s)
		},
		pkTr: func(pk, tr []byte) {
			var s [176]uint64
			mldsa.MLDSA87PkTrAuto((*[2592]byte)(pk), (*[64]byte)(tr), &s)
		},
		preparePk: func(pk []byte, ppk []uint64) {
			var s [1664]uint64
			mldsa.MLDSA87PrepareVerifyingKeyMatrixAuto((*[2592]byte)(pk), (*[8520]uint64)(ppk), &s)
		},
		prepareSk: func(sk []byte, psk []uint64) {
			var s [1664]uint64
			mldsa.MLDSA87PrepareSigningKeyMatrixAuto((*[4896]byte)(sk), (*[8808]uint64)(psk), &s)
		},
		sign: func(sk, mu, rnd, sig []byte) uint32 {
			var s [16256]uint64
			return mldsa.MLDSA87SignAuto((*[4896]byte)(sk), (*[64]byte)(mu), (*[32]byte)(rnd), (*[4627]byte)(sig), &s)
		},
		signPrepared: func(psk []uint64, mu, rnd, sig []byte) uint32 {
			var s [16256]uint64
			return mldsa.MLDSA87SignPreparedMatrixAuto((*[8808]uint64)(psk), (*[64]byte)(mu), (*[32]byte)(rnd), (*[4627]byte)(sig), &s)
		},
		signMessage: func(sk, msg, ctx, rnd, sig []byte) uint32 {
			var s [16384]uint64
			return mldsa.MLDSA87SignMessageAuto((*[4896]byte)(sk), msg, ctx, (*[32]byte)(rnd), (*[4627]byte)(sig), &s)
		},
		signMessagePrepared: func(psk []uint64, msg, ctx, rnd, sig []byte) uint32 {
			var s [16384]uint64
			return mldsa.MLDSA87SignMessagePreparedMatrixAuto((*[8808]uint64)(psk), msg, ctx, (*[32]byte)(rnd), (*[4627]byte)(sig), &s)
		},
		verify: func(pk, mu, sig []byte) uint32 {
			var s [6656]uint64
			return mldsa.MLDSA87VerifyAuto((*[2592]byte)(pk), (*[64]byte)(mu), (*[4627]byte)(sig), &s)
		},
		verifyPrepared: func(ppk []uint64, mu, sig []byte) uint32 {
			var s [6656]uint64
			return mldsa.MLDSA87VerifyPreparedMatrixAuto((*[8520]uint64)(ppk), (*[64]byte)(mu), (*[4627]byte)(sig), &s)
		},
		verifyMessage: func(pk, msg, ctx, sig, tr []byte) uint32 {
			var s [6784]uint64
			return mldsa.MLDSA87VerifyMessageCachedAuto((*[2592]byte)(pk), msg, ctx, (*[4627]byte)(sig), &s, (*[64]byte)(tr))
		},
		verifyMessagePrepared: func(ppk []uint64, msg, ctx, sig, tr []byte) uint32 {
			var s [6784]uint64
			return mldsa.MLDSA87VerifyMessagePreparedMatrixAuto((*[8520]uint64)(ppk), msg, ctx, (*[4627]byte)(sig), &s, (*[64]byte)(tr))
		},
	}
}

func dsas() []dsa { return []dsa{mldsa44(), mldsa65(), mldsa87()} }

// generate is the key pair of the seed.
func (d dsa) generate(t testing.TB, seed []byte) (pk, sk []byte) {
	pk, sk = make([]byte, d.pk), make([]byte, d.sk)
	if r := d.keygen(seed, pk, sk); r != 1 {
		t.Fatalf("%s keygen: %d", d.name, r)
	}
	return pk, sk
}

// tr is H(pk, 64) (FIPS 204 Algorithm 3, line 6), by pkTr.
func (d dsa) tr(pk []byte) []byte {
	tr := make([]byte, 64)
	d.pkTr(pk, tr)
	return tr
}

func (d dsa) preparedPk(pk []byte) []uint64 {
	ppk := make([]uint64, d.ppk)
	d.preparePk(pk, ppk)
	return ppk
}

func (d dsa) preparedSk(sk []byte) []uint64 {
	psk := make([]uint64, d.psk)
	d.prepareSk(sk, psk)
	return psk
}

// mu is μ = H(tr ‖ M′, 64) (FIPS 204 Algorithm 7, line 6) of the formatted
// message M′, as the internal interface's vectors give it.
func mu(tr, mPrime []byte) []byte {
	return sha3.SumSHAKE256(append(bytes.Clone(tr), mPrime...), 64)
}

// signs checks that the key sk, and the key prepared from it, sign μ with the
// randomness rnd as want.
func (d dsa) signs(t testing.TB, id string, sk, mu, rnd, want []byte) {
	sig := make([]byte, d.sig)
	if r := d.sign(sk, mu, rnd, sig); r != 1 || !bytes.Equal(sig, want) {
		t.Errorf("%s sign %s: %d", d.name, id, r)
	}
	sig = make([]byte, d.sig)
	if r := d.signPrepared(d.preparedSk(sk), mu, rnd, sig); r != 1 || !bytes.Equal(sig, want) {
		t.Errorf("%s prepared sign %s: %d", d.name, id, r)
	}
}

// signsMessage checks that the key sk, and the key prepared from it, sign the
// message msg with the context string ctx and the randomness rnd as want.
func (d dsa) signsMessage(t testing.TB, id string, sk, msg, ctx, rnd, want []byte) {
	sig := make([]byte, d.sig)
	if r := d.signMessage(sk, msg, ctx, rnd, sig); r != 1 || !bytes.Equal(sig, want) {
		t.Errorf("%s sign message %s: %d", d.name, id, r)
	}
	sig = make([]byte, d.sig)
	if r := d.signMessagePrepared(d.preparedSk(sk), msg, ctx, rnd, sig); r != 1 || !bytes.Equal(sig, want) {
		t.Errorf("%s prepared sign message %s: %d", d.name, id, r)
	}
}

// verifies checks that pk, and the key prepared from it, verify the signature
// sig of μ as want (1 valid, 0 not).
func (d dsa) verifies(t testing.TB, id string, pk, mu, sig []byte, want uint32) {
	if r := d.verify(pk, mu, sig); r != want {
		t.Errorf("%s verify %s: %d, want %d", d.name, id, r, want)
	}
	if r := d.verifyPrepared(d.preparedPk(pk), mu, sig); r != want {
		t.Errorf("%s prepared verify %s: %d, want %d", d.name, id, r, want)
	}
}

// verifiesMessage checks that pk, and the key prepared from it, verify the
// signature sig of the message msg with the context string ctx as want.
func (d dsa) verifiesMessage(t testing.TB, id string, pk, msg, ctx, sig []byte, want uint32) {
	tr := d.tr(pk)
	if r := d.verifyMessage(pk, msg, ctx, sig, tr); r != want {
		t.Errorf("%s verify message %s: %d, want %d", d.name, id, r, want)
	}
	if r := d.verifyMessagePrepared(d.preparedPk(pk), msg, ctx, sig, tr); r != want {
		t.Errorf("%s prepared verify message %s: %d, want %d", d.name, id, r, want)
	}
}

type acvpDSAKeyGen struct{ Seed, Pk, Sk hexBytes }

// acvpDSAGroup is a group of ACVP's ML-DSA signature vectors.
type acvpDSAGroup[T any] struct {
	ParameterSet       string
	SignatureInterface string
	PreHash            string
	ExternalMu         bool
	Deterministic      bool
	Tests              []T
}

func acvpDSAGroups[T any](t testing.TB, name, set string) []acvpDSAGroup[T] {
	b, err := os.ReadFile(filepath.Join(root, "vectors/nist-acvp", name, "internalProjection.json"))
	if err != nil {
		t.Fatal(err)
	}
	var file struct{ TestGroups []acvpDSAGroup[T] }
	if err := json.Unmarshal(b, &file); err != nil {
		t.Fatal(err)
	}
	var gs []acvpDSAGroup[T]
	for _, g := range file.TestGroups {
		// HashML-DSA is not provided.
		if g.ParameterSet == set && g.PreHash != "preHash" {
			gs = append(gs, g)
		}
	}
	if len(gs) == 0 {
		t.Fatalf("%s: no %s groups", set, name)
	}
	return gs
}

// TestMLDSAKeyGen checks every implementation of key generation on the ACVP
// vectors: the public and private keys of each seed.
// skipped counts a vector of a test, in `k`, and reports whether a run with
// -short leaves it out: such a run tests every 32nd vector, and the run
// without -short tests them all. CI makes the run with -short under SDE, which
// emulates the AVX-512 code many times slower than the CPU runs it, but which
// must still call each function's AVX-512 implementation, the only run that
// covers it; the coverage of the two runs is merged.
func skipped(k *int) bool {
	*k++
	return testing.Short() && (*k-1)%32 != 0
}

func TestMLDSAKeyGen(t *testing.T) { allImplementations(t, "mldsa", testMLDSAKeyGen) }

func testMLDSAKeyGen(t *testing.T) {
	for _, d := range dsas() {
		n := 0
		for _, g := range acvpDSAGroups[acvpDSAKeyGen](t, "ML-DSA-keyGen-FIPS204", d.name) {
			for i, v := range g.Tests {
				pk, sk := d.generate(t, v.Seed)
				if !bytes.Equal(pk, v.Pk) || !bytes.Equal(sk, v.Sk) {
					t.Errorf("%s keygen %d: wrong keys", d.name, i)
				}
				n++
			}
		}
		if n != 25 {
			t.Errorf("%s: %d key generation vectors, not 25", d.name, n)
		}
	}
}

type acvpDSASigGen struct {
	TcID                                     int
	Sk, Message, Context, Mu, Rnd, Signature hexBytes
}

// TestMLDSASigGen checks every implementation of signing, with the private key
// and with the key prepared from it, on the ACVP vectors, deterministic (no
// randomness, 32 zero bytes) and hedged: pure ML-DSA of a message and its
// context string, and the internal interface of μ, given or of M′.
func TestMLDSASigGen(t *testing.T) { allImplementations(t, "mldsa", testMLDSASigGen) }

func testMLDSASigGen(t *testing.T) {
	for _, d := range dsas() {
		k := 0
		n := 0
		for _, g := range acvpDSAGroups[acvpDSASigGen](t, "ML-DSA-sigGen-FIPS204", d.name) {
			for _, v := range g.Tests {
				if skipped(&k) {
					continue
				}
				id := fmt.Sprintf("tcId %d", v.TcID)
				rnd := v.Rnd
				if g.Deterministic {
					rnd = make([]byte, 32)
				}
				switch {
				case g.SignatureInterface == "external":
					d.signsMessage(t, id, v.Sk, v.Message, v.Context, rnd, v.Signature)
				case g.ExternalMu:
					d.signs(t, id, v.Sk, v.Mu, rnd, v.Signature)
				default:
					// tr is the 64 bytes of the private key after ρ and K
					// (FIPS 204 Algorithm 24).
					d.signs(t, id, v.Sk, mu(v.Sk[64:128], v.Message), rnd, v.Signature)
				}
				n++
			}
		}
		if !testing.Short() && n != 90 {
			t.Errorf("%s: %d signing vectors, not 90", d.name, n)
		}
	}
}

type acvpDSASigVer struct {
	TcID                                int
	Pk, Message, Context, Mu, Signature hexBytes
	TestPassed                          bool
}

// TestMLDSASigVer checks every implementation of verification, with the public
// key and with the key prepared from it, on the ACVP vectors: pure ML-DSA of a
// message and its context string, and the internal interface of μ, given or of
// M′, with H(pk) from pkTr.
func TestMLDSASigVer(t *testing.T) { allImplementations(t, "mldsa", testMLDSASigVer) }

func testMLDSASigVer(t *testing.T) {
	for _, d := range dsas() {
		k := 0
		n, passed := 0, 0
		for _, g := range acvpDSAGroups[acvpDSASigVer](t, "ML-DSA-sigVer-FIPS204", d.name) {
			for _, v := range g.Tests {
				if skipped(&k) {
					continue
				}
				id := fmt.Sprintf("tcId %d", v.TcID)
				want := uint32(0)
				if v.TestPassed {
					want = 1
					passed++
				}
				switch {
				case g.SignatureInterface == "external":
					d.verifiesMessage(t, id, v.Pk, v.Message, v.Context, v.Signature, want)
				case g.ExternalMu:
					d.verifies(t, id, v.Pk, v.Mu, v.Signature, want)
				default:
					d.verifies(t, id, v.Pk, mu(d.tr(v.Pk), v.Message), v.Signature, want)
				}
				n++
			}
		}
		if !testing.Short() && (n != 45 || passed == 0 || passed == n) {
			t.Errorf("%s: %d verification vectors, %d passing", d.name, n, passed)
		}
	}
}

// wycheproofDSASign is a test of Wycheproof's MlDsaSign vectors.
type wycheproofDSASign struct {
	TcID                   int
	Msg, Ctx, Mu, Rnd, Sig hexBytes
	Result                 string
	Flags                  []string
}

// TestWycheproofMLDSASignSeed checks every implementation of key generation
// and signing on Wycheproof's mldsa_*_sign_seed_test vectors: of each seed of
// 32 bytes, the public key; of a valid vector, the signature of μ, and of its
// message (hedged with its randomness, or deterministic), which verifies; an
// invalid vector's context string is longer than 255 bytes, which signing and
// verification refuse (2), leaving the signature as it was. A seed of another
// length cannot be passed.
func TestWycheproofMLDSASignSeed(t *testing.T) {
	allImplementations(t, "mldsa", testWycheproofMLDSASignSeed)
}

func testWycheproofMLDSASignSeed(t *testing.T) {
	for _, d := range dsas() {
		k := 0
		var file struct {
			TestGroups []struct {
				PrivateSeed, PublicKey hexBytes
				Tests                  []wycheproofDSASign
			}
		}
		wycheproof(t, fmt.Sprintf("mldsa_%s_sign_seed_test.json", d.n), &file)
		valid, refused := 0, 0
		for _, g := range file.TestGroups {
			if len(g.PrivateSeed) != 32 {
				for _, tc := range g.Tests {
					if tc.Result == "valid" {
						t.Errorf("%s tcId %d: a valid seed of %d bytes", d.name, tc.TcID, len(g.PrivateSeed))
					}
				}
				continue
			}
			pk, sk := d.generate(t, g.PrivateSeed)
			if !bytes.Equal(pk, g.PublicKey) {
				t.Errorf("%s: the public key of a seed", d.name)
			}
			for _, tc := range g.Tests {
				if skipped(&k) {
					continue
				}
				id := fmt.Sprintf("tcId %d", tc.TcID)
				if tc.Result != "valid" {
					d.refusesContext(t, id, pk, sk, tc.Msg, tc.Ctx)
					refused++
					continue
				}
				d.signsVector(t, id, pk, sk, tc)
				valid++
			}
		}
		if !testing.Short() && (valid == 0 || refused == 0) {
			t.Errorf("%s: %d valid and %d refused vectors", d.name, valid, refused)
		}
	}
}

// signsVector checks a valid signing vector of the key pair pk, sk.
func (d dsa) signsVector(t testing.TB, id string, pk, sk []byte, tc wycheproofDSASign) {
	rnd := tc.Rnd
	if rnd == nil {
		rnd = make([]byte, 32)
	}
	d.signs(t, id, sk, tc.Mu, rnd, tc.Sig)
	d.verifies(t, id, pk, tc.Mu, tc.Sig, 1)
	// Every valid vector gives μ; some (Internal) give no message.
	if tc.Msg != nil {
		d.signsMessage(t, id, sk, tc.Msg, tc.Ctx, rnd, tc.Sig)
		d.verifiesMessage(t, id, pk, tc.Msg, tc.Ctx, tc.Sig, 1)
	}
}

// refusesContext checks that signing and verification refuse the context
// string ctx, longer than 255 bytes, and leave the signature as it was.
func (d dsa) refusesContext(t testing.TB, id string, pk, sk, msg, ctx []byte) {
	if len(ctx) <= 255 {
		t.Fatalf("%s %s: an invalid vector with a context string of %d bytes", d.name, id, len(ctx))
	}
	for _, f := range []func(sig []byte) uint32{
		func(sig []byte) uint32 { return d.signMessage(sk, msg, ctx, make([]byte, 32), sig) },
		func(sig []byte) uint32 {
			return d.signMessagePrepared(d.preparedSk(sk), msg, ctx, make([]byte, 32), sig)
		},
		func(sig []byte) uint32 { return d.verifyMessage(pk, msg, ctx, sig, d.tr(pk)) },
		func(sig []byte) uint32 { return d.verifyMessagePrepared(d.preparedPk(pk), msg, ctx, sig, d.tr(pk)) },
	} {
		sig := bytes.Repeat([]byte{0xa5}, d.sig)
		if r := f(sig); r != 2 || !bytes.Equal(sig, bytes.Repeat([]byte{0xa5}, d.sig)) {
			t.Errorf("%s %s: a context string of %d bytes: %d", d.name, id, len(ctx), r)
		}
	}
}

// TestWycheproofMLDSASignNoSeed checks every implementation of signing on
// Wycheproof's mldsa_*_sign_noseed_test vectors, of expanded private keys,
// which the functions take: a valid vector's signature, as of a seed's key.
// An invalid vector's key is of a length that cannot be passed, or one no key
// generation writes, which the functions do not take (their documentation:
// `sk` must have been written by keygen), or its context string is longer
// than 255 bytes, which signing refuses.
func TestWycheproofMLDSASignNoSeed(t *testing.T) {
	allImplementations(t, "mldsa", testWycheproofMLDSASignNoSeed)
}

func testWycheproofMLDSASignNoSeed(t *testing.T) {
	for _, d := range dsas() {
		k := 0
		var file struct {
			TestGroups []struct {
				PrivateKey, PublicKey hexBytes
				Tests                 []wycheproofDSASign
			}
		}
		wycheproof(t, fmt.Sprintf("mldsa_%s_sign_noseed_test.json", d.n), &file)
		valid := 0
		for _, g := range file.TestGroups {
			for _, tc := range g.Tests {
				if skipped(&k) {
					continue
				}
				id := fmt.Sprintf("tcId %d", tc.TcID)
				switch {
				case tc.Result == "valid":
					d.signsVector(t, id, g.PublicKey, g.PrivateKey, tc)
					valid++
				case len(g.PrivateKey) != d.sk || hasFlag(tc.Flags, "InvalidPrivateKey"):
				default:
					d.refusesContext(t, id, g.PublicKey, g.PrivateKey, tc.Msg, tc.Ctx)
				}
			}
		}
		if !testing.Short() && valid == 0 {
			t.Errorf("%s: no valid vectors", d.name)
		}
	}
}

func hasFlag(flags []string, f string) bool {
	for _, g := range flags {
		if g == f {
			return true
		}
	}
	return false
}

// TestWycheproofMLDSAVerify checks every implementation of verification on
// Wycheproof's mldsa_*_verify_test vectors, with the public key and the key
// prepared from it: a valid vector's signature verifies, an invalid one's does
// not (or, of a context string longer than 255 bytes, is refused, 2); a key or
// signature of another length cannot be passed.
func TestWycheproofMLDSAVerify(t *testing.T) {
	allImplementations(t, "mldsa", testWycheproofMLDSAVerify)
}

func testWycheproofMLDSAVerify(t *testing.T) {
	for _, d := range dsas() {
		k := 0
		var file struct {
			TestGroups []struct {
				PublicKey hexBytes
				Tests     []struct {
					TcID          int
					Msg, Ctx, Sig hexBytes
					Result        string
				}
			}
		}
		wycheproof(t, fmt.Sprintf("mldsa_%s_verify_test.json", d.n), &file)
		valid, invalid := 0, 0
		for _, g := range file.TestGroups {
			for _, tc := range g.Tests {
				if skipped(&k) {
					continue
				}
				id := fmt.Sprintf("tcId %d", tc.TcID)
				if len(g.PublicKey) != d.pk || len(tc.Sig) != d.sig {
					if tc.Result == "valid" {
						t.Errorf("%s %s: a valid vector of lengths %d, %d", d.name, id, len(g.PublicKey), len(tc.Sig))
					}
					continue
				}
				want := uint32(0)
				switch {
				case tc.Result == "valid":
					want = 1
					valid++
				case len(tc.Ctx) > 255:
					want = 2
					invalid++
				default:
					invalid++
				}
				d.verifiesMessage(t, id, g.PublicKey, tc.Msg, tc.Ctx, tc.Sig, want)
			}
		}
		if !testing.Short() && (valid == 0 || invalid == 0) {
			t.Errorf("%s: %d valid and %d invalid vectors", d.name, valid, invalid)
		}
	}
}

// TestMLDSARoundTrip checks the functions of every implementation against each
// other, with the keys of the ACVP key generation vectors: a signature of a
// message verifies, with the key and the prepared key, and of μ as of the
// message; a signature with a bit changed, or of another message, does not.
func TestMLDSARoundTrip(t *testing.T) { allImplementations(t, "mldsa", testMLDSARoundTrip) }

func testMLDSARoundTrip(t *testing.T) {
	for _, d := range dsas() {
		for i, v := range acvpDSAGroups[acvpDSAKeyGen](t, "ML-DSA-keyGen-FIPS204", d.name)[0].Tests[:4] {
			id := fmt.Sprintf("key %d", i)
			pk, sk := d.generate(t, v.Seed)
			msg, ctx, rnd := []byte("message"), []byte("context"), bytes.Repeat([]byte{byte(i)}, 32)
			sig := make([]byte, d.sig)
			if r := d.signMessage(sk, msg, ctx, rnd, sig); r != 1 {
				t.Fatalf("%s sign %s: %d", d.name, id, r)
			}
			d.signsMessage(t, id, sk, msg, ctx, rnd, sig)
			d.verifiesMessage(t, id, pk, msg, ctx, sig, 1)
			// μ of the formatted message 0 ‖ |ctx| ‖ ctx ‖ M (Algorithm 2, line 10).
			m := mu(d.tr(pk), append(append([]byte{0, byte(len(ctx))}, ctx...), msg...))
			d.signs(t, id, sk, m, rnd, sig)
			d.verifies(t, id, pk, m, sig, 1)
			bad := bytes.Clone(sig)
			bad[i] ^= 1
			d.verifiesMessage(t, id, pk, msg, ctx, bad, 0)
			d.verifies(t, id, pk, m, bad, 0)
			d.verifiesMessage(t, id, pk, []byte("other"), ctx, sig, 0)
		}
	}
}

// mldsaRuns is key generation, signing (of a message and of μ, with the
// private key and the prepared key) and verification of each parameter set on
// its first ACVP vectors, for the tests of what Go's ABI asks of the code
// (TestCPUProfile, …).
func mldsaRuns(t testing.TB) []run {
	var rs []run
	ds := dsas()
	if testing.Short() {
		// ML-DSA-44's alone (see skipped): the tests that repeat these runs
		// check how the code runs in Go, not each function's results, which
		// the tests of the vectors check with every set.
		ds = ds[:1]
	}
	for _, d := range ds {
		k := acvpDSAGroups[acvpDSAKeyGen](t, "ML-DSA-keyGen-FIPS204", d.name)[0].Tests[0]
		var gen, genMu acvpDSASigGen
		for _, g := range acvpDSAGroups[acvpDSASigGen](t, "ML-DSA-sigGen-FIPS204", d.name) {
			if g.Deterministic && g.SignatureInterface == "external" {
				gen = g.Tests[0]
			}
			if g.Deterministic && g.ExternalMu {
				genMu = g.Tests[0]
			}
		}
		var ver acvpDSASigVer
		for _, g := range acvpDSAGroups[acvpDSASigVer](t, "ML-DSA-sigVer-FIPS204", d.name) {
			for _, v := range g.Tests {
				if g.SignatureInterface == "external" && v.TestPassed {
					ver = v
				}
			}
		}
		rnd := make([]byte, 32)
		psk := d.preparedSk(gen.Sk)
		tr := d.tr(ver.Pk)
		rs = append(rs, run{d.name + " keygen", func() string {
			pk, sk := make([]byte, d.pk), make([]byte, d.sk)
			if r := d.keygen(k.Seed, pk, sk); r != 1 || !bytes.Equal(pk, k.Pk) || !bytes.Equal(sk, k.Sk) {
				return "wrong keys"
			}
			return ""
		}}, run{d.name + " sign", func() string {
			sig := make([]byte, d.sig)
			if r := d.signMessage(gen.Sk, gen.Message, gen.Context, rnd, sig); r != 1 || !bytes.Equal(sig, gen.Signature) {
				return "wrong signature"
			}
			return ""
		}}, run{d.name + " sign μ, prepared", func() string {
			sig := make([]byte, d.sig)
			if r := d.signPrepared(d.preparedSk(genMu.Sk), genMu.Mu, rnd, sig); r != 1 || !bytes.Equal(sig, genMu.Signature) {
				return "wrong signature"
			}
			return ""
		}}, run{d.name + " sign, prepared", func() string {
			sig := make([]byte, d.sig)
			if r := d.signMessagePrepared(psk, gen.Message, gen.Context, rnd, sig); r != 1 || !bytes.Equal(sig, gen.Signature) {
				return "wrong signature"
			}
			return ""
		}}, run{d.name + " verify", func() string {
			if r := d.verifyMessage(ver.Pk, ver.Message, ver.Context, ver.Signature, tr); r != 1 {
				return "refused"
			}
			return ""
		}})
	}
	return rs
}

// TestMLDSACPUProfile is TestCPUProfile of the ML-DSA functions.
func TestMLDSACPUProfile(t *testing.T) {
	allImplementations(t, "mldsa", func(t *testing.T) { testCPUProfile(t, mldsaRuns) })
}

// TestMLDSAConcurrentGC is TestConcurrentGC of the ML-DSA functions.
func TestMLDSAConcurrentGC(t *testing.T) {
	allImplementations(t, "mldsa", func(t *testing.T) { testConcurrentGC(t, mldsaRuns) })
}

// TestMLDSAStackDepth is TestStackDepth of the ML-DSA functions.
func TestMLDSAStackDepth(t *testing.T) {
	allImplementations(t, "mldsa", func(t *testing.T) { testStackDepth(t, mldsaRuns) })
}
