//go:build (amd64 || arm64) && !purego

package nistec_test

import (
	"crypto/ecdh"
	"crypto/ecdsa"
	"crypto/elliptic"
	"crypto/rand"
	"crypto/sha512"
	"testing"
)

// The benchmarks measure each function's every implementation this CPU has
// (forEachImplementation), next to Go's own (crypto/ecdh, crypto/ecdsa), on
// the first CDH vector's keys, as the Rust benchmarks measure OpenSSL's.

// benchCurve is a curve's functions (curve) with Go's equivalents.
type benchCurve struct {
	curve
	ecdh  ecdh.Curve
	ecdsa elliptic.Curve
}

func benchCurves() []benchCurve {
	return []benchCurve{
		{p384(), ecdh.P384(), elliptic.P384()},
		{p521(), ecdh.P521(), elliptic.P521()},
	}
}

// eachImplementation runs f as a sub-benchmark of each implementation this
// CPU has, then f of Go's own as "go".
func eachImplementation(b *testing.B, f, std func(*testing.B)) {
	forEachImplementation(func(name string, chosen bool) {
		if chosen {
			b.Run(name, f)
		}
	})
	b.Run("go", std)
}

func BenchmarkPublicKey(b *testing.B) {
	for _, c := range benchCurves() {
		v := cdhVectors(b, c.name, c.size)[0]
		b.Run(c.name, func(b *testing.B) {
			out := make([]byte, 1+2*c.size)
			eachImplementation(b, func(b *testing.B) {
				for b.Loop() {
					c.publicKey(out, v.d)
				}
			}, func(b *testing.B) {
				for b.Loop() {
					if _, err := c.ecdh.NewPrivateKey(v.d); err != nil {
						b.Fatal(err)
					}
				}
			})
		})
	}
}

func BenchmarkECDH(b *testing.B) {
	for _, c := range benchCurves() {
		v := cdhVectors(b, c.name, c.size)[0]
		b.Run(c.name, func(b *testing.B) {
			out := make([]byte, c.size)
			priv, err := c.ecdh.NewPrivateKey(v.d)
			if err != nil {
				b.Fatal(err)
			}
			peer, err := c.ecdh.NewPublicKey(v.peer)
			if err != nil {
				b.Fatal(err)
			}
			eachImplementation(b, func(b *testing.B) {
				for b.Loop() {
					c.curve.ecdh(out, v.d, v.peer)
				}
			}, func(b *testing.B) {
				for b.Loop() {
					if _, err := priv.ECDH(peer); err != nil {
						b.Fatal(err)
					}
				}
			})
		})
	}
}

func BenchmarkVerify(b *testing.B) {
	for _, c := range benchCurves() {
		v := cdhVectors(b, c.name, c.size)[0]
		b.Run(c.name, func(b *testing.B) {
			priv, err := ecdsa.ParseRawPrivateKey(c.ecdsa, v.d)
			if err != nil {
				b.Fatal(err)
			}
			pub, err := priv.PublicKey.Bytes()
			if err != nil {
				b.Fatal(err)
			}
			digest := sha512.Sum384([]byte("verified-garbage"))
			r, s, err := ecdsa.Sign(rand.Reader, priv, digest[:])
			if err != nil {
				b.Fatal(err)
			}
			sig := make([]byte, 2*c.size)
			r.FillBytes(sig[:c.size])
			s.FillBytes(sig[c.size:])
			asn1, err := ecdsa.SignASN1(rand.Reader, priv, digest[:])
			if err != nil {
				b.Fatal(err)
			}
			if c.verify(pub, digest[:], sig) != 1 {
				b.Fatal("the signature does not verify")
			}
			eachImplementation(b, func(b *testing.B) {
				for b.Loop() {
					c.verify(pub, digest[:], sig)
				}
			}, func(b *testing.B) {
				for b.Loop() {
					if !ecdsa.VerifyASN1(&priv.PublicKey, digest[:], asn1) {
						b.Fatal("the signature does not verify")
					}
				}
			})
		})
	}
}
