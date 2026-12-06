module

public import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.BackendAvx2
public import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.Backend
public import VerifiedGarbage.Proof.MlDsa.X86_64.PreparedKey.Scrub
public import VerifiedGarbage.Proof.Variants.Keccak.X86_64

/-! # The implementations of `MlDsaArith` on x86-64

And the pairs of one of them and an implementation of Keccak-f[1600] that
key generation, signing and verification are emitted for (`withKeccak`). -/

@[expose] public section

namespace VG.Proof.Variants.MlDsaArith.X86_64

def avx2 : Proof.MlDsa.X86_64.ArithImpl := .avx2

def avx512 : Proof.MlDsa.X86_64.ArithImpl := .avx512

def sse2 : Proof.MlDsa.X86_64.ArithImpl := .sse2

/-- Every implementation, best first: each function generic over them is
emitted with each (the registration files that import this), and its
dispatcher tries them in this order. -/
def variants := [avx512, avx2, sse2]

/-- The implementations for the functions that call no sampler (the preparation
of keys), best first, each with the residue analysis of those functions over
it: those of `variants` but `avx512`, which would speed up only their
transforms, a small part of using a prepared key, for twice their code. -/
def samplerFreeVariants : List Proof.MlDsa.X86_64.PreparedKey.Scrub.PrepImpl :=
  [Proof.MlDsa.X86_64.PreparedKey.Scrub.avx2, Proof.MlDsa.X86_64.PreparedKey.Scrub.sse2]

/-- The pairs of an implementation and a Keccak-f[1600] permutation that key
generation, signing and verification are emitted for, best first: each
implementation with the permutation of its suffix, or the baseline permutation
where there is none.
The AVX-512 permutation needs only features the `_avx512` arithmetic needs
too. -/
def withKeccak : List (Proof.MlDsa.X86_64.ArithImpl × Proof.Sha3.X86_64.Scrub.Variant) :=
  variants.map fun v =>
    (v, (Proof.Variants.Keccak.X86_64.variants.find? (·.callee.suffix == v.code.sfx)).getD
      Proof.Variants.Keccak.X86_64.scalar)

end VG.Proof.Variants.MlDsaArith.X86_64
