module

public import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.BackendAvx2
public import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.Backend
public import VerifiedGarbage.Proof.MlDsa.X86_64.PreparedKey.Scrub

/-! # The implementations of `MlDsaArith` on x86-64 -/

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

end VG.Proof.Variants.MlDsaArith.X86_64
