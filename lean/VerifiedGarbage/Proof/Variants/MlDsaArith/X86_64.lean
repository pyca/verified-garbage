module

public import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.BackendAvx2
public import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.Backend
public import VerifiedGarbage.Proof.MlDsa.X86_64.PreparedKey.Scrub

/-! # The implementations of `MlDsaArith` on x86-64 -/

@[expose] public section

namespace VG.Proof.Variants.MlDsaArith.X86_64

def avx2 : Proof.MlDsa.X86_64.ArithImpl := .avx2

def avx512 : Proof.MlDsa.X86_64.ArithImpl := .avx512

def avx512Ntt : Proof.MlDsa.X86_64.ArithImpl := .avx512Ntt

def sse2 : Proof.MlDsa.X86_64.ArithImpl := .sse2

/-- The implementations for functions that spend little of their time in the
transforms (key generation), best first: each is emitted with each (the
registration files that import this), and its dispatcher tries them in this
order. The 512-bit multiplications of `avx512Ntt`'s transforms lower the clock
of some Intel CPUs, where key generation takes longer with them. -/
def variants := [avx512, avx2, sse2]

/-- Those for signing and verification, best first. -/
def transformVariants := [avx512Ntt, avx2, sse2]

/-- The implementations of the arithmetic but the samplers, best first: those
of `variants` but `avx512`, which differs from `avx2` only in its samplers
(`rej8`, `expandMask4`), for the functions that call no sampler (the
preparation of keys; their instances for `avx512` would be `avx2`'s), each
with the residue analysis of those functions over it. -/
def samplerFreeVariants : List Proof.MlDsa.X86_64.PreparedKey.Scrub.PrepImpl :=
  [Proof.MlDsa.X86_64.PreparedKey.Scrub.avx2, Proof.MlDsa.X86_64.PreparedKey.Scrub.sse2]

end VG.Proof.Variants.MlDsaArith.X86_64
