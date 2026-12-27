module

public import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.BackendAvx2
public import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.Backend
public import VerifiedGarbage.Proof.Variants.Keccak.X86_64

/-! # The implementations of `MlDsaArith` on x86-64

And the pairs of one of them and an implementation of Keccak-f[1600] that
key generation, signing and verification are emitted for (`withKeccak`). -/

@[expose] public section

namespace VG.Proof.Variants.MlDsaArith.X86_64

def avx2 : Proof.MlDsa.X86_64.ArithImpl := .avx2

def avx512 : Proof.MlDsa.X86_64.ArithImpl := .avx512

/-- `avx512` with a faster sampler of the secrets, for key generation alone. -/
def vbmi2 : Proof.MlDsa.X86_64.ArithImpl := .vbmi2

def sse2 : Proof.MlDsa.X86_64.ArithImpl := .sse2

/-- Every implementation, best first: each function generic over them is
emitted with each (the registration files that import this), and its
dispatcher tries them in this order. -/
def variants := [avx512, avx2, sse2]

/-- The pairs of an implementation and a Keccak-f[1600] permutation that key
generation, signing and verification are emitted for, best first. The AVX-512
permutation needs only features the `_avx512` arithmetic needs too. The
`_avx2` functions need BMI1 and BMI2 for theirs, which the CPUs we know of with
AVX2 have. -/
def withKeccak : List (Proof.MlDsa.X86_64.ArithImpl × Proof.Sha3.X86_64.Scrub.Variant) :=
  [(avx512, Proof.Variants.Keccak.X86_64.avx512), (avx2, Proof.Variants.Keccak.X86_64.bmi2),
    (sse2, Proof.Variants.Keccak.X86_64.scalar)]

/-- Those that key generation is emitted for, best first, each with the
suffix that tells its functions from those of the same implementation with
another permutation: `_lines` for SHA-3's lines Keccak, which some
microarchitectures never choose (`notWith`), and whose functions share all
of their code with the `_avx512` permutation's but their entries. -/
def keyGen : List (Proof.MlDsa.X86_64.ArithImpl × Proof.Sha3.X86_64.Scrub.Variant × String) :=
  [(vbmi2, Proof.Variants.Keccak.X86_64.lines, "_lines"), (vbmi2, Proof.Variants.Keccak.X86_64.avx512, ""),
    (avx512, Proof.Variants.Keccak.X86_64.lines, "_lines"), (avx512, Proof.Variants.Keccak.X86_64.avx512, ""),
    (avx2, Proof.Variants.Keccak.X86_64.bmi2, ""), (sse2, Proof.Variants.Keccak.X86_64.scalar, "")]

/-- Those that verification is emitted for, best first, with their suffixes
as in `keyGen`. -/
def verify : List (Proof.MlDsa.X86_64.ArithImpl × Proof.Sha3.X86_64.Scrub.Variant × String) :=
  (avx512, Proof.Variants.Keccak.X86_64.lines, "_lines") :: withKeccak.map fun (v, k) => (v, k, "")

end VG.Proof.Variants.MlDsaArith.X86_64
