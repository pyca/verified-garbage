module

public import VerifiedGarbage.Proof.SlhDsa.X86_64.Thash4Sha2Impls
public import VerifiedGarbage.Proof.SlhDsa.X86_64.ScrubKeyGenSha2
public import VerifiedGarbage.Proof.Variants.Sha256Compress.X86_64

/-! # The implementations of `SlhDsaSha2` on x86-64 -/

@[expose] public section

namespace VG.Proof.Variants.SlhDsaSha2.X86_64

open VG.Proof.SlhDsa.X86_64

/-- The baseline: SHA2's `thash4` and the hashes of the key and the message
with the scalar compression function. -/
def base : Sha2Impl :=
  ⟨Thash4Sha2.base16, Proof.Variants.Sha256Compress.X86_64.scalar, by decide,
    Proof.Variants.Sha256Compress.X86_64.scalar.side⟩

/-- The SHA extensions: SHA2's `thash4` and the hashes of the key and the
message with their compression function. -/
def shani : Sha2Impl :=
  ⟨Thash4Sha2.shani16, Proof.Variants.Sha256Compress.X86_64.shaNi, by decide,
    Proof.Variants.Sha256Compress.X86_64.shaNi.side⟩

/-- Every implementation, best first: each function generic over them is
emitted with each (the registration files that import this), and its
dispatcher tries them in this order. -/
def variants : List Sha2Impl := [shani, base]

end VG.Proof.Variants.SlhDsaSha2.X86_64
