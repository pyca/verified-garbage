module

public import VerifiedGarbage.Impl.Dsa.AArch64.Generation.ProbablePrime

/-! Test a candidate directly from its saved big-endian byte buffer. -/
@[expose] public section
namespace VG.Impl.Dsa.AArch64.Generation
open VG VG.AArch64 VG.Impl.Bignum.AArch64 VG.Impl.Rsa.AArch64

def primeBytes (mul : Nat → Nat → Nat → Prog isa) (roundCode : List (Prog isa)) : Prog isa :=
  .seq (seqs (Keys.loadA 0 20 VG.Impl.RsaKeyGen.AArch64.Candidate.kUsedP)) (probablePrime mul roundCode)

/-- `primeBytes`, called: it is the same code for every size, whose widths are
in the header. The link register is the caller's to keep. -/
def primeBytesCall (mul : Nat → Nat → Nat → Prog isa) (roundCode : List (Prog isa)) : Prog isa :=
  .call "vg_dsa_prime_bytes" (primeBytes mul roundCode)

end VG.Impl.Dsa.AArch64.Generation
