module

public import VerifiedGarbage.Proof.SlhDsa.X86.Thash4Impls

/-! # The implementations of `SlhDsaThash4` on x86 (32-bit) -/

@[expose] public section

namespace VG.Proof.Variants.SlhDsaThash4.X86

open VG.Proof.SlhDsa.X86

/-- Every implementation of SHAKE's `thash4` for outputs of 16 bytes, best
first: each function generic over them is emitted with each (the
registration files that import this), and its dispatcher tries them in this
order. -/
def variants16 : List (Thash4Impl .shake 16) := [base16]

/-- For outputs of 32 bytes, best first. -/
def variants32 : List (Thash4Impl .shake 32) := [base32]

end VG.Proof.Variants.SlhDsaThash4.X86
