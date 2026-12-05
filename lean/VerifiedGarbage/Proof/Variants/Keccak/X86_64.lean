module

public import VerifiedGarbage.Proof.Sha3.X86_64.Scrub

/-! # The implementations of `Keccak` on x86-64 -/

@[expose] public section

namespace VG.Proof.Variants.Keccak.X86_64

def scalar : Proof.Sha3.X86_64.Scrub.Variant := Proof.Sha3.X86_64.Scrub.Variant.scalar

/-- Every implementation, best first: each function generic over them is
emitted with each (the registration files that import this), and its
dispatcher tries them in this order. -/
def variants := [scalar]

end VG.Proof.Variants.Keccak.X86_64
