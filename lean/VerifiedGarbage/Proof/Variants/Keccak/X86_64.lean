module

public import VerifiedGarbage.Proof.Sha3.X86_64.Scrub
public import VerifiedGarbage.Proof.Variants.Keccak.X86_64.Avx512
public import VerifiedGarbage.Proof.Variants.Keccak.X86_64.Bmi2
public import VerifiedGarbage.Proof.Variants.Keccak.X86_64.Lines

/-! # The implementations of `Keccak` on x86-64 -/

@[expose] public section

namespace VG.Proof.Variants.Keccak.X86_64

def scalar : Proof.Sha3.X86_64.Scrub.Variant := Proof.Sha3.X86_64.Scrub.Variant.scalar

def avx512 : Proof.Sha3.X86_64.Scrub.Variant := Proof.Variants.Keccak.X86_64.Avx512.variant

def lines : Proof.Sha3.X86_64.Scrub.Variant := Proof.Variants.Keccak.X86_64.Lines.variant

def bmi2 : Proof.Sha3.X86_64.Scrub.Variant := Proof.Variants.Keccak.X86_64.Bmi2.variant

/-- Every implementation, best first: each function generic over them is
emitted with each (the registration files that import this), and its
dispatcher tries them in this order. -/
def variants := [lines, avx512, bmi2, scalar]

/-- The implementations that every CPU with their features may run, best
first: those of `variants` with no microarchitecture they are kept off
(`notWith`): those a caller may choose by CPU features alone. -/
def anyCpu := variants.filter (·.callee.notWith.isEmpty)

end VG.Proof.Variants.Keccak.X86_64
