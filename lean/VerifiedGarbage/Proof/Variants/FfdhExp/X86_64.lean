module

public import VerifiedGarbage.Proof.Variants.FfdhExp.X86_64.Base
public import VerifiedGarbage.Proof.Variants.FfdhExp.X86_64.Ifma
public import VerifiedGarbage.Proof.Variants.MillerRabin.X86_64

/-! # The implementations of `FfdhExp` on x86-64 -/

@[expose] public section

namespace VG.Proof.Variants.FfdhExp.X86_64

def base : Proof.Ffdh.X86_64.ExpImpl := Proof.Variants.FfdhExp.X86_64.Base.variant

def ifma : Proof.Ffdh.X86_64.ExpImpl := Proof.Variants.FfdhExp.X86_64.Ifma.variant

/-- Every implementation, best first: each function generic over them is
emitted with each (the registration files that import this), and its
dispatcher tries them in this order. -/
def variants := [ifma, base]

/-- The arithmetic and the exponentiation of each instance of the domain
operations, best first: the vector exponentiation only with the BMI2 and ADX
arithmetic, as every CPU with AVX-512 IFMA has both. -/
def domainVariants : List (Proof.MillerRabin.X86_64.RoundImpl × Proof.Ffdh.X86_64.ExpImpl) :=
  variants.flatMap fun e => (MillerRabin.X86_64.arithVariants.filter fun v =>
    e.features.isEmpty || !v.features.isEmpty).map fun v => (v, e)

end VG.Proof.Variants.FfdhExp.X86_64
