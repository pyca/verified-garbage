module

public import VerifiedGarbage.Impl.Ecdsa.X86

/-! # ECDSA over brainpoolP224r1 on x86 (32-bit): four-word field elements and scalars -/

@[expose] public section

namespace VG.Impl.Ecdsa.X86

open VG.X86

/-- brainpoolP224r1 as the code has it. -/
def brainpoolp224r1 : Cfg where
  n := 4
  C := Spec.BrainpoolP224r1.curve
  SP := Impl.Weierstrass.Mont.brainpoolp224r1p
  SN := Impl.Weierstrass.Mont.brainpoolp224r1n
  divsteps := true
  winCall := true

end VG.Impl.Ecdsa.X86
