module

public import VerifiedGarbage.Impl.Ecdsa.PPC64LE

/-! # ECDSA over brainpoolP224r1 on PPC64LE: four-word field elements and scalars -/

@[expose] public section

namespace VG.Impl.Ecdsa.PPC64LE

open VG.PPC64LE

/-- brainpoolP224r1 as the code has it. -/
def brainpoolp224r1 : Cfg := ⟨4, Spec.BrainpoolP224r1.curve, Impl.Weierstrass.Mont.brainpoolp224r1p, Impl.Weierstrass.Mont.brainpoolp224r1n, none, "VG_BRAINPOOLP224R1_FRAME_CONSTS"⟩


end VG.Impl.Ecdsa.PPC64LE
