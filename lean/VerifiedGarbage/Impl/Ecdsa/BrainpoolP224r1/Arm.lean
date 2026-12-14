module

public import VerifiedGarbage.Impl.Ecdsa.Arm

/-! # ECDSA over brainpoolP224r1 on 32-bit ARM: four-word field elements and scalars -/

@[expose] public section

namespace VG.Impl.Ecdsa.Arm

open VG.Arm

/-- brainpoolP224r1 as the code has it, its field multiplications by
`vg_brainpoolp224r1_mul_mod_<p|n>_umaal` if `u`. -/
def brainpoolp224r1With (u : Bool) : Cfg :=
  ⟨4, Spec.BrainpoolP224r1.curve, Impl.Weierstrass.Mont.brainpoolp224r1p, Impl.Weierstrass.Mont.brainpoolp224r1n,
    some Impl.Weierstrass.Mul.brainpoolp224r1, u, "VG_BRAINPOOLP224R1_FRAME_CONSTS", true⟩

/-- brainpoolP224r1 as the code has it. -/
def brainpoolp224r1 : Cfg := brainpoolp224r1With false

/-- `vg_ecdsa_brainpoolp224r1_sign`. -/
def signBrainpoolP224r1 : Prog isa := brainpoolp224r1.sign

/-- `vg_brainpoolp224r1_mul`, or with `u` `vg_brainpoolp224r1_mul_umaal`. -/
def mulBrainpoolP224r1With (u : Bool) : Prog isa := (brainpoolp224r1With u).mulFn

/-- `vg_brainpoolp224r1_mul`. -/
def mulBrainpoolP224r1 : Prog isa := mulBrainpoolP224r1With false

/-- `vg_brainpoolp224r1_mul_umaal`. -/
def mulBrainpoolP224r1U : Prog isa := mulBrainpoolP224r1With true

/-- `vg_brainpoolp224r1_mul_public`, or with `u` `vg_brainpoolp224r1_mul_public_umaal`. -/
def mulPubBrainpoolP224r1With (u : Bool) : Prog isa := (brainpoolp224r1With u).pubFn

/-- `vg_brainpoolp224r1_mul_public`. -/
def mulPubBrainpoolP224r1 : Prog isa := mulPubBrainpoolP224r1With false

/-- `vg_brainpoolp224r1_mul_public_umaal`. -/
def mulPubBrainpoolP224r1U : Prog isa := mulPubBrainpoolP224r1With true

end VG.Impl.Ecdsa.Arm
