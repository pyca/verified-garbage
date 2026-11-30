module

public import VerifiedGarbage.Impl.Ecdh.Arm
public import VerifiedGarbage.Impl.Ecdsa.BrainpoolP224r1.Arm

/-! # ECDH over brainpoolP224r1 on 32-bit ARM: four-word field elements and scalars -/

@[expose] public section

namespace VG.Impl.Ecdh.Arm

open VG.Arm

/-- `vg_ecdh_brainpoolp224r1`, or with `u` `vg_ecdh_brainpoolp224r1_umaal`. -/
def exchangeBrainpoolP224r1With (u : Bool) : Prog isa := Cfg.exchange (Impl.Ecdsa.Arm.brainpoolp224r1With u)

/-- `vg_ecdh_brainpoolp224r1`. -/
def exchangeBrainpoolP224r1 : Prog isa := exchangeBrainpoolP224r1With false

/-- `vg_ecdh_brainpoolp224r1_umaal`. -/
def exchangeBrainpoolP224r1U : Prog isa := exchangeBrainpoolP224r1With true

end VG.Impl.Ecdh.Arm
