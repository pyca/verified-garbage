module

public import VerifiedGarbage.Impl.Ecdh.BrainpoolP256r1.Arm
public import VerifiedGarbage.Impl.Frame.Arm
public import VerifiedGarbage.Impl.Scrub.Arm

/-!
# ECDH over brainpoolP256r1 on 32-bit ARM, as emitted

`vg_ecdh_brainpoolp256r1` and its `_umaal` variant: each one's code, which has
no frames, then the instructions that set the registers a callee may change,
but the result, and the flags to constants (`Impl.Scrub.Arm.scrub`). Each runs in a frame that holds its frame
record and copies of its stack arguments (`Impl.Frame.Arm.framed`).
-/

@[expose] public section

namespace VG.Impl.Ecdh.Arm.Fn

open VG.Arm VG.Impl.Scrub.Arm

/-- `vg_ecdh_brainpoolp256r1`. -/
def exchangeBrainpoolP256r1 : Prog isa := Impl.Frame.Arm.framed 0 (scrub 32 Impl.Ecdh.Arm.exchangeBrainpoolP256r1)

/-- `vg_ecdh_brainpoolp256r1_umaal`. -/
def exchangeBrainpoolP256r1U : Prog isa := Impl.Frame.Arm.framed 0 (scrub 32 Impl.Ecdh.Arm.exchangeBrainpoolP256r1U)

end VG.Impl.Ecdh.Arm.Fn
