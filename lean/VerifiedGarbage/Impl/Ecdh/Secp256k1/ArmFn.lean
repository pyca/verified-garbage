module

public import VerifiedGarbage.Impl.Ecdh.Secp256k1.Arm
public import VerifiedGarbage.Impl.Ecdsa.ArmShared
public import VerifiedGarbage.Impl.Frame.Arm
public import VerifiedGarbage.Impl.Scrub.Arm

/-!
# ECDH over secp256k1 on 32-bit ARM, as emitted

`vg_ecdh_secp256k1` and its `_umaal` variant: each one's call of the body they
share, `vg_ecdh_secp256k1_core`, which has no frames, with the addresses of its
field operations (`Impl.Ecdsa.Arm.Cfg.shared`), then the instructions that
zero the stack it used and set the registers a callee may change, but the
result, and the flags to constants (`Impl.Scrub.Arm.scrubAll`). Each runs in
a frame that holds its frame record (`Impl.Frame.Arm.framed`).
-/

@[expose] public section

namespace VG.Impl.Ecdh.Arm.Fn

open VG.Arm VG.Impl.Scrub.Arm

/-- `vg_ecdh_secp256k1`, or with `u` `vg_ecdh_secp256k1_umaal`. -/
def exchangeSecp256k1 (u : Bool) : Prog isa :=
  Impl.Frame.Arm.framed 0 (scrubAll 32 24 ((Impl.Ecdsa.Arm.secp256k1With u).shared 24 0 (Impl.Ecdsa.Arm.secp256k1With u).fieldFns
    "vg_ecdh_secp256k1_core" (exchangeSecp256k1With u)))

end VG.Impl.Ecdh.Arm.Fn
