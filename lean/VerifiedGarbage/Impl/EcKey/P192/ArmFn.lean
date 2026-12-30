module

public import VerifiedGarbage.Impl.Ecdsa.ArmShared
public import VerifiedGarbage.Impl.EcKey.Compressed.Arm
public import VerifiedGarbage.Impl.EcKey.Compressed.Arm.Decompress
public import VerifiedGarbage.Impl.Ecdsa.P192.ArmComb
public import VerifiedGarbage.Impl.Frame.Arm
public import VerifiedGarbage.Impl.Scrub.Arm

/-!
# P-192 public keys on 32-bit ARM, as emitted

`vg_ec_p192_public_key`, `_compress_public_key` and `_decompress_public_key`,
with and without `umaal`: each one's call of the body that both share, which
has no frames, with the addresses of its field operations
(`Impl.Ecdsa.Arm.Cfg.shared`), then the instructions that zero the stack it
used and set the registers a callee may change, but the result, and the flags
to constants (`Impl.Scrub.Arm.scrubAll`). Each runs in a frame that holds its frame
record (`Impl.Frame.Arm.framed`).
-/

@[expose] public section

namespace VG.Impl.EcKey.Arm.Fn

open VG.Arm VG.Impl.Scrub.Arm VG.Impl.Ecdsa.Arm

/-- `vg_ec_p192_public_key`, or with `u` `vg_ec_p192_public_key_umaal`. -/
def publicKeyP192 (u : Bool) : Prog isa :=
  Impl.Frame.Arm.framed 0 (scrubAll 32 24 ((p192With u).shared 24 0 (p192With u).fieldFns
    "vg_ec_p192_public_key_core" (publicKeyP192CombWith u)))

/-- `vg_ec_p192_compress_public_key`, or with `u` its `_umaal` variant. -/
def compressP192 (u : Bool) : Prog isa :=
  Impl.Frame.Arm.framed 0 (scrubAll 32 24 ((p192With u).shared 24 0 (p192With u).fieldFns
    "vg_ec_p192_compress_public_key_core" (Impl.EcKey.Compressed.Arm.compress (p192With u))))

/-- `vg_ec_p192_decompress_public_key`, or with `u` its `_umaal` variant. -/
def decompressP192 (u : Bool) : Prog isa :=
  Impl.Frame.Arm.framed 0 (scrubAll 32 24 ((p192With u).shared 24 0 (p192With u).fieldFns
    "vg_ec_p192_decompress_public_key_core" (Impl.EcKey.Compressed.Arm.decompress (p192With u))))

end VG.Impl.EcKey.Arm.Fn
