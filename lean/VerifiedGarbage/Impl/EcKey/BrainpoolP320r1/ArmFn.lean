module

public import VerifiedGarbage.Impl.Ecdsa.ArmShared
public import VerifiedGarbage.Impl.EcKey.Compressed.Arm
public import VerifiedGarbage.Impl.EcKey.Compressed.Arm.Decompress
public import VerifiedGarbage.Impl.Ecdsa.BrainpoolP320r1.ArmComb
public import VerifiedGarbage.Impl.Frame.Arm
public import VerifiedGarbage.Impl.Scrub.Arm

/-!
# brainpoolP320r1 public keys on 32-bit ARM, as emitted

`vg_ec_brainpoolp320r1_public_key`, `_compress_public_key` and `_decompress_public_key`,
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

/-- `vg_ec_brainpoolp320r1_public_key`, or with `u` `vg_ec_brainpoolp320r1_public_key_umaal`. -/
def publicKeyBrainpoolP320r1 (u : Bool) : Prog isa :=
  Impl.Frame.Arm.framed 0 (scrubAll 32 24 ((brainpoolp320r1With u).shared 24 0 (brainpoolp320r1With u).fieldFns
    "vg_ec_brainpoolp320r1_public_key_core" (publicKeyBrainpoolP320r1CombWith u)))

/-- `vg_ec_brainpoolp320r1_compress_public_key`, or with `u` its `_umaal` variant. -/
def compressBrainpoolP320r1 (u : Bool) : Prog isa :=
  Impl.Frame.Arm.framed 0 (scrubAll 32 24 ((brainpoolp320r1With u).shared 24 0 (brainpoolp320r1With u).fieldFns
    "vg_ec_brainpoolp320r1_compress_public_key_core" (Impl.EcKey.Compressed.Arm.compress (brainpoolp320r1With u))))

/-- `vg_ec_brainpoolp320r1_decompress_public_key`, or with `u` its `_umaal` variant. -/
def decompressBrainpoolP320r1 (u : Bool) : Prog isa :=
  Impl.Frame.Arm.framed 0 (scrubAll 32 24 ((brainpoolp320r1With u).shared 24 0 (brainpoolp320r1With u).fieldFns
    "vg_ec_brainpoolp320r1_decompress_public_key_core" (Impl.EcKey.Compressed.Arm.decompress (brainpoolp320r1With u))))

end VG.Impl.EcKey.Arm.Fn
