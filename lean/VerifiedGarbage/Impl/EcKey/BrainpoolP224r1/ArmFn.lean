module

public import VerifiedGarbage.Impl.Ecdsa.BrainpoolP224r1.ArmComb
public import VerifiedGarbage.Impl.EcKey.Compressed.Arm
public import VerifiedGarbage.Impl.EcKey.Compressed.Arm.Decompress
public import VerifiedGarbage.Impl.Scrub.Arm

/-!
# brainpoolP224r1 public keys on 32-bit ARM, as emitted

`vg_ec_brainpoolp224r1_public_key`, `_compress_public_key` and `_decompress_public_key`,
with and without `umaal`: each one's code, which has no frames, then the
instructions that set the registers a callee may change, but the result, and
the flags to constants (`Impl.Scrub.Arm.scrub`).
-/

@[expose] public section

namespace VG.Impl.EcKey.Arm.Fn

open VG.Arm VG.Impl.Scrub.Arm

/-- `vg_ec_brainpoolp224r1_public_key`. -/
def publicKeyBrainpoolP224r1 : Prog isa := scrub 32 Impl.Ecdsa.Arm.publicKeyBrainpoolP224r1Comb

/-- `vg_ec_brainpoolp224r1_public_key_umaal`. -/
def publicKeyBrainpoolP224r1U : Prog isa := scrub 32 Impl.Ecdsa.Arm.publicKeyBrainpoolP224r1CombU

/-- `vg_ec_brainpoolp224r1_compress_public_key`. -/
def compressBrainpoolP224r1 : Prog isa := scrub 32 (Impl.EcKey.Compressed.Arm.compress Impl.Ecdsa.Arm.brainpoolp224r1)

/-- `vg_ec_brainpoolp224r1_compress_public_key_umaal`. -/
def compressBrainpoolP224r1U : Prog isa :=
  scrub 32 (Impl.EcKey.Compressed.Arm.compress (Impl.Ecdsa.Arm.brainpoolp224r1With true))

/-- `vg_ec_brainpoolp224r1_decompress_public_key`. -/
def decompressBrainpoolP224r1 : Prog isa := scrub 32 (Impl.EcKey.Compressed.Arm.decompress Impl.Ecdsa.Arm.brainpoolp224r1)

/-- `vg_ec_brainpoolp224r1_decompress_public_key_umaal`. -/
def decompressBrainpoolP224r1U : Prog isa :=
  scrub 32 (Impl.EcKey.Compressed.Arm.decompress (Impl.Ecdsa.Arm.brainpoolp224r1With true))

end VG.Impl.EcKey.Arm.Fn
