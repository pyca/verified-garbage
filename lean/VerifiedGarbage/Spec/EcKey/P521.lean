module

public import VerifiedGarbage.Spec.EcKey.Compressed.Contract
public import VerifiedGarbage.Spec.EcKey.Generic
public import VerifiedGarbage.Spec.EcKey.Validate
public import VerifiedGarbage.Spec.P521

/-!
# P-521 keys: the contracts, on every target

**Trusted** (as every file in `Spec/`). The `Instance` of P-521
(`Spec/P521.lean`): `vg_ec_p521_public_key`, in the module `ec_p521`, with
8 KiB of working space (`EcKey.scratchWords`), 24 KiB (`wideScratchWords`)
on a target with an implementation that needs it, or 5,952 bytes
(`compactScratchWords`) on one whose implementations need no more. Each
target's registrations pick one of the three for all its implementations, and
the function's signature on that target states it. The functions on public
points take 8 KiB, or 4 KiB (`pointScratchWords`), likewise.
-/

@[expose] public section

namespace VG.Spec.EcKey.P521

/-- P-521. -/
def inst : Instance where
  curve := Spec.P521.curve
  name := "p521"
  title := "P-521"

/-- The longer working space of `vg_ec_p521_public_key` in `u64`s. -/
def wideScratchWords : Nat := 3072

/-- The shorter working space of `vg_ec_p521_public_key` in `u64`s. -/
def compactScratchWords : Nat := 744

/-- 4 KiB of working space, in `u64`s, for a target whose implementations of
the functions on public points (validation, compression and decompression) all
need no more. -/
def pointScratchWords : Nat := 512

/-- `vg_ec_p521_public_key`, with `words` `u64`s of working space. -/
def publicKeyApi (words : Nat := scratchWords) : Api := inst.publicKeyApi words

/-- `vg_ec_p521_validate_public_key`, with `words` `u64`s of working space. -/
def validatePublicKeyApi (words : Nat := scratchWords) : Api := inst.validatePublicKeyApiWith words

/-- `vg_ec_p521_compress_public_key`, with `words` `u64`s of working space. -/
def compressPublicKeyApi (words : Nat := scratchWords) : Api := inst.compressPublicKeyApiWith words

/-- `vg_ec_p521_decompress_public_key`, with `words` `u64`s of working space. -/
def decompressPublicKeyApi (words : Nat := scratchWords) : Api := inst.decompressPublicKeyApiWith words

end VG.Spec.EcKey.P521
