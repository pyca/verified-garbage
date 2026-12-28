module

public import VerifiedGarbage.Spec.EcKey.Compressed.Contract
public import VerifiedGarbage.Spec.EcKey.Generic
public import VerifiedGarbage.Spec.EcKey.Validate
public import VerifiedGarbage.Spec.P384

/-!
# P-384 keys: the contracts, on every target

**Trusted** (as every file in `Spec/`). The `Instance` of P-384
(`Spec/P384.lean`): `vg_ec_p384_public_key`, in the module `ec_p384`. The
working space of each of P-384's functions is a parameter of its contract, 8 KiB
unless a target's registrations give another: one size for all of that target's
implementations, which the function's signature on that target states.
-/

@[expose] public section

namespace VG.Spec.EcKey.P384

/-- P-384. -/
def inst : Instance where
  curve := Spec.P384.curve
  name := "p384"
  title := "P-384"

/-- 5,984 bytes of working space, in `u64`s, for a target whose
implementations of P-384's functions all need no more. -/
def compactScratchWords : Nat := 748

/-- 6,784 bytes of working space, in `u64`s, for a target whose
implementations of a function all need no more, but more than
`compactScratchWords`. -/
def midScratchWords : Nat := 848

/-- 4 KiB of working space, in `u64`s, for a target whose implementations of
the functions on public points (validation, compression and decompression) all
need no more. -/
def pointScratchWords : Nat := 512

/-- `vg_ec_p384_public_key` on every target, with `words` `u64`s of working space. -/
def publicKeyApi (words : Nat := scratchWords) : Api := inst.publicKeyApi words

/-- `vg_ec_p384_validate_public_key` on every target, with `words` `u64`s of working space. -/
def validatePublicKeyApi (words : Nat := scratchWords) : Api := inst.validatePublicKeyApiWith words

/-- `vg_ec_p384_compress_public_key` on every target, with `words` `u64`s of working space. -/
def compressPublicKeyApi (words : Nat := scratchWords) : Api := inst.compressPublicKeyApiWith words

/-- `vg_ec_p384_decompress_public_key` on every target, with `words` `u64`s of working space. -/
def decompressPublicKeyApi (words : Nat := scratchWords) : Api := inst.decompressPublicKeyApiWith words

end VG.Spec.EcKey.P384
