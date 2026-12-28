module

public import VerifiedGarbage.Spec.EcKey.Generic
public import VerifiedGarbage.Spec.P384

/-!
# P-384 keys: the contracts, on every target

**Trusted** (as every file in `Spec/`). The `Instance` of P-384
(`Spec/P384.lean`): `vg_ec_p384_public_key`, in the module `ec_p384`, with
8 KiB of working space (`EcKey.scratchWords`), or 6,784 bytes
(`midScratchWords`) or 5,984 bytes (`compactScratchWords`) on a target whose
implementations need no more. Each target's registrations pick one of the
three for all its implementations, and the function's signature on that
target states it.
-/

@[expose] public section

namespace VG.Spec.EcKey.P384

/-- P-384. -/
def inst : Instance where
  curve := Spec.P384.curve
  name := "p384"
  title := "P-384"

/-- The shortest working space of P-384's functions in `u64`s. -/
def compactScratchWords : Nat := 748

/-- The working space between `compactScratchWords` and 8 KiB, in `u64`s. -/
def midScratchWords : Nat := 848

/-- `vg_ec_p384_public_key`, with 8 KiB of working space. -/
def publicKeyApi : Api := inst.publicKeyApi

/-- `vg_ec_p384_public_key`, with 5,984 bytes of working space. -/
def publicKeyCompactApi : Api := inst.publicKeyApi compactScratchWords

/-- `vg_ec_p384_public_key`, with 6,784 bytes of working space. -/
def publicKeyMidApi : Api := inst.publicKeyApi midScratchWords

end VG.Spec.EcKey.P384
