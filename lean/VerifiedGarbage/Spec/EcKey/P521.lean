module

public import VerifiedGarbage.Spec.EcKey.Generic
public import VerifiedGarbage.Spec.P521

/-!
# P-521 keys: the contracts, on every target

**Trusted** (as every file in `Spec/`). The `Instance` of P-521
(`Spec/P521.lean`): `vg_ec_p521_public_key`, in the module `ec_p521`, with
8 KiB of working space (`EcKey.scratchWords`), 24 KiB (`wideScratchWords`)
on a target with an implementation that needs it, or 5,952 bytes
(`compactScratchWords`) on one whose implementations need no more. Each
target's registrations pick one of the three for all its implementations, and
the function's signature on that target states it.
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

/-- `vg_ec_p521_public_key`, with 8 KiB of working space. -/
def publicKeyApi : Api := inst.publicKeyApi

/-- `vg_ec_p521_public_key`, with 24 KiB of working space. -/
def publicKeyWideApi : Api := inst.publicKeyApi wideScratchWords

/-- `vg_ec_p521_public_key`, with 5,952 bytes of working space. -/
def publicKeyCompactApi : Api := inst.publicKeyApi compactScratchWords

end VG.Spec.EcKey.P521
