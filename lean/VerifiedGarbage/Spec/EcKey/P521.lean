module

public import VerifiedGarbage.Spec.EcKey.Generic
public import VerifiedGarbage.Spec.P521

/-!
# P-521 keys: the contracts, on every target

**Trusted** (as every file in `Spec/`). The `Instance` of P-521
(`Spec/P521.lean`): `vg_ec_p521_public_key`, in the module `ec_p521`, with
24 KiB of working space (`scratchWords`).
-/

@[expose] public section

namespace VG.Spec.EcKey.P521

/-- P-521. -/
def inst : Instance where
  curve := Spec.P521.curve
  name := "p521"
  title := "P-521"

/-- The working space of `vg_ec_p521_public_key` in `u64`s. -/
def scratchWords : Nat := 3072

/-- `vg_ec_p521_public_key` on every target. -/
def publicKeyApi : Api := inst.publicKeyApi scratchWords

end VG.Spec.EcKey.P521
