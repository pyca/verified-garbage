module

public import VerifiedGarbage.Spec.EcKey.Generic
public import VerifiedGarbage.Spec.BrainpoolP224r1

/-!
# brainpoolP224r1 keys: the contracts, on every target

**Trusted** (as every file in `Spec/`). The `Instance` of brainpoolP224r1
(`Spec/BrainpoolP224r1.lean`): `vg_ec_brainpoolp224r1_public_key`, in the module `ec_brainpoolp224r1`.
-/

@[expose] public section

namespace VG.Spec.EcKey.BrainpoolP224r1

/-- brainpoolP224r1. -/
def inst : Instance where
  curve := Spec.BrainpoolP224r1.curve
  name := "brainpoolp224r1"
  title := "brainpoolP224r1"

/-- `vg_ec_brainpoolp224r1_public_key` on every target. -/
def publicKeyApi : Api := inst.publicKeyApi

end VG.Spec.EcKey.BrainpoolP224r1
