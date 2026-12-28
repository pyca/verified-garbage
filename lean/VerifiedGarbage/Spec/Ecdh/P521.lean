module

public import VerifiedGarbage.Spec.Ecdh.Generic
public import VerifiedGarbage.Spec.EcKey.P521

/-!
# ECDH over P-521: the contracts, on every target

**Trusted** (as every file in `Spec/`). `vg_ecdh_p521`, in the module
`ecdh_p521`, for P-521's `EcKey.Instance`, with 8 KiB of working space
(`EcKey.scratchWords`), or 16 KiB (`wideScratchWords`) on a target with an
implementation that needs it. Each target's registrations pick one of the two
for all its implementations, and the function's signature on that target
states it.
-/

@[expose] public section

namespace VG.Spec.Ecdh.P521

/-- The longer working space of `vg_ecdh_p521` in `u64`s. -/
def wideScratchWords : Nat := 2048

/-- `vg_ecdh_p521`, with 8 KiB of working space. -/
def exchangeApi : Api := Instance.exchangeApi EcKey.P521.inst

/-- `vg_ecdh_p521`, with 16 KiB of working space. -/
def exchangeWideApi : Api := Instance.exchangeApi EcKey.P521.inst wideScratchWords

end VG.Spec.Ecdh.P521
