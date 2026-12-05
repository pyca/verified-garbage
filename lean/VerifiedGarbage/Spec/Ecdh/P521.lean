module

public import VerifiedGarbage.Spec.Ecdh.Generic
public import VerifiedGarbage.Spec.EcKey.P521

/-!
# ECDH over P-521: the contracts, on every target

**Trusted** (as every file in `Spec/`). `vg_ecdh_p521`, in the module
`ecdh_p521`, for P-521's `EcKey.Instance`, with 16 KiB of working space
(`scratchWords`).
-/

@[expose] public section

namespace VG.Spec.Ecdh.P521

/-- The working space of `vg_ecdh_p521` in `u64`s. -/
def scratchWords : Nat := 2048

/-- `vg_ecdh_p521` on every target. -/
def exchangeApi : Api := Instance.exchangeApi EcKey.P521.inst scratchWords

end VG.Spec.Ecdh.P521
