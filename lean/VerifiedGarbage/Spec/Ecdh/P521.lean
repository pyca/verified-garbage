module

public import VerifiedGarbage.Spec.Ecdh.Generic
public import VerifiedGarbage.Spec.EcKey.P521

/-!
# ECDH over P-521: the contracts, on every target

**Trusted** (as every file in `Spec/`). `vg_ecdh_p521`, in the module
`ecdh_p521`, for P-521's `EcKey.Instance`, with 8 KiB of working space
(`EcKey.scratchWords`), 16 KiB (`wideScratchWords`) on a target with an
implementation that needs it, or 5,952 bytes
(`EcKey.P521.compactScratchWords`) on one whose implementations need no more.
Each target's registrations pick one of the three for all its implementations,
and the function's signature on that target states it.
-/

@[expose] public section

namespace VG.Spec.Ecdh.P521

/-- The longer working space of `vg_ecdh_p521` in `u64`s. -/
def wideScratchWords : Nat := 2048

/-- `vg_ecdh_p521`, with `words` `u64`s of working space. -/
def exchangeApi (words : Nat := EcKey.scratchWords) : Api := Instance.exchangeApi EcKey.P521.inst words

end VG.Spec.Ecdh.P521
