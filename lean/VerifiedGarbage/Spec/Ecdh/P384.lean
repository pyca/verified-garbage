module

public import VerifiedGarbage.Spec.Ecdh.Generic
public import VerifiedGarbage.Spec.EcKey.P384

/-!
# ECDH over P-384: the contracts, on every target

**Trusted** (as every file in `Spec/`). `vg_ecdh_p384`, in the module
`ecdh_p384`, for P-384's `EcKey.Instance`, with 8 KiB of working space
(`EcKey.scratchWords`), or 5,984 bytes (`EcKey.P384.compactScratchWords`) on a
target whose implementations need no more. Each target's registrations pick
one of the two for all its implementations, and the function's signature on
that target states it.
-/

@[expose] public section

namespace VG.Spec.Ecdh.P384

/-- `vg_ecdh_p384`, with 8 KiB of working space. -/
def exchangeApi : Api := Instance.exchangeApi EcKey.P384.inst

/-- `vg_ecdh_p384`, with 5,984 bytes of working space. -/
def exchangeCompactApi : Api := Instance.exchangeApi EcKey.P384.inst EcKey.P384.compactScratchWords

end VG.Spec.Ecdh.P384
