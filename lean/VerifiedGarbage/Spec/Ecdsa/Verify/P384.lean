module

public import VerifiedGarbage.Spec.Ecdsa.Verify.Generic
public import VerifiedGarbage.Spec.Ecdsa.P384
public import VerifiedGarbage.Spec.EcKey.P384

/-!
# ECDSA signature verification over P-384: the contracts, on every target

**Trusted** (as every file in `Spec/`). `vg_ecdsa_p384_verify`, in the
module `ecdsa_p384`, for P-384's `Ecdsa.Instance`, with 8 KiB of working space
(`Ecdsa.scratchWords`), or 5,984 bytes (`EcKey.P384.compactScratchWords`) on a
target whose implementations need no more. Each target's registrations pick
one of the two for all its implementations, and the function's signature on
that target states it.
-/

@[expose] public section

namespace VG.Spec.Ecdsa.P384

/-- `vg_ecdsa_p384_verify`, taking the hash function's output, with 8 KiB of working space. -/
def verifyHashApi : Api := inst.verifyHashApi

/-- `vg_ecdsa_p384_verify`, taking the hash function's output, with 5,984 bytes of working space. -/
def verifyHashCompactApi : Api := inst.verifyHashApi EcKey.P384.compactScratchWords

end VG.Spec.Ecdsa.P384
