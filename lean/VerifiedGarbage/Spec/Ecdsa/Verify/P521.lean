module

public import VerifiedGarbage.Spec.Ecdsa.Verify.Generic
public import VerifiedGarbage.Spec.Ecdsa.P521

/-!
# ECDSA signature verification over P-521: the contracts, on every target

**Trusted** (as every file in `Spec/`). `vg_ecdsa_p521_verify`, in the
module `ecdsa_p521`, for P-521's `Ecdsa.Instance`, with 8 KiB of working space
(`Ecdsa.scratchWords`), or 16 KiB (`wideScratchWords`) on a target with an
implementation that needs it. Each target's registrations pick one of the two
for all its implementations, and the function's signature on that target
states it.
-/

@[expose] public section

namespace VG.Spec.Ecdsa.P521

/-- The longer working space of `vg_ecdsa_p521_verify` in `u64`s. -/
def wideScratchWords : Nat := 2048

/-- `vg_ecdsa_p521_verify`, taking the hash function's output, with 8 KiB of working space. -/
def verifyHashApi : Api := inst.verifyHashApi

/-- `vg_ecdsa_p521_verify`, taking the hash function's output, with 16 KiB of working space. -/
def verifyHashWideApi : Api := inst.verifyHashApi wideScratchWords

end VG.Spec.Ecdsa.P521
