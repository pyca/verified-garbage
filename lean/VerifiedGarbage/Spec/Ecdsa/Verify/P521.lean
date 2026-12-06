module

public import VerifiedGarbage.Spec.Ecdsa.Verify.Generic
public import VerifiedGarbage.Spec.Ecdsa.P521

/-!
# ECDSA signature verification over P-521: the contracts, on every target

**Trusted** (as every file in `Spec/`). `vg_ecdsa_p521_verify`, in the
module `ecdsa_p521`, for P-521's `Ecdsa.Instance`, with 16 KiB of working space
(`scratchWords`).
-/

@[expose] public section

namespace VG.Spec.Ecdsa.P521

/-- The working space of `vg_ecdsa_p521_verify` in `u64`s. -/
def scratchWords : Nat := 2048

/-- `vg_ecdsa_p521_verify` on every target, taking the hash function's output. -/
def verifyHashApi : Api := inst.verifyHashApi scratchWords

end VG.Spec.Ecdsa.P521
