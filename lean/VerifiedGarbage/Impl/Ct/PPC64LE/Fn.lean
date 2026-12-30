module

public import VerifiedGarbage.Impl.Ct.PPC64LE
public import VerifiedGarbage.Impl.Scrub.PPC64LE

/-!
# Ct on PPC64LE: the functions as emitted

Each function followed by its cleanup, so that it returns without secret
residue (`Proof/Ct/PPC64LE/Scrub.lean`). It uses no stack, so the cleanup
clears the registers it wrote (`Impl.Scrub.PPC64LE.scrubAll`).
-/

@[expose] public section

namespace VG.Impl.Ct.PPC64LE.Fn

open VG.PPC64LE
open VG.Impl.Scrub.PPC64LE (scrubAll)

/-- `vg_ct_eq`, as emitted. -/
def eq : Prog isa :=
  scrubAll 32 ⟨false, true, [.r7, .r8, .r9, .r10, .r11, .r12], false, [], []⟩
    (Impl.Ct.PPC64LE.eq)

end VG.Impl.Ct.PPC64LE.Fn
