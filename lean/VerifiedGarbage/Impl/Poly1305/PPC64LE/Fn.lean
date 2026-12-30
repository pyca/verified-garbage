module

public import VerifiedGarbage.Impl.Frame.PPC64LE
public import VerifiedGarbage.Impl.Poly1305.PPC64LE
public import VerifiedGarbage.Impl.Scrub.PPC64LE.ClearAll
public import VerifiedGarbage.Impl.StackScratch.PPC64LE

/-!
# Poly1305 on PPC64LE: the functions as emitted

Each function followed by its cleanup, so that it returns without secret
residue (`Proof/Poly1305/PPC64LE/Scrub.lean`): one that uses the stack calls
the shared cleanup (`Impl.Scrub.PPC64LE.scrubAllShared`), which zeroes that
stack and every volatile register; one that uses none clears the registers it
wrote (`scrubAll`).
-/

@[expose] public section

namespace VG.Impl.Poly1305.PPC64LE.Fn

open VG.PPC64LE
open VG.Impl.Frame.PPC64LE (framed)
open VG.Impl.Scrub.PPC64LE (scrubAll scrubAllShared)

/-- `vg_poly1305_init`, as emitted. -/
def init : Prog isa :=
  scrubAll 0 ⟨false, false, [.r5, .r6, .r7, .r8], false, [], []⟩
    (Impl.Poly1305.PPC64LE.init)

/-- `vg_poly1305_update`, as emitted. -/
def update : Prog isa :=
  framed (scrubAllShared 0 160
    (Impl.StackScratch.PPC64LE.withStackScratch 160 .r7 Impl.Poly1305.PPC64LE.update))

/-- `vg_poly1305_finalize`, as emitted. -/
def finalize : Prog isa :=
  framed (scrubAllShared 0 160
    (Impl.StackScratch.PPC64LE.withStackScratch 160 .r6 Impl.Poly1305.PPC64LE.finalize))

end VG.Impl.Poly1305.PPC64LE.Fn
