module

public import VerifiedGarbage.Impl.Rc4.PPC64LE
public import VerifiedGarbage.Impl.Scrub.PPC64LE

/-!
# Rc4 on PPC64LE: the functions as emitted

Each function followed by its cleanup, so that it returns without secret
residue (`Proof/Rc4/PPC64LE/Scrub.lean`). They use no stack, so the cleanup
clears the registers they wrote (`Impl.Scrub.PPC64LE.scrubAll`).
-/

@[expose] public section

namespace VG.Impl.Rc4.PPC64LE.Fn

open VG.PPC64LE
open VG.Impl.Scrub.PPC64LE (scrubAll)

/-- `vg_rc4_init`, as emitted. -/
def init : Prog isa :=
  scrubAll 32 ⟨true, true, [.r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false, [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15], []⟩
    (Impl.Rc4.PPC64LE.init)

/-- `vg_rc4_apply`, as emitted. -/
def apply : Prog isa :=
  scrubAll 0 ⟨true, false, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false, [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15], []⟩
    (Impl.Rc4.PPC64LE.apply)

end VG.Impl.Rc4.PPC64LE.Fn
