module

public import VerifiedGarbage.Impl.Frame.PPC64LE
public import VerifiedGarbage.Impl.AesXts.PPC64LEUnit
public import VerifiedGarbage.Impl.Scrub.PPC64LE.ClearAll

/-!
# AesXts on PPC64LE: the functions as emitted

Each function followed by its cleanup (`Impl.Scrub.PPC64LE.scrubAllShared`):
the result's bits, and the bytes of stack its frames use or a few more, which
the cleanup zeroes (none for a function that wipes its own frame before it
releases it). The cleanup also clears the volatile registers, so that the
function returns without secret residue (`Proof/AesXts/PPC64LE/Scrub.lean`).
-/

@[expose] public section

namespace VG.Impl.AesXts.PPC64LE.Fn

open VG.Impl.Frame.PPC64LE (framed)

open VG.PPC64LE
open VG.Impl.Scrub.PPC64LE (scrubAllShared)

/-- `vg_aes_xts_encrypt_unit`, as emitted. -/
def encryptUnit : Prog isa :=
  framed (scrubAllShared 0 0
    (Impl.AesXts.PPC64LEUnit.encrypt))

/-- `vg_aes_xts_decrypt_unit`, as emitted. -/
def decryptUnit : Prog isa :=
  framed (scrubAllShared 0 0
    (Impl.AesXts.PPC64LEUnit.decrypt))

end VG.Impl.AesXts.PPC64LE.Fn
