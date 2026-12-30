module

public import VerifiedGarbage.Impl.Frame.PPC64LE
public import VerifiedGarbage.Impl.Ed448.PPC64LE.Whole
public import VerifiedGarbage.Impl.Scrub.PPC64LE.ClearAll

/-!
# Ed448 on PPC64LE: the functions as emitted

Each function followed by its cleanup (`Impl.Scrub.PPC64LE.scrubAllShared`):
the result's bits, and the bytes of stack its frames use or a few more, which
the cleanup zeroes (none for a function that wipes its own frame before it
releases it). The cleanup also clears the volatile registers, so that the
function returns without secret residue (`Proof/Ed448/PPC64LE/Scrub.lean`).
-/

@[expose] public section

namespace VG.Impl.Ed448.PPC64LE.Fn

open VG.Impl.Frame.PPC64LE (framed)

open VG.PPC64LE
open VG.Impl.Scrub.PPC64LE (scrubAllShared)

/-- `vg_ed448_public_key`, as emitted. -/
def publicKey : Prog isa :=
  framed (scrubAllShared 0 240
    (Impl.Ed448.PPC64LE.Whole.publicKeyCode))

/-- `vg_ed448_sign_cached`, as emitted. -/
def signCached : Prog isa :=
  framed (scrubAllShared 0 672
    (Impl.Ed448.PPC64LE.Whole.signCachedCode))

/-- `vg_ed448_verify`, as emitted. -/
def verify : Prog isa :=
  framed (scrubAllShared 32 384
    (Impl.Ed448.PPC64LE.Whole.verifyCode))

end VG.Impl.Ed448.PPC64LE.Fn
