module

public import VerifiedGarbage.Impl.Frame.PPC64LE
public import VerifiedGarbage.Impl.Scrub.PPC64LE.ClearAll
public import VerifiedGarbage.Impl.X25519.PPC64LE.Base
public import VerifiedGarbage.Impl.X25519.PPC64LE.Fe51
public import VerifiedGarbage.Impl.Xdh.PPC64LE

/-!
# X25519 on PPC64LE: the functions as emitted

Each function followed by its cleanup (`Impl.Scrub.PPC64LE.scrubAllShared`):
the result's bits, and the bytes of stack its frames use or a few more, which
the cleanup zeroes (none for a function that wipes its own frame before it
releases it). The cleanup also clears the volatile registers, so that the
function returns without secret residue (`Proof/X25519/PPC64LE/Scrub.lean`).
-/

@[expose] public section

namespace VG.Impl.X25519.PPC64LE.Fn

open VG.Impl.Frame.PPC64LE (framed)

open VG.PPC64LE
open VG.Impl.Scrub.PPC64LE (scrubAllShared)

/-- `vg_x25519_exchange`, as emitted. -/
def exchange : Prog isa :=
  framed (scrubAllShared 32 112
    (Impl.Xdh.PPC64LE.exchange "vg_x25519" Impl.X25519.PPC64LE.Fe51.x25519 32))

/-- `vg_x25519_base`, as emitted. -/
def base : Prog isa :=
  framed (scrubAllShared 0 0
    (Impl.X25519.PPC64LE.Base.x25519Base))

end VG.Impl.X25519.PPC64LE.Fn
