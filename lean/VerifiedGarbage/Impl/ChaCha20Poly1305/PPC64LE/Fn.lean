module

public import VerifiedGarbage.Impl.Frame.PPC64LE.Args
public import VerifiedGarbage.Impl.Frame.PPC64LE
public import VerifiedGarbage.Impl.ChaCha20Poly1305.PPC64LE
public import VerifiedGarbage.Impl.ChaCha20Poly1305.PPC64LE.SealGather
public import VerifiedGarbage.Impl.Scrub.PPC64LE.ClearAll
public import VerifiedGarbage.Impl.StackScratch.PPC64LE
public import VerifiedGarbage.Impl.StackScratch.PPC64LE.Args

/-!
# ChaCha20Poly1305 on PPC64LE: the functions as emitted

Each function followed by its cleanup (`Impl.Scrub.PPC64LE.scrubAllShared`):
the result's bits, and the bytes of stack its frames use or a few more, which
the cleanup zeroes (none for a function that wipes its own frame before it
releases it). The cleanup also clears the volatile registers, so that the
function returns without secret residue
(`Proof/ChaCha20Poly1305/PPC64LE/Scrub.lean`).
-/

@[expose] public section

namespace VG.Impl.ChaCha20Poly1305.PPC64LE.Fn

open VG.Impl.Frame.PPC64LE (framed framedArgs)

open VG.PPC64LE
open VG.Impl.Scrub.PPC64LE (scrubAllShared)

/-- `vg_chacha20_poly1305_seal`, as emitted. -/
def «seal» : Prog isa :=
  framed (scrubAllShared 0 960
    (Impl.StackScratch.PPC64LE.withStackScratchWiped 688 PPC64LE.Reg.r10 82 (Impl.ChaCha20Poly1305.PPC64LE.inPlace Impl.ChaCha20Poly1305.PPC64LE.seal)))

/-- `vg_chacha20_poly1305_open`, as emitted. -/
def «open» : Prog isa :=
  framed (scrubAllShared 32 960
    (Impl.StackScratch.PPC64LE.withStackScratchWiped 688 PPC64LE.Reg.r10 82 (Impl.ChaCha20Poly1305.PPC64LE.inPlace Impl.ChaCha20Poly1305.PPC64LE.open)))

/-- `vg_chacha20_poly1305_open_to`, as emitted. -/
def openTo : Prog isa :=
  framedArgs 1 (scrubAllShared 32 960
    (Impl.StackScratch.PPC64LE.withStackScratchArgsWiped 768 1 82 Impl.ChaCha20Poly1305.PPC64LE.openTo))

/-- `vg_chacha20_poly1305_seal_gather`, as emitted. -/
def sealGather : Prog isa :=
  framedArgs 1 (scrubAllShared 0 960
    (Impl.ChaCha20Poly1305.PPC64LE.SealGather.sealGather))

end VG.Impl.ChaCha20Poly1305.PPC64LE.Fn
