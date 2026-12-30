module

public import VerifiedGarbage.Impl.Frame.PPC64LE
public import VerifiedGarbage.Impl.AesSiv.PPC64LE
public import VerifiedGarbage.Impl.Scrub.PPC64LE.ClearAll
public import VerifiedGarbage.Impl.StackScratch.PPC64LE

/-!
# AesSiv on PPC64LE: the functions as emitted

Each function followed by its cleanup (`Impl.Scrub.PPC64LE.scrubAllShared`):
the result's bits, and the bytes of stack its frames use or a few more, which
the cleanup zeroes (none for a function that wipes its own frame before it
releases it). The cleanup also clears the volatile registers, so that the
function returns without secret residue (`Proof/AesSiv/PPC64LE/Scrub.lean`).
-/

@[expose] public section

namespace VG.Impl.AesSiv.PPC64LE.Fn

open VG.Impl.Frame.PPC64LE (framed)

open VG.PPC64LE
open VG.Impl.Scrub.PPC64LE (scrubAllShared)

/-- `vg_aes_siv_init`, as emitted. -/
def init : Prog isa :=
  framed (scrubAllShared 0 240
    (Impl.StackScratch.PPC64LE.withStackScratch 144 .r6 Impl.AesSiv.PPC64LE.init))

/-- `vg_aes_siv_encrypt`, as emitted. -/
def encrypt : Prog isa :=
  framed (scrubAllShared 0 672
    (Impl.StackScratch.PPC64LE.withStackScratch 480 .r10 Impl.AesSiv.PPC64LE.encrypt))

/-- `vg_aes_siv_decrypt`, as emitted. -/
def decrypt : Prog isa :=
  framed (scrubAllShared 32 672
    (Impl.StackScratch.PPC64LE.withStackScratch 480 .r10 Impl.AesSiv.PPC64LE.decrypt))

end VG.Impl.AesSiv.PPC64LE.Fn
