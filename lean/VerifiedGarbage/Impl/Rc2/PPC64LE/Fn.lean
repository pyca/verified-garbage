module

public import VerifiedGarbage.Impl.Frame.PPC64LE
public import VerifiedGarbage.Impl.Rc2.PPC64LE.Cbc
public import VerifiedGarbage.Impl.Rc2.PPC64LE.Stream
public import VerifiedGarbage.Impl.Scrub.PPC64LE.ClearAll
public import VerifiedGarbage.Impl.StackScratch.PPC64LE

/-!
# Rc2 on PPC64LE: the functions as emitted

Each function followed by its cleanup (`Impl.Scrub.PPC64LE.scrubAllShared`):
the result's bits, and the bytes of stack its frames use or a few more, which
the cleanup zeroes (none for a function that wipes its own frame before it
releases it). The cleanup also clears the volatile registers, so that the
function returns without secret residue (`Proof/Rc2/PPC64LE/Scrub.lean`).
-/

@[expose] public section

namespace VG.Impl.Rc2.PPC64LE.Fn

open VG.Impl.Frame.PPC64LE (framed)

open VG.PPC64LE
open VG.Impl.Scrub.PPC64LE (scrubAllShared)

/-- `vg_rc2_cbc_init`, as emitted. -/
def cbcInit : Prog isa :=
  framed (scrubAllShared 32 672
    (Impl.StackScratch.PPC64LE.withStackScratchWiped 608 .r9 72 Impl.Rc2.PPC64LE.Stream.init))

/-- `vg_rc2_cbc_encrypt_chained`, as emitted. -/
def cbcEncryptChained : Prog isa :=
  framed (scrubAllShared 0 672
    (Impl.StackScratch.PPC64LE.withStackScratchWiped 544 .r7 64 Impl.Rc2.PPC64LE.Cbc.encrypt))

/-- `vg_rc2_cbc_decrypt_chained`, as emitted. -/
def cbcDecryptChained : Prog isa :=
  framed (scrubAllShared 0 672
    (Impl.StackScratch.PPC64LE.withStackScratchWiped 544 .r7 64 Impl.Rc2.PPC64LE.Cbc.decrypt))

end VG.Impl.Rc2.PPC64LE.Fn
