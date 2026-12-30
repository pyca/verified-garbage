module

public import VerifiedGarbage.Impl.Frame.PPC64LE
public import VerifiedGarbage.Impl.AesSiv.PPC64LE
public import VerifiedGarbage.Impl.Scrub.PPC64LE.ClearAll
public import VerifiedGarbage.Impl.StackScratch.PPC64LE

/-!
# AesSiv on PPC64LE: the functions as emitted

Each function followed by its cleanup, so that it returns without secret
residue (`Proof/AesSiv/PPC64LE/Scrub.lean`): a call of the shared one
(`Impl.Scrub.PPC64LE.scrubAllShared`), which zeroes the stack the function used
and every volatile register.
-/

@[expose] public section

namespace VG.Impl.AesSiv.PPC64LE.Fn

open VG.Impl.Frame.PPC64LE (framed)

open VG.PPC64LE
open VG.Impl.Scrub.PPC64LE (scrubAllShared)

/-- `vg_aes_siv_init`, as emitted. -/
def init : Prog isa :=
  framed (scrubAllShared 0 160
    (Impl.StackScratch.PPC64LE.withStackScratch 144 .r6 Impl.AesSiv.PPC64LE.init))

/-- `vg_aes_siv_encrypt`, as emitted. -/
def encrypt : Prog isa :=
  framed (scrubAllShared 0 480
    (Impl.StackScratch.PPC64LE.withStackScratch 480 .r10 Impl.AesSiv.PPC64LE.encrypt))

/-- `vg_aes_siv_decrypt`, as emitted. -/
def decrypt : Prog isa :=
  framed (scrubAllShared 32 480
    (Impl.StackScratch.PPC64LE.withStackScratch 480 .r10 Impl.AesSiv.PPC64LE.decrypt))

end VG.Impl.AesSiv.PPC64LE.Fn
