module

public import VerifiedGarbage.Impl.Frame.PPC64LE.Args
public import VerifiedGarbage.Impl.Frame.PPC64LE
public import VerifiedGarbage.Impl.AesGcm.PPC64LE
public import VerifiedGarbage.Impl.AesOcb.PPC64LE
public import VerifiedGarbage.Impl.Scrub.PPC64LE.ClearAll
public import VerifiedGarbage.Impl.StackScratch.PPC64LE
public import VerifiedGarbage.Impl.StackScratch.PPC64LE.Args

/-!
# AesOcb on PPC64LE: the functions as emitted

Each function followed by its cleanup, so that it returns without secret
residue (`Proof/AesOcb/PPC64LE/Scrub.lean`): a call of the shared one
(`Impl.Scrub.PPC64LE.scrubAllShared`), which zeroes the stack the function used
and every volatile register.
-/

@[expose] public section

namespace VG.Impl.AesOcb.PPC64LE.Fn

open VG.Impl.Frame.PPC64LE (framed framedArgs)

open VG.PPC64LE
open VG.Impl.Scrub.PPC64LE (scrubAllShared)

/-- `vg_aes_ocb_init`, as emitted. -/
def init : Prog isa :=
  framed (scrubAllShared 0 352
    (Impl.StackScratch.PPC64LE.withStackScratch 320 .r6 Impl.AesGcm.PPC64LE.init))

/-- `vg_aes_ocb_seal`, as emitted. -/
def «seal» : Prog isa :=
  framedArgs 2 (scrubAllShared 0 672
    (Impl.StackScratch.PPC64LE.withStackScratchArgs 640 2 Impl.AesOcb.PPC64LE.seal))

/-- `vg_aes_ocb_open`, as emitted. -/
def «open» : Prog isa :=
  framedArgs 2 (scrubAllShared 32 672
    (Impl.StackScratch.PPC64LE.withStackScratchArgs 640 2 Impl.AesOcb.PPC64LE.open))

end VG.Impl.AesOcb.PPC64LE.Fn
