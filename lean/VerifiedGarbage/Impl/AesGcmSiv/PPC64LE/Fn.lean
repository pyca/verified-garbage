module

public import VerifiedGarbage.Impl.Frame.PPC64LE
public import VerifiedGarbage.Impl.AesGcmSiv.PPC64LE
public import VerifiedGarbage.Impl.Scrub.PPC64LE.ClearAll
public import VerifiedGarbage.Impl.StackScratch.PPC64LE.Args

/-!
# AesGcmSiv on PPC64LE: the functions as emitted

Each function followed by its cleanup, so that it returns without secret
residue (`Proof/AesGcmSiv/PPC64LE/Scrub.lean`): a call of the shared one
(`Impl.Scrub.PPC64LE.scrubAllShared`), which zeroes the stack the function used
and every volatile register.
-/

@[expose] public section

namespace VG.Impl.AesGcmSiv.PPC64LE.Fn

open VG.PPC64LE
open VG.Impl.Scrub.PPC64LE (scrubAllShared)
open VG.Impl.Frame.PPC64LE (framed)

/-- `vg_aes_gcm_siv_seal`, as emitted. -/
def «seal» : Prog isa :=
  framed (scrubAllShared 0 1632
    (Impl.StackScratch.PPC64LE.withStackScratchArgs 1632 0 Impl.AesGcmSiv.PPC64LE.seal))

/-- `vg_aes_gcm_siv_open`, as emitted. -/
def «open» : Prog isa :=
  framed (scrubAllShared 32 1632
    (Impl.StackScratch.PPC64LE.withStackScratchArgs 1632 0 Impl.AesGcmSiv.PPC64LE.open))

end VG.Impl.AesGcmSiv.PPC64LE.Fn
