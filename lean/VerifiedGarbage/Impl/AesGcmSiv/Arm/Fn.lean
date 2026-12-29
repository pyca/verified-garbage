module

public import VerifiedGarbage.Impl.Frame.Arm
public import VerifiedGarbage.Impl.AesGcmSiv.Arm
public import VerifiedGarbage.Impl.StackScratch.Arm
public import VerifiedGarbage.Impl.Scrub.Arm

/-!
# AES-GCM-SIV on ARMv7, as emitted

Each function's code followed by its cleanup (`Impl/Scrub/Arm.lean`,
`scrubAll`): the stack its contract reserves, where its frames were, zeroed,
and the registers a callee may change, but its result, set to constants.
`Proof/AesGcmSiv/Arm/Verified.lean` states that each returns without secret residue.
Each runs in a frame that holds its frame record and copies of its stack
arguments (`Impl.Frame.Arm.framed`).
-/

@[expose] public section

namespace VG.Impl.AesGcmSiv.Arm.Fn

open VG.Arm VG.Impl.Frame.Arm VG.Impl.Scrub.Arm VG.Impl.AesGcmSiv.Arm

/-- `vg_aes_gcm_siv_seal`. -/
def «seal» : Prog isa := framed 4 (scrubAll 0 3808 (Impl.StackScratch.Arm.withStackScratch 3792 4 Impl.AesGcmSiv.Arm.«seal»))

/-- `vg_aes_gcm_siv_open`. -/
def «open» : Prog isa := framed 4 (scrubAll 32 3808 (Impl.StackScratch.Arm.withStackScratch 3792 4 Impl.AesGcmSiv.Arm.«open»))

end VG.Impl.AesGcmSiv.Arm.Fn
