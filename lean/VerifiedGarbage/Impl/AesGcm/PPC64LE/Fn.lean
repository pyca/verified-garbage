module

public import VerifiedGarbage.Impl.Frame.PPC64LE.Args
public import VerifiedGarbage.Impl.Frame.PPC64LE
public import VerifiedGarbage.Impl.AesGcm.PPC64LE
public import VerifiedGarbage.Impl.AesGcm.PPC64LE.DirectGather
public import VerifiedGarbage.Impl.AesGcm.PPC64LE.OpenTo
public import VerifiedGarbage.Impl.AesGcm.PPC64LE.SealFused
public import VerifiedGarbage.Impl.Scrub.PPC64LE.ClearAll
public import VerifiedGarbage.Impl.Scrub.PPC64LE.Inline
public import VerifiedGarbage.Impl.StackScratch.PPC64LE
public import VerifiedGarbage.Impl.StackScratch.PPC64LE.Args

/-!
# AesGcm on PPC64LE: the functions as emitted

Each function followed by its cleanup, so that it returns without secret
residue (`Proof/AesGcm/PPC64LE/Scrub.lean`). The functions that seal or open a
whole message have it written out (`Impl.Scrub.PPC64LE.scrubAllInline`), since
short messages are fast enough for a call to show; the others call the shared
one (`Impl.Scrub.PPC64LE.scrubAllShared`).
-/

@[expose] public section

namespace VG.Impl.AesGcm.PPC64LE.Fn

open VG.Impl.Frame.PPC64LE (framed framedArgs)

open VG.PPC64LE
open VG.Impl.Scrub.PPC64LE (Clear scrubAllInline scrubAllShared)

/-- `vg_aes_gcm_init`, as emitted. -/
def init : Prog isa :=
  framed (scrubAllShared 0 352
    (Impl.StackScratch.PPC64LE.withStackScratch 320 .r6 Impl.AesGcm.PPC64LE.init))

/-- `vg_aes_gcm_stream_init`, as emitted. -/
def streamInit : Prog isa :=
  framed (scrubAllShared 0 352
    (Impl.StackScratch.PPC64LE.withStackScratch 320 .r7 Impl.AesGcm.PPC64LE.streamInit))

/-- `vg_aes_gcm_stream_aad`, as emitted. -/
def streamAad : Prog isa :=
  framed (scrubAllShared 0 352
    (Impl.StackScratch.PPC64LE.withStackScratch 320 .r8 Impl.AesGcm.PPC64LE.streamAad))

/-- `vg_aes_gcm_stream_encrypt`, as emitted. -/
def streamEncrypt : Prog isa :=
  framed (scrubAllShared 0 352
    (Impl.StackScratch.PPC64LE.withStackScratch 320 .r10 Impl.AesGcm.PPC64LE.streamEncrypt))

/-- `vg_aes_gcm_stream_decrypt`, as emitted. -/
def streamDecrypt : Prog isa :=
  framed (scrubAllShared 0 352
    (Impl.StackScratch.PPC64LE.withStackScratch 320 .r10 Impl.AesGcm.PPC64LE.streamDecrypt))

/-- `vg_aes_gcm_stream_finish`, as emitted. -/
def streamFinish : Prog isa :=
  framed (scrubAllShared 0 352
    (Impl.StackScratch.PPC64LE.withStackScratch 320 .r9 Impl.AesGcm.PPC64LE.streamFinish))

/-- `vg_aes_gcm_stream_verify`, as emitted. -/
def streamVerify : Prog isa :=
  framed (scrubAllShared 32 352
    (Impl.StackScratch.PPC64LE.withStackScratch 320 .r10 Impl.AesGcm.PPC64LE.streamVerify))

/-- `vg_aes_gcm_open`, as emitted. -/
def «open» : Prog isa :=
  framedArgs 2 (scrubAllInline 32 1312 Clear.noVsx
    (Impl.StackScratch.PPC64LE.withStackScratchArgs 1280 2 Impl.AesGcm.PPC64LE.open))

/-- `vg_aes_gcm_seal_gather`, as emitted. -/
def sealGather : Prog isa :=
  framedArgs 3 (scrubAllInline 0 1312 Clear.noVsx
    Impl.AesGcm.PPC64LE.DirectGather.code)

/-- `vg_aes_gcm_open_to`, as emitted. -/
def openTo : Prog isa :=
  framedArgs 4 (scrubAllInline 32 1312 Clear.noVsx
    (Impl.AesGcm.PPC64LE.OpenTo.openTo))

end VG.Impl.AesGcm.PPC64LE.Fn
