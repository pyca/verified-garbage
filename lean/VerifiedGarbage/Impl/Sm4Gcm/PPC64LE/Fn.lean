module

public import VerifiedGarbage.Impl.Frame.PPC64LE.Args
public import VerifiedGarbage.Impl.Frame.PPC64LE
public import VerifiedGarbage.Impl.AesGcm.PPC64LE
public import VerifiedGarbage.Impl.Scrub.PPC64LE.ClearAll
public import VerifiedGarbage.Impl.Sm4Gcm.PPC64LE
public import VerifiedGarbage.Impl.StackScratch.PPC64LE
public import VerifiedGarbage.Impl.StackScratch.PPC64LE.Args

/-!
# Sm4Gcm on PPC64LE: the functions as emitted

Each function followed by its cleanup (`Impl.Scrub.PPC64LE.scrubAllShared`):
the result's bits, and the bytes of stack its frames use or a few more, which
the cleanup zeroes (none for a function that wipes its own frame before it
releases it). The cleanup also clears the volatile registers, so that the
function returns without secret residue (`Proof/Sm4Gcm/PPC64LE/Scrub.lean`).
-/

@[expose] public section

namespace VG.Impl.Sm4Gcm.PPC64LE.Fn

open VG.Impl.Frame.PPC64LE (framed framedArgs)

open VG.PPC64LE
open VG.Impl.Scrub.PPC64LE (scrubAllShared Clear scratchRegs vregs fregs)

/-- The volatile registers the functions write: all but CA. -/
def written : Clear := ⟨true, true, scratchRegs, false, vregs, fregs⟩

/-- `vg_sm4_gcm_init`, as emitted. -/
def init : Prog isa :=
  framed (scrubAllShared 0 960
    (Impl.StackScratch.PPC64LE.withStackScratch 320 .r5 (Impl.StackScratch.PPC64LE.withStackScratch 464 .r6 Impl.Sm4Gcm.PPC64LE.init)))

/-- `vg_sm4_gcm_seal`, as emitted. -/
def «seal» : Prog isa :=
  framed (scrubAllShared 0 960
    (Impl.StackScratch.PPC64LE.withStackScratchArgs 400 0 (Impl.StackScratch.PPC64LE.withStackScratchArgs 544 1 Impl.Sm4Gcm.PPC64LE.seal)))

/-- `vg_sm4_gcm_open`, as emitted. -/
def «open» : Prog isa :=
  framedArgs 1 (scrubAllShared 32 960
    (Impl.StackScratch.PPC64LE.withStackScratchArgs 400 1 (Impl.StackScratch.PPC64LE.withStackScratchArgs 560 2 Impl.Sm4Gcm.PPC64LE.open)))

/-- `vg_sm4_gcm_stream_encrypt`, as emitted. -/
def streamEncrypt : Prog isa :=
  framed (scrubAllShared 0 960
    (Impl.StackScratch.PPC64LE.withStackScratch 320 .r9 (Impl.StackScratch.PPC64LE.withStackScratch 464 .r10 Impl.Sm4Gcm.PPC64LE.streamEncrypt)))

/-- `vg_sm4_gcm_stream_decrypt`, as emitted. -/
def streamDecrypt : Prog isa :=
  framed (scrubAllShared 0 960
    (Impl.StackScratch.PPC64LE.withStackScratch 320 .r9 (Impl.StackScratch.PPC64LE.withStackScratch 464 .r10 Impl.Sm4Gcm.PPC64LE.streamDecrypt)))

/-- `vg_sm4_gcm_stream_finish`, as emitted. -/
def streamFinish : Prog isa :=
  framed (scrubAllShared 0 960
    (Impl.StackScratch.PPC64LE.withStackScratch 320 .r8 (Impl.StackScratch.PPC64LE.withStackScratch 464 .r9 Impl.Sm4Gcm.PPC64LE.streamFinish)))

/-- `vg_sm4_gcm_stream_verify`, as emitted. -/
def streamVerify : Prog isa :=
  framed (scrubAllShared 32 960
    (Impl.StackScratch.PPC64LE.withStackScratch 320 .r9 (Impl.StackScratch.PPC64LE.withStackScratch 464 .r10 Impl.Sm4Gcm.PPC64LE.streamVerify)))

end VG.Impl.Sm4Gcm.PPC64LE.Fn
