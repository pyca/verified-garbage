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

Each function followed by its cleanup, so that it returns without secret
residue (`Proof/Sm4Gcm/PPC64LE/Scrub.lean`): a call of the shared one
(`Impl.Scrub.PPC64LE.scrubAllShared`), which zeroes the stack the function used
and every volatile register.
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
  framed (scrubAllShared 0 800
    (Impl.StackScratch.PPC64LE.withStackScratch 320 .r5 (Impl.StackScratch.PPC64LE.withStackScratch 464 .r6 Impl.Sm4Gcm.PPC64LE.init)))

/-- `vg_sm4_gcm_seal`, as emitted. -/
def «seal» : Prog isa :=
  framed (scrubAllShared 0 992
    (Impl.StackScratch.PPC64LE.withStackScratchArgs 400 0 (Impl.StackScratch.PPC64LE.withStackScratchArgs 544 1 Impl.Sm4Gcm.PPC64LE.seal)))

/-- `vg_sm4_gcm_open`, as emitted. -/
def «open» : Prog isa :=
  framedArgs 1 (scrubAllShared 32 992
    (Impl.StackScratch.PPC64LE.withStackScratchArgs 400 1 (Impl.StackScratch.PPC64LE.withStackScratchArgs 560 2 Impl.Sm4Gcm.PPC64LE.open)))

/-- `vg_sm4_gcm_stream_encrypt`, as emitted. -/
def streamEncrypt : Prog isa :=
  framed (scrubAllShared 0 800
    (Impl.StackScratch.PPC64LE.withStackScratch 320 .r9 (Impl.StackScratch.PPC64LE.withStackScratch 464 .r10 Impl.Sm4Gcm.PPC64LE.streamEncrypt)))

/-- `vg_sm4_gcm_stream_decrypt`, as emitted. -/
def streamDecrypt : Prog isa :=
  framed (scrubAllShared 0 800
    (Impl.StackScratch.PPC64LE.withStackScratch 320 .r9 (Impl.StackScratch.PPC64LE.withStackScratch 464 .r10 Impl.Sm4Gcm.PPC64LE.streamDecrypt)))

/-- `vg_sm4_gcm_stream_finish`, as emitted. -/
def streamFinish : Prog isa :=
  framed (scrubAllShared 0 800
    (Impl.StackScratch.PPC64LE.withStackScratch 320 .r8 (Impl.StackScratch.PPC64LE.withStackScratch 464 .r9 Impl.Sm4Gcm.PPC64LE.streamFinish)))

/-- `vg_sm4_gcm_stream_verify`, as emitted. -/
def streamVerify : Prog isa :=
  framed (scrubAllShared 32 800
    (Impl.StackScratch.PPC64LE.withStackScratch 320 .r9 (Impl.StackScratch.PPC64LE.withStackScratch 464 .r10 Impl.Sm4Gcm.PPC64LE.streamVerify)))

end VG.Impl.Sm4Gcm.PPC64LE.Fn
