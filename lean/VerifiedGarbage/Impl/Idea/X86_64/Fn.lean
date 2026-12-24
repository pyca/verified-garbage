module

public import VerifiedGarbage.Impl.Frame.X86_64
public import VerifiedGarbage.Impl.Idea.X86_64
public import VerifiedGarbage.Impl.Idea.X86_64.FbFinal
public import VerifiedGarbage.Impl.Idea.X86_64.Modes
public import VerifiedGarbage.Impl.Idea.X86_64.Shared
public import VerifiedGarbage.Impl.Scrub.X86_64.Fn
public import VerifiedGarbage.Impl.StackScratch.X86_64

/-! # Idea on x86-64: the functions as emitted

Each function, then its cleanup (`Impl.Scrub.X86_64.scrubSel v rb n rs`, or
`scrubAll v rb n` where the residue analysis does not follow the code): every
vector register at the level `v` and every caller-saved register but the `rb`
bits of the result cleared, and of the `n` bytes of stack its frames use, the
runs of granules `rs` that the residue analysis (`X86_64.RTaint`) finds may
differ between two runs, or all of them, zeroed.
-/

@[expose] public section

namespace VG.Impl.Idea.X86_64.Fn

open VG.X86_64
open VG.Impl.Scrub.X86_64 (scrubSel scrubAll)

/-- `Spec.Idea.expandKeyApi`'s function as emitted. -/
def expandKey : Prog isa :=
  scrubSel .sse 0 0 []
    (Impl.Idea.X86_64.expandKey)

/-- `Spec.Idea.invertKeyApi`'s function as emitted. -/
def invertKey.body : Prog isa :=
  scrubSel .sse 0 8 []
    (Impl.Idea.X86_64.invertKey)

/-- `invertKey.body` in a frame with a record (`Impl.Frame.X86_64.framed`). -/
def invertKey : Prog isa := Impl.Frame.X86_64.framed invertKey.body

/-- `Spec.Idea.ecbApi`'s function as emitted. -/
def ecb : Prog isa :=
  scrubSel .sse 0 24 [(0, 2)]
    (Impl.StackScratch.X86_64.withStackScratch 24 .rcx Impl.Idea.X86_64.ecb)

/-- `Spec.Idea.cbcEncryptChainedApi`'s function as emitted. -/
def cbcEncrypt.body : Prog isa :=
  scrubSel .sse 0 192 [(8, 1)]
    (Impl.StackScratch.X86_64.withStackScratchWiped 184 .r8 22 Impl.Idea.X86_64.Shared.cbcEncryptChained)

/-- `cbcEncrypt.body` in a frame with a record (`Impl.Frame.X86_64.framed`). -/
def cbcEncrypt : Prog isa := Impl.Frame.X86_64.framed cbcEncrypt.body

/-- `Spec.Idea.cbcDecryptChainedApi`'s function as emitted. -/
def cbcDecrypt.body : Prog isa :=
  scrubSel .sse 0 192 [(8, 1)]
    (Impl.StackScratch.X86_64.withStackScratchWiped 184 .r8 22 Impl.Idea.X86_64.Shared.cbcDecryptChained)

/-- `cbcDecrypt.body` in a frame with a record (`Impl.Frame.X86_64.framed`). -/
def cbcDecrypt : Prog isa := Impl.Frame.X86_64.framed cbcDecrypt.body

/-- `Spec.Idea.cfbEncryptApi`'s function as emitted. -/
def cfbEncrypt.body : Prog isa :=
  scrubSel .sse 0 192 [(8, 1)]
    (Impl.StackScratch.X86_64.withStackScratchWiped 184 .r8 22 Impl.Idea.X86_64.Shared.cfbEncrypt)

/-- `cfbEncrypt.body` in a frame with a record (`Impl.Frame.X86_64.framed`). -/
def cfbEncrypt : Prog isa := Impl.Frame.X86_64.framed cfbEncrypt.body

/-- `Spec.Idea.cfbDecryptApi`'s function as emitted. -/
def cfbDecrypt.body : Prog isa :=
  scrubSel .sse 0 192 [(8, 1)]
    (Impl.StackScratch.X86_64.withStackScratchWiped 184 .r8 22 Impl.Idea.X86_64.Shared.cfbDecrypt)

/-- `cfbDecrypt.body` in a frame with a record (`Impl.Frame.X86_64.framed`). -/
def cfbDecrypt : Prog isa := Impl.Frame.X86_64.framed cfbDecrypt.body

/-- `Spec.Idea.cfbEncryptFinalApi`'s function as emitted. -/
def cfbEncryptFinal.body : Prog isa :=
  scrubSel .sse 0 192 [(8, 1)]
    (Impl.StackScratch.X86_64.withStackScratchWiped 184 .r8 22 Impl.Idea.X86_64.Shared.cfbEncryptFinal)

/-- `cfbEncryptFinal.body` in a frame with a record (`Impl.Frame.X86_64.framed`). -/
def cfbEncryptFinal : Prog isa := Impl.Frame.X86_64.framed cfbEncryptFinal.body

/-- `Spec.Idea.cfbDecryptFinalApi`'s function as emitted. -/
def cfbDecryptFinal.body : Prog isa :=
  scrubSel .sse 0 192 [(8, 1)]
    (Impl.StackScratch.X86_64.withStackScratchWiped 184 .r8 22 Impl.Idea.X86_64.Shared.cfbDecryptFinal)

/-- `cfbDecryptFinal.body` in a frame with a record (`Impl.Frame.X86_64.framed`). -/
def cfbDecryptFinal : Prog isa := Impl.Frame.X86_64.framed cfbDecryptFinal.body

/-- `Spec.Idea.ofbApi`'s function as emitted. -/
def ofb.body : Prog isa :=
  scrubSel .sse 0 192 [(8, 1)]
    (Impl.StackScratch.X86_64.withStackScratchWiped 184 .r8 22 Impl.Idea.X86_64.Shared.ofb)

/-- `ofb.body` in a frame with a record (`Impl.Frame.X86_64.framed`). -/
def ofb : Prog isa := Impl.Frame.X86_64.framed ofb.body

/-- `Spec.Idea.ofbFinalApi`'s function as emitted. -/
def ofbFinal.body : Prog isa :=
  scrubSel .sse 0 192 [(8, 1)]
    (Impl.StackScratch.X86_64.withStackScratchWiped 184 .r8 22 Impl.Idea.X86_64.Shared.ofbFinal)

/-- `ofbFinal.body` in a frame with a record (`Impl.Frame.X86_64.framed`). -/
def ofbFinal : Prog isa := Impl.Frame.X86_64.framed ofbFinal.body

end VG.Impl.Idea.X86_64.Fn
