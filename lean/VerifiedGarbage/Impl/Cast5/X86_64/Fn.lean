module

public import VerifiedGarbage.Impl.Frame.X86_64
public import VerifiedGarbage.Impl.Cast5.X86_64
public import VerifiedGarbage.Impl.Cast5.X86_64.FbFinal
public import VerifiedGarbage.Impl.Cast5.X86_64.Modes
public import VerifiedGarbage.Impl.Cast5.X86_64.Shared
public import VerifiedGarbage.Impl.Scrub.X86_64.Fn
public import VerifiedGarbage.Impl.StackScratch.X86_64

/-! # Cast5 on x86-64: the functions as emitted

Each function, then its cleanup (`Impl.Scrub.X86_64.scrubSel v rb n rs`, or
`scrubAll v rb n` where the residue analysis does not follow the code): every
vector register at the level `v` and every caller-saved register but the `rb`
bits of the result cleared, and of the `n` bytes of stack its frames use, the
runs of granules `rs` that the residue analysis (`X86_64.RTaint`) finds may
differ between two runs, or all of them, zeroed.
-/

@[expose] public section

namespace VG.Impl.Cast5.X86_64.Fn

open VG.X86_64
open VG.Impl.Scrub.X86_64 (scrubSel scrubAll)

/-- `Spec.Cast5.expandKeyApi`'s function as emitted. -/
def expandKey.body : Prog isa :=
  scrubAll .sse 0 8
    (Impl.Cast5.X86_64.expandKey)

/-- `expandKey.body` in a frame with a record (`Impl.Frame.X86_64.framed`). -/
def expandKey : Prog isa := Impl.Frame.X86_64.framed expandKey.body

/-- `Spec.Cast5.ecbEncryptApi`'s function as emitted. -/
def ecbEncrypt : Prog isa :=
  scrubAll .sse 0 0
    (Impl.Cast5.X86_64.ecbEncrypt)

/-- `Spec.Cast5.ecbDecryptApi`'s function as emitted. -/
def ecbDecrypt : Prog isa :=
  scrubAll .sse 0 0
    (Impl.Cast5.X86_64.ecbDecrypt)

/-- `Spec.Cast5.cbcEncryptChainedApi`'s function as emitted. -/
def cbcEncryptChained.body : Prog isa :=
  scrubAll .sse 0 248
    (Impl.StackScratch.X86_64.withStackScratchWiped 240 .r9 0 Impl.Cast5.X86_64.Shared.cbcEncryptChained)

/-- `cbcEncryptChained.body` in a frame with a record (`Impl.Frame.X86_64.framed`). -/
def cbcEncryptChained : Prog isa := Impl.Frame.X86_64.framed cbcEncryptChained.body

/-- `Spec.Cast5.cbcDecryptChainedApi`'s function as emitted. -/
def cbcDecryptChained.body : Prog isa :=
  scrubAll .sse 0 248
    (Impl.StackScratch.X86_64.withStackScratchWiped 240 .r9 0 Impl.Cast5.X86_64.Shared.cbcDecryptChained)

/-- `cbcDecryptChained.body` in a frame with a record (`Impl.Frame.X86_64.framed`). -/
def cbcDecryptChained : Prog isa := Impl.Frame.X86_64.framed cbcDecryptChained.body

/-- `Spec.Cast5.cfbEncryptApi`'s function as emitted. -/
def cfbEncrypt.body : Prog isa :=
  scrubAll .sse 0 248
    (Impl.StackScratch.X86_64.withStackScratchWiped 240 .r9 0 Impl.Cast5.X86_64.Shared.cfbEncrypt)

/-- `cfbEncrypt.body` in a frame with a record (`Impl.Frame.X86_64.framed`). -/
def cfbEncrypt : Prog isa := Impl.Frame.X86_64.framed cfbEncrypt.body

/-- `Spec.Cast5.cfbDecryptApi`'s function as emitted. -/
def cfbDecrypt.body : Prog isa :=
  scrubAll .sse 0 248
    (Impl.StackScratch.X86_64.withStackScratchWiped 240 .r9 0 Impl.Cast5.X86_64.Shared.cfbDecrypt)

/-- `cfbDecrypt.body` in a frame with a record (`Impl.Frame.X86_64.framed`). -/
def cfbDecrypt : Prog isa := Impl.Frame.X86_64.framed cfbDecrypt.body

/-- `Spec.Cast5.cfbEncryptFinalApi`'s function as emitted. -/
def cfbEncryptFinal.body : Prog isa :=
  scrubAll .sse 0 248
    (Impl.StackScratch.X86_64.withStackScratchWiped 240 .r9 0 Impl.Cast5.X86_64.Shared.cfbEncryptFinal)

/-- `cfbEncryptFinal.body` in a frame with a record (`Impl.Frame.X86_64.framed`). -/
def cfbEncryptFinal : Prog isa := Impl.Frame.X86_64.framed cfbEncryptFinal.body

/-- `Spec.Cast5.cfbDecryptFinalApi`'s function as emitted. -/
def cfbDecryptFinal.body : Prog isa :=
  scrubAll .sse 0 248
    (Impl.StackScratch.X86_64.withStackScratchWiped 240 .r9 0 Impl.Cast5.X86_64.Shared.cfbDecryptFinal)

/-- `cfbDecryptFinal.body` in a frame with a record (`Impl.Frame.X86_64.framed`). -/
def cfbDecryptFinal : Prog isa := Impl.Frame.X86_64.framed cfbDecryptFinal.body

/-- `Spec.Cast5.ofbApi`'s function as emitted. -/
def ofb.body : Prog isa :=
  scrubAll .sse 0 248
    (Impl.StackScratch.X86_64.withStackScratchWiped 240 .r9 0 Impl.Cast5.X86_64.Shared.ofb)

/-- `ofb.body` in a frame with a record (`Impl.Frame.X86_64.framed`). -/
def ofb : Prog isa := Impl.Frame.X86_64.framed ofb.body

/-- `Spec.Cast5.ofbFinalApi`'s function as emitted. -/
def ofbFinal.body : Prog isa :=
  scrubAll .sse 0 248
    (Impl.StackScratch.X86_64.withStackScratchWiped 240 .r9 0 Impl.Cast5.X86_64.Shared.ofbFinal)

/-- `ofbFinal.body` in a frame with a record (`Impl.Frame.X86_64.framed`). -/
def ofbFinal : Prog isa := Impl.Frame.X86_64.framed ofbFinal.body

end VG.Impl.Cast5.X86_64.Fn
