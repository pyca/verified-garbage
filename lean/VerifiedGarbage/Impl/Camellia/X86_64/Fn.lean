module

public import VerifiedGarbage.Impl.Frame.X86_64
public import VerifiedGarbage.Impl.Camellia.X86_64.Cbc
public import VerifiedGarbage.Impl.Camellia.X86_64.Ctr
public import VerifiedGarbage.Impl.Camellia.X86_64.CtrFinal
public import VerifiedGarbage.Impl.Camellia.X86_64.Ecb
public import VerifiedGarbage.Impl.Camellia.X86_64.ExpandKey
public import VerifiedGarbage.Impl.Camellia.X86_64.Fb
public import VerifiedGarbage.Impl.Camellia.X86_64.FbFinal
public import VerifiedGarbage.Impl.Camellia.X86_64.Shared
public import VerifiedGarbage.Impl.Scrub.X86_64.Fn
public import VerifiedGarbage.Impl.StackScratch.X86_64

/-! # Camellia on x86-64: the functions as emitted

Each function, then its cleanup (`Impl.Scrub.X86_64.scrubAll v rb n`): every
vector register at the level `v` and every caller-saved register but the `rb`
bits of the result cleared, and the `n` bytes of stack its frames use, the
working space among them, zeroed.
-/

@[expose] public section

namespace VG.Impl.Camellia.X86_64.Fn

open VG.X86_64
open VG.Impl.Scrub.X86_64 (scrubAll)

/-- `Spec.Camellia.expandKeyApi`'s function as emitted. -/
def expandKey.body : Prog isa :=
  scrubAll .sse 0 3224
    (Impl.StackScratch.X86_64.withStackScratch 3216 .rcx (Impl.Camellia.X86_64.Shared.expandKey Impl.Camellia.X86_64.Shared.callAs))

/-- `expandKey.body` in a frame with a record (`Impl.Frame.X86_64.framed`). -/
def expandKey : Prog isa := Impl.Frame.X86_64.framed expandKey.body

/-- `Spec.Camellia.ecbEncryptApi`'s function as emitted. -/
def ecbEncrypt.body : Prog isa :=
  scrubAll .sse 0 3232
    (Impl.StackScratch.X86_64.withStackScratch 3216 .r8 (Impl.Camellia.X86_64.Shared.ecb Impl.Camellia.X86_64.Shared.callAs .encrypt))

/-- `ecbEncrypt.body` in a frame with a record (`Impl.Frame.X86_64.framed`). -/
def ecbEncrypt : Prog isa := Impl.Frame.X86_64.framed ecbEncrypt.body

/-- `Spec.Camellia.ecbDecryptApi`'s function as emitted. -/
def ecbDecrypt.body : Prog isa :=
  scrubAll .sse 0 3232
    (Impl.StackScratch.X86_64.withStackScratch 3216 .r8 (Impl.Camellia.X86_64.Shared.ecb Impl.Camellia.X86_64.Shared.callAs .decrypt))

/-- `ecbDecrypt.body` in a frame with a record (`Impl.Frame.X86_64.framed`). -/
def ecbDecrypt : Prog isa := Impl.Frame.X86_64.framed ecbDecrypt.body

/-- `Spec.Camellia.cbcEncryptChainedApi`'s function as emitted. -/
def cbcEncrypt.body : Prog isa :=
  scrubAll .sse 0 3296
    (Impl.StackScratch.X86_64.withStackScratch 3280 .r9 (Impl.Camellia.X86_64.Shared.cbcEncryptChained Impl.Camellia.X86_64.Shared.callAs))

/-- `cbcEncrypt.body` in a frame with a record (`Impl.Frame.X86_64.framed`). -/
def cbcEncrypt : Prog isa := Impl.Frame.X86_64.framed cbcEncrypt.body

/-- `Spec.Camellia.cbcDecryptChainedApi`'s function as emitted. -/
def cbcDecrypt.body : Prog isa :=
  scrubAll .sse 0 3296
    (Impl.StackScratch.X86_64.withStackScratch 3280 .r9 (Impl.Camellia.X86_64.Shared.cbcDecryptChained Impl.Camellia.X86_64.Shared.callAs))

/-- `cbcDecrypt.body` in a frame with a record (`Impl.Frame.X86_64.framed`). -/
def cbcDecrypt : Prog isa := Impl.Frame.X86_64.framed cbcDecrypt.body

/-- `Spec.Camellia.cfbEncryptApi`'s function as emitted. -/
def cfbEncrypt.body : Prog isa :=
  scrubAll .sse 0 3296
    (Impl.StackScratch.X86_64.withStackScratch 3280 .r9 (Impl.Camellia.X86_64.Shared.cfbEncrypt Impl.Camellia.X86_64.Shared.callAs))

/-- `cfbEncrypt.body` in a frame with a record (`Impl.Frame.X86_64.framed`). -/
def cfbEncrypt : Prog isa := Impl.Frame.X86_64.framed cfbEncrypt.body

/-- `Spec.Camellia.cfbEncryptFinalApi`'s function as emitted. -/
def cfbEncryptFinal.body : Prog isa :=
  scrubAll .sse 0 3296
    (Impl.StackScratch.X86_64.withStackScratch 3280 .r9 (Impl.Camellia.X86_64.Shared.cfbEncryptFinal Impl.Camellia.X86_64.Shared.callAs))

/-- `cfbEncryptFinal.body` in a frame with a record (`Impl.Frame.X86_64.framed`). -/
def cfbEncryptFinal : Prog isa := Impl.Frame.X86_64.framed cfbEncryptFinal.body

/-- `Spec.Camellia.cfbDecryptApi`'s function as emitted. -/
def cfbDecrypt.body : Prog isa :=
  scrubAll .sse 0 3296
    (Impl.StackScratch.X86_64.withStackScratch 3280 .r9 (Impl.Camellia.X86_64.Shared.cfbDecrypt Impl.Camellia.X86_64.Shared.callAs))

/-- `cfbDecrypt.body` in a frame with a record (`Impl.Frame.X86_64.framed`). -/
def cfbDecrypt : Prog isa := Impl.Frame.X86_64.framed cfbDecrypt.body

/-- `Spec.Camellia.cfbDecryptFinalApi`'s function as emitted. -/
def cfbDecryptFinal.body : Prog isa :=
  scrubAll .sse 0 3296
    (Impl.StackScratch.X86_64.withStackScratch 3280 .r9 (Impl.Camellia.X86_64.Shared.cfbDecryptFinal Impl.Camellia.X86_64.Shared.callAs))

/-- `cfbDecryptFinal.body` in a frame with a record (`Impl.Frame.X86_64.framed`). -/
def cfbDecryptFinal : Prog isa := Impl.Frame.X86_64.framed cfbDecryptFinal.body

/-- `Spec.Camellia.ofbApi`'s function as emitted. -/
def ofb.body : Prog isa :=
  scrubAll .sse 0 3296
    (Impl.StackScratch.X86_64.withStackScratch 3280 .r9 (Impl.Camellia.X86_64.Shared.ofb Impl.Camellia.X86_64.Shared.callAs))

/-- `ofb.body` in a frame with a record (`Impl.Frame.X86_64.framed`). -/
def ofb : Prog isa := Impl.Frame.X86_64.framed ofb.body

/-- `Spec.Camellia.ofbFinalApi`'s function as emitted. -/
def ofbFinal.body : Prog isa :=
  scrubAll .sse 0 3296
    (Impl.StackScratch.X86_64.withStackScratch 3280 .r9 (Impl.Camellia.X86_64.Shared.ofbFinal Impl.Camellia.X86_64.Shared.callAs))

/-- `ofbFinal.body` in a frame with a record (`Impl.Frame.X86_64.framed`). -/
def ofbFinal : Prog isa := Impl.Frame.X86_64.framed ofbFinal.body

/-- `Spec.Camellia.ctrApi`'s function as emitted. -/
def ctr.body : Prog isa :=
  scrubAll .sse 0 3296
    (Impl.StackScratch.X86_64.withStackScratch 3280 .r9 (Impl.Camellia.X86_64.Shared.ctr Impl.Camellia.X86_64.Shared.callAs))

/-- `ctr.body` in a frame with a record (`Impl.Frame.X86_64.framed`). -/
def ctr : Prog isa := Impl.Frame.X86_64.framed ctr.body

/-- `Spec.Camellia.ctrFinalApi`'s function as emitted. -/
def ctrFinal.body : Prog isa :=
  scrubAll .sse 0 3376
    (Impl.StackScratch.X86_64.withStackScratch 72 .r9 Impl.Camellia.X86_64.ctrFinal)

/-- `ctrFinal.body` in a frame with a record (`Impl.Frame.X86_64.framed`). -/
def ctrFinal : Prog isa := Impl.Frame.X86_64.framed ctrFinal.body

end VG.Impl.Camellia.X86_64.Fn
