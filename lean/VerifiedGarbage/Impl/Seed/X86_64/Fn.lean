module

public import VerifiedGarbage.Impl.Frame.X86_64
public import VerifiedGarbage.Impl.Scrub.X86_64.Fn
public import VerifiedGarbage.Impl.Seed.X86_64.ExpandKey
public import VerifiedGarbage.Impl.Seed.X86_64.FbFinal
public import VerifiedGarbage.Impl.Seed.X86_64.Modes
public import VerifiedGarbage.Impl.Seed.X86_64.Shared
public import VerifiedGarbage.Impl.StackScratch.X86_64

/-! # Seed on x86-64: the functions as emitted

Each function, then its cleanup (`Impl.Scrub.X86_64.scrubSel v rb n rs`, or
`scrubAll v rb n` where the residue analysis does not follow the code): every
vector register at the level `v` and every caller-saved register but the `rb`
bits of the result cleared, and of the `n` bytes of stack its frames use, the
runs of granules `rs` that the residue analysis (`X86_64.RTaint`) finds may
differ between two runs, or all of them, zeroed.
-/

@[expose] public section

namespace VG.Impl.Seed.X86_64.Fn

open VG.X86_64
open VG.Impl.Scrub.X86_64 (scrubSel scrubAll)

/-- `Spec.Seed.expandKeyApi`'s function as emitted. -/
def expandKey.body : Prog isa :=
  scrubSel .sse 0 1072 [(8, 67)]
    (Impl.StackScratch.X86_64.withStackScratch 1064 .rdx (Impl.Seed.X86_64.Shared.expandKey Shared.shared))

/-- `expandKey.body` in a frame with a record (`Impl.Frame.X86_64.framed`). -/
def expandKey : Prog isa := Impl.Frame.X86_64.framed expandKey.body

/-- `Spec.Seed.ecbEncryptApi`'s function as emitted. -/
def ecbEncrypt.body : Prog isa :=
  scrubSel .sse 0 1120 [(24, 69)]
    (Impl.StackScratch.X86_64.withStackScratch 1096 .rcx (Impl.Seed.X86_64.Shared.blockCall Shared.shared .encrypt))

/-- `ecbEncrypt.body` in a frame with a record (`Impl.Frame.X86_64.framed`). -/
def ecbEncrypt : Prog isa := Impl.Frame.X86_64.framed ecbEncrypt.body

/-- `Spec.Seed.ecbDecryptApi`'s function as emitted. -/
def ecbDecrypt.body : Prog isa :=
  scrubSel .sse 0 1120 [(24, 69)]
    (Impl.StackScratch.X86_64.withStackScratch 1096 .rcx (Impl.Seed.X86_64.Shared.blockCall Shared.shared .decrypt))

/-- `ecbDecrypt.body` in a frame with a record (`Impl.Frame.X86_64.framed`). -/
def ecbDecrypt : Prog isa := Impl.Frame.X86_64.framed ecbDecrypt.body

/-- `Spec.Seed.cbcEncryptChainedApi`'s function as emitted. -/
def cbcEncrypt.body : Prog isa :=
  scrubSel .sse 0 1568 [(24, 97)]
    (Impl.StackScratch.X86_64.withStackScratch 1544 .r8 (Impl.Seed.X86_64.Shared.cbcEncryptChained Shared.shared))

/-- `cbcEncrypt.body` in a frame with a record (`Impl.Frame.X86_64.framed`). -/
def cbcEncrypt : Prog isa := Impl.Frame.X86_64.framed cbcEncrypt.body

/-- `Spec.Seed.cbcDecryptChainedApi`'s function as emitted. -/
def cbcDecrypt.body : Prog isa :=
  scrubSel .sse 0 1568 [(24, 97)]
    (Impl.StackScratch.X86_64.withStackScratch 1544 .r8 (Impl.Seed.X86_64.Shared.cbcDecryptChained Shared.shared))

/-- `cbcDecrypt.body` in a frame with a record (`Impl.Frame.X86_64.framed`). -/
def cbcDecrypt : Prog isa := Impl.Frame.X86_64.framed cbcDecrypt.body

/-- `Spec.Seed.cfbEncryptApi`'s function as emitted. -/
def cfbEncrypt.body : Prog isa :=
  scrubSel .sse 0 1568 [(24, 97)]
    (Impl.StackScratch.X86_64.withStackScratch 1544 .r8 (Impl.Seed.X86_64.Shared.cfbEncrypt Shared.shared))

/-- `cfbEncrypt.body` in a frame with a record (`Impl.Frame.X86_64.framed`). -/
def cfbEncrypt : Prog isa := Impl.Frame.X86_64.framed cfbEncrypt.body

/-- `Spec.Seed.cfbEncryptFinalApi`'s function as emitted. -/
def cfbEncryptFinal.body : Prog isa :=
  scrubSel .sse 0 1568 [(24, 97)]
    (Impl.StackScratch.X86_64.withStackScratch 1544 .r8 (Impl.Seed.X86_64.Shared.cfbEncryptFinal Shared.shared))

/-- `cfbEncryptFinal.body` in a frame with a record (`Impl.Frame.X86_64.framed`). -/
def cfbEncryptFinal : Prog isa := Impl.Frame.X86_64.framed cfbEncryptFinal.body

/-- `Spec.Seed.cfbDecryptApi`'s function as emitted. -/
def cfbDecrypt.body : Prog isa :=
  scrubSel .sse 0 1568 [(24, 97)]
    (Impl.StackScratch.X86_64.withStackScratch 1544 .r8 (Impl.Seed.X86_64.Shared.cfbDecrypt Shared.shared))

/-- `cfbDecrypt.body` in a frame with a record (`Impl.Frame.X86_64.framed`). -/
def cfbDecrypt : Prog isa := Impl.Frame.X86_64.framed cfbDecrypt.body

/-- `Spec.Seed.cfbDecryptFinalApi`'s function as emitted. -/
def cfbDecryptFinal.body : Prog isa :=
  scrubSel .sse 0 1568 [(24, 97)]
    (Impl.StackScratch.X86_64.withStackScratch 1544 .r8 (Impl.Seed.X86_64.Shared.cfbDecryptFinal Shared.shared))

/-- `cfbDecryptFinal.body` in a frame with a record (`Impl.Frame.X86_64.framed`). -/
def cfbDecryptFinal : Prog isa := Impl.Frame.X86_64.framed cfbDecryptFinal.body

/-- `Spec.Seed.ofbApi`'s function as emitted. -/
def ofb.body : Prog isa :=
  scrubSel .sse 0 1568 [(24, 97)]
    (Impl.StackScratch.X86_64.withStackScratch 1544 .r8 (Impl.Seed.X86_64.Shared.ofb Shared.shared))

/-- `ofb.body` in a frame with a record (`Impl.Frame.X86_64.framed`). -/
def ofb : Prog isa := Impl.Frame.X86_64.framed ofb.body

/-- `Spec.Seed.ofbFinalApi`'s function as emitted. -/
def ofbFinal.body : Prog isa :=
  scrubSel .sse 0 1568 [(24, 97)]
    (Impl.StackScratch.X86_64.withStackScratch 1544 .r8 (Impl.Seed.X86_64.Shared.ofbFinal Shared.shared))

/-- `ofbFinal.body` in a frame with a record (`Impl.Frame.X86_64.framed`). -/
def ofbFinal : Prog isa := Impl.Frame.X86_64.framed ofbFinal.body

end VG.Impl.Seed.X86_64.Fn
