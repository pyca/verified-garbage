module

public import VerifiedGarbage.Impl.Save.X86_64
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
def expandKey : Prog isa := Impl.Save.X86_64.withSave [.rbp] <|
  scrubSel .sse 0 1064 [(0, 1)]
    (Impl.StackScratch.X86_64.withStackScratchWiped 1064 .rdx 132 Impl.Seed.X86_64.expandKey)

/-- `Spec.Seed.ecbEncryptApi`'s function as emitted. -/
def ecbEncrypt : Prog isa := Impl.Save.X86_64.withSave [.rbp] <|
  scrubSel .sse 0 1112 [(16, 1)]
    (Impl.StackScratch.X86_64.withStackScratchWiped 1096 .rcx 136 (Impl.Seed.X86_64.Shared.blockCall Shared.roundCall .encrypt))

/-- `Spec.Seed.ecbDecryptApi`'s function as emitted. -/
def ecbDecrypt : Prog isa := Impl.Save.X86_64.withSave [.rbp] <|
  scrubSel .sse 0 1112 [(16, 1)]
    (Impl.StackScratch.X86_64.withStackScratchWiped 1096 .rcx 136 (Impl.Seed.X86_64.Shared.blockCall Shared.roundCall .decrypt))

/-- `Spec.Seed.cbcEncryptChainedApi`'s function as emitted. -/
def cbcEncrypt : Prog isa := Impl.Save.X86_64.withSave [.rbp] <|
  scrubSel .sse 0 1560 [(16, 1)]
    (Impl.StackScratch.X86_64.withStackScratchWiped 1544 .r8 192 (Impl.Seed.X86_64.Shared.cbcEncryptChained Shared.roundCall))

/-- `Spec.Seed.cbcDecryptChainedApi`'s function as emitted. -/
def cbcDecrypt : Prog isa := Impl.Save.X86_64.withSave [.rbp] <|
  scrubSel .sse 0 1560 [(16, 1)]
    (Impl.StackScratch.X86_64.withStackScratchWiped 1544 .r8 192 (Impl.Seed.X86_64.Shared.cbcDecryptChained Shared.roundCall))

/-- `Spec.Seed.cfbEncryptApi`'s function as emitted. -/
def cfbEncrypt : Prog isa := Impl.Save.X86_64.withSave [.rbp] <|
  scrubSel .sse 0 1560 [(16, 1)]
    (Impl.StackScratch.X86_64.withStackScratchWiped 1544 .r8 192 (Impl.Seed.X86_64.Shared.cfbEncrypt Shared.roundCall))

/-- `Spec.Seed.cfbEncryptFinalApi`'s function as emitted. -/
def cfbEncryptFinal : Prog isa := Impl.Save.X86_64.withSave [.rbp] <|
  scrubSel .sse 0 1560 [(16, 1)]
    (Impl.StackScratch.X86_64.withStackScratchWiped 1544 .r8 192 (Impl.Seed.X86_64.Shared.cfbEncryptFinal Shared.roundCall))

/-- `Spec.Seed.cfbDecryptApi`'s function as emitted. -/
def cfbDecrypt : Prog isa := Impl.Save.X86_64.withSave [.rbp] <|
  scrubSel .sse 0 1560 [(16, 1)]
    (Impl.StackScratch.X86_64.withStackScratchWiped 1544 .r8 192 (Impl.Seed.X86_64.Shared.cfbDecrypt Shared.roundCall))

/-- `Spec.Seed.cfbDecryptFinalApi`'s function as emitted. -/
def cfbDecryptFinal : Prog isa := Impl.Save.X86_64.withSave [.rbp] <|
  scrubSel .sse 0 1560 [(16, 1)]
    (Impl.StackScratch.X86_64.withStackScratchWiped 1544 .r8 192 (Impl.Seed.X86_64.Shared.cfbDecryptFinal Shared.roundCall))

/-- `Spec.Seed.ofbApi`'s function as emitted. -/
def ofb : Prog isa := Impl.Save.X86_64.withSave [.rbp] <|
  scrubSel .sse 0 1560 [(16, 1)]
    (Impl.StackScratch.X86_64.withStackScratchWiped 1544 .r8 192 (Impl.Seed.X86_64.Shared.ofb Shared.roundCall))

/-- `Spec.Seed.ofbFinalApi`'s function as emitted. -/
def ofbFinal : Prog isa := Impl.Save.X86_64.withSave [.rbp] <|
  scrubSel .sse 0 1560 [(16, 1)]
    (Impl.StackScratch.X86_64.withStackScratchWiped 1544 .r8 192 (Impl.Seed.X86_64.Shared.ofbFinal Shared.roundCall))

end VG.Impl.Seed.X86_64.Fn
