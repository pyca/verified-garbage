module

public import VerifiedGarbage.Impl.Save.X86_64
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
def invertKey : Prog isa :=
  scrubSel .sse 0 8 []
    (Impl.Idea.X86_64.invertKey)

/-- `Spec.Idea.ecbApi`'s function as emitted. -/
def ecb : Prog isa := Impl.Save.X86_64.withSave [.rbp] <|
  scrubSel .sse 0 24 [(0, 2)]
    (Impl.StackScratch.X86_64.withStackScratch 24 .rcx Impl.Idea.X86_64.ecb)

/-- `Spec.Idea.cbcEncryptChainedApi`'s function as emitted. -/
def cbcEncrypt : Prog isa := Impl.Save.X86_64.withSave [.rbp] <|
  scrubSel .sse 0 192 [(8, 1)]
    (Impl.StackScratch.X86_64.withStackScratchWiped 184 .r8 22 Impl.Idea.X86_64.Shared.cbcEncryptChained)

/-- `Spec.Idea.cbcDecryptChainedApi`'s function as emitted. -/
def cbcDecrypt : Prog isa := Impl.Save.X86_64.withSave [.rbp] <|
  scrubSel .sse 0 192 [(8, 1)]
    (Impl.StackScratch.X86_64.withStackScratchWiped 184 .r8 22 Impl.Idea.X86_64.Shared.cbcDecryptChained)

/-- `Spec.Idea.cfbEncryptApi`'s function as emitted. -/
def cfbEncrypt : Prog isa := Impl.Save.X86_64.withSave [.rbp] <|
  scrubSel .sse 0 192 [(8, 1)]
    (Impl.StackScratch.X86_64.withStackScratchWiped 184 .r8 22 Impl.Idea.X86_64.Shared.cfbEncrypt)

/-- `Spec.Idea.cfbDecryptApi`'s function as emitted. -/
def cfbDecrypt : Prog isa := Impl.Save.X86_64.withSave [.rbp] <|
  scrubSel .sse 0 192 [(8, 1)]
    (Impl.StackScratch.X86_64.withStackScratchWiped 184 .r8 22 Impl.Idea.X86_64.Shared.cfbDecrypt)

/-- `Spec.Idea.cfbEncryptFinalApi`'s function as emitted. -/
def cfbEncryptFinal : Prog isa := Impl.Save.X86_64.withSave [.rbp] <|
  scrubSel .sse 0 192 [(8, 1)]
    (Impl.StackScratch.X86_64.withStackScratchWiped 184 .r8 22 Impl.Idea.X86_64.Shared.cfbEncryptFinal)

/-- `Spec.Idea.cfbDecryptFinalApi`'s function as emitted. -/
def cfbDecryptFinal : Prog isa := Impl.Save.X86_64.withSave [.rbp] <|
  scrubSel .sse 0 192 [(8, 1)]
    (Impl.StackScratch.X86_64.withStackScratchWiped 184 .r8 22 Impl.Idea.X86_64.Shared.cfbDecryptFinal)

/-- `Spec.Idea.ofbApi`'s function as emitted. -/
def ofb : Prog isa := Impl.Save.X86_64.withSave [.rbp] <|
  scrubSel .sse 0 192 [(8, 1)]
    (Impl.StackScratch.X86_64.withStackScratchWiped 184 .r8 22 Impl.Idea.X86_64.Shared.ofb)

/-- `Spec.Idea.ofbFinalApi`'s function as emitted. -/
def ofbFinal : Prog isa := Impl.Save.X86_64.withSave [.rbp] <|
  scrubSel .sse 0 192 [(8, 1)]
    (Impl.StackScratch.X86_64.withStackScratchWiped 184 .r8 22 Impl.Idea.X86_64.Shared.ofbFinal)

end VG.Impl.Idea.X86_64.Fn
