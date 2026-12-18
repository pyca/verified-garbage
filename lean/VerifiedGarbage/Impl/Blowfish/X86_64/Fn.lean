module

public import VerifiedGarbage.Impl.Save.X86_64
public import VerifiedGarbage.Impl.Blowfish.X86_64
public import VerifiedGarbage.Impl.Blowfish.X86_64.FbFinal
public import VerifiedGarbage.Impl.Blowfish.X86_64.Modes
public import VerifiedGarbage.Impl.Blowfish.X86_64.Shared
public import VerifiedGarbage.Impl.Scrub.X86_64.Fn
public import VerifiedGarbage.Impl.StackScratch.X86_64

/-! # Blowfish on x86-64: the functions as emitted

Each function, then its cleanup (`Impl.Scrub.X86_64.scrubSel v rb n rs`, or
`scrubAll v rb n` where the residue analysis does not follow the code): every
vector register at the level `v` and every caller-saved register but the `rb`
bits of the result cleared, and of the `n` bytes of stack its frames use, the
runs of granules `rs` that the residue analysis (`X86_64.RTaint`) finds may
differ between two runs, or all of them, zeroed.
-/

@[expose] public section

namespace VG.Impl.Blowfish.X86_64.Fn

open VG.X86_64
open VG.Impl.Scrub.X86_64 (scrubSel scrubAll)

/-- `Spec.Blowfish.expandKeyApi`'s function as emitted. -/
def expandKey : Prog isa :=
  scrubSel .sse 0 48 [(8, 1)]
    (Impl.StackScratch.X86_64.withStackScratchWiped 40 .rcx 4 Impl.Blowfish.X86_64.Shared.expandKey)

/-- `Spec.Blowfish.ecbEncryptApi`'s function as emitted. -/
def ecbEncrypt : Prog isa :=
  scrubSel .sse 0 272 [(8, 17)]
    (Impl.StackScratch.X86_64.withStackScratchWiped 264 .rcx 2 Impl.Blowfish.X86_64.Shared.ecbEncrypt)

/-- `Spec.Blowfish.ecbDecryptApi`'s function as emitted. -/
def ecbDecrypt : Prog isa :=
  scrubSel .sse 0 272 [(8, 17)]
    (Impl.StackScratch.X86_64.withStackScratchWiped 264 .rcx 2 Impl.Blowfish.X86_64.Shared.ecbDecrypt)

/-- `Spec.Blowfish.cbcEncryptChainedApi`'s function as emitted. -/
def cbcEncrypt : Prog isa := Impl.Save.X86_64.withSave [.rbp] <|
  scrubSel .sse 0 104 [(0, 1)]
    (Impl.StackScratch.X86_64.withStackScratchWiped 96 .r8 11 Impl.Blowfish.X86_64.Shared.cbcEncryptChained)

/-- `Spec.Blowfish.cbcDecryptChainedApi`'s function as emitted. -/
def cbcDecrypt : Prog isa := Impl.Save.X86_64.withSave [.rbp] <|
  scrubSel .sse 0 104 [(0, 1)]
    (Impl.StackScratch.X86_64.withStackScratchWiped 96 .r8 11 Impl.Blowfish.X86_64.Shared.cbcDecryptChained)

/-- `Spec.Blowfish.cfbEncryptApi`'s function as emitted. -/
def cfbEncrypt : Prog isa := Impl.Save.X86_64.withSave [.rbp] <|
  scrubSel .sse 0 104 [(0, 1)]
    (Impl.StackScratch.X86_64.withStackScratchWiped 96 .r8 11 Impl.Blowfish.X86_64.Shared.cfbEncrypt)

/-- `Spec.Blowfish.cfbDecryptApi`'s function as emitted. -/
def cfbDecrypt : Prog isa := Impl.Save.X86_64.withSave [.rbp] <|
  scrubSel .sse 0 104 [(0, 1)]
    (Impl.StackScratch.X86_64.withStackScratchWiped 96 .r8 11 Impl.Blowfish.X86_64.Shared.cfbDecrypt)

/-- `Spec.Blowfish.cfbEncryptFinalApi`'s function as emitted. -/
def cfbEncryptFinal : Prog isa := Impl.Save.X86_64.withSave [.rbp] <|
  scrubSel .sse 0 104 [(0, 1)]
    (Impl.StackScratch.X86_64.withStackScratchWiped 96 .r8 11 Impl.Blowfish.X86_64.Shared.cfbEncryptFinal)

/-- `Spec.Blowfish.cfbDecryptFinalApi`'s function as emitted. -/
def cfbDecryptFinal : Prog isa := Impl.Save.X86_64.withSave [.rbp] <|
  scrubSel .sse 0 104 [(0, 1)]
    (Impl.StackScratch.X86_64.withStackScratchWiped 96 .r8 11 Impl.Blowfish.X86_64.Shared.cfbDecryptFinal)

/-- `Spec.Blowfish.ofbApi`'s function as emitted. -/
def ofb : Prog isa := Impl.Save.X86_64.withSave [.rbp] <|
  scrubSel .sse 0 104 [(0, 1)]
    (Impl.StackScratch.X86_64.withStackScratchWiped 96 .r8 11 Impl.Blowfish.X86_64.Shared.ofb)

/-- `Spec.Blowfish.ofbFinalApi`'s function as emitted. -/
def ofbFinal : Prog isa := Impl.Save.X86_64.withSave [.rbp] <|
  scrubSel .sse 0 104 [(0, 1)]
    (Impl.StackScratch.X86_64.withStackScratchWiped 96 .r8 11 Impl.Blowfish.X86_64.Shared.ofbFinal)

end VG.Impl.Blowfish.X86_64.Fn
