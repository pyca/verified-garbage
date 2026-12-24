module

public import VerifiedGarbage.Impl.Rc2.X86_64.Cbc
public import VerifiedGarbage.Impl.Frame.X86_64
public import VerifiedGarbage.Impl.Rc2.X86_64.Shared
public import VerifiedGarbage.Impl.Scrub.X86_64.Fn
public import VerifiedGarbage.Impl.StackScratch.X86_64

/-! # RC2 on x86-64: the functions as emitted

Each function, then its cleanup (`Impl.Scrub.X86_64.scrubSel v rb n rs`):
every SSE register and every caller-saved register but the `rb` bits of the
result cleared, and of the `n` bytes of stack its frames use, only the runs
of granules `rs` that the residue analysis (`X86_64.RTaint`) finds may
differ between two runs zeroed.
-/

@[expose] public section

namespace VG.Impl.Rc2.X86_64.Fn

open VG.X86_64
open VG.Impl.Scrub.X86_64 (scrubSel)

/-- `Spec.Rc2.cbcInitApi`'s function, before it saves its frame record. -/
def cbcInit.body : Prog isa :=
  scrubSel .sse 32 608 [(8, 2)]
    (Impl.StackScratch.X86_64.withStackArgScratchWiped 592 0 72 (Impl.Rc2.X86_64.Shared.init Shared.piCall))

/-- `Spec.Rc2.cbcInitApi`'s function as emitted: it saves its own frame
record, and the key expansion it calls saves one too
(`Impl.Frame.X86_64.recordCalls`). -/
def cbcInit : Prog isa := Impl.Frame.X86_64.framed (Impl.Frame.X86_64.recordCalls 1 cbcInit.body)

/-- `Spec.Rc2.cbcEncryptChainedApi`'s function as emitted. -/
def cbcEncryptChained.body : Prog isa :=
  scrubSel .sse 0 528 [(8, 1)]
    (Impl.StackScratch.X86_64.withStackScratchWiped 520 .r8 64 Impl.Rc2.X86_64.Cbc.encrypt)

/-- `cbcEncryptChained.body` saving its own frame record. -/
def cbcEncryptChained : Prog isa := Impl.Frame.X86_64.framed cbcEncryptChained.body

/-- `Spec.Rc2.cbcDecryptChainedApi`'s function as emitted. -/
def cbcDecryptChained.body : Prog isa :=
  scrubSel .sse 0 528 [(8, 1)]
    (Impl.StackScratch.X86_64.withStackScratchWiped 520 .r8 64 Impl.Rc2.X86_64.Cbc.decrypt)

/-- `cbcDecryptChained.body` saving its own frame record. -/
def cbcDecryptChained : Prog isa := Impl.Frame.X86_64.framed cbcDecryptChained.body

end VG.Impl.Rc2.X86_64.Fn
