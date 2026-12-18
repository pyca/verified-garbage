module

public import VerifiedGarbage.Impl.Save.X86_64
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
def expandKey : Prog isa := Impl.Save.X86_64.withSave [.rbp] <|
  scrubAll .sse 0 3224
    (Impl.StackScratch.X86_64.withStackScratch 3216 .rcx (Impl.Camellia.X86_64.Shared.expandKey Impl.Camellia.X86_64.Shared.callAs))

/-- `Spec.Camellia.ecbEncryptApi`'s function as emitted. -/
def ecbEncrypt : Prog isa := Impl.Save.X86_64.withSave [.rbp] <|
  scrubAll .sse 0 3224
    (Impl.StackScratch.X86_64.withStackScratch 3216 .r8 (Impl.Camellia.X86_64.Shared.ecb .encrypt))

/-- `Spec.Camellia.ecbDecryptApi`'s function as emitted. -/
def ecbDecrypt : Prog isa := Impl.Save.X86_64.withSave [.rbp] <|
  scrubAll .sse 0 3224
    (Impl.StackScratch.X86_64.withStackScratch 3216 .r8 (Impl.Camellia.X86_64.Shared.ecb .decrypt))

/-- `Spec.Camellia.cbcEncryptChainedApi`'s function as emitted. -/
def cbcEncrypt : Prog isa := Impl.Save.X86_64.withSave [.rbp] <|
  scrubAll .sse 0 3288
    (Impl.StackScratch.X86_64.withStackScratch 3280 .r9 Impl.Camellia.X86_64.Shared.cbcEncryptChained)

/-- `Spec.Camellia.cbcDecryptChainedApi`'s function as emitted. -/
def cbcDecrypt : Prog isa := Impl.Save.X86_64.withSave [.rbp] <|
  scrubAll .sse 0 3288
    (Impl.StackScratch.X86_64.withStackScratch 3280 .r9 Impl.Camellia.X86_64.Shared.cbcDecryptChained)

/-- `Spec.Camellia.cfbEncryptApi`'s function as emitted. -/
def cfbEncrypt : Prog isa := Impl.Save.X86_64.withSave [.rbp] <|
  scrubAll .sse 0 3288
    (Impl.StackScratch.X86_64.withStackScratch 3280 .r9 Impl.Camellia.X86_64.Shared.cfbEncrypt)

/-- `Spec.Camellia.cfbEncryptFinalApi`'s function as emitted. -/
def cfbEncryptFinal : Prog isa := Impl.Save.X86_64.withSave [.rbp] <|
  scrubAll .sse 0 3288
    (Impl.StackScratch.X86_64.withStackScratch 3280 .r9 Impl.Camellia.X86_64.Shared.cfbEncryptFinal)

/-- `Spec.Camellia.cfbDecryptApi`'s function as emitted. -/
def cfbDecrypt : Prog isa := Impl.Save.X86_64.withSave [.rbp] <|
  scrubAll .sse 0 3288
    (Impl.StackScratch.X86_64.withStackScratch 3280 .r9 Impl.Camellia.X86_64.Shared.cfbDecrypt)

/-- `Spec.Camellia.cfbDecryptFinalApi`'s function as emitted. -/
def cfbDecryptFinal : Prog isa := Impl.Save.X86_64.withSave [.rbp] <|
  scrubAll .sse 0 3288
    (Impl.StackScratch.X86_64.withStackScratch 3280 .r9 Impl.Camellia.X86_64.Shared.cfbDecryptFinal)

/-- `Spec.Camellia.ofbApi`'s function as emitted. -/
def ofb : Prog isa := Impl.Save.X86_64.withSave [.rbp] <|
  scrubAll .sse 0 3288
    (Impl.StackScratch.X86_64.withStackScratch 3280 .r9 Impl.Camellia.X86_64.Shared.ofb)

/-- `Spec.Camellia.ofbFinalApi`'s function as emitted. -/
def ofbFinal : Prog isa := Impl.Save.X86_64.withSave [.rbp] <|
  scrubAll .sse 0 3288
    (Impl.StackScratch.X86_64.withStackScratch 3280 .r9 Impl.Camellia.X86_64.Shared.ofbFinal)

/-- `Spec.Camellia.ctrApi`'s function as emitted. -/
def ctr : Prog isa := Impl.Save.X86_64.withSave [.rbp] <|
  scrubAll .sse 0 3288
    (Impl.StackScratch.X86_64.withStackScratch 3280 .r9 Impl.Camellia.X86_64.Shared.ctr)

/-- `Spec.Camellia.ctrFinalApi`'s function as emitted. -/
def ctrFinal : Prog isa := Impl.Save.X86_64.withSave [.rbp] <|
  scrubAll .sse 0 3368
    (Impl.StackScratch.X86_64.withStackScratch 72 .r9 Impl.Camellia.X86_64.ctrFinal)

end VG.Impl.Camellia.X86_64.Fn
