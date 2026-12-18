module

public import VerifiedGarbage.Impl.Save.X86_64
public import VerifiedGarbage.Impl.Scrub.X86_64.Fn
public import VerifiedGarbage.Impl.Sm4.X86_64.Cbc
public import VerifiedGarbage.Impl.Sm4.X86_64.Ctr
public import VerifiedGarbage.Impl.Sm4.X86_64.CtrFinal
public import VerifiedGarbage.Impl.Sm4.X86_64.Ecb
public import VerifiedGarbage.Impl.Sm4.X86_64.ExpandKey
public import VerifiedGarbage.Impl.Sm4.X86_64.Fb
public import VerifiedGarbage.Impl.Sm4.X86_64.FbFinal
public import VerifiedGarbage.Impl.Sm4.X86_64.Shared
public import VerifiedGarbage.Impl.StackScratch.X86_64

/-! # Sm4 on x86-64: the functions as emitted

Each function, then its cleanup (`Impl.Scrub.X86_64.scrubAll v rb n`): every
vector register at the level `v` and every caller-saved register but the `rb`
bits of the result cleared, and the `n` bytes of stack its frames use, the
working space among them, zeroed.
-/

@[expose] public section

namespace VG.Impl.Sm4.X86_64.Fn

open VG.X86_64
open VG.Impl.Scrub.X86_64 (scrubAll)

/-- The key expansion core also called by SM4-GCM. Its frame is wiped by
its caller. -/
def keyCore : Prog isa :=
  Impl.StackScratch.X86_64.withStackScratch 3144 .rdx Impl.Sm4.X86_64.expandKey

/-- Call the shared core with the System V stack alignment. -/
def keyCall : Prog isa :=
  .frame (.subRsp 8) (.call "vg_sm4_expand_key_core" keyCore) (.addRsp 8)

/-- `Spec.Sm4.expandKeyApi`'s function as emitted, clearing the core's
frame, return-address slot and alignment slot. -/
def expandKey : Prog isa := Impl.Save.X86_64.withSave [.rbp] <| scrubAll .sse 0 3168 keyCall

/-- `Spec.Sm4.ecbEncryptApi`'s function as emitted. -/
def ecbEncrypt : Prog isa := Impl.Save.X86_64.withSave [.rbp] <|
  scrubAll .sse 0 3144
    (Impl.StackScratch.X86_64.withStackScratch 3128 .rcx (Impl.Sm4.X86_64.Shared.ecb .encrypt))

/-- `Spec.Sm4.ecbDecryptApi`'s function as emitted. -/
def ecbDecrypt : Prog isa := Impl.Save.X86_64.withSave [.rbp] <|
  scrubAll .sse 0 3144
    (Impl.StackScratch.X86_64.withStackScratch 3128 .rcx (Impl.Sm4.X86_64.Shared.ecb .decrypt))

/-- `Spec.Sm4.cbcEncryptChainedApi`'s function as emitted. -/
def cbcEncrypt : Prog isa := Impl.Save.X86_64.withSave [.rbp] <|
  scrubAll .sse 0 3224
    (Impl.StackScratch.X86_64.withStackScratch 3208 .r8 Impl.Sm4.X86_64.Shared.cbcEncryptChained)

/-- `Spec.Sm4.cbcDecryptChainedApi`'s function as emitted. -/
def cbcDecrypt : Prog isa := Impl.Save.X86_64.withSave [.rbp] <|
  scrubAll .sse 0 3224
    (Impl.StackScratch.X86_64.withStackScratch 3208 .r8 Impl.Sm4.X86_64.Shared.cbcDecryptChained)

/-- `Spec.Sm4.cfbEncryptApi`'s function as emitted. -/
def cfbEncrypt : Prog isa := Impl.Save.X86_64.withSave [.rbp] <|
  scrubAll .sse 0 3224
    (Impl.StackScratch.X86_64.withStackScratch 3208 .r8 Impl.Sm4.X86_64.Shared.cfbEncrypt)

/-- `Spec.Sm4.cfbEncryptFinalApi`'s function as emitted. -/
def cfbEncryptFinal : Prog isa := Impl.Save.X86_64.withSave [.rbp] <|
  scrubAll .sse 0 3224
    (Impl.StackScratch.X86_64.withStackScratch 3208 .r8 Impl.Sm4.X86_64.Shared.cfbEncryptFinal)

/-- `Spec.Sm4.cfbDecryptApi`'s function as emitted. -/
def cfbDecrypt : Prog isa := Impl.Save.X86_64.withSave [.rbp] <|
  scrubAll .sse 0 3224
    (Impl.StackScratch.X86_64.withStackScratch 3208 .r8 Impl.Sm4.X86_64.Shared.cfbDecrypt)

/-- `Spec.Sm4.cfbDecryptFinalApi`'s function as emitted. -/
def cfbDecryptFinal : Prog isa := Impl.Save.X86_64.withSave [.rbp] <|
  scrubAll .sse 0 3224
    (Impl.StackScratch.X86_64.withStackScratch 3208 .r8 Impl.Sm4.X86_64.Shared.cfbDecryptFinal)

/-- `Spec.Sm4.ofbApi`'s function as emitted. -/
def ofb : Prog isa := Impl.Save.X86_64.withSave [.rbp] <|
  scrubAll .sse 0 3224
    (Impl.StackScratch.X86_64.withStackScratch 3208 .r8 Impl.Sm4.X86_64.Shared.ofb)

/-- `Spec.Sm4.ofbFinalApi`'s function as emitted. -/
def ofbFinal : Prog isa := Impl.Save.X86_64.withSave [.rbp] <|
  scrubAll .sse 0 3224
    (Impl.StackScratch.X86_64.withStackScratch 3208 .r8 Impl.Sm4.X86_64.Shared.ofbFinal)

/-- `Spec.Sm4.ctrApi`'s function as emitted. -/
def ctr : Prog isa := Impl.Save.X86_64.withSave [.rbp] <|
  scrubAll .sse 0 3224
    (Impl.StackScratch.X86_64.withStackScratch 3208 .r8 Impl.Sm4.X86_64.Shared.ctr)

/-- `Spec.Sm4.ctrFinalApi`'s function as emitted. -/
def ctrFinal : Prog isa := Impl.Save.X86_64.withSave [.rbp] <|
  scrubAll .sse 0 3304
    (Impl.StackScratch.X86_64.withStackScratch 72 .r8 Impl.Sm4.X86_64.ctrFinal)

end VG.Impl.Sm4.X86_64.Fn
