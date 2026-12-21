module

public import VerifiedGarbage.Impl.Frame.AArch64
public import VerifiedGarbage.Impl.Idea.AArch64
public import VerifiedGarbage.Impl.Idea.AArch64.FbFinal
public import VerifiedGarbage.Impl.Idea.AArch64.Modes
public import VerifiedGarbage.Impl.Scrub.AArch64
public import VerifiedGarbage.Impl.StackScratch.AArch64
public import VerifiedGarbage.TCB.AArch64.Isa

/-!
# Idea on AArch64: the functions as emitted

Each function is its code, then its cleanup: the registers it leaves secrets
in are cleared and, where it leaves any there, its stack is zeroed, so that
it returns without secret residue (`Proof/Idea/AArch64/`).
-/

@[expose] public section

namespace VG.Impl.Idea.AArch64.Fn

open VG.AArch64
open VG.Impl.Scrub.AArch64

/-- The code of `cbcDecryptChained`, cleanup included, before its frame. -/
def cbcDecryptChained.body : Prog isa :=
  withClears [.x3, .x4, .x6, .x7, .x8, .x9, .x10, .x11, .x12] [] none
    (Impl.StackScratch.AArch64.withStackScratchWiped 208 .x4 26 Impl.Idea.AArch64.cbcDecryptChained)

/-- `cbcDecryptChained`, in its frame. -/
def cbcDecryptChained : Prog AArch64.isa :=
  Frame.AArch64.framed cbcDecryptChained.body

/-- The code of `cbcEncryptChained`, cleanup included, before its frame. -/
def cbcEncryptChained.body : Prog isa :=
  withClears [.x3, .x4, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x13, .x14] [] none
    (Impl.StackScratch.AArch64.withStackScratchWiped 208 .x4 26 Impl.Idea.AArch64.cbcEncryptChained)

/-- `cbcEncryptChained`, in its frame. -/
def cbcEncryptChained : Prog AArch64.isa :=
  Frame.AArch64.framed cbcEncryptChained.body

/-- The code of `cfbDecrypt`, cleanup included, before its frame. -/
def cfbDecrypt.body : Prog isa :=
  withClears [.x3, .x4, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x13, .x14] [] none
    (Impl.StackScratch.AArch64.withStackScratchWiped 208 .x4 26 Impl.Idea.AArch64.cfbDecrypt)

/-- `cfbDecrypt`, in its frame. -/
def cfbDecrypt : Prog AArch64.isa :=
  Frame.AArch64.framed cfbDecrypt.body

/-- The code of `cfbDecryptFinal`, cleanup included, before its frame. -/
def cfbDecryptFinal.body : Prog isa :=
  withClears [.x3, .x4, .x6, .x7, .x9, .x10, .x11, .x12, .x13, .x14] [] none
    (Impl.StackScratch.AArch64.withStackScratchWiped 208 .x4 26 Impl.Idea.AArch64.cfbDecryptFinal)

/-- `cfbDecryptFinal`, in its frame. -/
def cfbDecryptFinal : Prog AArch64.isa :=
  Frame.AArch64.framed cfbDecryptFinal.body

/-- The code of `cfbEncrypt`, cleanup included, before its frame. -/
def cfbEncrypt.body : Prog isa :=
  withClears [.x3, .x4, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x13, .x14] [] none
    (Impl.StackScratch.AArch64.withStackScratchWiped 208 .x4 26 Impl.Idea.AArch64.cfbEncrypt)

/-- `cfbEncrypt`, in its frame. -/
def cfbEncrypt : Prog AArch64.isa :=
  Frame.AArch64.framed cfbEncrypt.body

/-- The code of `cfbEncryptFinal`, cleanup included, before its frame. -/
def cfbEncryptFinal.body : Prog isa :=
  withClears [.x3, .x4, .x6, .x7, .x9, .x10, .x11, .x12, .x13, .x14] [] none
    (Impl.StackScratch.AArch64.withStackScratchWiped 208 .x4 26 Impl.Idea.AArch64.cfbEncryptFinal)

/-- `cfbEncryptFinal`, in its frame. -/
def cfbEncryptFinal : Prog AArch64.isa :=
  Frame.AArch64.framed cfbEncryptFinal.body

/-- The code of `ofb`, cleanup included, before its frame. -/
def ofb.body : Prog isa :=
  withClears [.x3, .x4, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x13, .x14] [] none
    (Impl.StackScratch.AArch64.withStackScratchWiped 208 .x4 26 Impl.Idea.AArch64.ofb)

/-- `ofb`, in its frame. -/
def ofb : Prog AArch64.isa :=
  Frame.AArch64.framed ofb.body

/-- The code of `ofbFinal`, cleanup included, before its frame. -/
def ofbFinal.body : Prog isa :=
  withClears [.x3, .x4, .x6, .x7, .x9, .x10, .x11, .x12, .x13, .x14] [] none
    (Impl.StackScratch.AArch64.withStackScratchWiped 208 .x4 26 Impl.Idea.AArch64.ofbFinal)

/-- `ofbFinal`, in its frame. -/
def ofbFinal : Prog AArch64.isa :=
  Frame.AArch64.framed ofbFinal.body

/-- `ecb`, then what it leaves cleared, before its frame. -/
def ecb.body : Prog isa :=
  withClears [.x3, .x4, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x13, .x14]
    [] none Impl.Idea.AArch64.ecb

/-- `ecb`, in its frame. -/
def ecb : Prog isa := Frame.AArch64.framed (Frame.AArch64.recordCalls 1 ecb.body)

/-- `expandKey`, then what it leaves cleared. -/
def expandKey : Prog isa :=
  withClears [.x9, .x11]
    [] none Impl.Idea.AArch64.expandKey

/-- `invertKey`, then what it leaves cleared, before its frame. -/
def invertKey.body : Prog isa :=
  withClears [.x3, .x4, .x5, .x6, .x9, .x11, .x12]
    [] none Impl.Idea.AArch64.invertKey

/-- `invertKey`, in its frame. -/
def invertKey : Prog isa := Frame.AArch64.framed (Frame.AArch64.recordCalls 1 invertKey.body)

end VG.Impl.Idea.AArch64.Fn
