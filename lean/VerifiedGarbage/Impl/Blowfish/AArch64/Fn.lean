module

public import VerifiedGarbage.Impl.Frame.AArch64
public import VerifiedGarbage.Impl.Blowfish.AArch64
public import VerifiedGarbage.Impl.Blowfish.AArch64.FbFinal
public import VerifiedGarbage.Impl.Blowfish.AArch64.Modes
public import VerifiedGarbage.Impl.Scrub.AArch64
public import VerifiedGarbage.Impl.StackScratch.AArch64
public import VerifiedGarbage.TCB.AArch64.Isa
public import VerifiedGarbage.TCB.Code

/-!
# Blowfish on AArch64: the functions as emitted

Each function is its code, then its cleanup: the registers it leaves secrets
in are cleared and, where it leaves any there, its stack is zeroed, so that
it returns without secret residue (`Proof/Blowfish/AArch64/`).
-/

@[expose] public section

namespace VG.Impl.Blowfish.AArch64.Fn

open VG.AArch64
open VG.Impl.Scrub.AArch64

/-- The code of `cbcDecryptChained`, cleanup included, before its frame. -/
def cbcDecryptChained.body : Prog isa :=
  withClears [.x6, .x8, .x9] [.v0, .v1, .v4, .v5, .v6, .v7, .v16, .v17, .v18, .v19, .v20, .v21, .v22, .v23, .v24, .v25,
     .v26, .v28, .v29, .v30, .v31] none (Impl.StackScratch.AArch64.withStackScratchWiped 224 .x4 28 Impl.Blowfish.AArch64.cbcDecryptChained)

/-- `cbcDecryptChained`, in its frame. -/
def cbcDecryptChained : Prog AArch64.isa :=
  Frame.AArch64.framed cbcDecryptChained.body

/-- `c`, then the registers a mode leaves secret cleared, the scratch register `xs` among them. -/
def modeCleared (xs : Reg) (c : Prog isa) : Prog isa :=
  withClears [.x6, xs] [.v0, .v1, .v4, .v5, .v6, .v7, .v16, .v17, .v18, .v19, .v20, .v21, .v22, .v23, .v24, .v25,
     .v26, .v28, .v29, .v30, .v31] none c

/-- The code of `cbcEncryptChained`, cleanup included, before its frame. -/
def cbcEncryptChained.body : Prog isa :=
  modeCleared .x7 (Impl.StackScratch.AArch64.withStackScratchWiped 224 .x4 28 Impl.Blowfish.AArch64.cbcEncryptChained)

/-- `cbcEncryptChained`, in its frame. -/
def cbcEncryptChained : Prog AArch64.isa :=
  Frame.AArch64.framed cbcEncryptChained.body

/-- The code of `cfbDecrypt`, cleanup included, before its frame. -/
def cfbDecrypt.body : Prog isa :=
  modeCleared .x7 (Impl.StackScratch.AArch64.withStackScratchWiped 224 .x4 28 Impl.Blowfish.AArch64.cfbDecrypt)

/-- `cfbDecrypt`, in its frame. -/
def cfbDecrypt : Prog AArch64.isa :=
  Frame.AArch64.framed cfbDecrypt.body

/-- The code of `cfbDecryptFinal`, cleanup included, before its frame. -/
def cfbDecryptFinal.body : Prog isa :=
  modeCleared .x7 (Impl.StackScratch.AArch64.withStackScratchWiped 224 .x4 28 Impl.Blowfish.AArch64.cfbDecryptFinal)

/-- `cfbDecryptFinal`, in its frame. -/
def cfbDecryptFinal : Prog AArch64.isa :=
  Frame.AArch64.framed cfbDecryptFinal.body

/-- The code of `cfbEncrypt`, cleanup included, before its frame. -/
def cfbEncrypt.body : Prog isa :=
  modeCleared .x7 (Impl.StackScratch.AArch64.withStackScratchWiped 224 .x4 28 Impl.Blowfish.AArch64.cfbEncrypt)

/-- `cfbEncrypt`, in its frame. -/
def cfbEncrypt : Prog AArch64.isa :=
  Frame.AArch64.framed cfbEncrypt.body

/-- The code of `cfbEncryptFinal`, cleanup included, before its frame. -/
def cfbEncryptFinal.body : Prog isa :=
  modeCleared .x7 (Impl.StackScratch.AArch64.withStackScratchWiped 224 .x4 28 Impl.Blowfish.AArch64.cfbEncryptFinal)

/-- `cfbEncryptFinal`, in its frame. -/
def cfbEncryptFinal : Prog AArch64.isa :=
  Frame.AArch64.framed cfbEncryptFinal.body

def ecbCleared (c : Prog isa) : Prog isa :=
  withClearsHi [.x6, .x10] [.v0, .v1, .v4, .v5, .v6, .v7, .v16, .v17, .v18, .v19, .v20, .v21, .v22, .v23, .v24, .v25,
     .v26, .v28, .v29, .v30, .v31] none .x6 [.v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15] c

/-- The code of `ecbDecrypt`, cleanup included, before its frame. -/
def ecbDecrypt.body : Prog isa :=
  ecbCleared (Impl.StackScratch.AArch64.withStackScratchWiped 256 .x3 32 Impl.Blowfish.AArch64.decrypt)

/-- `ecbDecrypt`, in its frame. -/
def ecbDecrypt : Prog AArch64.isa :=
  Frame.AArch64.framed ecbDecrypt.body

/-- The code of `ecbEncrypt`, cleanup included, before its frame. -/
def ecbEncrypt.body : Prog isa :=
  ecbCleared (Impl.StackScratch.AArch64.withStackScratchWiped 256 .x3 32 Impl.Blowfish.AArch64.encrypt)

/-- `ecbEncrypt`, in its frame. -/
def ecbEncrypt : Prog AArch64.isa :=
  Frame.AArch64.framed ecbEncrypt.body

/-- The code of `ofb`, cleanup included, before its frame. -/
def ofb.body : Prog isa :=
  modeCleared .x7 (Impl.StackScratch.AArch64.withStackScratchWiped 224 .x4 28 Impl.Blowfish.AArch64.ofb)

/-- `ofb`, in its frame. -/
def ofb : Prog AArch64.isa :=
  Frame.AArch64.framed ofb.body

/-- The code of `ofbFinal`, cleanup included, before its frame. -/
def ofbFinal.body : Prog isa :=
  modeCleared .x7 (Impl.StackScratch.AArch64.withStackScratchWiped 224 .x4 28 Impl.Blowfish.AArch64.ofbFinal)

/-- `ofbFinal`, in its frame. -/
def ofbFinal : Prog AArch64.isa :=
  Frame.AArch64.framed ofbFinal.body

def expandKey : Prog isa :=
  withClears [.x6, .x8, .x13]
    [.v0, .v1, .v4, .v5, .v6, .v7, .v16, .v17, .v18, .v19, .v20, .v21, .v22, .v23, .v24, .v25,
     .v26, .v28, .v29, .v30, .v31] none Impl.Blowfish.AArch64.expandKey

end VG.Impl.Blowfish.AArch64.Fn
