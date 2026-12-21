module

public import VerifiedGarbage.Impl.Frame.AArch64
public import VerifiedGarbage.Impl.Cast5.AArch64.FbFinal
public import VerifiedGarbage.Impl.Cast5.AArch64.Modes
public import VerifiedGarbage.Impl.Cast5.AArch64.Tbl
public import VerifiedGarbage.Impl.Cast5.AArch64.TblModes
public import VerifiedGarbage.Impl.Scrub.AArch64
public import VerifiedGarbage.Impl.Scrub.AArch64.Scrub
public import VerifiedGarbage.Impl.StackScratch.AArch64
public import VerifiedGarbage.TCB.AArch64.Isa
public import VerifiedGarbage.TCB.Code

/-!
# Cast5 on AArch64: the functions as emitted

Each function is its code, then its cleanup: the registers it leaves secrets
in are cleared and, where it leaves any there, its stack is zeroed, so that
it returns without secret residue (`Proof/Cast5/AArch64/`).
-/

@[expose] public section

namespace VG.Impl.Cast5.AArch64.Fn

open VG.AArch64
open VG.Impl.Scrub.AArch64

/-- `c`, then what CAST5-OFB leaves in its registers cleared. -/
def ofbCleared (c : Prog isa) : Prog isa :=
  withClears [.x4, .x6, .x7, .x10, .x13, .x14, .x15]
    [.v0, .v1, .v2, .v3, .v4, .v5, .v16, .v17, .v18, .v19] (some .x4) c

def ofbBase : Prog isa :=
  ofbCleared (Impl.StackScratch.AArch64.withStackScratchWiped 112 .x5 13 Impl.Cast5.AArch64.ofb)

/-- The code of `ofb`, cleanup included, before its frame. -/
def ofb.body : Prog isa := scrubSel 112 [0, 1, 2, 3, 4, 5, 6] ofbBase

/-- `ofb`, in its frame. -/
def ofb : Prog AArch64.isa :=
  Frame.AArch64.framed ofb.body

def ofbFinalBase : Prog isa :=
  ofbCleared (Impl.StackScratch.AArch64.withStackScratchWiped 112 .x5 13 Impl.Cast5.AArch64.ofbFinal)

/-- The code of `ofbFinal`, cleanup included, before its frame. -/
def ofbFinal.body : Prog isa := scrubSel 112 [0, 1, 2, 3, 4, 5, 6] ofbFinalBase

/-- `ofbFinal`, in its frame. -/
def ofbFinal : Prog AArch64.isa :=
  Frame.AArch64.framed ofbFinal.body

def tblCleared (c : Prog isa) : Prog isa :=
  withClears [.x6, .x8, .x9] [.v0, .v1, .v4, .v5, .v6, .v7, .v16, .v17, .v18, .v19, .v20, .v21, .v22,
    .v23, .v24, .v25, .v26, .v27] (some .x6) c

/-- The code of `cbcDecryptChained`, cleanup included, before its frame. -/
def cbcDecryptChained.body : Prog isa :=
  tblCleared (Impl.StackScratch.AArch64.withStackScratchWiped 224 .x5 28 Impl.Cast5.AArch64.Tbl.cbcDecryptChained)

/-- `cbcDecryptChained`, in its frame. -/
def cbcDecryptChained : Prog AArch64.isa :=
  Frame.AArch64.framed cbcDecryptChained.body

def cbcEncryptChainedBase : Prog isa :=
  ofbCleared (Impl.StackScratch.AArch64.withStackScratchWiped 112 .x5 13 Impl.Cast5.AArch64.cbcEncryptChained)

/-- The code of `cbcEncryptChained`, cleanup included, before its frame. -/
def cbcEncryptChained.body : Prog isa := scrubSel 112 [6] cbcEncryptChainedBase

/-- `cbcEncryptChained`, in its frame. -/
def cbcEncryptChained : Prog AArch64.isa :=
  Frame.AArch64.framed cbcEncryptChained.body

/-- The code of `cfbDecrypt`, cleanup included, before its frame. -/
def cfbDecrypt.body : Prog isa :=
  tblCleared (Impl.StackScratch.AArch64.withStackScratchWiped 224 .x5 28 Impl.Cast5.AArch64.Tbl.cfbDecrypt)

/-- `cfbDecrypt`, in its frame. -/
def cfbDecrypt : Prog AArch64.isa :=
  Frame.AArch64.framed cfbDecrypt.body

def cfbDecryptFinalBase : Prog isa :=
  ofbCleared (Impl.StackScratch.AArch64.withStackScratchWiped 112 .x5 13 Impl.Cast5.AArch64.cfbDecryptFinal)

/-- The code of `cfbDecryptFinal`, cleanup included, before its frame. -/
def cfbDecryptFinal.body : Prog isa := scrubSel 112 [6] cfbDecryptFinalBase

/-- `cfbDecryptFinal`, in its frame. -/
def cfbDecryptFinal : Prog AArch64.isa :=
  Frame.AArch64.framed cfbDecryptFinal.body

def cfbEncryptBase : Prog isa :=
  ofbCleared (Impl.StackScratch.AArch64.withStackScratchWiped 112 .x5 13 Impl.Cast5.AArch64.cfbEncrypt)

/-- The code of `cfbEncrypt`, cleanup included, before its frame. -/
def cfbEncrypt.body : Prog isa := scrubSel 112 [6] cfbEncryptBase

/-- `cfbEncrypt`, in its frame. -/
def cfbEncrypt : Prog AArch64.isa :=
  Frame.AArch64.framed cfbEncrypt.body

def cfbEncryptFinalBase : Prog isa :=
  ofbCleared (Impl.StackScratch.AArch64.withStackScratchWiped 112 .x5 13 Impl.Cast5.AArch64.cfbEncryptFinal)

/-- The code of `cfbEncryptFinal`, cleanup included, before its frame. -/
def cfbEncryptFinal.body : Prog isa := scrubSel 112 [6] cfbEncryptFinalBase

/-- `cfbEncryptFinal`, in its frame. -/
def cfbEncryptFinal : Prog AArch64.isa :=
  Frame.AArch64.framed cfbEncryptFinal.body

/-- `c`, then the clears of what both directions leave. -/
def ecbCleared (c : Prog isa) : Prog isa :=
  withClearsHi [.x6, .x9, .x10, .x13, .x15]
    [.v0, .v1, .v4, .v5, .v6, .v7, .v16, .v17, .v18, .v19, .v20, .v21, .v22, .v23, .v24, .v25,
     .v26, .v27] (some .x6) .x6 [.v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15] c

/-- The code of `ecbDecrypt`, cleanup included, before its frame. -/
def ecbDecrypt.body : Prog isa := ecbCleared Impl.Cast5.AArch64.Tbl.ecbDecrypt

/-- `ecbDecrypt`, in its frame. -/
def ecbDecrypt : Prog isa := Frame.AArch64.framed (Frame.AArch64.recordCalls 1 ecbDecrypt.body)

/-- The code of `ecbEncrypt`, cleanup included, before its frame. -/
def ecbEncrypt.body : Prog isa := ecbCleared Impl.Cast5.AArch64.Tbl.ecbEncrypt

/-- `ecbEncrypt`, in its frame. -/
def ecbEncrypt : Prog isa := Frame.AArch64.framed (Frame.AArch64.recordCalls 1 ecbEncrypt.body)

end VG.Impl.Cast5.AArch64.Fn
