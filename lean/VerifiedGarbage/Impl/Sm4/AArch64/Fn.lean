module

public import VerifiedGarbage.Impl.Frame.AArch64
public import VerifiedGarbage.Impl.Modes.FbMode
public import VerifiedGarbage.Impl.Scrub.AArch64
public import VerifiedGarbage.Impl.Scrub.AArch64.Writes
public import VerifiedGarbage.Impl.Sm4.AArch64.Cbc
public import VerifiedGarbage.Impl.Sm4.AArch64.Ecb
public import VerifiedGarbage.Impl.Sm4.AArch64.EcbFew
public import VerifiedGarbage.Impl.Sm4.AArch64.Fb
public import VerifiedGarbage.Impl.Sm4.AArch64.FbFinal
public import VerifiedGarbage.Impl.Sm4.AArch64.Sm4e.Ecb
public import VerifiedGarbage.Impl.Sm4.AArch64.Sm4e.Modes
public import VerifiedGarbage.Impl.StackScratch.AArch64
public import VerifiedGarbage.Spec.Sm4
public import VerifiedGarbage.TCB.AArch64.Isa

/-!
# Sm4 on AArch64: the functions as emitted

Each function is its code, then its cleanup: the registers it leaves secrets
in are cleared and, where it leaves any there, its stack is zeroed (by a loop
for the bitsliced modes, `scrubOfC`), so that
it returns without secret residue (`Proof/Sm4/AArch64/`).
-/

@[expose] public section

namespace VG.Impl.Sm4.AArch64.Fn

open VG.AArch64
open VG.Impl.Scrub.AArch64

/-- The code of `ecbDecrypt`, cleanup included, before its frame. -/
def ecbDecrypt.body : Prog isa :=
  scrubOfC 3264 0 (Impl.StackScratch.AArch64.withStackScratch 3264 .x3 (Impl.Sm4.AArch64.ecbFew .decrypt))

/-- `vg_sm4_ecb_decrypt`. -/
def ecbDecrypt : Prog AArch64.isa :=
  Frame.AArch64.framed (Frame.AArch64.recordCalls 1 ecbDecrypt.body)

/-- The code of `ecbEncrypt`, cleanup included, before its frame. -/
def ecbEncrypt.body : Prog isa :=
  scrubOfC 3264 0 (Impl.StackScratch.AArch64.withStackScratch 3264 .x3 (Impl.Sm4.AArch64.ecbFew .encrypt))

/-- `vg_sm4_ecb_encrypt`. -/
def ecbEncrypt : Prog AArch64.isa :=
  Frame.AArch64.framed (Frame.AArch64.recordCalls 1 ecbEncrypt.body)

/-- The code of `cbcDecryptChained`, cleanup included, before its frame. -/
def cbcDecryptChained.body : Prog isa :=
  scrubOfC 3264 0 (Impl.StackScratch.AArch64.withStackScratch 3264 .x4 Impl.Sm4.AArch64.cbcDecryptChained)

/-- `vg_sm4_cbc_decrypt_chained`. -/
def cbcDecryptChained : Prog AArch64.isa :=
  Frame.AArch64.framed (Frame.AArch64.recordCalls 1 cbcDecryptChained.body)

/-- The code of `cbcDecryptChainedSm4`, cleanup included, before its frame. -/
def cbcDecryptChainedSm4.body : Prog isa :=
  withClears [.x6, .x8, .x9]
    [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v16, .v17, .v18, .v19, .v20, .v21, .v22, .v23] none
    (Impl.StackScratch.AArch64.withStackScratchWiped 224 .x4 28 Impl.Sm4.AArch64.Sm4e.cbcDecryptChained)

/-- `vg_sm4_cbc_decrypt_chained_sm4`. -/
def cbcDecryptChainedSm4 : Prog AArch64.isa :=
  Frame.AArch64.framed cbcDecryptChainedSm4.body

/-- The code of `cbcEncryptChained`, cleanup included, before its frame. -/
def cbcEncryptChained.body : Prog isa :=
  scrubOfC 3264 0 (Impl.StackScratch.AArch64.withStackScratch 3264 .x4 Impl.Sm4.AArch64.cbcEncryptChained)

/-- `vg_sm4_cbc_encrypt_chained`. -/
def cbcEncryptChained : Prog AArch64.isa :=
  Frame.AArch64.framed cbcEncryptChained.body

/-- The code of `cbcEncryptChainedSm4`, cleanup included, before its frame. -/
def cbcEncryptChainedSm4.body : Prog isa :=
  withClears [.x6, .x7]
    [.v0, .v16, .v17, .v18, .v19, .v20, .v21, .v22, .v23] none
    (Impl.StackScratch.AArch64.withStackScratchWiped 112 .x4 14 Impl.Sm4.AArch64.Sm4e.cbcEncryptChained)

/-- `vg_sm4_cbc_encrypt_chained_sm4`. -/
def cbcEncryptChainedSm4 : Prog AArch64.isa :=
  Frame.AArch64.framed cbcEncryptChainedSm4.body

/-- The code of `cfbDecrypt`, cleanup included, before its frame. -/
def cfbDecrypt.body : Prog isa :=
  scrubOfC 3264 0 (Impl.StackScratch.AArch64.withStackScratch 3264 .x4 Impl.Sm4.AArch64.cfbDecrypt)

/-- `vg_sm4_cfb128_decrypt`. -/
def cfbDecrypt : Prog AArch64.isa :=
  Frame.AArch64.framed (Frame.AArch64.recordCalls 1 cfbDecrypt.body)

/-- The code of `cfbDecryptFinal`, cleanup included, before its frame. -/
def cfbDecryptFinal.body : Prog isa :=
  scrubOfC 3264 0 (Impl.StackScratch.AArch64.withStackScratch 3264 .x4 Impl.Sm4.AArch64.cfbDecryptFinal)

/-- `vg_sm4_cfb128_decrypt_final`. -/
def cfbDecryptFinal : Prog AArch64.isa :=
  Frame.AArch64.framed cfbDecryptFinal.body

/-- The code of `cfbDecryptFinalSm4`, cleanup included, before its frame. -/
def cfbDecryptFinalSm4.body : Prog isa :=
  withClears [.x6, .x7]
    [.v0, .v16, .v17, .v18, .v19, .v20, .v21, .v22, .v23] none
    (Impl.StackScratch.AArch64.withStackScratchWiped 112 .x4 14 (Impl.Sm4.AArch64.Sm4e.fbFinal .cfbDec))

/-- `vg_sm4_cfb128_decrypt_final_sm4`. -/
def cfbDecryptFinalSm4 : Prog AArch64.isa :=
  Frame.AArch64.framed cfbDecryptFinalSm4.body

/-- The code of `cfbDecryptSm4`, cleanup included, before its frame. -/
def cfbDecryptSm4.body : Prog isa :=
  withClears [.x6, .x8, .x9]
    [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v16, .v17, .v18, .v19, .v20, .v21, .v22, .v23] none
    (Impl.StackScratch.AArch64.withStackScratchWiped 224 .x4 28 Impl.Sm4.AArch64.Sm4e.cfbDecrypt)

/-- `vg_sm4_cfb128_decrypt_sm4`. -/
def cfbDecryptSm4 : Prog AArch64.isa :=
  Frame.AArch64.framed cfbDecryptSm4.body

/-- The code of `cfbEncrypt`, cleanup included, before its frame. -/
def cfbEncrypt.body : Prog isa :=
  scrubOfC 3264 0 (Impl.StackScratch.AArch64.withStackScratch 3264 .x4 Impl.Sm4.AArch64.cfbEncrypt)

/-- `vg_sm4_cfb128_encrypt`. -/
def cfbEncrypt : Prog AArch64.isa :=
  Frame.AArch64.framed cfbEncrypt.body

/-- The code of `cfbEncryptFinal`, cleanup included, before its frame. -/
def cfbEncryptFinal.body : Prog isa :=
  scrubOfC 3264 0 (Impl.StackScratch.AArch64.withStackScratch 3264 .x4 Impl.Sm4.AArch64.cfbEncryptFinal)

/-- `vg_sm4_cfb128_encrypt_final`. -/
def cfbEncryptFinal : Prog AArch64.isa :=
  Frame.AArch64.framed cfbEncryptFinal.body

/-- The code of `cfbEncryptFinalSm4`, cleanup included, before its frame. -/
def cfbEncryptFinalSm4.body : Prog isa :=
  withClears [.x6, .x7]
    [.v0, .v16, .v17, .v18, .v19, .v20, .v21, .v22, .v23] none
    (Impl.StackScratch.AArch64.withStackScratchWiped 112 .x4 14 (Impl.Sm4.AArch64.Sm4e.fbFinal .cfbEnc))

/-- `vg_sm4_cfb128_encrypt_final_sm4`. -/
def cfbEncryptFinalSm4 : Prog AArch64.isa :=
  Frame.AArch64.framed cfbEncryptFinalSm4.body

/-- The code of `cfbEncryptSm4`, cleanup included, before its frame. -/
def cfbEncryptSm4.body : Prog isa :=
  withClears [.x6, .x7]
    [.v0, .v16, .v17, .v18, .v19, .v20, .v21, .v22, .v23] none
    (Impl.StackScratch.AArch64.withStackScratchWiped 112 .x4 14 (Impl.Sm4.AArch64.Sm4e.fb .cfbEnc))

/-- `vg_sm4_cfb128_encrypt_sm4`. -/
def cfbEncryptSm4 : Prog AArch64.isa :=
  Frame.AArch64.framed cfbEncryptSm4.body

/-- The code of `ofb`, cleanup included, before its frame. -/
def ofb.body : Prog isa :=
  scrubOfC 3264 0 (Impl.StackScratch.AArch64.withStackScratch 3264 .x4 Impl.Sm4.AArch64.ofb)

/-- `vg_sm4_ofb`. -/
def ofb : Prog AArch64.isa :=
  Frame.AArch64.framed ofb.body

/-- The code of `ofbFinal`, cleanup included, before its frame. -/
def ofbFinal.body : Prog isa :=
  scrubOfC 3264 0 (Impl.StackScratch.AArch64.withStackScratch 3264 .x4 Impl.Sm4.AArch64.ofbFinal)

/-- `vg_sm4_ofb_final`. -/
def ofbFinal : Prog AArch64.isa :=
  Frame.AArch64.framed ofbFinal.body

/-- The code of `ofbFinalSm4`, cleanup included, before its frame. -/
def ofbFinalSm4.body : Prog isa :=
  withClears [.x6, .x7]
    [.v0, .v16, .v17, .v18, .v19, .v20, .v21, .v22, .v23] none
    (Impl.StackScratch.AArch64.withStackScratchWiped 112 .x4 14 (Impl.Sm4.AArch64.Sm4e.fbFinal .ofb))

/-- `vg_sm4_ofb_final_sm4`. -/
def ofbFinalSm4 : Prog AArch64.isa :=
  Frame.AArch64.framed ofbFinalSm4.body

/-- The code of `ofbSm4`, cleanup included, before its frame. -/
def ofbSm4.body : Prog isa :=
  withClears [.x6, .x7]
    [.v0, .v16, .v17, .v18, .v19, .v20, .v21, .v22, .v23] none
    (Impl.StackScratch.AArch64.withStackScratchWiped 112 .x4 14 (Impl.Sm4.AArch64.Sm4e.fb .ofb))

/-- `vg_sm4_ofb_sm4`. -/
def ofbSm4 : Prog AArch64.isa :=
  Frame.AArch64.framed ofbSm4.body

/-- The vector registers `ecb` leaves secrets in. -/
def ecbLeft : List VReg :=
  [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v16, .v17, .v18, .v19, .v20, .v21, .v22, .v23]

/-- `ecb dir`, then `ecbLeft` cleared. -/
def ecb (dir : Impl.Sm4.AArch64.Dir) : Prog isa := withClears [] ecbLeft none (Impl.Sm4.AArch64.Sm4e.ecb dir)

end VG.Impl.Sm4.AArch64.Fn
