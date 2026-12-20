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

/-- `vg_sm4_ecb_decrypt`. -/
def ecbDecrypt : Prog isa :=
  scrubOfC 3264 0 (Impl.StackScratch.AArch64.withStackScratch 3264 .x3 (Impl.Sm4.AArch64.ecbFew .decrypt))

/-- `ecbDecrypt` in a frame that holds its frame record: the function as emitted. -/
def ecbDecrypt.framed : Prog AArch64.isa :=
  Frame.AArch64.framed ecbDecrypt

/-- `vg_sm4_ecb_encrypt`. -/
def ecbEncrypt : Prog isa :=
  scrubOfC 3264 0 (Impl.StackScratch.AArch64.withStackScratch 3264 .x3 (Impl.Sm4.AArch64.ecbFew .encrypt))

/-- `ecbEncrypt` in a frame that holds its frame record: the function as emitted. -/
def ecbEncrypt.framed : Prog AArch64.isa :=
  Frame.AArch64.framed ecbEncrypt

/-- `vg_sm4_cbc_decrypt_chained`. -/
def cbcDecryptChained : Prog isa :=
  scrubOfC 3264 0 (Impl.StackScratch.AArch64.withStackScratch 3264 .x4 Impl.Sm4.AArch64.cbcDecryptChained)

/-- `cbcDecryptChained` in a frame that holds its frame record: the function as emitted. -/
def cbcDecryptChained.framed : Prog AArch64.isa :=
  Frame.AArch64.framed cbcDecryptChained

/-- `vg_sm4_cbc_decrypt_chained_sm4`. -/
def cbcDecryptChainedSm4 : Prog isa :=
  withClears [.x6, .x8, .x9]
    [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v16, .v17, .v18, .v19, .v20, .v21, .v22, .v23] none
    (Impl.StackScratch.AArch64.withStackScratchWiped 224 .x4 28 Impl.Sm4.AArch64.Sm4e.cbcDecryptChained)

/-- `cbcDecryptChainedSm4` in a frame that holds its frame record: the function as emitted. -/
def cbcDecryptChainedSm4.framed : Prog AArch64.isa :=
  Frame.AArch64.framed cbcDecryptChainedSm4

/-- `vg_sm4_cbc_encrypt_chained`. -/
def cbcEncryptChained : Prog isa :=
  scrubOfC 3264 0 (Impl.StackScratch.AArch64.withStackScratch 3264 .x4 Impl.Sm4.AArch64.cbcEncryptChained)

/-- `cbcEncryptChained` in a frame that holds its frame record: the function as emitted. -/
def cbcEncryptChained.framed : Prog AArch64.isa :=
  Frame.AArch64.framed cbcEncryptChained

/-- `vg_sm4_cbc_encrypt_chained_sm4`. -/
def cbcEncryptChainedSm4 : Prog isa :=
  withClears [.x6, .x7]
    [.v0, .v16, .v17, .v18, .v19, .v20, .v21, .v22, .v23] none
    (Impl.StackScratch.AArch64.withStackScratchWiped 112 .x4 14 Impl.Sm4.AArch64.Sm4e.cbcEncryptChained)

/-- `cbcEncryptChainedSm4` in a frame that holds its frame record: the function as emitted. -/
def cbcEncryptChainedSm4.framed : Prog AArch64.isa :=
  Frame.AArch64.framed cbcEncryptChainedSm4

/-- `vg_sm4_cfb128_decrypt`. -/
def cfbDecrypt : Prog isa :=
  scrubOfC 3264 0 (Impl.StackScratch.AArch64.withStackScratch 3264 .x4 Impl.Sm4.AArch64.cfbDecrypt)

/-- `cfbDecrypt` in a frame that holds its frame record: the function as emitted. -/
def cfbDecrypt.framed : Prog AArch64.isa :=
  Frame.AArch64.framed cfbDecrypt

/-- `vg_sm4_cfb128_decrypt_final`. -/
def cfbDecryptFinal : Prog isa :=
  scrubOfC 3264 0 (Impl.StackScratch.AArch64.withStackScratch 3264 .x4 Impl.Sm4.AArch64.cfbDecryptFinal)

/-- `cfbDecryptFinal` in a frame that holds its frame record: the function as emitted. -/
def cfbDecryptFinal.framed : Prog AArch64.isa :=
  Frame.AArch64.framed cfbDecryptFinal

/-- `vg_sm4_cfb128_decrypt_final_sm4`. -/
def cfbDecryptFinalSm4 : Prog isa :=
  withClears [.x6, .x7]
    [.v0, .v16, .v17, .v18, .v19, .v20, .v21, .v22, .v23] none
    (Impl.StackScratch.AArch64.withStackScratchWiped 112 .x4 14 (Impl.Sm4.AArch64.Sm4e.fbFinal .cfbDec))

/-- `cfbDecryptFinalSm4` in a frame that holds its frame record: the function as emitted. -/
def cfbDecryptFinalSm4.framed : Prog AArch64.isa :=
  Frame.AArch64.framed cfbDecryptFinalSm4

/-- `vg_sm4_cfb128_decrypt_sm4`. -/
def cfbDecryptSm4 : Prog isa :=
  withClears [.x6, .x8, .x9]
    [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v16, .v17, .v18, .v19, .v20, .v21, .v22, .v23] none
    (Impl.StackScratch.AArch64.withStackScratchWiped 224 .x4 28 Impl.Sm4.AArch64.Sm4e.cfbDecrypt)

/-- `cfbDecryptSm4` in a frame that holds its frame record: the function as emitted. -/
def cfbDecryptSm4.framed : Prog AArch64.isa :=
  Frame.AArch64.framed cfbDecryptSm4

/-- `vg_sm4_cfb128_encrypt`. -/
def cfbEncrypt : Prog isa :=
  scrubOfC 3264 0 (Impl.StackScratch.AArch64.withStackScratch 3264 .x4 Impl.Sm4.AArch64.cfbEncrypt)

/-- `cfbEncrypt` in a frame that holds its frame record: the function as emitted. -/
def cfbEncrypt.framed : Prog AArch64.isa :=
  Frame.AArch64.framed cfbEncrypt

/-- `vg_sm4_cfb128_encrypt_final`. -/
def cfbEncryptFinal : Prog isa :=
  scrubOfC 3264 0 (Impl.StackScratch.AArch64.withStackScratch 3264 .x4 Impl.Sm4.AArch64.cfbEncryptFinal)

/-- `cfbEncryptFinal` in a frame that holds its frame record: the function as emitted. -/
def cfbEncryptFinal.framed : Prog AArch64.isa :=
  Frame.AArch64.framed cfbEncryptFinal

/-- `vg_sm4_cfb128_encrypt_final_sm4`. -/
def cfbEncryptFinalSm4 : Prog isa :=
  withClears [.x6, .x7]
    [.v0, .v16, .v17, .v18, .v19, .v20, .v21, .v22, .v23] none
    (Impl.StackScratch.AArch64.withStackScratchWiped 112 .x4 14 (Impl.Sm4.AArch64.Sm4e.fbFinal .cfbEnc))

/-- `cfbEncryptFinalSm4` in a frame that holds its frame record: the function as emitted. -/
def cfbEncryptFinalSm4.framed : Prog AArch64.isa :=
  Frame.AArch64.framed cfbEncryptFinalSm4

/-- `vg_sm4_cfb128_encrypt_sm4`. -/
def cfbEncryptSm4 : Prog isa :=
  withClears [.x6, .x7]
    [.v0, .v16, .v17, .v18, .v19, .v20, .v21, .v22, .v23] none
    (Impl.StackScratch.AArch64.withStackScratchWiped 112 .x4 14 (Impl.Sm4.AArch64.Sm4e.fb .cfbEnc))

/-- `cfbEncryptSm4` in a frame that holds its frame record: the function as emitted. -/
def cfbEncryptSm4.framed : Prog AArch64.isa :=
  Frame.AArch64.framed cfbEncryptSm4

/-- `vg_sm4_ofb`. -/
def ofb : Prog isa :=
  scrubOfC 3264 0 (Impl.StackScratch.AArch64.withStackScratch 3264 .x4 Impl.Sm4.AArch64.ofb)

/-- `ofb` in a frame that holds its frame record: the function as emitted. -/
def ofb.framed : Prog AArch64.isa :=
  Frame.AArch64.framed ofb

/-- `vg_sm4_ofb_final`. -/
def ofbFinal : Prog isa :=
  scrubOfC 3264 0 (Impl.StackScratch.AArch64.withStackScratch 3264 .x4 Impl.Sm4.AArch64.ofbFinal)

/-- `ofbFinal` in a frame that holds its frame record: the function as emitted. -/
def ofbFinal.framed : Prog AArch64.isa :=
  Frame.AArch64.framed ofbFinal

/-- `vg_sm4_ofb_final_sm4`. -/
def ofbFinalSm4 : Prog isa :=
  withClears [.x6, .x7]
    [.v0, .v16, .v17, .v18, .v19, .v20, .v21, .v22, .v23] none
    (Impl.StackScratch.AArch64.withStackScratchWiped 112 .x4 14 (Impl.Sm4.AArch64.Sm4e.fbFinal .ofb))

/-- `ofbFinalSm4` in a frame that holds its frame record: the function as emitted. -/
def ofbFinalSm4.framed : Prog AArch64.isa :=
  Frame.AArch64.framed ofbFinalSm4

/-- `vg_sm4_ofb_sm4`. -/
def ofbSm4 : Prog isa :=
  withClears [.x6, .x7]
    [.v0, .v16, .v17, .v18, .v19, .v20, .v21, .v22, .v23] none
    (Impl.StackScratch.AArch64.withStackScratchWiped 112 .x4 14 (Impl.Sm4.AArch64.Sm4e.fb .ofb))

/-- `ofbSm4` in a frame that holds its frame record: the function as emitted. -/
def ofbSm4.framed : Prog AArch64.isa :=
  Frame.AArch64.framed ofbSm4

/-- The vector registers `ecb` leaves secrets in. -/
def ecbLeft : List VReg :=
  [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v16, .v17, .v18, .v19, .v20, .v21, .v22, .v23]

/-- `ecb dir`, then `ecbLeft` cleared. -/
def ecb (dir : Impl.Sm4.AArch64.Dir) : Prog isa := withClears [] ecbLeft none (Impl.Sm4.AArch64.Sm4e.ecb dir)

end VG.Impl.Sm4.AArch64.Fn
