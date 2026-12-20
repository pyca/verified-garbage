module

public import VerifiedGarbage.Impl.Frame.AArch64
public import VerifiedGarbage.Impl.Scrub.AArch64.Writes
public import VerifiedGarbage.Impl.StackScratch.AArch64
public import VerifiedGarbage.Impl.TripleDes.AArch64.Cbc
public import VerifiedGarbage.Impl.TripleDes.AArch64.ExpandKey
public import VerifiedGarbage.Impl.TripleDes.AArch64.Fb
public import VerifiedGarbage.Impl.TripleDes.AArch64.FbFinal
public import VerifiedGarbage.Impl.TripleDes.AArch64.Short
public import VerifiedGarbage.TCB.AArch64.Isa

/-!
# TripleDes on AArch64: the functions as emitted

Each function is its code, then its cleanup (`scrubOfC`): the registers it may
write are cleared and its stack is zeroed, by a loop, so that it returns without secret residue (`Proof/TripleDes/AArch64/`).
-/

@[expose] public section

namespace VG.Impl.TripleDes.AArch64.Fn

open VG.AArch64
open VG.Impl.Scrub.AArch64

/-- The code of `cbcDecryptChained`, cleanup included, before its frame. -/
def cbcDecryptChained.body : Prog isa :=
  scrubOfC 1120 0 (Impl.StackScratch.AArch64.withStackScratch 1120 .x4 Impl.TripleDes.AArch64.Short.cbcDecryptChained)

/-- `vg_triple_des_cbc_decrypt_chained`. -/
def cbcDecryptChained : Prog AArch64.isa :=
  Frame.AArch64.framed cbcDecryptChained.body

/-- The code of `cbcEncryptChained`, cleanup included, before its frame. -/
def cbcEncryptChained.body : Prog isa :=
  scrubOfC 464 0 (Impl.StackScratch.AArch64.withStackScratch 464 .x4 Impl.TripleDes.AArch64.TablesCbc.encrypt)

/-- `vg_triple_des_cbc_encrypt_chained`. -/
def cbcEncryptChained : Prog AArch64.isa :=
  Frame.AArch64.framed cbcEncryptChained.body

/-- The code of `cfb8Decrypt`, cleanup included, before its frame. -/
def cfb8Decrypt.body : Prog isa :=
  scrubOfC 560 0 (Impl.StackScratch.AArch64.withStackScratch 560 .x4 Impl.TripleDes.AArch64.cfb8Decrypt)

/-- `vg_triple_des_cfb8_decrypt`. -/
def cfb8Decrypt : Prog AArch64.isa :=
  Frame.AArch64.framed cfb8Decrypt.body

/-- The code of `cfb8Encrypt`, cleanup included, before its frame. -/
def cfb8Encrypt.body : Prog isa :=
  scrubOfC 560 0 (Impl.StackScratch.AArch64.withStackScratch 560 .x4 Impl.TripleDes.AArch64.cfb8Encrypt)

/-- `vg_triple_des_cfb8_encrypt`. -/
def cfb8Encrypt : Prog AArch64.isa :=
  Frame.AArch64.framed cfb8Encrypt.body

/-- The code of `cfbDecrypt`, cleanup included, before its frame. -/
def cfbDecrypt.body : Prog isa :=
  scrubOfC 1120 0 (Impl.StackScratch.AArch64.withStackScratch 1120 .x4 Impl.TripleDes.AArch64.Short.cfb64Decrypt)

/-- `vg_triple_des_cfb64_decrypt`. -/
def cfbDecrypt : Prog AArch64.isa :=
  Frame.AArch64.framed cfbDecrypt.body

/-- The code of `cfbDecryptFinal`, cleanup included, before its frame. -/
def cfbDecryptFinal.body : Prog isa :=
  scrubOfC 560 0 (Impl.StackScratch.AArch64.withStackScratch 560 .x4 Impl.TripleDes.AArch64.cfbDecryptFinal)

/-- `vg_triple_des_cfb64_decrypt_final`. -/
def cfbDecryptFinal : Prog AArch64.isa :=
  Frame.AArch64.framed cfbDecryptFinal.body

/-- The code of `cfbEncrypt`, cleanup included, before its frame. -/
def cfbEncrypt.body : Prog isa :=
  scrubOfC 560 0 (Impl.StackScratch.AArch64.withStackScratch 560 .x4 Impl.TripleDes.AArch64.cfbEncrypt)

/-- `vg_triple_des_cfb64_encrypt`. -/
def cfbEncrypt : Prog AArch64.isa :=
  Frame.AArch64.framed cfbEncrypt.body

/-- The code of `cfbEncryptFinal`, cleanup included, before its frame. -/
def cfbEncryptFinal.body : Prog isa :=
  scrubOfC 560 0 (Impl.StackScratch.AArch64.withStackScratch 560 .x4 Impl.TripleDes.AArch64.cfbEncryptFinal)

/-- `vg_triple_des_cfb64_encrypt_final`. -/
def cfbEncryptFinal : Prog AArch64.isa :=
  Frame.AArch64.framed cfbEncryptFinal.body

/-- The code of `ecbDecrypt`, cleanup included, before its frame. -/
def ecbDecrypt.body : Prog isa :=
  scrubOfC 1024 0 (Impl.StackScratch.AArch64.withStackScratch 1024 .x3 Impl.TripleDes.AArch64.Short.ecbDecrypt)

/-- `vg_triple_des_ecb_decrypt`. -/
def ecbDecrypt : Prog AArch64.isa :=
  Frame.AArch64.framed ecbDecrypt.body

/-- The code of `ecbEncrypt`, cleanup included, before its frame. -/
def ecbEncrypt.body : Prog isa :=
  scrubOfC 1024 0 (Impl.StackScratch.AArch64.withStackScratch 1024 .x3 Impl.TripleDes.AArch64.Short.ecbEncrypt)

/-- `vg_triple_des_ecb_encrypt`. -/
def ecbEncrypt : Prog AArch64.isa :=
  Frame.AArch64.framed ecbEncrypt.body

/-- The code of `ofb`, cleanup included, before its frame. -/
def ofb.body : Prog isa :=
  scrubOfC 560 0 (Impl.StackScratch.AArch64.withStackScratch 560 .x4 Impl.TripleDes.AArch64.ofb)

/-- `vg_triple_des_ofb`. -/
def ofb : Prog AArch64.isa :=
  Frame.AArch64.framed ofb.body

/-- The code of `ofbFinal`, cleanup included, before its frame. -/
def ofbFinal.body : Prog isa :=
  scrubOfC 560 0 (Impl.StackScratch.AArch64.withStackScratch 560 .x4 Impl.TripleDes.AArch64.ofbFinal)

/-- `vg_triple_des_ofb_final`. -/
def ofbFinal : Prog AArch64.isa :=
  Frame.AArch64.framed ofbFinal.body

end VG.Impl.TripleDes.AArch64.Fn
