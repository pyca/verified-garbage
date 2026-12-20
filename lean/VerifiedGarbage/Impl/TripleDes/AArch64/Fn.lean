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

/-- `vg_triple_des_cbc_decrypt_chained`. -/
def cbcDecryptChained : Prog isa :=
  scrubOfC 1120 0 (Impl.StackScratch.AArch64.withStackScratch 1120 .x4 Impl.TripleDes.AArch64.Short.cbcDecryptChained)

/-- `cbcDecryptChained` in a frame that holds its frame record: the function as emitted. -/
def cbcDecryptChained.framed : Prog AArch64.isa :=
  Frame.AArch64.framed cbcDecryptChained

/-- `vg_triple_des_cbc_encrypt_chained`. -/
def cbcEncryptChained : Prog isa :=
  scrubOfC 464 0 (Impl.StackScratch.AArch64.withStackScratch 464 .x4 Impl.TripleDes.AArch64.TablesCbc.encrypt)

/-- `cbcEncryptChained` in a frame that holds its frame record: the function as emitted. -/
def cbcEncryptChained.framed : Prog AArch64.isa :=
  Frame.AArch64.framed cbcEncryptChained

/-- `vg_triple_des_cfb8_decrypt`. -/
def cfb8Decrypt : Prog isa :=
  scrubOfC 560 0 (Impl.StackScratch.AArch64.withStackScratch 560 .x4 Impl.TripleDes.AArch64.cfb8Decrypt)

/-- `cfb8Decrypt` in a frame that holds its frame record: the function as emitted. -/
def cfb8Decrypt.framed : Prog AArch64.isa :=
  Frame.AArch64.framed cfb8Decrypt

/-- `vg_triple_des_cfb8_encrypt`. -/
def cfb8Encrypt : Prog isa :=
  scrubOfC 560 0 (Impl.StackScratch.AArch64.withStackScratch 560 .x4 Impl.TripleDes.AArch64.cfb8Encrypt)

/-- `cfb8Encrypt` in a frame that holds its frame record: the function as emitted. -/
def cfb8Encrypt.framed : Prog AArch64.isa :=
  Frame.AArch64.framed cfb8Encrypt

/-- `vg_triple_des_cfb64_decrypt`. -/
def cfbDecrypt : Prog isa :=
  scrubOfC 1120 0 (Impl.StackScratch.AArch64.withStackScratch 1120 .x4 Impl.TripleDes.AArch64.Short.cfb64Decrypt)

/-- `cfbDecrypt` in a frame that holds its frame record: the function as emitted. -/
def cfbDecrypt.framed : Prog AArch64.isa :=
  Frame.AArch64.framed cfbDecrypt

/-- `vg_triple_des_cfb64_decrypt_final`. -/
def cfbDecryptFinal : Prog isa :=
  scrubOfC 560 0 (Impl.StackScratch.AArch64.withStackScratch 560 .x4 Impl.TripleDes.AArch64.cfbDecryptFinal)

/-- `cfbDecryptFinal` in a frame that holds its frame record: the function as emitted. -/
def cfbDecryptFinal.framed : Prog AArch64.isa :=
  Frame.AArch64.framed cfbDecryptFinal

/-- `vg_triple_des_cfb64_encrypt`. -/
def cfbEncrypt : Prog isa :=
  scrubOfC 560 0 (Impl.StackScratch.AArch64.withStackScratch 560 .x4 Impl.TripleDes.AArch64.cfbEncrypt)

/-- `cfbEncrypt` in a frame that holds its frame record: the function as emitted. -/
def cfbEncrypt.framed : Prog AArch64.isa :=
  Frame.AArch64.framed cfbEncrypt

/-- `vg_triple_des_cfb64_encrypt_final`. -/
def cfbEncryptFinal : Prog isa :=
  scrubOfC 560 0 (Impl.StackScratch.AArch64.withStackScratch 560 .x4 Impl.TripleDes.AArch64.cfbEncryptFinal)

/-- `cfbEncryptFinal` in a frame that holds its frame record: the function as emitted. -/
def cfbEncryptFinal.framed : Prog AArch64.isa :=
  Frame.AArch64.framed cfbEncryptFinal

/-- `vg_triple_des_ecb_decrypt`. -/
def ecbDecrypt : Prog isa :=
  scrubOfC 1024 0 (Impl.StackScratch.AArch64.withStackScratch 1024 .x3 Impl.TripleDes.AArch64.Short.ecbDecrypt)

/-- `ecbDecrypt` in a frame that holds its frame record: the function as emitted. -/
def ecbDecrypt.framed : Prog AArch64.isa :=
  Frame.AArch64.framed ecbDecrypt

/-- `vg_triple_des_ecb_encrypt`. -/
def ecbEncrypt : Prog isa :=
  scrubOfC 1024 0 (Impl.StackScratch.AArch64.withStackScratch 1024 .x3 Impl.TripleDes.AArch64.Short.ecbEncrypt)

/-- `ecbEncrypt` in a frame that holds its frame record: the function as emitted. -/
def ecbEncrypt.framed : Prog AArch64.isa :=
  Frame.AArch64.framed ecbEncrypt

/-- `vg_triple_des_ofb`. -/
def ofb : Prog isa :=
  scrubOfC 560 0 (Impl.StackScratch.AArch64.withStackScratch 560 .x4 Impl.TripleDes.AArch64.ofb)

/-- `ofb` in a frame that holds its frame record: the function as emitted. -/
def ofb.framed : Prog AArch64.isa :=
  Frame.AArch64.framed ofb

/-- `vg_triple_des_ofb_final`. -/
def ofbFinal : Prog isa :=
  scrubOfC 560 0 (Impl.StackScratch.AArch64.withStackScratch 560 .x4 Impl.TripleDes.AArch64.ofbFinal)

/-- `ofbFinal` in a frame that holds its frame record: the function as emitted. -/
def ofbFinal.framed : Prog AArch64.isa :=
  Frame.AArch64.framed ofbFinal

end VG.Impl.TripleDes.AArch64.Fn
