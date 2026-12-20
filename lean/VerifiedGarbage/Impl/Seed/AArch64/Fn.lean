module

public import VerifiedGarbage.Impl.Frame.AArch64
public import VerifiedGarbage.Impl.Scrub.AArch64.Writes
public import VerifiedGarbage.Impl.Seed.AArch64.ExpandKey
public import VerifiedGarbage.Impl.Seed.AArch64.FbFinal
public import VerifiedGarbage.Impl.Seed.AArch64.Modes
public import VerifiedGarbage.Impl.StackScratch.AArch64
public import VerifiedGarbage.TCB.AArch64.Isa

/-!
# Seed on AArch64: the functions as emitted

Each function is its code, then its cleanup (`scrubOfC`): the registers it may
write are cleared and its stack is zeroed, by a loop, so that it returns without secret residue (`Proof/Seed/AArch64/`).
-/

@[expose] public section

namespace VG.Impl.Seed.AArch64.Fn

open VG.AArch64
open VG.Impl.Scrub.AArch64

/-- The code of `ecbDecrypt`, cleanup included, before its frame. -/
def ecbDecrypt.body : Prog isa :=
  scrubOfC 1472 0 (Impl.StackScratch.AArch64.withStackScratch 1456 .x3 Impl.Seed.AArch64.ecbDecrypt)

/-- `vg_seed_ecb_decrypt`. -/
def ecbDecrypt : Prog AArch64.isa :=
  Frame.AArch64.framed (Frame.AArch64.recordCalls 1 ecbDecrypt.body)

/-- The code of `ecbEncrypt`, cleanup included, before its frame. -/
def ecbEncrypt.body : Prog isa :=
  scrubOfC 1472 0 (Impl.StackScratch.AArch64.withStackScratch 1456 .x3 Impl.Seed.AArch64.ecbEncrypt)

/-- `vg_seed_ecb_encrypt`. -/
def ecbEncrypt : Prog AArch64.isa :=
  Frame.AArch64.framed (Frame.AArch64.recordCalls 1 ecbEncrypt.body)

/-- The code of `cbcDecryptChained`, cleanup included, before its frame. -/
def cbcDecryptChained.body : Prog isa :=
  scrubOfC 1456 0 (Impl.StackScratch.AArch64.withStackScratch 1456 .x4 Impl.Seed.AArch64.cbcDecryptChained)

/-- `vg_seed_cbc_decrypt_chained`. -/
def cbcDecryptChained : Prog AArch64.isa :=
  Frame.AArch64.framed (Frame.AArch64.recordCalls 1 cbcDecryptChained.body)

/-- The code of `cbcEncryptChained`, cleanup included, before its frame. -/
def cbcEncryptChained.body : Prog isa :=
  scrubOfC 1456 0 (Impl.StackScratch.AArch64.withStackScratch 1456 .x4 Impl.Seed.AArch64.cbcEncryptChained)

/-- `vg_seed_cbc_encrypt_chained`. -/
def cbcEncryptChained : Prog AArch64.isa :=
  Frame.AArch64.framed cbcEncryptChained.body

/-- The code of `cfbDecrypt`, cleanup included, before its frame. -/
def cfbDecrypt.body : Prog isa :=
  scrubOfC 1456 0 (Impl.StackScratch.AArch64.withStackScratch 1456 .x4 Impl.Seed.AArch64.cfbDecrypt)

/-- `vg_seed_cfb128_decrypt`. -/
def cfbDecrypt : Prog AArch64.isa :=
  Frame.AArch64.framed (Frame.AArch64.recordCalls 1 cfbDecrypt.body)

/-- The code of `cfbDecryptFinal`, cleanup included, before its frame. -/
def cfbDecryptFinal.body : Prog isa :=
  scrubOfC 1456 0 (Impl.StackScratch.AArch64.withStackScratch 1456 .x4 Impl.Seed.AArch64.cfbDecryptFinal)

/-- `vg_seed_cfb128_decrypt_final`. -/
def cfbDecryptFinal : Prog AArch64.isa :=
  Frame.AArch64.framed cfbDecryptFinal.body

/-- The code of `cfbEncrypt`, cleanup included, before its frame. -/
def cfbEncrypt.body : Prog isa :=
  scrubOfC 1456 0 (Impl.StackScratch.AArch64.withStackScratch 1456 .x4 Impl.Seed.AArch64.cfbEncrypt)

/-- `vg_seed_cfb128_encrypt`. -/
def cfbEncrypt : Prog AArch64.isa :=
  Frame.AArch64.framed cfbEncrypt.body

/-- The code of `cfbEncryptFinal`, cleanup included, before its frame. -/
def cfbEncryptFinal.body : Prog isa :=
  scrubOfC 1456 0 (Impl.StackScratch.AArch64.withStackScratch 1456 .x4 Impl.Seed.AArch64.cfbEncryptFinal)

/-- `vg_seed_cfb128_encrypt_final`. -/
def cfbEncryptFinal : Prog AArch64.isa :=
  Frame.AArch64.framed cfbEncryptFinal.body

/-- The code of `expandKey`, cleanup included, before its frame. -/
def expandKey.body : Prog isa :=
  scrubOfC 976 0 (Impl.StackScratch.AArch64.withStackScratch 976 .x2 Impl.Seed.AArch64.expandKey)

/-- `vg_seed_expand_key`. -/
def expandKey : Prog AArch64.isa :=
  Frame.AArch64.framed expandKey.body

/-- The code of `ofb`, cleanup included, before its frame. -/
def ofb.body : Prog isa :=
  scrubOfC 1456 0 (Impl.StackScratch.AArch64.withStackScratch 1456 .x4 Impl.Seed.AArch64.ofb)

/-- `vg_seed_ofb`. -/
def ofb : Prog AArch64.isa :=
  Frame.AArch64.framed ofb.body

/-- The code of `ofbFinal`, cleanup included, before its frame. -/
def ofbFinal.body : Prog isa :=
  scrubOfC 1456 0 (Impl.StackScratch.AArch64.withStackScratch 1456 .x4 Impl.Seed.AArch64.ofbFinal)

/-- `vg_seed_ofb_final`. -/
def ofbFinal : Prog AArch64.isa :=
  Frame.AArch64.framed ofbFinal.body

end VG.Impl.Seed.AArch64.Fn
