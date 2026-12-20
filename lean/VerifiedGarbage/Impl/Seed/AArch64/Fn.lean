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

/-- `vg_seed_ecb_decrypt`. -/
def ecbDecrypt : Prog isa :=
  scrubOfC 1472 0 (Impl.StackScratch.AArch64.withStackScratch 1456 .x3 Impl.Seed.AArch64.ecbDecrypt)

/-- `ecbDecrypt` in a frame that holds its frame record: the function as emitted. -/
def ecbDecrypt.framed : Prog AArch64.isa :=
  Frame.AArch64.framed ecbDecrypt

/-- `vg_seed_ecb_encrypt`. -/
def ecbEncrypt : Prog isa :=
  scrubOfC 1472 0 (Impl.StackScratch.AArch64.withStackScratch 1456 .x3 Impl.Seed.AArch64.ecbEncrypt)

/-- `ecbEncrypt` in a frame that holds its frame record: the function as emitted. -/
def ecbEncrypt.framed : Prog AArch64.isa :=
  Frame.AArch64.framed ecbEncrypt

/-- `vg_seed_cbc_decrypt_chained`. -/
def cbcDecryptChained : Prog isa :=
  scrubOfC 1456 0 (Impl.StackScratch.AArch64.withStackScratch 1456 .x4 Impl.Seed.AArch64.cbcDecryptChained)

/-- `cbcDecryptChained` in a frame that holds its frame record: the function as emitted. -/
def cbcDecryptChained.framed : Prog AArch64.isa :=
  Frame.AArch64.framed cbcDecryptChained

/-- `vg_seed_cbc_encrypt_chained`. -/
def cbcEncryptChained : Prog isa :=
  scrubOfC 1456 0 (Impl.StackScratch.AArch64.withStackScratch 1456 .x4 Impl.Seed.AArch64.cbcEncryptChained)

/-- `cbcEncryptChained` in a frame that holds its frame record: the function as emitted. -/
def cbcEncryptChained.framed : Prog AArch64.isa :=
  Frame.AArch64.framed cbcEncryptChained

/-- `vg_seed_cfb128_decrypt`. -/
def cfbDecrypt : Prog isa :=
  scrubOfC 1456 0 (Impl.StackScratch.AArch64.withStackScratch 1456 .x4 Impl.Seed.AArch64.cfbDecrypt)

/-- `cfbDecrypt` in a frame that holds its frame record: the function as emitted. -/
def cfbDecrypt.framed : Prog AArch64.isa :=
  Frame.AArch64.framed cfbDecrypt

/-- `vg_seed_cfb128_decrypt_final`. -/
def cfbDecryptFinal : Prog isa :=
  scrubOfC 1456 0 (Impl.StackScratch.AArch64.withStackScratch 1456 .x4 Impl.Seed.AArch64.cfbDecryptFinal)

/-- `cfbDecryptFinal` in a frame that holds its frame record: the function as emitted. -/
def cfbDecryptFinal.framed : Prog AArch64.isa :=
  Frame.AArch64.framed cfbDecryptFinal

/-- `vg_seed_cfb128_encrypt`. -/
def cfbEncrypt : Prog isa :=
  scrubOfC 1456 0 (Impl.StackScratch.AArch64.withStackScratch 1456 .x4 Impl.Seed.AArch64.cfbEncrypt)

/-- `cfbEncrypt` in a frame that holds its frame record: the function as emitted. -/
def cfbEncrypt.framed : Prog AArch64.isa :=
  Frame.AArch64.framed cfbEncrypt

/-- `vg_seed_cfb128_encrypt_final`. -/
def cfbEncryptFinal : Prog isa :=
  scrubOfC 1456 0 (Impl.StackScratch.AArch64.withStackScratch 1456 .x4 Impl.Seed.AArch64.cfbEncryptFinal)

/-- `cfbEncryptFinal` in a frame that holds its frame record: the function as emitted. -/
def cfbEncryptFinal.framed : Prog AArch64.isa :=
  Frame.AArch64.framed cfbEncryptFinal

/-- `vg_seed_expand_key`. -/
def expandKey : Prog isa :=
  scrubOfC 976 0 (Impl.StackScratch.AArch64.withStackScratch 976 .x2 Impl.Seed.AArch64.expandKey)

/-- `expandKey` in a frame that holds its frame record: the function as emitted. -/
def expandKey.framed : Prog AArch64.isa :=
  Frame.AArch64.framed expandKey

/-- `vg_seed_ofb`. -/
def ofb : Prog isa :=
  scrubOfC 1456 0 (Impl.StackScratch.AArch64.withStackScratch 1456 .x4 Impl.Seed.AArch64.ofb)

/-- `ofb` in a frame that holds its frame record: the function as emitted. -/
def ofb.framed : Prog AArch64.isa :=
  Frame.AArch64.framed ofb

/-- `vg_seed_ofb_final`. -/
def ofbFinal : Prog isa :=
  scrubOfC 1456 0 (Impl.StackScratch.AArch64.withStackScratch 1456 .x4 Impl.Seed.AArch64.ofbFinal)

/-- `ofbFinal` in a frame that holds its frame record: the function as emitted. -/
def ofbFinal.framed : Prog AArch64.isa :=
  Frame.AArch64.framed ofbFinal

end VG.Impl.Seed.AArch64.Fn
