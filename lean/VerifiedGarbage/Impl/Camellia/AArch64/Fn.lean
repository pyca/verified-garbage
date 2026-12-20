module

public import VerifiedGarbage.Impl.Frame.AArch64
public import VerifiedGarbage.Impl.Camellia.AArch64.Cbc
public import VerifiedGarbage.Impl.Camellia.AArch64.Ecb
public import VerifiedGarbage.Impl.Camellia.AArch64.ExpandKey
public import VerifiedGarbage.Impl.Camellia.AArch64.Fb
public import VerifiedGarbage.Impl.Camellia.AArch64.FbFinal
public import VerifiedGarbage.Impl.Scrub.AArch64
public import VerifiedGarbage.Impl.Scrub.AArch64.Writes
public import VerifiedGarbage.Impl.StackScratch.AArch64
public import VerifiedGarbage.TCB.AArch64.Isa

/-!
# Camellia on AArch64: the functions as emitted

Each function is its code, then its cleanup: the registers it leaves secrets
in are cleared and, where it leaves any there, its stack is zeroed (by a loop
for the modes, `scrubOfC`), so that
it returns without secret residue (`Proof/Camellia/AArch64/`).
-/

@[expose] public section

namespace VG.Impl.Camellia.AArch64.Fn

open VG.AArch64
open VG.Impl.Scrub.AArch64

/-- `vg_camellia_cbc_decrypt_chained`. -/
def cbcDecryptChained : Prog isa :=
  Frame.AArch64.framed <| Frame.AArch64.recordCalls 1 <| scrubOfC 3344 0 (Impl.StackScratch.AArch64.withStackScratch 3344 .x5 Impl.Camellia.AArch64.cbcDecryptChained)

/-- `vg_camellia_cbc_encrypt_chained`. -/
def cbcEncryptChained : Prog isa :=
  Frame.AArch64.framed <| scrubOfC 3344 0 (Impl.StackScratch.AArch64.withStackScratch 3344 .x5 Impl.Camellia.AArch64.cbcEncryptChained)

/-- `vg_camellia_cfb128_decrypt`. -/
def cfbDecrypt : Prog isa :=
  Frame.AArch64.framed <| Frame.AArch64.recordCalls 1 <| scrubOfC 3344 0 (Impl.StackScratch.AArch64.withStackScratch 3344 .x5 Impl.Camellia.AArch64.cfbDecrypt)

/-- `vg_camellia_cfb128_decrypt_final`. -/
def cfbDecryptFinal : Prog isa :=
  Frame.AArch64.framed <| scrubOfC 3344 0 (Impl.StackScratch.AArch64.withStackScratch 3344 .x5 Impl.Camellia.AArch64.cfbDecryptFinal)

/-- `vg_camellia_cfb128_encrypt`. -/
def cfbEncrypt : Prog isa :=
  Frame.AArch64.framed <| scrubOfC 3344 0 (Impl.StackScratch.AArch64.withStackScratch 3344 .x5 Impl.Camellia.AArch64.cfbEncrypt)

/-- `vg_camellia_cfb128_encrypt_final`. -/
def cfbEncryptFinal : Prog isa :=
  Frame.AArch64.framed <| scrubOfC 3344 0 (Impl.StackScratch.AArch64.withStackScratch 3344 .x5 Impl.Camellia.AArch64.cfbEncryptFinal)

/-- `vg_camellia_ecb_decrypt`. -/
def ecbDecrypt : Prog isa :=
  Frame.AArch64.framed <| Frame.AArch64.recordCalls 1 <| scrubOfC 3344 0 (Impl.StackScratch.AArch64.withStackScratch 3344 .x4 (Impl.Camellia.AArch64.ecb .decrypt))

/-- `vg_camellia_ecb_encrypt`. -/
def ecbEncrypt : Prog isa :=
  Frame.AArch64.framed <| Frame.AArch64.recordCalls 1 <| scrubOfC 3344 0 (Impl.StackScratch.AArch64.withStackScratch 3344 .x4 (Impl.Camellia.AArch64.ecb .encrypt))

/-- The code of `expandKey`, cleanup included, before its frame. -/
def expandKey.body : Prog isa :=
  withClears [.x6, .x7, .x8, .x9, .x10, .x11, .x12, .x13]
    [.v0, .v1, .v2, .v3] none
    (Impl.StackScratch.AArch64.withStackScratchWiped 160 .x3 20 Impl.Camellia.AArch64.expandKey)

/-- `vg_camellia_expand_key`. -/
def expandKey : Prog AArch64.isa :=
  Frame.AArch64.framed expandKey.body

/-- `vg_camellia_ofb`. -/
def ofb : Prog isa :=
  Frame.AArch64.framed <| scrubOfC 3344 0 (Impl.StackScratch.AArch64.withStackScratch 3344 .x5 Impl.Camellia.AArch64.ofb)

/-- `vg_camellia_ofb_final`. -/
def ofbFinal : Prog isa :=
  Frame.AArch64.framed <| scrubOfC 3344 0 (Impl.StackScratch.AArch64.withStackScratch 3344 .x5 Impl.Camellia.AArch64.ofbFinal)

end VG.Impl.Camellia.AArch64.Fn
