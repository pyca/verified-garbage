module

public import VerifiedGarbage.Impl.Sm4.X86_64.Cbc
public import VerifiedGarbage.Impl.Sm4.X86_64.Ctr32
public import VerifiedGarbage.Impl.Sm4.X86_64.FbFinal

/-!
# SM4 on x86-64, sharing the key setup

ECB and the modes as emitted: each calls the code that builds the table of
bitsliced round keys, a function per direction that all of them share, where
the functions of `Prepared.lean`, `Cbc.lean`, `Ctr.lean`, `Ctr32.lean`,
`Fb.lean` and `FbFinal.lean`, which the proofs run, hold it inline.
-/

@[expose] public section

namespace VG.Impl.Sm4.X86_64.Shared

open VG.X86_64 VG.Impl.Aes.X86_64

/-- The key setup in the direction `d`, called. -/
def keysCall (d : Dir) : Prog isa :=
  .call (match d with | .encrypt => "vg_sm4_table_encrypt" | .decrypt => "vg_sm4_table_decrypt") (keys d)

/-- SM4's core in the direction `d`, calling the key setup. -/
def core (d : Dir) : Impl.Modes.X86_64.Core :=
  { dirCore d with prepare := .seq (.block (setMasks keyMasks)) (parked .xmm14 .r8 (keysCall d)) }

/-- ECB in the direction `d`: `ecbShared` calling the key setup. -/
def ecb (d : Dir) : Prog isa :=
  .seq (.block ([movR sb .rcx, movR .r8 .rdx, movR .rdx .rsi] ++ saveRegs ++ setMasks keyMasks))
    (.seq (parked .xmm14 .r8 (keysCall d))
      (.seq (.block [.alu .test .r8 (.reg .r8)])
        (.seq (.ite .e (.block []) (.loop (groupWith cryptShared) .ne)) (.block restoreRegs))))

/-- `vg_sm4_cbc_encrypt_chained`. -/
def cbcEncryptChained : Prog isa := (core .encrypt).cbcEncryptChained ⟨.rsi, .rdx, .rcx, .r8⟩

/-- `vg_sm4_cbc_decrypt_chained`. -/
def cbcDecryptChained : Prog isa := (core .decrypt).cbcDecryptChained ⟨.rsi, .rdx, .rcx, .r8⟩

/-- `vg_sm4_ctr`. -/
def ctr : Prog isa := (core .encrypt).ctr ⟨.rsi, .rdx, .rcx, .r8⟩

/-- `vg_sm4_ctr32`. -/
def ctr32 : Prog isa := (core .encrypt).ctr32 ⟨.rsi, .rdx, .rcx, .r8⟩

/-- `vg_sm4_ofb`. -/
def ofb : Prog isa := (core .encrypt).fb .ofb ⟨.rsi, .rdx, .rcx, .r8⟩

/-- `vg_sm4_cfb128_encrypt`. -/
def cfbEncrypt : Prog isa := (core .encrypt).fb .cfbEnc ⟨.rsi, .rdx, .rcx, .r8⟩

/-- `vg_sm4_cfb128_decrypt`. -/
def cfbDecrypt : Prog isa := (core .encrypt).cfbDecryptBatched ⟨.rsi, .rdx, .rcx, .r8⟩

/-- `vg_sm4_cfb128_encrypt_final`. -/
def cfbEncryptFinal : Prog isa := (core .encrypt).fbFinal .cfbEnc ⟨.rsi, .rdx, .rcx, .r8⟩

/-- `vg_sm4_cfb128_decrypt_final`. -/
def cfbDecryptFinal : Prog isa := (core .encrypt).fbFinal .cfbDec ⟨.rsi, .rdx, .rcx, .r8⟩

/-- `vg_sm4_ofb_final`. -/
def ofbFinal : Prog isa := (core .encrypt).fbFinal .ofb ⟨.rsi, .rdx, .rcx, .r8⟩

end VG.Impl.Sm4.X86_64.Shared
