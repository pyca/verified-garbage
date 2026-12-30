module

public import VerifiedGarbage.Impl.Sm4.X86_64.Cbc
public import VerifiedGarbage.Impl.Sm4.X86_64.Ctr32
public import VerifiedGarbage.Impl.Sm4.X86_64.FbFinal
public import VerifiedGarbage.Impl.Sm4.X86_64.ExpandKey

/-!
# SM4 on x86-64, sharing the key setup and the transposes

ECB and the modes as emitted: each calls the code that builds the table of
bitsliced round keys, a function per direction that all of them share, where
the functions of `Prepared.lean`, `Cbc.lean`, `Ctr.lean`, `Ctr32.lean`,
`Fb.lean` and `FbFinal.lean`, which the proofs run, hold it inline. The key
schedule and `vg_sm4_crypt_prepared` call the transposes to and from planes,
which `ExpandKey.lean` and `Prepared.lean` hold inline.
-/

@[expose] public section

namespace VG.Impl.Sm4.X86_64.Shared

open VG.X86_64 VG.Impl.Aes.X86_64

/-- The key setup in the direction `d`, called. -/
def keysCall (d : Dir) : Prog isa :=
  .call (match d with | .encrypt => "vg_sm4_table_encrypt" | .decrypt => "vg_sm4_table_decrypt") (keys d)

/-- The sixteen blocks of the tail buffer to planes, called. -/
def toBsCall : Prog isa := .call "vg_sm4_to_planes" (.block toBs)

/-- The planes back to the tail buffer, called. -/
def fromBsCall : Prog isa := .call "vg_sm4_from_planes" (.block fromBs)

/-- `vg_sm4_crypt_prepared`, calling the transposes. -/
def cryptPrepared : Prog isa :=
  .seq (.block ([movR sb .rdi] ++ saveRegs ++ slotAddr .rdi tableEnd))
    (.seq (.seq toBsCall (.seq (rounds .enc) fromBsCall)) (.block restoreRegs))

/-- `X86_64.cryptCall`, of `cryptPrepared`. -/
def cryptCall : Prog isa :=
  .seq (.block [movR .rdi sb, .movImm64 .rsi (BitVec.ofNat 64 slots)])
    (.call "vg_sm4_crypt_prepared" cryptPrepared)

/-- `X86_64.cryptShared`, of `cryptPrepared`. -/
def cryptShared : Prog isa :=
  .seq (.block restoreRegs) (.seq cryptCall (.block (slotAddr .rdi tableEnd)))

/-- SM4's core in the direction `d`, calling the key setup. -/
def core (d : Dir) : Impl.Modes.X86_64.Core :=
  { dirCore d with
    prepare := .seq (.block (setMasks keyMasks)) (parked .xmm14 .r8 (keysCall d))
    crypt := parked .xmm14 .r8 cryptCall }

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

/-! ## The key schedule -/

/-- `keyBody`, the transpose run by `f`. -/
def keyBody (f : Prog isa) : Prog isa :=
  .seq (rounds4P .key) (.seq (.block [.alu .add kp (.imm 256)]) (.seq f
    (.block (extract ++ [.alu .add .rdx (.imm 16), .alu .cmp kp (.reg .rdi)]))))

/-- `X86_64.expandKey`, the transposes run by `t` and `f`. -/
def expandKeyWith (t f : Prog isa) : Prog isa :=
  .seq (.block ([movR sb .rdx, movR .rdx .rsi] ++ saveRegs ++ setMasks keyMasks ++ ckTable ++ loadHalf 0 ++ loadHalf 1))
    (.seq t (.seq (.block (slotAddr .rdi tableEnd ++ slotAddr kp tableSlot))
      (.seq (.loop (keyBody f) .ne) (.block restoreRegs))))

/-- `X86_64.expandKey`, calling the transposes. -/
def expandKey : Prog isa := expandKeyWith toBsCall fromBsCall

end VG.Impl.Sm4.X86_64.Shared
