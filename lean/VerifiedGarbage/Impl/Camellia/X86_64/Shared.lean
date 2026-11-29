module

public import VerifiedGarbage.Impl.Camellia.X86_64.Cbc
public import VerifiedGarbage.Impl.Camellia.X86_64.FbFinal

/-!
# Camellia on x86-64, sharing the key setup, and ECB the rounds

ECB and the modes as emitted: each calls the code that builds the table of
bitsliced subkeys (`keysCall`), and ECB in both directions the rounds of
eight blocks (`crypt8Call`), functions that they share, where the functions
of `Ecb.lean`, `Cbc.lean`, `Ctr.lean`, `Fb.lean` and `FbFinal.lean`, which
the proofs run, hold them inline. (The modes call `vg_camellia_crypt_prepared`,
which holds the rounds inline: another call in it is measurably slower.)
-/

@[expose] public section

namespace VG.Impl.Camellia.X86_64.Shared

open VG.X86_64 VG.Impl.Aes.X86_64

/-- The name of the key setup in the direction `d` for `g` groups of six rounds. -/
def keysName (d : Dir) (g : Nat) : String :=
  (match d with | .encrypt => "vg_camellia_table_encrypt_" | .decrypt => "vg_camellia_table_decrypt_") ++
    (if g = 3 then "18" else "24")

/-- The key setup in the direction `d` for `g` groups of six rounds, called. -/
def keysCall (d : Dir) (g : Nat) : Prog isa := .call (keysName d g) (keys d g)

/-- The rounds of eight blocks, called. -/
def crypt8Call : Prog isa := .call "vg_camellia_crypt8" crypt8

/-- Camellia's core in the direction `d`, calling its parts. -/
def core (d : Dir) : Impl.Modes.X86_64.Core :=
  { dirCore d with
    prepare := .seq (.block (setMasks layerMasks ++ ([.alu .cmp .rsi (.imm 18)] : List Instr)))
      (.ite .e (.seq (keysCall d 3) (.block [.movImm64 .rdi 18])) (.seq (keysCall d 4) (.block [.movImm64 .rdi 24]))) }

/-- ECB's group, calling the rounds. -/
def group : Prog isa :=
  .seq copyIn (.seq (.block saveState) (.seq crypt8Call (.seq (.block loadState) (.seq copyOut advance))))

/-- ECB in the direction `d`, calling its parts. -/
def ecb (d : Dir) : Prog isa :=
  .seq (.block ([movR .r9 .r8, movR .r8 .rcx] ++ saveRegs ++ setMasks layerMasks ++
    ([.alu .cmp .rsi (.imm 18)] : List Instr)))
    (.seq (.ite .e (keysCall d 3) (keysCall d 4))
      (.seq (.block [.alu .test .r8 (.reg .r8)])
        (.seq (.ite .e (.block []) (.loop group .ne)) (.block restoreRegs))))

/-- `vg_camellia_cbc_encrypt_chained`. -/
def cbcEncryptChained : Prog isa := (core .encrypt).cbcEncryptChained ⟨.rdx, .rcx, .r8, .r9⟩

/-- `vg_camellia_cbc_decrypt_chained`. -/
def cbcDecryptChained : Prog isa := (core .decrypt).cbcDecryptChained ⟨.rdx, .rcx, .r8, .r9⟩

/-- `vg_camellia_ctr`. -/
def ctr : Prog isa := (core .encrypt).ctr ⟨.rdx, .rcx, .r8, .r9⟩

/-- `vg_camellia_ofb`. -/
def ofb : Prog isa := (core .encrypt).fb .ofb ⟨.rdx, .rcx, .r8, .r9⟩

/-- `vg_camellia_cfb128_encrypt`. -/
def cfbEncrypt : Prog isa := (core .encrypt).fb .cfbEnc ⟨.rdx, .rcx, .r8, .r9⟩

/-- `vg_camellia_cfb128_decrypt`. -/
def cfbDecrypt : Prog isa := (core .encrypt).cfbDecryptBatched ⟨.rdx, .rcx, .r8, .r9⟩

/-- `vg_camellia_cfb128_encrypt_final`. -/
def cfbEncryptFinal : Prog isa := (core .encrypt).fbFinal .cfbEnc ⟨.rdx, .rcx, .r8, .r9⟩

/-- `vg_camellia_cfb128_decrypt_final`. -/
def cfbDecryptFinal : Prog isa := (core .encrypt).fbFinal .cfbDec ⟨.rdx, .rcx, .r8, .r9⟩

/-- `vg_camellia_ofb_final`. -/
def ofbFinal : Prog isa := (core .encrypt).fbFinal .ofb ⟨.rdx, .rcx, .r8, .r9⟩

end VG.Impl.Camellia.X86_64.Shared
