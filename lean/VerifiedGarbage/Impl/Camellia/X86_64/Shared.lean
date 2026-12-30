module

public import VerifiedGarbage.Impl.Camellia.X86_64.Cbc
public import VerifiedGarbage.Impl.Camellia.X86_64.FbFinal
public import VerifiedGarbage.Impl.Camellia.X86_64.ExpandKey

/-!
# Camellia on x86-64, sharing the key setup and the rounds

ECB and the modes as emitted: each calls the code that builds the table of
bitsliced subkeys (`keysCall`) and the rounds of eight blocks (`crypt8Call`,
which the modes reach through `vg_camellia_crypt_prepared`), functions that
they share, where the functions of `Ecb.lean`, `Cbc.lean`, `Ctr.lean`,
`Fb.lean` and `FbFinal.lean`, which the proofs run, hold them inline.

The key schedule as emitted calls, for each pair of rounds, its spread of a
word into the planes, its F-function but the subkey and the Feistel XOR, and
its gather of the planes back into a word, each twice, where `expandKey` of
`ExpandKey.lean`, which the proofs run, holds them inline. `w` is how those
parts are run: called (`callAs`), or, for the proofs, inline (`inline`),
which is the code of `ExpandKey.lean` but for how it is cut into blocks.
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

/-- `vg_camellia_crypt_prepared`, calling the rounds. -/
def cryptPrepared : Prog isa :=
  .seq (.block ([movR sb .rsi] ++ saveRegs ++ ([.alu .cmp .rdi (.imm 18)] : List Instr)))
    (.seq (.ite .e (.block (endAddr 3)) (.block (endAddr 4)))
      (.seq (.block ([st endSlot .rdi] ++ tailAddr .rdx)) (.seq crypt8Call (.block restoreRegs))))

/-- `Impl.Camellia.X86_64.cryptCall`, of `cryptPrepared`. -/
def cryptCall : Prog isa :=
  .seq (.block [movR .r12 .rdx, movR .r13 .r8, movR .r14 .rdi, movR .rsi sb,
      .movImm64 .rdx (BitVec.ofNat 64 slots)])
    (.seq (.call "vg_camellia_crypt_prepared" cryptPrepared)
      (.block [movR .rdx .r12, movR .r8 .r13, movR .rdi .r14]))

/-- Camellia's core in the direction `d`, calling its parts. -/
def core (d : Dir) : Impl.Modes.X86_64.Core :=
  { dirCore d with
    prepare := .seq (.block (setMasks layerMasks ++ ([.alu .cmp .rsi (.imm 18)] : List Instr)))
      (parked .xmm14 .r8 (.ite .e (.seq (keysCall d 3) (.block [.movImm64 .rdi 18]))
        (.seq (keysCall d 4) (.block [.movImm64 .rdi 24]))))
    crypt := cryptCall }

/-- ECB's group, calling the rounds. -/
def group : Prog isa :=
  .seq copyIn (.seq (.block saveState) (.seq crypt8Call (.seq (.block loadState) (.seq copyOut advance))))

/-- ECB in the direction `d`, calling its parts. -/
def ecb (d : Dir) : Prog isa :=
  .seq (.block ([movR .r9 .r8, movR .r8 .rcx] ++ saveRegs ++ setMasks layerMasks ++
    ([.alu .cmp .rsi (.imm 18)] : List Instr)))
    (.seq (parked .xmm14 .r8 (.ite .e (keysCall d 3) (keysCall d 4)))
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

/-! ## The key schedule -/

/-- `c`, called as the function `n`. -/
def callAs (n : String) (c : Prog isa) : Prog isa := .call n c

/-- `c`, inline. -/
def inline (_ : String) (c : Prog isa) : Prog isa := c

/-- `spread d` but its load: the word in `q 0` to all eight lanes, bitsliced. -/
def spreadCode : Prog isa := .block (((List.range 7).map fun i => movR (q (i + 1)) (q 0)) ++ toBs)

/-- A round's F-function but its subkey and its Feistel XOR. -/
def fCode : Prog isa := .block (inSel ++ sboxCode ++ outSel ++ pLayer)

/-- `pairPlain`, its spreads, F-functions and gathers run by `w`. -/
def pair (w : String → Prog isa → Prog isa) : Prog isa :=
  .seq (.block [.mov (q 0) (.mem (at_ .rdi 8))]) (.seq (w "vg_camellia_key_spread" spreadCode)
  (.seq (.block (storeHalf d2Slot ++ [.mov (q 0) (.mem (at_ .rdi 0))])) (.seq (w "vg_camellia_key_spread" spreadCode)
  (.seq (.block (storeHalf d1Slot ++ keyXor 0)) (.seq (w "vg_camellia_key_f" fCode)
  (.seq (.block (feistel d2Slot ++ keyXor 8)) (.seq (w "vg_camellia_key_f" fCode)
  (.seq (.block (feistel d1Slot)) (.seq (w "vg_camellia_key_gather" (.block fromBs))
  (.seq (.block ([st wSlot (q 0)] ++ loadHalf d2Slot)) (.seq (w "vg_camellia_key_gather" (.block fromBs))
  (.block [st (wSlot + 1) (q 0), .alu .add kp (.imm 128)]))))))))))))

/-- `kaKb`, its pairs `pair w`. -/
def kaKb (w : String → Prog isa → Prog isa) : Prog isa :=
  .seq (.block (copyWords wSlot klSlot ++ xorWords wSlot krSlot ++ ([.movImm64 .r8 3, movR .rdi sb,
      .alu .add .rdi (.imm (BitVec.ofNat 32 (8 * wSlot)))] : List Instr)))
    (.loop (.seq (parked .xmm14 .r8 (pair w))
      (.seq (.block [.alu .cmp .r8 (.imm 2)])
        (.seq (.ite .ae
          (.seq (.block [.alu .cmp .r8 (.imm 3)])
            (.ite .e (.block (xorWords wSlot klSlot))
              (.block (copyWords kaSlot wSlot ++ xorWords wSlot krSlot))))
          (.block (copyWords kbSlot wSlot)))
          (.block [.alu .sub .r8 (.imm 1)])))) .ne)

/-- `expandKey`, its pairs `pair w`. -/
def expandKey (w : String → Prog isa → Prog isa) : Prog isa :=
  .seq (.block ([movR .r9 .rcx] ++ saveRegs ++ setMasks layerMasks ++ [st dataSlot .rsi] ++
      [movR .rsi sb, .alu .add .rsi (.imm (BitVec.ofNat 32 (8 * keySlot)))] ++
      sigmas.flatMap sigmaOne ++ [movS .rsi dataSlot]))
    (.seq loadKey
      (.seq (.block [movR kp sb, .alu .add kp (.imm (BitVec.ofNat 32 (8 * keySlot)))])
        (.seq (kaKb w)
          (.seq (.block (loadValues ++ [movS t0 dataSlot, .alu .cmp t0 (.imm 16)]))
            (.seq (.ite .e (.block (storeSubkeys subkeys128)) (.block (storeSubkeys subkeys256)))
              (.block restoreRegs))))))

end VG.Impl.Camellia.X86_64.Shared
