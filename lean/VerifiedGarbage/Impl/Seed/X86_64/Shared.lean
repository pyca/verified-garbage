module

public import VerifiedGarbage.Impl.Seed.X86_64.FbFinal
public import VerifiedGarbage.Impl.Seed.X86_64.ExpandKey

/-!
# SEED on x86-64, sharing the rounds

ECB's blocks functions and the modes as emitted: both directions call the
code of a round but its key (`roundCode`), and the modes their core's
`prepare`, where the functions of `Ecb.lean`, `Modes.lean` and
`FbFinal.lean`, which the proofs run, hold them inline. A round calls the
code of its three `G`s (`g16`), as key expansion does (`expandKey`). `w` is
how the round and the `G`s are run, given their names: called (`shared`),
or, for the proofs, inline (`inlined`), which is the code of `Ecb.lean` and
`ExpandKey.lean` but for how it is cut into blocks.
-/

@[expose] public section

namespace VG.Impl.Seed.X86_64.Shared

open VG.X86_64 VG.Impl.Aes.X86_64
open VG.Spec.Seed (Direction)

/-- `c`, called as the function `f`. -/
def shared (f : String) (c : Prog isa) : Prog isa := .call f c

/-- `c` itself, in place of a call of the function `f`. -/
def inlined (_f : String) (c : Prog isa) : Prog isa := c

/-- `G` of the sixteen words. -/
def gCode (w : String → Prog isa → Prog isa) : Prog isa := w "vg_seed_g16" (.block g16)

/-- A round, from its key in `r11` and `r12`. -/
def roundCode (w : String → Prog isa → Prog isa) : Prog isa :=
  .seq (.block (lanes16 step1)) (.seq (gCode w) (.seq (.block (lanes16 step2)) (.seq (gCode w)
    (.seq (.block (lanes16 step3)) (.seq (gCode w) (.block (lanes16 step4 ++ swapHalves)))))))

/-- One round, with its key at `rdi`; advances `rdi` and counts down `r8`. -/
def round (w : String → Prog isa → Prog isa) (d : Direction) : Prog isa :=
  .seq (.block [.mov32 .r11 (.mem { base := .rdi, disp := 0 }), .mov32 .r12 (.mem { base := .rdi, disp := 4 })])
    (.seq (Impl.Aes.X86_64.parked .xmm11 .r8 (w "vg_seed_round" (roundCode w))) (.block [.alu .add .rdi (.imm (BitVec.ofInt 32 (keyStep d))), .alu .sub .r8 (.imm 1)]))

/-- Sixteen rounds, then the key pointer back to the first round's key. -/
def rounds (w : String → Prog isa → Prog isa) (d : Direction) : Prog isa :=
  .seq (.block [.mov .r8 (.imm 16)])
    (.seq (.loop (round w d) .ne)
      (.block [.alu .sub .rdi (.imm (BitVec.ofInt 32 (16 * keyStep d)))]))

/-- The blocks function in the direction `d`. -/
def blocks (w : String → Prog isa → Prog isa) (d : Direction) : Prog isa :=
  .seq (.block (setup d)) (.seq (.ite .e (.block []) (.loop (.seq copyIn (.seq (rounds w d) copyOut)) .ne))
    (.block restore))

/-- A call of the blocks function in the direction `d`. -/
def blockCall (w : String → Prog isa → Prog isa) (d : Direction) : Prog isa :=
  .call (match d with | .encrypt => "vg_seed_encrypt_blocks" | .decrypt => "vg_seed_decrypt_blocks") (blocks w d)

/-- SEED's core for the modes, in the direction `d`. -/
def core (w : String → Prog isa → Prog isa) (d : Direction) : Impl.Modes.X86_64.Core :=
  { dirCore d with crypt := .seq (.block cryptHead) (.seq (blockCall w d) (.block cryptTail)) }

/-- `vg_seed_cbc_encrypt_chained`. -/
def cbcEncryptChained (w : String → Prog isa → Prog isa) : Prog isa := (core w .encrypt).cbcEncryptChained modeRegs

/-- `vg_seed_cbc_decrypt_chained`. -/
def cbcDecryptChained (w : String → Prog isa → Prog isa) : Prog isa := (core w .decrypt).cbcDecryptChained modeRegs

/-- `vg_seed_ofb`. -/
def ofb (w : String → Prog isa → Prog isa) : Prog isa := (core w .encrypt).fb .ofb modeRegs

/-- `vg_seed_cfb128_encrypt`. -/
def cfbEncrypt (w : String → Prog isa → Prog isa) : Prog isa := (core w .encrypt).fb .cfbEnc modeRegs

/-- `vg_seed_cfb128_decrypt`. -/
def cfbDecrypt (w : String → Prog isa → Prog isa) : Prog isa := (core w .encrypt).cfbDecryptBatched modeRegs

/-- `vg_seed_cfb128_encrypt_final`. -/
def cfbEncryptFinal (w : String → Prog isa → Prog isa) : Prog isa := (core w .encrypt).fbFinal .cfbEnc modeRegs

/-- `vg_seed_cfb128_decrypt_final`. -/
def cfbDecryptFinal (w : String → Prog isa → Prog isa) : Prog isa := (core w .encrypt).fbFinal .cfbDec modeRegs

/-- `vg_seed_ofb_final`. -/
def ofbFinal (w : String → Prog isa → Prog isa) : Prog isa := (core w .encrypt).fbFinal .ofb modeRegs

/-- `keyHalf`. -/
def keyHalf (w : String → Prog isa → Prog isa) : Prog isa :=
  .seq (.seq (gCode w) (.block (keyStore 0 ++ [.alu .add .rsi (.imm 64), .alu .cmp .rsi (.reg .rdx)])))
    (.ite .ne (.block (keyMove ++ [.alu .cmp .rsi (.reg .rdx)])) (.block []))

/-- `vg_seed_expand_key`. -/
def expandKey (w : String → Prog isa → Prog isa) : Prog isa :=
  .seq (.block ([movR .r9 .rdx] ++ savedRegs.map (fun (r, k) => st k r) ++ setG16Masks ++ keyLoad ++
      (List.range 16).flatMap keyRound ++ [movR .rdx .rsi, .alu .add .rdx (.imm 128)]))
    (.seq (.loop (keyHalf w) .ne) (.block restore))

end VG.Impl.Seed.X86_64.Shared
