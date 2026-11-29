module

public import VerifiedGarbage.Impl.Seed.X86_64.FbFinal

/-!
# SEED on x86-64, sharing the rounds

ECB's blocks functions and the modes as emitted: both directions call the
code of a round but its key (`roundCode`), and the modes their core's
`prepare`, where the functions of `Ecb.lean`, `Modes.lean` and
`FbFinal.lean`, which the proofs run, hold them inline. `w` is how the round
is run: called (`roundCall`), or, for the proofs, inline (`id`), which is the
code of `Ecb.lean` but for how it is cut into blocks.
-/

@[expose] public section

namespace VG.Impl.Seed.X86_64.Shared

open VG.X86_64
open VG.Spec.Seed (Direction)

/-- A round, from its key in `r11` and `r12`. -/
def roundCode : Prog isa :=
  .block (lanes16 step1 ++ g16 ++ lanes16 step2 ++ g16 ++ lanes16 step3 ++ g16 ++ lanes16 step4 ++ swapHalves)

/-- `c`, called as the round. -/
def roundCall (c : Prog isa) : Prog isa := .call "vg_seed_round" c

/-- One round, with its key at `rdi`; advances `rdi` and counts down `r8`. -/
def round (w : Prog isa → Prog isa) (d : Direction) : Prog isa :=
  .seq (.block [.mov32 .r11 (.mem { base := .rdi, disp := 0 }), .mov32 .r12 (.mem { base := .rdi, disp := 4 })])
    (.seq (w roundCode) (.block [.alu .add .rdi (.imm (BitVec.ofInt 32 (keyStep d))), .alu .sub .r8 (.imm 1)]))

/-- Sixteen rounds, then the key pointer back to the first round's key. -/
def rounds (w : Prog isa → Prog isa) (d : Direction) : Prog isa :=
  .seq (.block [.mov .r8 (.imm 16)])
    (.seq (.loop (round w d) .ne)
      (.block [.alu .sub .rdi (.imm (BitVec.ofInt 32 (16 * keyStep d)))]))

/-- The blocks function in the direction `d`. -/
def blocks (w : Prog isa → Prog isa) (d : Direction) : Prog isa :=
  .seq (.block (setup d)) (.seq (.ite .e (.block []) (.loop (.seq copyIn (.seq (rounds w d) copyOut)) .ne))
    (.block restore))

/-- A call of the blocks function in the direction `d`. -/
def blockCall (w : Prog isa → Prog isa) (d : Direction) : Prog isa :=
  .call (match d with | .encrypt => "vg_seed_encrypt_blocks" | .decrypt => "vg_seed_decrypt_blocks") (blocks w d)

/-- SEED's core for the modes, in the direction `d`. -/
def core (w : Prog isa → Prog isa) (d : Direction) : Impl.Modes.X86_64.Core :=
  { dirCore d with crypt := .seq (.block cryptHead) (.seq (blockCall w d) (.block cryptTail)) }

/-- `vg_seed_cbc_encrypt_chained`. -/
def cbcEncryptChained (w : Prog isa → Prog isa) : Prog isa := (core w .encrypt).cbcEncryptChained modeRegs

/-- `vg_seed_cbc_decrypt_chained`. -/
def cbcDecryptChained (w : Prog isa → Prog isa) : Prog isa := (core w .decrypt).cbcDecryptChained modeRegs

/-- `vg_seed_ofb`. -/
def ofb (w : Prog isa → Prog isa) : Prog isa := (core w .encrypt).fb .ofb modeRegs

/-- `vg_seed_cfb128_encrypt`. -/
def cfbEncrypt (w : Prog isa → Prog isa) : Prog isa := (core w .encrypt).fb .cfbEnc modeRegs

/-- `vg_seed_cfb128_decrypt`. -/
def cfbDecrypt (w : Prog isa → Prog isa) : Prog isa := (core w .encrypt).cfbDecryptBatched modeRegs

/-- `vg_seed_cfb128_encrypt_final`. -/
def cfbEncryptFinal (w : Prog isa → Prog isa) : Prog isa := (core w .encrypt).fbFinal .cfbEnc modeRegs

/-- `vg_seed_cfb128_decrypt_final`. -/
def cfbDecryptFinal (w : Prog isa → Prog isa) : Prog isa := (core w .encrypt).fbFinal .cfbDec modeRegs

/-- `vg_seed_ofb_final`. -/
def ofbFinal (w : Prog isa → Prog isa) : Prog isa := (core w .encrypt).fbFinal .ofb modeRegs

end VG.Impl.Seed.X86_64.Shared
