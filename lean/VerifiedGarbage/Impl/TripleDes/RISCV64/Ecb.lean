module

public import VerifiedGarbage.Impl.Modes.RISCV64.Shared
public import VerifiedGarbage.Impl.TripleDes.RISCV64.Block
public import VerifiedGarbage.Impl.TripleDes.RISCV64.Lay

/-!
# Triple DES ECB on RISC-V

`inlineCore dec`: the block function (`Block.lean`), inlined, as a core for
the modes (`Impl/Modes/RISCV64/Seq.lean`), encrypting (`dec` false) or
decrypting the block in its buffer in place, as `prepare` lays the copy of
the schedules out (`layCopy`). Its slots: the buffer's one block (slot 6),
the registers the block function saves (slots 7–12), the round function's
words of constants (slots 15–69) and the copy of the three schedules (from
slot 70, byte `keyOff`). 118 slots in all, with the modes', which the mode
zeroes before it frees them. `dirCore` is the encryption core with its two
halves functions of their own (`Core.shared`): `vg_triple_des_prepare`, and
`vg_triple_des_block`, which every mode of one block at a time calls, and
the wide modes for their last blocks (`Modes.lean`).

`encrypt` (schedule = a0, data = a1, n = a2) runs the same frame as the
modes, with the data pointer in `s2` and the blocks left in `s3`, and the
block function on each block in place.
-/

@[expose] public section

namespace VG.Impl.TripleDes.RISCV64

open VG.RISCV64
open VG.Impl.Words.RISCV64 (copyLoop bigFrame)

/-- The buffer's block. -/
def bufSlot : Nat := 6

/-- The buffer's offset in the frame. -/
def bufOff : Nat := 8 * bufSlot

/-- The schedules at `a0` to their copy in the frame, laid out for the
direction `dec` (`layCopy`). -/
def modePrepare (dec : Bool) : Prog isa := layCopy dec sb keyOff

/-- Triple DES's core for the modes, in the direction `dec`, inlined. -/
def inlineCore (dec : Bool) : Modes.RISCV64.Core where
  prepare := modePrepare dec
  crypt := block sb bufOff
  total := 118
  buf := bufSlot
  G := 1
  bw := 2

/-- The encryption core with its preparation and its block called
(`Core.shared`). -/
def dirCore : Modes.RISCV64.Core :=
  (inlineCore false).shared "vg_triple_des_prepare" "vg_triple_des_block"

namespace Ecb

open VG.Impl.Modes.RISCV64 (mov)

/-- On to the next block. -/
def advance : List Instr := [.addi .s2 .s2 8, .addi .s3 .s3 (-1)]

/-- The blocks, in the frame of the modes: the caller's `s1`–`s4` saved
(`Core.entry`, which also moves the data pointer, in `a1`, to `s2`), the
blocks left to `s3`, the schedules copied, each block encrypted or decrypted
in place, the registers restored and the frame zeroed. -/
def ecb : Prog isa :=
  .ite (.zero .a2) (.block [])
    (bigFrame (inlineCore false).frameBytes
      (.seq (.block (Modes.RISCV64.Core.entry ++ [mov .s3 .a2])) (.seq (inlineCore false).prepare
        (.seq (.loop (.seq (block .s2 0) (.block advance)) (.nonzero .s3))
          (.seq (.block Modes.RISCV64.Core.restore) (inlineCore false).wipe)))))

def encrypt : Prog isa := ecb

end Ecb

end VG.Impl.TripleDes.RISCV64
