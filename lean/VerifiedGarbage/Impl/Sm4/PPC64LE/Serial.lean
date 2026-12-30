module

public import VerifiedGarbage.Impl.Modes.PPC64LE.Seq
public import VerifiedGarbage.Impl.Sm4.PPC64LE.Layers
public import VerifiedGarbage.Impl.Sm4.PPC64LE.Ecb

/-!
# A single-block SM4 core on PPC64LE

The serial modes (CBC and CFB encryption, OFB) take one block a step, but
`vg_sm4_crypt_prepared` (`Modes.lean`) costs a whole batch of sixteen for
each. `core` enciphers the one block of its buffer: the rounds of
`Layers.lean` on one group, whose four blocks are copies of it.

One function, `vg_sm4_serial`, serves both directions and every mode: each
round reads its key at `r3`, which then moves on by the stride in `r9`, 4 to
encrypt and -4 to decrypt (the round keys in reverse, §7.2), and the rounds
end by moving `r3` back to where they began. The caller puts the stride in
`r9`, and to decrypt points `r3` at the last round key first and back after
(`cryptCall`). The function writes only `r0`, `r10`, `r11` and vector
registers.

Its slots are those of `Modes.lean`'s core, its buffer that core's first
block (`tailSlot`), so that the modes over either take the same scratch
buffer (`[u64; 54]`).
-/

@[expose] public section

namespace VG.Impl.Sm4.PPC64LE.Serial

open VG.PPC64LE VG.Impl.VBlocks.PPC64LE
open VG.Impl.Modes.PPC64LE (mov sb)

/-- The block's words, and the rounds left, by fours. -/
def head : List Instr :=
  loadTables ++ setRots .enc ++ loadGroup sb (fun _ => 8 * tailSlot) 0 ++ [.li .r11 8]

/-- Round `i mod 4`, with its key at `r3`, which moves on by the stride. -/
def round (i : Nat) : List Instr :=
  [.load .w .r10 .r3 0, .add .r3 .r3 .r9, .mtvsrd .v17 .r10, .vop (.splat true .v17 .v17 1)] ++ rounds1 1 .enc i

/-- Four rounds. -/
def rounds : List Instr := (List.range 4).flatMap round ++ [.subi .r11 .r11 1]

/-- `r3` back by the rounds' 32 strides, and the block. -/
def tail : List Instr :=
  [.lsl .r10 .r9 5, .sub .r3 .r3 .r10] ++ turnGroup (3 - ·) 0 ++ storeBlock sb (8 * tailSlot) 0

/-- The code of the single-block core, the stride in `r9`, which keeps the
link register. -/
def body : Prog isa :=
  .seq (.block tableAddr) (.seq (.block head) (.seq (.loop (.block rounds) (.nonzero .d .r11)) (.block tail)))

/-- The call of the single-block core in the direction `d`: the stride to
`r9`, and to decrypt, `r3` at the last round key and back. -/
def cryptCall : Dir → Prog isa
  | .encrypt => .seq (.block [.li .r9 4]) (.call "vg_sm4_serial" body)
  | .decrypt => .seq (.block [.lis .r9 0xffff, .ori .r9 .r9 0xfffc, .addi .r3 .r3 124])
      (.seq (.call "vg_sm4_serial" body) (.block [.subi .r3 .r3 124]))

/-- The single-block core in the direction `d`. -/
def core (d : Dir) : Modes.PPC64LE.Core where
  prepare := .block []
  crypt := cryptCall d
  slots := slots
  total := slots + 6
  buf := tailSlot
  G := 1
  bw := 4

end VG.Impl.Sm4.PPC64LE.Serial
