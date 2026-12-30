module

public import VerifiedGarbage.Impl.Modes.PPC64LE.Seq
public import VerifiedGarbage.Impl.Seed.PPC64LE.Layers
public import VerifiedGarbage.Spec.Seed

/-!
# A single-block SEED core on PPC64LE

The serial modes (CBC and CFB encryption, OFB) take one block a step, and
CBC and CFB decryption one block a step for the blocks left after their
groups of sixteen, but the blocks function (`Modes.lean`) computes sixteen
blocks whatever their number. `core d` enciphers (`d = .encrypt`) or
deciphers (the round keys in reverse, RFC 4269 §2.4) the one block of its
buffer. Its rounds are those of `Layers.lean` on one group, whose four blocks are
copies of it.

The core is a call of one function for both directions (`vg_seed_serial`),
shared by every mode, as SM4's is (`Impl/Sm4/PPC64LE/Serial.lean`): the round
keys are read through the key pointer `r3`, which steps by `r9` after each
round (`8` to encrypt, `-8` from the schedule's last key to decrypt, which
the call sets up, `cryptCall`) and is moved back after them. It writes only
`r3`, `r6`, `r10`, `r11` and vector registers, and keeps the link register.
Its slots are those of the blocks function's core on one block (`dirCore`,
`Modes.lean`), so that the modes over either take the same scratch buffer
(`[u64; 40]`).
-/

@[expose] public section

namespace VG.Impl.Seed.PPC64LE

/-- The modes' buffer's block (`Modes.lean`), after the blocks function's
working space. -/
def bufSlot : Nat := 32

end VG.Impl.Seed.PPC64LE

namespace VG.Impl.Seed.PPC64LE.Serial

open VG.PPC64LE VG.Impl.VBlocks.PPC64LE
open VG.Impl.Modes.PPC64LE (sb)
open VG.Spec.Seed (Direction)

/-- The block, four times. -/
def load : List Instr := loadGroup sb (fun _ => 8 * bufSlot) 0

/-- `r3` back by the rounds' sixteen strides, and the block. -/
def store : List Instr :=
  [.lsl .r10 .r9 4, .sub .r3 .r3 .r10] ++ turnGroup outWord 0 ++ storeBlock sb (8 * bufSlot) 0

/-- The code of the single-block core, the stride in `r9`, which keeps the
link register. -/
def body : Prog isa := crypt .r9 1 load store

/-- Before the call in the direction `d`: the first round's key to `r3` (the
schedule's last to decrypt) and the step to `r9`, `8` or `-8`. -/
def stepHead : Direction → List Instr
  | .encrypt => [.li .r9 8]
  | .decrypt => [.addi .r3 .r3 120, .li .r9 0, .subi .r9 .r9 8]

/-- After the call in the direction `d`: the schedule back to `r3` from the
first round's key. -/
def stepTail : Direction → List Instr
  | .encrypt => []
  | .decrypt => [.subi .r3 .r3 120]

/-- The call of the single-block core in the direction `d`: one function for
both directions, shared by every mode. -/
def cryptCall (d : Direction) : Prog isa :=
  .seq (.block (stepHead d)) (.seq (.call "vg_seed_serial" body) (.block (stepTail d)))

/-- The single-block core in the direction `d`. -/
def core (d : Direction) : Modes.PPC64LE.Core where
  prepare := .block []
  crypt := cryptCall d
  slots := bufSlot + 2
  total := bufSlot + 8
  buf := bufSlot
  G := 1
  bw := 4

end VG.Impl.Seed.PPC64LE.Serial
