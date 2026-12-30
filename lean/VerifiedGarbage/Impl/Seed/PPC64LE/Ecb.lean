module

public import VerifiedGarbage.Impl.Seed.PPC64LE.Layers
public import VerifiedGarbage.Spec.Seed

/-!
# SEED ECB on PPC64LE

`vg_seed_blocks(schedule = r3, data = r4, n = r5, scratch = r6, start = r7)`,
which `vg_seed_ecb_{en,de}crypt` and the modes call in either direction.

* Up to sixteen blocks at a time are copied to the scratch buffer (moved to
  `r8`), whose sixteen blocks go through the rounds four at a time in four
  groups (`Layers.lean`), and copied back; the blocks past the batch hold
  whatever they held.
* Encryption steps through the round keys from the first, decryption from
  the last: the caller passes the first round's key's offset in the
  schedule (`r7`, `keyStart`), from which the step follows (`r0`, `setup`).
  `r7` becomes the first round's key's address, where `r3` ends.
* The data pointer (`r4`), the blocks left (`r5`), the first key (`r7`), the
  scratch buffer (`r8`) and the step (`r0`) stay in registers that nothing
  else writes, and `r12` holds the batch's blocks (`groupCount`). Every
  address and branch depends only on them. No callee-saved register is
  written.
-/

@[expose] public section

namespace VG.Impl.Seed.PPC64LE

open VG.PPC64LE VG.Impl.Aes.PPC64LE VG.Impl.VBlocks.PPC64LE
open VG.Spec.Seed (Direction)

/-- The scratch buffer's size, in slots: sixteen blocks. -/
def scratchSlots : Nat := 32

/-- Where the first round's key is, from the schedule. -/
def keyStart : Direction → Nat
  | .encrypt => 0
  | .decrypt => 120

/-! ## Batches -/

/-- The batch's blocks to the scratch buffer. -/
def copyIn : Prog isa :=
  .seq groupCount (.seq (.block [movR .r6 .r4, movR .r10 sb, movR .r3 .r12]) copyBlocks)

/-- The scratch buffer's sixteen blocks, with the first round's key at `r7`. -/
def cryptBatch : Prog isa :=
  .seq (.block [movR .r3 .r7]) (crypt .r0 4 (loadGroups sb 0 4) (storeGroups sb 0 outWord 4))

/-- The batch's blocks back, and on to the next. -/
def copyOut : Prog isa :=
  .seq (.block [movR .r6 sb, movR .r10 .r4, movR .r3 .r12])
    (.seq copyBlocks (.block [.sub .r5 .r5 .r12, .addi .r4 .r4 256]))

def batch : Prog isa := .seq copyIn (.seq cryptBatch copyOut)

/-! ## The function -/

/-- The scratch buffer to `r8`; the step from a round's key to the next,
`8 - 16 * (r7 >> 6)` (8, or -8 where the first is the last of the schedule),
to `r0`; and the first round's key, `keyStart` (in `r7`) past the schedule,
to `r7`. -/
def setup : List Instr :=
  [movR sb .r6, .lsr .d .r9 .r7 6, .lsl .r9 .r9 4, .li .r0 8, .sub .r0 .r0 .r9, .add .r7 .r3 .r7]

/-- ECB in either direction, with the first round's key at `r3 + r7`
(`keyStart`). -/
def blocks : Prog isa :=
  .seq (.block setup) (.seq (.ite (.zero .d .r5) (.block []) (.loop batch (.nonzero .d .r5))) (.block [movR .r3 .r7]))

end VG.Impl.Seed.PPC64LE
