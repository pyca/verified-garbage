module

public import VerifiedGarbage.Impl.Modes.PPC64LE.Seq
public import VerifiedGarbage.Impl.Modes.Wide

/-!
# Block cipher modes on PPC64LE, a group of blocks at a time

`seq2 wide narrow lg`: `seq` (`Seq.lean`) with two loops of steps, as on
RISC-V (`Impl/Modes/RISCV64/Wide.lean`). The first takes the steps of the
mode `wide`, each of `2 ^ lg` blocks (`Mode.widen`, whose core enciphers
its buffer's `2 ^ lg` blocks at once), while at least `2 ^ lg` blocks are
left; the second the steps of the mode `narrow`, one block each, for the
rest. `r30` counts the blocks left in both: a wide step takes `2 ^ lg`
from it, and the first loop goes on while `r30 >> lg` is not zero
(computed into `r8`, which the operations use as scratch), the second
while `r30` is not zero. Both loops branch only on `r30`, as `seq`'s does,
which is public.

`seq2With one wide narrow lg`: `seq2`, with the narrow steps on the core
`c.withOne one` (`c` with `one` as its code, which enciphers only the
buffer's first block), for a core whose code costs as much on one block as
on its `G`.

`seqGroupsWith one pre post lg small narrow`: `seq2With` with groups of any
number of blocks, at most `2 ^ lg` (`2 ^ lg ≤ G`), for modes on blocks of 8
bytes: while at least `2 ^ small` blocks are left (`groups`),
the next `min (2 ^ lg) r30` of them take one call of the core's code
(`groupBody`), and loops over the group's blocks (`pass`) run `pre` before it
and `post` after it on each block of the data and of the buffer. So fewer
blocks than the core's `G` still take one call rather than one a block, and
the code does not grow with `G`. `Blk` has the code of `pre` and `post` for
CBC and CFB decryption; their loops branch on the number of blocks, which is
public.

`pick lg short long`: `short` if fewer than `2 ^ lg` steps are to be taken
(the count in `r6`, shifted right by `lg`, is zero), `long` otherwise: for a
function whose batched code costs a fixed amount per call (a key schedule to
prepare), with a cheaper function for messages shorter than a batch. The
branch is on the count, which is public; `r8` is scratch, as in the modes.
-/

@[expose] public section

namespace VG.Impl.Modes.PPC64LE

open VG.PPC64LE
open VG.Impl.Modes

namespace Core

variable (c : Core)

/-- `r8 := r30 >> lg`: whether a group of `2 ^ lg` blocks is left. -/
def groupsLeft (lg : Nat) : Instr := .lsr .d .r8 .r30 lg

/-- One wide step: `pre`, the core, `post`, on by `step` bytes and `2 ^ lg`
blocks fewer, and whether another group is left. -/
def bodyWide (m : Mode) (lg : Nat) : Prog isa :=
  .seq (.block (c.opsCode m.pre)) (.seq c.crypt
    (.block (c.opsCode m.post ++ [.addi .r31 .r31 m.step, .subi .r30 .r30 (2 ^ lg), groupsLeft lg])))

/-- The wide steps, while a group is left. -/
def loopWide (m : Mode) (lg : Nat) : Prog isa :=
  .seq (.block [groupsLeft lg]) (.ite (.zero .d .r8) (.block []) (.loop (c.bodyWide m lg) (.nonzero .d .r8)))

/-- The whole function: the wide steps, then the narrow ones. -/
def seq2 (wide narrow : Mode) (lg : Nat) : Prog isa :=
  c.seqWith (.seq (c.loopWide wide lg) (c.steps narrow)) narrow.ivOut

/-- The core `c` with the code `one` on the first block of its buffer. -/
def withOne (one : Prog isa) : Core := { c with crypt := one, G := 1 }

/-- `seq2`, with the narrow steps on `c.withOne one`. -/
def seq2With (one : Prog isa) (wide narrow : Mode) (lg : Nat) : Prog isa :=
  c.seqWith (.seq (c.loopWide wide lg) ((c.withOne one).steps narrow)) narrow.ivOut

/-- `r9 := min (2 ^ lg) r30`: the next group's number of blocks. -/
def groupCount (lg : Nat) : Prog isa :=
  .seq (.block [groupsLeft lg]) (.ite (.zero .d .r8) (.block [mov .r9 .r30]) (.block [.li .r9 (2 ^ lg)]))

/-- `blk` on each block of the next group: with `r4` at the block of the data,
`r6` at the buffer's, the chaining value in `r7`, and `r8` and `r10` scratch.
`first` runs before the blocks, with their number in `r9`, and `last` after
them, with `r4` past the last. -/
def pass (lg : Nat) (first blk last : List Instr) : Prog isa :=
  .seq (groupCount lg)
    (.seq (.block (first ++ [.load .d .r7 sb (8 * c.chnSlot), mov .r4 .r31, .addi .r6 sb (8 * c.buf)]))
      (.seq (.loop (.block (blk ++ [.addi .r4 .r4 8, .addi .r6 .r6 8, .subi .r9 .r9 1])) (.nonzero .d .r9))
        (.block (.store .d .r7 sb (8 * c.chnSlot) :: last))))

/-- One group: `pre` on its blocks, the core, `post`, on by the group, and
whether `2 ^ small` blocks are left. -/
def groupBody (pre post : List Instr) (lg small : Nat) : Prog isa :=
  .seq (c.pass lg [] pre [])
    (.seq c.crypt (c.pass lg [.sub .r30 .r30 .r9] post [mov .r31 .r4, groupsLeft small]))

/-- The groups, while `2 ^ small` blocks are left. -/
def groups (pre post : List Instr) (lg small : Nat) : Prog isa :=
  .seq (.block [groupsLeft small])
    (.ite (.zero .d .r8) (.block []) (.loop (c.groupBody pre post lg small) (.nonzero .d .r8)))

/-- `seq2With`, with `groups` for the wide steps. -/
def seqGroupsWith (one : Prog isa) (pre post : List Instr) (lg small : Nat) (narrow : Mode) : Prog isa :=
  c.seqWith (.seq (c.groups pre post lg small) ((c.withOne one).steps narrow)) narrow.ivOut

end Core

/-! ## A block of 8 bytes of a group (`Core.pass`) -/

namespace Blk

/-- CBC decryption before the core: the block to the buffer. -/
def cbcPre : List Instr := [.load .d .r8 .r4 0, .store .d .r8 .r6 0]

/-- CBC decryption after the core: the buffer's block XORed with the chaining
value to the data, whose block is the next chaining value. -/
def cbcPost : List Instr :=
  [.load .d .r8 .r6 0, .logic .xor .r8 .r8 .r7, .load .d .r7 .r4 0, .store .d .r8 .r4 0]

/-- CFB decryption before the core: the chaining value to the buffer, the
data's block the next chaining value. -/
def cfbPre : List Instr := [.store .d .r7 .r6 0, .load .d .r7 .r4 0]

/-- CFB decryption after the core: the buffer's block XORed into the data. -/
def cfbPost : List Instr :=
  [.load .d .r8 .r4 0, .load .d .r10 .r6 0, .logic .xor .r8 .r8 .r10, .store .d .r8 .r4 0]

end Blk

/-- `short` for fewer than `2 ^ lg` steps, `long` otherwise. -/
def pick (lg : Nat) (short long : Prog isa) : Prog isa :=
  .seq (.block [.lsr .d .r8 .r6 lg]) (.ite (.zero .d .r8) short long)

end VG.Impl.Modes.PPC64LE
