module

public import VerifiedGarbage.Impl.Words.RISCV64.Bytes

/-!
# The schedules' copy on RISC-V, laid out for forward passes

`layCopy dec b off` copies the 48 round keys at `a0` to the 384 bytes at
`off(b)` (8-byte aligned), laid out so that every pass takes its keys in
order (`Proof/TripleDes/Laid.lean`): to encrypt (`dec` false), the first
and last components in order and the middle one reversed; to decrypt, all
of that reversed. Each key is assembled from its bytes (`loadLE64`), as the
contracts state no alignment for the schedule, and stored with one `sd`.
The block function (`Block.lean`) and the bitsliced passes
(`Bitsliced.lean`) then serve both directions.
-/

@[expose] public section

namespace VG.Impl.TripleDes.RISCV64

open VG.RISCV64
open VG.Impl.Words.RISCV64 (loadLE64)

/-- The 16 keys from `t2` on, which it advances, to `off(b)` on, 8 bytes
apart, up (`up`) or down (`t0` the destination, `t4` the count). -/
def copyKeys (b : Reg) (off : Nat) (up : Bool) : Prog isa :=
  .seq (.block [.addi .t0 b (off : Int), .li .t4 16])
    (.loop (.block (loadLE64 .t1 .t3 .t5 .t2 0 ++
      [.store .d .t1 .t0 0, .addi .t2 .t2 8, .addi .t0 .t0 (if up then 8 else -8), .addi .t4 .t4 (-1)]))
      (.nonzero .t4))

/-- The schedules at `a0`, laid out for forward passes in the direction
`dec`, to `off(b)` on: `[c0, rev c1, c2]` to encrypt, `[rev c2, c1, rev c0]`
to decrypt. -/
def layCopy (dec : Bool) (b : Reg) (off : Nat) : Prog isa :=
  .seq (.block [.addi .t2 .a0 0])
    (if dec then .seq (copyKeys b (off + 376) false) (.seq (copyKeys b (off + 128) true) (copyKeys b (off + 120) false))
     else .seq (copyKeys b off true) (.seq (copyKeys b (off + 248) false) (copyKeys b (off + 256) true)))

end VG.Impl.TripleDes.RISCV64
