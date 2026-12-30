module

public import VerifiedGarbage.Impl.Scrub.PPC64LE

/-!
# The cleanup as one shared function (PPC64LE)

`scrubAll`'s cleanup is up to 450 bytes of code in every function it follows.
`scrubAllShared rb n c` runs `c`, then calls one function, `vg_clear_all`,
that every caller shares, whatever `n` is:

* the caller takes a frame of `n` bytes, which covers the stack that `c`'s
  frames used, puts the number of bytes to clear in `r5`, and calls it;
* `vg_clear_all` zeroes those bytes and every volatile register but `r3` and
  `r4`: from 512 bytes on, mostly a block of 128 at a time (`dcbz`), and 64
  bytes at a time by stores before that and at the end;
* the caller releases the frame, and clears `r4`, which kept its return
  address during the call, and the bits of `r3` above the result.

The bytes cleared are all of the frame but the 32 of its header, and a multiple
of 64, so `n` is 32 more than a multiple of 64: the next one that covers what
`c` uses.
-/

@[expose] public section

namespace VG.Impl.Scrub.PPC64LE

open VG.PPC64LE

/-- Zero the 64 bytes at `r12`, with `r0` zero, and move on: `r5` counts the
bytes left. -/
def clearStep : List Instr :=
  stores 0 8 ++ [.addi .r12 .r12 64, .subi .r5 .r5 64]

/-- Zero the 128-byte block that holds the address 128 past `r12`, with `r0`
zero, and move `r12` there: `r5` counts the bytes left, and `r6` the blocks. -/
def clearBlock : List Instr :=
  zeroBlocks 1 ++ [.subi .r5 .r5 128, .subi .r6 .r6 1]

/-- Zero most of a region of 512 bytes or more at `r12`, of `r5` bytes, by
blocks: its first 128 bytes by stores, then every block of 128 that starts in
it past `r12` until 128 to 255 bytes are left to zero, counted in `r5`. A
smaller region is left as it is. The blocks follow each other from within the
first 128 bytes on, past the last `r12`, so nothing between is missed. -/
def clearBlocks : Prog isa :=
  .seq (.block [.lsr .d .r6 .r5 9])
    (.ite (.nonzero .d .r6)
      (.seq (.block (stores 0 16 ++ [.lsr .d .r6 .r5 7, .subi .r6 .r6 1]))
        (.loop (.block clearBlock) (.nonzero .d .r6)))
      (.block []))

/-- The volatile registers that `clearAll` clears once the stack is zeroed:
but for `r0`, already zero, and `r3` and `r4`, which it leaves to its caller. -/
def clearRegs : List Reg := [.r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12]

/-- `vg_clear_all`: zero the `r5` bytes (a multiple of 64, not zero) above the
header of the caller's frame, then every volatile register but `r3` and
`r4`. -/
def clearAll : Prog isa :=
  .seq (.block [zeroR .r0, .addSp .r12 32])
    (.seq clearBlocks (.seq (.loop (.block clearStep) (.nonzero .d .r5))
      (.seq (.block (clearRegs.map zeroR))
        (.seq (.block (.addc .r0 .r0 .r0 :: vregs.map zeroV)) (.block (fregs.map zeroF))))))

/-- The cleanup of the `n` bytes of stack below the stack pointer and of every
volatile register, by a call of `clearAll`. -/
def clearTail (retBits n : Nat) : Prog isa :=
  .seq (.block [.mflr .r4])
    (.seq (.frame (.alloc n) (.seq (.block [.li .r5 (n - 32)]) (.call "vg_clear_all" clearAll)) (.free n))
      (.block (.mtlr .r4 :: zeroR .r4 :: retFix retBits)))

/-- `c`, then the cleanup of the `n` bytes of stack that its frames use at
most, and of the volatile registers. -/
def scrubAllShared (retBits n : Nat) (c : Prog isa) : Prog isa :=
  .seq c (clearTail retBits n)

end VG.Impl.Scrub.PPC64LE
