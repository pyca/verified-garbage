module

public import VerifiedGarbage.TCB.RISCV64.Isa

/-!
# A scratch buffer on the stack (RISC-V)

`withStackScratch bytes r c` runs code `c`, written for a function whose last
argument is a scratch buffer, passed in `r`, without that argument: it
allocates a frame of `bytes` bytes on the stack (`addi sp, sp, -bytes`) and
passes its address, `sp`, in `r`. The buffer is below the stack pointer on
entry, where no Rust object lies.

`withStackScratchWiped bytes r words c` is the same, but zeroes the first
`words` doublewords of the buffer after its code (`wipe`), for a function
whose working space may hold secrets that its caller would otherwise wipe:
through `t5` (their address) and `t6` (zero), from 16 doublewords on by a
loop of 64 bytes a pass that runs `t5` up to `t4` (`wipeAt`), where it is
smaller than a store for each doubleword.
-/

@[expose] public section

namespace VG.Impl.StackScratch.RISCV64

open VG.RISCV64

/-- `c`, with its scratch buffer (passed in `r`) in a frame of `bytes` bytes
on the stack, at `sp`. -/
def withStackScratch (bytes : Nat) (r : Reg) (c : Prog isa) : Prog isa :=
  .frame (.alloc bytes) (.seq (.block [.addSp r 0]) c) (.free bytes)

/-- `sd t6, 8k(t5)` for each `k < words`. -/
def wipeStores (words : Nat) : List Instr :=
  (List.range words).map fun k => .store .d .t6 .t5 (8 * k)

/-- `wipeStores` of `words` doublewords from `t5`, 256 at a time, adding 2048
to `t5` (in two steps, as an immediate reaches only 2047) after each 256 but
the last; `fuel` bounds the chunks: the straight-line wipe. -/
def wipeChunks : Nat → Nat → List Instr
  | 0, words => wipeStores words
  | fuel + 1, words =>
    if words ≤ 256 then wipeStores words
    else wipeStores 256 ++ [.addi .t5 .t5 1024, .addi .t5 .t5 1024] ++ wipeChunks fuel (words - 256)

/-- A pass of `wipeAt`'s loop: the 64 bytes at `t5` zeroed, then `t5` moved
past them. -/
def wipePass : List Instr := wipeStores 8 ++ [.addi .t5 .t5 64]

/-- `t4 := t5 + n`, for `n < 4080`: in two steps from 2048 on, as an
immediate reaches only 2047. -/
def wipeEnd (n : Nat) : List Instr :=
  if n < 2048 then [.addi .t4 .t5 (n : Int)]
  else [.addi .t4 .t5 2032, .addi .t4 .t4 ((n - 2032 : Nat) : Int)]

/-- Zeroes the `words` doublewords (fewer than 512) at `sp + off`, through `t5`
(their address) and `t6` (zero): if `loop`, from 16 of them on, the
`words / 8` passes of 64 bytes by a loop (`wipePass`) that runs until `t5`
reaches `t4`, the end of the last pass, then the `words % 8` left; else, or
fewer, a store each (`wipeChunks`). A function whose code chooses the
straight-line wipe says so with `loop := false`. -/
def wipeAt (off words : Nat) (loop : Bool := true) : Prog isa :=
  if loop = true ∧ 16 ≤ words then
    .seq (.block (.addSp .t5 off :: .li .t6 0 :: wipeEnd (64 * (words / 8))))
      (.seq (.loop (.block wipePass) (.ne .t5 .t4)) (.block (wipeStores (words % 8))))
  else .block (.addSp .t5 off :: .li .t6 0 :: wipeChunks (words / 256) words)

/-- Zeroes the `words` doublewords of the buffer, at `sp` (`wipeAt`). -/
def wipe (words : Nat) (loop : Bool := true) : Prog isa := wipeAt 0 words loop

/-- `withStackScratch`, zeroing the first `words` doublewords of the buffer
after the code, by a loop unless `loop` is false (`wipeAt`). -/
def withStackScratchWiped (bytes : Nat) (r : Reg) (words : Nat) (c : Prog isa) (loop : Bool := true) :
    Prog isa :=
  withStackScratch bytes r (.seq c (wipe words loop))

end VG.Impl.StackScratch.RISCV64
