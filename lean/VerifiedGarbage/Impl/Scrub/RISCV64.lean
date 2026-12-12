module

public import VerifiedGarbage.TCB.RISCV64.Isa

/-!
# Returning without secret residue (64-bit RISC-V)

`scrubAll retBits cs c` runs `c`, then clears everything `c` may have left
where its Rust caller cannot clear it (`RISCV64.NoResidue`), as
`Impl/Scrub/X86_64.lean` does on x86-64:

* the stack below the stack pointer, within its `cs.sum` bytes (the stack
  `c`'s frames use), in nested frames of the sizes `cs` (each at most 2048
  bytes, so that every offset in it is an encodable displacement of `sd`):
  every doubleword of each, from `sp` up, with `sd t0, off(t1)`, where `t0`
  is zero and `t1` points into the frame (`sd` takes no base `sp` in the
  model): in a frame of 128 bytes or more, 64 bytes a pass of a loop that
  moves `t1` and counts its passes in `t2` (`frameBody`); or only some of
  them (`scrubSel`), a run of 16 doublewords or more by the same loop
  (`runL`);
* the caller-saved integer registers `a1`–`a7` and `t0`–`t6`, with
  `li r, 0`, and the bits of `a0`, the result, above its `retBits` low ones,
  which it leaves as the psABI requires (`retFix`).

The model has no other register a function may change (see
`TCB/RISCV64/Residue.lean`): `ra` and `s0`–`s11` are restored, and the
floating-point and vector registers and the CSRs are never written.
-/

@[expose] public section

namespace VG.Impl.Scrub.RISCV64

open VG.RISCV64

/-- `li r, 0`. -/
def zeroR (r : Reg) : Instr := .li r 0

/-- The caller-saved integer registers but `a0`. -/
def scratchRegs : List Reg :=
  [.a1, .a2, .a3, .a4, .a5, .a6, .a7, .t0, .t1, .t2, .t3, .t4, .t5, .t6]

/-- Leave the bits of `a0` above a result of `retBits` bits as the psABI
requires (`RISCV64.abi.retExt`): with no result, all of them cleared (`li`);
for a 32-bit one, the sign-extension of its bit 31 (`addiw a0, a0, 0`, what
the assembler calls `sext.w`), as for every integer narrower than XLEN bits
("Integer Calling Convention"); for another narrower one (no `IntTy` is), cleared by
a shift left then right of the same amount. -/
def retFix (retBits : Nat) : List Instr :=
  if retBits = 0 then [zeroR .a0]
  else if retBits = 32 then [.addiw .a0 .a0 0]
  else if retBits < 64 then
    [.shift .sll .d .a0 .a0 (64 - retBits), .shift .srl .d .a0 .a0 (64 - retBits)]
  else []

/-- `sd t0, 8k(t1)` for `k` from `k₀` to `k₀ + n - 1`. -/
def stores (k₀ : Nat) : Nat → List Instr
  | 0 => []
  | n + 1 => .store .d .t0 .t1 (8 * k₀) :: stores (k₀ + 1) n

/-- A pass of `frameBody`'s loop: the 64 bytes at `t1` zeroed with `t0`,
then `t1` moved past them and the passes left, in `t2`, counted down. -/
def wipePass : List Instr :=
  stores 0 8 ++ [.addi .t1 .t1 64, .addi .t2 .t2 (-1)]

/-- Zero each doubleword of a frame of `b` bytes at `sp` with `t0`, which is
zero, from `t1` the frame's base: from 128 bytes on, 64 bytes a pass of a
loop (`wipePass`, its passes counted in `t2`), then the rest. -/
def frameBody (b : Nat) : Prog isa :=
  if 128 ≤ b then
    .seq (.block [.addSp .t1 0, .li .t2 ((b / 64 : Nat) : Int)])
      (.seq (.loop (.block wipePass) (.nonzero .t2)) (.block (stores 0 (b % 64 / 8))))
  else .block (.addSp .t1 0 :: stores 0 (b / 8))

/-- Zero the stack below `sp` in nested frames of the sizes `cs`, each
doubleword of each frame with `t0`, which is zero. -/
def wipe : List Nat → Prog isa
  | [] => .block []
  | b :: bs => .frame (.alloc b) (.seq (frameBody b) (wipe bs)) (.free b)

/-- Frames of at most 2048 bytes (`fuel` of them at most) summing to `n`. -/
def chunksAux : Nat → Nat → List Nat
  | 0, _ => []
  | _ + 1, 0 => []
  | f + 1, n + 1 => if n + 1 ≤ 2048 then [n + 1] else 2048 :: chunksAux f (n + 1 - 2048)

def chunks (n : Nat) : List Nat := chunksAux (n / 2048 + 1) n

/-- The clearing: `t0` zeroed, the stack in frames of the sizes `cs`, then
the result's upper bits and the scratch registers. -/
def scrubTail (retBits : Nat) (cs : List Nat) : Prog isa :=
  .seq (.block [zeroR .t0]) (.seq (wipe cs) (.block (retFix retBits ++ scratchRegs.map zeroR)))

/-- `c`, then the clearing of `stack` bytes of stack. -/
def scrubAll (retBits stack : Nat) (c : Prog isa) : Prog isa :=
  .seq c (scrubTail retBits (chunks stack))

/-! ## Clearing only some of the stack

`scrubSel retBits fs c` is `scrubAll`, but its frames, of the sizes `fs.map (·.1)`, zero only
the doublewords of their runs `(k, n)` (`8k` to `8(k + n) - 1` from the frame's base): the
bytes the residue analysis (`RISCV64.RTaint`) finds may differ between two runs. -/

/-- The doublewords of the runs `rs`, from `t1`, zeroed with `t0`. -/
def storesRuns : List (Nat × Nat) → List Instr
  | [] => []
  | (k, n) :: rs => stores k n ++ storesRuns rs

/-- Zero the runs of each frame of `fs`, nested below `sp`. -/
def wipeSel : List (Nat × List (Nat × Nat)) → Prog isa
  | [] => .block []
  | (b, rs) :: bs => .frame (.alloc b) (.seq (.block (.addSp .t1 0 :: storesRuns rs)) (wipeSel bs)) (.free b)

/-- The clearing of `scrubSel` but the result's (`retFix`). -/
def scrubTailSel (fs : List (Nat × List (Nat × Nat))) : Prog isa :=
  .seq (.block [zeroR .t0]) (.seq (wipeSel fs) (.block (scratchRegs.map zeroR)))

/-- `c`, then the clearing of the runs of `fs` and of the caller-saved registers, but `a0`,
each run unrolled: what the residue analysis sees, which leaves `a0` to `retFix`. The code
(`scrubSelBodyL`) loops over long runs instead, and ends in the same state. -/
def scrubSelBody (fs : List (Nat × List (Nat × Nat))) (c : Prog isa) : Prog isa :=
  .seq c (scrubTailSel fs)

/-- The run `(k, n)` of a frame at `sp`, from `t1` its base: from 16 doublewords on, by
`frameBody`'s loop from `t1 = sp + 8k` (`wipePass`, its passes counted in `t2`), then the
rest, then `t1` back to the base; a shorter one unrolled. -/
def runL (k n : Nat) : Prog isa :=
  if 16 ≤ n then
    .seq (.block [.addSp .t1 (8 * k), .li .t2 ((n / 8 : Nat) : Int)])
      (.seq (.loop (.block wipePass) (.nonzero .t2)) (.block (stores 0 (n % 8) ++ [.addSp .t1 0])))
  else .block (stores k n)

/-- The runs `rs` of a frame, each by `runL`. -/
def runsL : List (Nat × Nat) → Prog isa
  | [] => .block []
  | (k, n) :: rs => .seq (runL k n) (runsL rs)

/-- `wipeSel`, its runs by `runsL`. -/
def wipeSelL : List (Nat × List (Nat × Nat)) → Prog isa
  | [] => .block []
  | (b, rs) :: bs => .frame (.alloc b) (.seq (.block [.addSp .t1 0]) (.seq (runsL rs) (wipeSelL bs))) (.free b)

/-- `scrubTailSel`, its frames by `wipeSelL`. -/
def scrubTailSelL (fs : List (Nat × List (Nat × Nat))) : Prog isa :=
  .seq (.block [zeroR .t0]) (.seq (wipeSelL fs) (.block (scratchRegs.map zeroR)))

/-- `scrubSelBody`, its runs by `runL`. -/
def scrubSelBodyL (fs : List (Nat × List (Nat × Nat))) (c : Prog isa) : Prog isa :=
  .seq c (scrubTailSelL fs)

/-- `c`, then the clearing of the runs of `fs`, then `retFix`. -/
def scrubSel (retBits : Nat) (fs : List (Nat × List (Nat × Nat))) (c : Prog isa) : Prog isa :=
  .seq (scrubSelBodyL fs c) (.block (retFix retBits))

end VG.Impl.Scrub.RISCV64
