module

public import VerifiedGarbage.Impl.Scrypt.X86_64.Salsa

/-!
# scryptBlockMix: x86-64 implementation

`blockmix(b = rdi, r = rsi, y = rdx, ry = rcx, scratch = r8)` writes
scryptBlockMix (RFC 7914 §4) of the `128 * r` bytes at `b` to the `128 * r`
bytes at `y`.

Step 2's `Y[i]` go straight to their places in step 3's output: `Y[2k]` to
`y + 64k` and `Y[2k + 1]` to `y + 64 (r + k)`. `X` is the block just written
(initially `B[2r - 1]`). The loop runs once for each pair `(2k, 2k + 1)`.

This file has what the two BlockMix implementations share, the scalar one
(`BlockMixFused.lean`) and the SSE2 one (`Packed.lean`): the prologue, which
saves our caller's `rbx, r12–r15` in `scratch` (`[64, 112)`, the slot at 72
unused) and sets `rbx = b`, `r12 = y + 64 r`, `r13 = scratch`, `r14 = r`
(the count of pairs) and `r15 = B[2r - 1]`, leaving `rdx = y`; and the
epilogue. `rbp` is never written, so it stays our caller's.
-/

@[expose] public section

namespace VG.Impl.Scrypt.X86_64

open VG.X86_64

/-- The callee-saved registers we use, and where they are saved in `scratch`.
`r13` is last: the epilogue reads the others through it. -/
def bmSaved : List (Reg × Nat) :=
  [(.rbx, 64), (.r12, 80), (.r14, 88), (.r15, 96), (.r13, 104)]

/-- `rsi ← 64 * rsi`, by doubling. -/
def times64 : List Instr := (List.range 6).map fun _ => .alu .add .rsi (.reg .rsi)

/-- Saving our caller's registers and setting up ours: `rsi = 64 r`,
`r12 = y + 64 r`, `r15 = b + 128 r - 64` (`B[2r - 1]`); `rdx` stays `y`. -/
def bmPrologue : List Instr :=
  bmSaved.map (fun (r, d) => .store (at_ .r8 d) r) ++
    ([.mov .r14 (.reg .rsi), .mov .rbx (.reg .rdi), .mov .r13 (.reg .r8)] : List Instr) ++
    times64 ++
    ([.mov .r12 (.reg .rdx), .alu .add .r12 (.reg .rsi),
     .mov .r15 (.reg .rdi), .alu .add .r15 (.reg .rsi), .alu .add .r15 (.reg .rsi),
     .alu .sub .r15 (.imm 64)] : List Instr)

/-- Restoring our caller's registers. -/
def bmEpilogue : List Instr := bmSaved.map fun (r, d) => .mov r (.mem (at_ .r13 d))

end VG.Impl.Scrypt.X86_64
