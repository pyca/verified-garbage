module

public import VerifiedGarbage.Impl.Sha3.X86_64

/-!
# Keccak-f[1600]: x86-64 implementation with BMI1 and BMI2

`vg_keccak_f1600_bmi2(state = rdi, scratch = rsi)`: as `vg_keccak_f1600`
(`Impl/Sha3/X86_64.lean`), with χ's `¬a ∧ b` computed by `andn` and the
rotations by `rorx`, which leave their operands alone. So no lane is kept
complemented, and few registers are copied.

**In place.** Both rounds of an iteration read and write the state at
`state`. A row of a round's output is computed from one lane of each row of
its input, and is stored over those five lanes. After an odd number of rounds
lane `x + 5y` is therefore where the round read the lane of its row `y` that
came from row `(2x + 3y) mod 5` (Cabral and López's assignment); after two
rounds every lane is back in its place.

**Between iterations** the column parities `C[x]` of the state are in
`rax, rbx, rcx, rdx, r8`: a round XORs those of its output from the lanes as
it computes and stores them.

`scratch` is laid out as in `Impl/Sha3/X86_64.lean`, but its first 200 bytes
are not used; the round constant of round `2i + k` is at
`[rsi + r14 + 392 + 8k]` (`rcOp`), where `r14 = 16i - 192`. `rbp` is left
alone.

**The order of the instructions.** The two rounds are one straight line, in
which they overlap. Its order was found by a search that timed the code on a Zen 3: a
change of the order needs no change of the proof.
-/

@[expose] public section

namespace VG.Impl.Sha3.X86_64.Bmi

open VG.X86_64
open VG.Impl.Sha3.X86_64

/-- `r = ROTLⁿ(q)`, for `0 < n < 64`. -/
def rl (r q : Reg) (n : Nat) : Instr := .rorx r q (64 - n)
/-- `r = ¬a ∧ b`. -/
def nd (r a b : Reg) : Instr := .andn r a b

/-- The registers of the column parities `C[0], …, C[4]` between iterations. -/
def colReg (x : Nat) : Reg := [Reg.rax, .rbx, .rcx, .rdx, .r8].getD x .rax

/-- `C[x]` of the state at `rdi`. -/
def column (x : Nat) : List Instr :=
  ld (colReg x) .rdi x :: (List.range 4).map fun y => xl (colReg x) .rdi (x + 5 * (y + 1))

/-- Two rounds, up to ι of the first. -/
def part₀ : List Instr := [
    rl .r9 .rbx 1, rl .r10 .rcx 1, xr .r9 .r8, rl .r8 .r8 1, rl .r11 .rax 1, xr .r8 .rcx,
    xr .r10 .rax, rl .rax .rdx 1, xr .rax .rbx, mv .rbx .r10, xl .rbx .rdi 6, mv .rcx .rax,
    xl .rcx .rdi 12, mv .r12 .r9, xl .r12 .rdi 0, xr .r11 .rdx, rl .rcx .rcx 43,
    rl .rbx .rbx 44, mv .rdx .r8, xl .rdx .rdi 18, nd .r13 .rbx .rcx, mv .r15 .r11,
    xl .r15 .rdi 24, xr .r13 .r12, rl .r15 .r15 14]

/-- From there to ι of the second. -/
def part₁ : List Instr := [
    rl .rdx .rdx 21, st .rdi 0 .r13, nd .r13 .rcx .rdx, xr .r13 .rbx, nd .rbx .r12 .rbx,
    st .rdi 12 .r13, xr .rbx .r15, nd .r13 .rdx .r15, nd .r15 .r15 .r12, mv .r12 .r9,
    xl .r12 .rdi 10, st .rdi 18 .rbx, xr .r15 .rdx, mv .rdx .r8, xl .rdx .rdi 3, mv .rbx .r11,
    xl .rbx .rdi 9, xr .r13 .rcx, st .rdi 24 .r13, st .rdi 6 .r15, rl .r12 .r12 3, mv .r15 .r10,
    xl .r15 .rdi 16, rl .rdx .rdx 28, mv .r13 .rax, xl .r13 .rdi 22, rl .rbx .rbx 20,
    rl .r15 .r15 45, nd .rcx .rbx .r12, rl .r13 .r13 61, xr .rcx .rdx, st .rdi 16 .rcx,
    nd .rcx .r15 .r13, xr .rcx .r12, st .rdi 10 .rcx, nd .rcx .rdx .rbx, xr .rcx .r13,
    nd .r12 .r12 .r15, xr .r12 .rbx, nd .rdx .r13 .rdx, mv .r13 .r11, xl .r13 .rdi 19,
    st .rdi 9 .rcx, mv .rcx .r10, xl .rcx .rdi 1, xr .rdx .r15, st .rdi 3 .r12, mv .r12 .rax,
    xl .r12 .rdi 7, rl .rcx .rcx 1, rl .r13 .r13 8, mv .r15 .r8, xl .r15 .rdi 13,
    rl .r12 .r12 6, rl .r15 .r15 25, st .rdi 22 .rdx, mv .rdx .r9, xl .rdx .rdi 20,
    nd .rbx .r12 .r15, xr .rbx .rcx, st .rdi 7 .rbx, nd .rbx .r15 .r13, xr .rbx .r12,
    rl .rdx .rdx 18, st .rdi 19 .rbx, nd .rbx .rdx .rcx, xr .rbx .r13, nd .r13 .r13 .rdx,
    xr .r13 .r15, mv .r15 .r11, xl .r15 .rdi 4, nd .r12 .rcx .r12, mv .rcx .r10,
    xl .rcx .rdi 11, st .rdi 1 .r13, mv .r13 .rax, xl .r13 .rdi 17, xr .r12 .rdx,
    xl .rax .rdi 2, st .rdi 13 .rbx, mv .rbx .r9, xl .rbx .rdi 5, xl .r10 .rdi 21,
    st .rdi 20 .r12, rl .rbx .rbx 36, rl .r15 .r15 27, rl .rcx .rcx 10, nd .r12 .rbx .rcx,
    mv .rdx .r8, xl .rdx .rdi 23, xr .r12 .r15, rl .r13 .r13 15, xl .r9 .rdi 15, rl .r9 .r9 41,
    st .rdi 23 .r12, rl .rdx .rdx 56, nd .r12 .rdx .r15, nd .r15 .r15 .rbx, xl .r8 .rdi 8,
    xr .r12 .r13, rl .r10 .r10 2, rl .rax .rax 62, st .rdi 4 .r12, nd .r12 .r13 .rdx,
    nd .r13 .rcx .r13, xl .r11 .rdi 14, xr .r13 .rbx, xr .r15 .rdx, st .rdi 11 .r15,
    rl .r8 .r8 55, st .rdi 5 .r13, nd .r13 .r10 .rax, nd .r15 .r9 .r10, rl .r11 .r11 39,
    nd .rdx .r8 .r11, nd .rbx .r11 .r9, xr .r13 .r9, nd .r9 .rax .r8, xr .rbx .r8, mv .r8 .rbx,
    xl .r8 .rdi 12, xr .r12 .rcx, st .rdi 17 .r12, xr .r15 .r11, xr .r9 .r10, xr .rdx .rax,
    st .rdi 2 .r9, mv .rax .rdx, xl .rax .rdi 0, xl .r8 .rdi 3, mv .r10 .r15, xl .r10 .rdi 24,
    xl .rax .rdi 16, xl .r8 .rdi 19, xl .r10 .rdi 10, mv .r11 .r13, xl .r11 .rdi 6,
    xl .r8 .rdi 5, xl .rax .rdi 7, xl .rax .rdi 23, xl .r11 .rdi 22, xl .r10 .rdi 1,
    xl .r9 .rdi 18, xl .r10 .rdi 17, st .rdi 15 .r13, xl .r9 .rdi 9, xl .r11 .rdi 13,
    xl .r11 .rdi 4, xl .r9 .rdi 20, rl .r13 .rax 1, xl .r9 .rdi 11, rl .r12 .r8 1,
    rl .rcx .r9 1, st .rdi 21 .rbx, rl .rbx .r11 1, xr .r12 .r9, st .rdi 8 .r15, xr .rcx .r10,
    xr .rbx .r8, st .rdi 14 .rdx, xr .r13 .r11, rl .r10 .r10 1, mv .r11 .r12, xl .r11 .rdi 0,
    mv .rdx .rcx, xl .rdx .rdi 4, xr .r10 .rax, mv .rax .rbx, xl .rax .rdi 1, rl .rax .rax 43,
    mv .r8 .r13, xl .r8 .rdi 2, mv .r15 .r10, xl .r15 .rdi 3, rl .r15 .r15 44, nd .r9 .r15 .rax,
    xr .r9 .r11]

/-- The rest, up to the column parities of the output in `colReg`. -/
def part₂ : List Instr := [
    st .rdi 0 .r9, rl .rdx .rdx 21, rl .r8 .r8 14, nd .r9 .rax .rdx, xr .r9 .r15, st .rdi 1 .r9,
    nd .r15 .r11 .r15, nd .r9 .rdx .r8, xr .r9 .rax, nd .r11 .r8 .r11, xr .r15 .r8, mv .r8 .rcx,
    xl .r8 .rdi 6, rl .r8 .r8 28, mv .rax .rbx, xl .rax .rdi 8, xr .r11 .rdx, mv .rdx .r10,
    xl .rdx .rdi 5, st .rdi 3 .r11, st .rdi 4 .r15, mv .r15 .r13, xl .r15 .rdi 9,
    rl .rdx .rdx 45, st .rdi 2 .r9, rl .r15 .r15 20, rl .rax .rax 61, mv .r9 .r12,
    xl .r9 .rdi 7, rl .r9 .r9 3, nd .r11 .r15 .r9, xr .r11 .r8, st .rdi 5 .r11,
    nd .r11 .r9 .rdx, xr .r11 .r15, nd .r15 .r8 .r15, nd .r8 .rax .r8, st .rdi 6 .r11,
    mv .r11 .r10, xl .r11 .rdi 12, rl .r11 .r11 1, xr .r8 .rdx, st .rdi 8 .r8, mv .r8 .rcx,
    xl .r8 .rdi 13, nd .rdx .rdx .rax, xr .r15 .rax, mv .rax .rbx, xl .rax .rdi 10, xr .rdx .r9,
    rl .rax .rax 6, st .rdi 7 .rdx, mv .rdx .r13, xl .rdx .rdi 11, rl .rdx .rdx 8,
    rl .r8 .r8 25, nd .r9 .rax .r8, st .rdi 9 .r15, mv .r15 .r12, xl .r15 .rdi 14, xr .r9 .r11,
    st .rdi 10 .r9, rl .r15 .r15 18, nd .r9 .r8 .rdx, xr .r9 .rax, nd .rax .r11 .rax,
    nd .r11 .r15 .r11, st .rdi 11 .r9, xr .r11 .rdx, st .rdi 13 .r11, mv .r11 .r13,
    xl .r11 .rdi 18, nd .rdx .rdx .r15, mv .r9 .rbx, xl .r9 .rdi 24, xr .rax .r15, mv .r15 .r10,
    xl .r15 .rdi 19, xl .rbx .rdi 17, xl .r10 .rdi 21, xr .rdx .r8, rl .r11 .r11 27,
    rl .r15 .r15 10, rl .r10 .r10 2, st .rdi 12 .rdx, mv .rdx .r12, xl .rdx .rdi 16,
    rl .rdx .rdx 36, st .rdi 14 .rax, mv .rax .rcx, xl .rax .rdi 15, nd .r8 .rdx .r15,
    rl .rbx .rbx 15, xr .r8 .r11, st .rdi 15 .r8, nd .r8 .r15 .rbx, xr .r8 .rdx,
    rl .rax .rax 56, nd .rdx .r11 .rdx, nd .r11 .rax .r11, xr .r11 .rbx, st .rdi 18 .r11,
    xl .r13 .rdi 20, xl .rcx .rdi 22, xr .rdx .rax, nd .rax .rbx .rax, xr .rax .r15,
    rl .rcx .rcx 55, st .rdi 19 .rdx, st .rdi 17 .rax, rl .r13 .r13 39, nd .rax .rcx .r13,
    rl .r9 .r9 62, xl .r12 .rdi 23, rl .r12 .r12 41, nd .rdx .r9 .rcx, xr .rax .r9,
    nd .r15 .r13 .r12, st .rdi 16 .r8, nd .r8 .r12 .r10, xr .r8 .r13, xr .rdx .r10,
    st .rdi 22 .r8, nd .r10 .r10 .r9, st .rdi 20 .rax, xr .r10 .r12, xl .rax .rdi 0,
    st .rdi 24 .rdx, st .rdi 23 .r10, xl .rax .rdi 5, xr .r15 .rcx, mv .rcx .r15,
    xl .rcx .rdi 1, xl .rax .rdi 10, xl .rax .rdi 15, xl .rcx .rdi 6, xl .r8 .rdi 2,
    st .rdi 21 .r15, xl .r8 .rdi 7, xl .r10 .rdi 3, xl .rdx .rdi 4, xl .r10 .rdi 8,
    xl .rcx .rdi 11, xl .rcx .rdi 16, xl .r10 .rdi 13, xl .rdx .rdi 9, xl .r8 .rdi 12,
    xl .rdx .rdi 14, xl .r8 .rdi 17, xl .rdx .rdi 19, xl .r10 .rdi 18, mv .rbx .rcx,
    mv .rcx .r8, mv .r8 .rdx, mv .rdx .r10]

/-- Where lane 0 is when ι of the `k`-th round of an iteration changes it. -/
def iotaReg (k : Nat) : Reg := if k = 0 then .r13 else .r9

/-- ι of the `k`-th round of an iteration. -/
def iota (k : Nat) : Instr := .alu .xor (iotaReg k) (.mem (rcOp k))

/-- Two rounds, and the next pair of round constants (setting ZF after the
last). -/
def body : List Instr :=
  part₀ ++ iota 0 :: (part₁ ++ iota 1 :: (part₂ ++ ([.alu .add .r14 (.imm 16)] : List Instr)))

def permute : Prog isa :=
  .seq (.block (setup ++ (List.range 5).flatMap column))
    (.seq (.loop (.block body) .ne) (.block restore))

end VG.Impl.Sha3.X86_64.Bmi
