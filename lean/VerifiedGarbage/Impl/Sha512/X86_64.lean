module

public import VerifiedGarbage.Spec.Sha512
public import VerifiedGarbage.TCB.X86_64.Isa

/-!
# SHA-512 compression function: x86-64 implementation

The registers and the pieces of
`vg_sha512_compress(state = rdi, blocks = rsi, n = rdx, scratch = rcx)`
(`Impl.Sha512.X86_64.Rolled`).

* The working variables `a … h` live in eight registers. Rather than moving
  them at the end of every round, the rounds rename them: in round `t`,
  variable `k` is in `var t k`. One of the eight is `rdi`, which holds the
  hash value's address between blocks, so the rounds leave `rbp`, the
  caller's frame pointer, alone.
* The message schedule is kept as a 16-word window `W[t mod 16]` in
  `scratch[0..128)`.
* `rbx, r12–r15` are saved in `scratch[128..168)` and restored on exit.
* The pointers and the block count are public; no address and no branch
  depends on anything else.
-/

@[expose] public section

namespace VG.Impl.Sha512.X86_64

open VG.X86_64

/-- The registers holding the working variables. `rdi` is the last, so that
`load` reads the hash value through it. -/
def work : List Reg := [.rax, .rbx, .r12, .r8, .r9, .r10, .r11, .rdi]

/-- The register holding working variable `k` (`a = 0, …, h = 7`) at the start of round `t`. -/
def var (t k : Nat) : Reg := work.getD ((k + 8 - t % 8) % 8) .rax

/-- Temporaries; `T0` holds `Wₜ` at the start of each round. -/
def T0 : Reg := .r13
def T1 : Reg := .r14
def T2 : Reg := .r15

def at_ (b : Reg) (d : Nat) : MemOp := { base := b, disp := d }

/-- `W[i mod 16]` in the scratch buffer. -/
def slot (i : Nat) : MemOp := at_ .rcx (8 * (i % 16))

/-- Leave `Wₜ` in `T0` and in its slot. The additions are in the order of the
specification. -/
def schedule (t : Nat) : List Instr :=
  if t < 16 then [
    .mov T0 (.mem (at_ .rsi (8 * t))),
    .bswap T0,
    .store (slot t) T0]
  else [
    -- T0 := σ₁(Wₜ₋₂)
    .mov T1 (.mem (slot (t + 14))),
    .mov T0 (.reg T1),
    .shift .ror T0 42,
    .alu .xor T0 (.reg T1),
    .shift .ror T0 19,
    .shift .shr T1 6,
    .alu .xor T0 (.reg T1),
    -- T0 := T0 + Wₜ₋₇
    .alu .add T0 (.mem (slot (t + 9))),
    -- T0 := T0 + σ₀(Wₜ₋₁₅)
    .mov T1 (.mem (slot (t + 1))),
    .mov T2 (.reg T1),
    .shift .ror T2 7,
    .alu .xor T2 (.reg T1),
    .shift .ror T2 1,
    .shift .shr T1 7,
    .alu .xor T2 (.reg T1),
    .alu .add T0 (.reg T2),
    -- T0 := T0 + Wₜ₋₁₆
    .alu .add T0 (.mem (slot t)),
    .store (slot t) T0]

/-- The callee-saved registers we use, and where they are saved. -/
def saved : List (Reg × Nat) :=
  [(.rbx, 128), (.r12, 136), (.r13, 144), (.r14, 152), (.r15, 160)]

def save : List Instr := saved.map fun (r, d) => .store (at_ .rcx d) r
def restore : List Instr := saved.map fun (r, d) => .mov r (.mem (at_ .rcx d))

/-- Load the hash value at `rdi` (`80 % 8 = 0`, so the variables are in the same
registers after the 80 rounds). -/
def load : List Instr := (List.range 8).map fun k => .mov (var 0 k) (.mem (at_ .rdi (8 * k)))

/-- Add the working variables into the hash value, whose address is in `T0`. -/
def update : List Instr :=
  (List.range 8).map (fun k => .alu .add (var 0 k) (.mem (at_ T0 (8 * k)))) ++
  (List.range 8).map (fun k => .store (at_ T0 (8 * k)) (var 0 k))

/-- Put the hash value's address back in `rdi`, advance to the next block and
decrement the count (setting ZF when it hits 0). -/
def advance : List Instr := [.mov .rdi (.reg T0), .alu .add .rsi (.imm 128), .alu .sub .rdx (.imm 1)]

end VG.Impl.Sha512.X86_64
