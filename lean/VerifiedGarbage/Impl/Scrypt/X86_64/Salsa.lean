module

public import VerifiedGarbage.TCB.X86_64.Isa

/-!
# The Salsa20/8 Core: x86-64 rounds

Pieces of the Salsa20/8 Core (RFC 7914 §3) for the scalar BlockMix
(`BlockMixFused.lean`), which inlines it.

During the rounds, words 0–11 live in fixed registers (`wreg`, word 7 in
`rdi`), words 12–15 in their home slots at the start of `scratch` (`rsi`),
word `k` at `4 (k - 12)`, and `eax` is the temporary of every line
`x[i] ^= R(x[j] + x[k], n)` (a rotation left by `n` is a rotation right by
`32 - n`). A word in a slot is read as a memory operand; a line whose
destination is in a slot xors the slot into `eax` and stores it back. The four
double rounds are a loop, whose count is in `xmm1`.

Outside the rounds `rdi` is a pointer, so word 7 lives in a slot too, at 16
(`slotOff`): the words in registers there are those with `inReg`.

Every address is `rsi` plus a constant, and there are no branches, so only the
pointer can affect timing.
-/

@[expose] public section

namespace VG.Impl.Scrypt.X86_64

open VG.X86_64

def at_ (b : Reg) (d : Nat) : MemOp := { base := b, disp := d }

/-- The offset in `scratch` of the home slot of word `k`: `4 (k - 12)` for
words 12–15, and 16 for word 7. -/
def slotOff (k : Nat) : Nat := 4 * ((k + 4) % 16 % 7)

/-- The register holding word `k` (0–11) during the rounds. -/
def wreg : Nat → Reg
  | 0 => .rcx | 1 => .rdx | 2 => .r8 | 3 => .r9
  | 4 => .r10 | 5 => .r11 | 6 => .rbx | 7 => .rdi
  | 8 => .r12 | 9 => .r13 | 10 => .r14 | _ => .r15

/-- Word `k` is in its register outside the rounds too. -/
abbrev inReg (k : Nat) : Prop := k < 12 ∧ k ≠ 7

/-- Word `k` as a source operand: its register, or its slot. -/
def src (k : Nat) : Src := if k < 12 then .reg (wreg k) else .mem (at_ .rsi (slotOff k))

/-- `x[i] ^= R(x[j] + x[k], n)`. -/
def line (i j k n : Nat) : List Instr :=
  ([.mov32 .rax (src j), .alu32 .add .rax (src k), .shift32 .ror .rax (32 - n)] : List Instr) ++
  if i < 12 then [.alu32 .xor (wreg i) (.reg .rax)]
  else [.alu32 .xor .rax (.mem (at_ .rsi (slotOff i))), .store32 (at_ .rsi (slotOff i)) .rax]

/-- The lines `(i, j, k, n)` of a double round. The four independent
quarter-round chains are interleaved at each rotation, first for the columns
and then for the rows, to expose their instruction-level parallelism.
The last two chains are reversed in each wave, putting the all-scratch
row chain before the final register-only chain. -/
def lines : List (Nat × Nat × Nat × Nat) := [
  (4, 0, 12, 7), (9, 5, 1, 7), (3, 15, 11, 7), (14, 10, 6, 7),
  (8, 4, 0, 9), (13, 9, 5, 9), (7, 3, 15, 9), (2, 14, 10, 9),
  (12, 8, 4, 13), (1, 13, 9, 13), (11, 7, 3, 13), (6, 2, 14, 13),
  (0, 12, 8, 18), (5, 1, 13, 18), (15, 11, 7, 18), (10, 6, 2, 18),
  (1, 0, 3, 7), (6, 5, 4, 7), (12, 15, 14, 7), (11, 10, 9, 7),
  (2, 1, 0, 9), (7, 6, 5, 9), (13, 12, 15, 9), (8, 11, 10, 9),
  (3, 2, 1, 13), (4, 7, 6, 13), (14, 13, 12, 13), (9, 8, 11, 13),
  (0, 3, 2, 18), (5, 4, 7, 18), (15, 14, 13, 18), (10, 9, 8, 18)]

def doubleRound : Prog isa := .block (lines.flatMap fun (i, j, k, n) => line i j k n)

/-- One double round fewer to go: the count is in `xmm1`. -/
def countDown : List Instr :=
  [.movqR .rax .xmm1, .alu .sub .rax (.imm 1), .xop (.movq .xmm1 .rax)]

/-- The four double rounds. -/
def rounds : Prog isa :=
  .seq (.block [.mov32 .rax (.imm 4), .xop (.movq .xmm1 .rax)])
    (.loop (.seq doubleRound (.block countDown)) .ne)

/-- Load word `k` of `b` (`rdi`) into its register, or copy it to its slot. -/
def loadWord (k : Nat) : List Instr :=
  if inReg k then [.mov32 (wreg k) (.mem (at_ .rdi (4 * k)))]
  else [.mov32 .rax (.mem (at_ .rdi (4 * k))), .store32 (at_ .rsi (slotOff k)) .rax]

def load : List Instr := (List.range 16).flatMap loadWord

/-- Add word `k` of the input (at `rdi`) to word `k` of the rounds'
result, and store the sum there. -/
def finishWord (k : Nat) : List Instr :=
  if inReg k then
    [.alu32 .add (wreg k) (.mem (at_ .rdi (4 * k))), .store32 (at_ .rdi (4 * k)) (wreg k)]
  else
    [.mov32 .rax (.mem (at_ .rsi (slotOff k))), .alu32 .add .rax (.mem (at_ .rdi (4 * k))),
     .store32 (at_ .rdi (4 * k)) .rax]


end VG.Impl.Scrypt.X86_64
