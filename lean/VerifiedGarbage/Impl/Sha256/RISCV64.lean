module

public import VerifiedGarbage.Spec.Sha256
public import VerifiedGarbage.Impl.Words.RISCV64

/-!
# SHA-256 compression function: RISC-V implementation

`vg_sha256_compress(state = a0, blocks = a1, n = a2, scratch = a3)`.

The structure of the PPC64LE implementation, for RV64I, which has neither
rotates nor byte-reversed loads, and faults on misaligned accesses:
* The working variables `a … h` live in the low words of `t0`–`t6` and
  `a4`; the fully unrolled rounds rename them: in round `t`, variable `k` is
  in `var t k`. The additions act on all 64 bits, so the high words hold
  carries, which the shifts of `Σ` and the stores ignore; the words `σ` acts
  on are zero-extended by the loads (`lwu`).
* RV64I has no rotation, but a word shifted up by 32 (`bsig`), or in both
  words of a register (`ssig`), is rotated by one 64-bit shift: see there.
* The hash value (`state`, an array of `u32`) and the blocks are argument
  buffers, whose alignment the contract does not state. The hash value is
  read and written a word at a time if `state` is a multiple of 4
  (`loadP`, `updateP`), else a byte at a time (`Impl/Words/RISCV64.lean`);
  the words of a block, which are big-endian, are read a byte at a time.
* `scratch` is rounded up to a multiple of 8 (it has room to spare), so the
  16-word message schedule window in its first 64 bytes takes naturally
  aligned word accesses. No callee-saved register is used.
* `a0`–`a3` (the pointers and the block count) are public; no address and
  no branch depends on anything else.
-/

@[expose] public section

namespace VG.Impl.Sha256.RISCV64

open VG.RISCV64
open VG.Impl.Words.RISCV64
open VG.Spec.Sha256 (K)

/-- The registers holding the working variables. -/
def work : List Reg := [.t0, .t1, .t2, .t3, .t4, .t5, .t6, .a4]

/-- The register holding working variable `k` (`a = 0, …, h = 7`) at the start of round `t`. -/
def var (t k : Nat) : Reg := work.getD ((k + 8 - t % 8) % 8) .t0

/-- Temporaries; `T0` holds `Wₜ` at the start of each round. -/
def T0 : Reg := .a5
def T1 : Reg := .a6
def T2 : Reg := .a7

/-- Round `scratch` up to a multiple of 8. -/
def align : List Instr := [.addi .a3 .a3 7, .logicImm .and .a3 .a3 (-8)]

/-- The offset of `W[i mod 16]` in the scratch buffer. -/
def slot (i : Nat) : Nat := 4 * (i % 16)

/-- The first instructions of `bsig`: `x ≪ 32` in `d`, and two of its shifts
in `t₁` and `t₂`. -/
def bsigShifts (d t₁ t₂ x : Reg) (r₁ r₂ : Nat) : List Instr :=
  [.shift .sll .d d x 32, .shift .srl .d t₁ d r₁, .shift .srl .d t₂ d r₂]

/-- The next instructions of `bsig`: the `xor` of the three shifts, in `t₁`. -/
def bsigXors (d t₁ t₂ : Reg) (r₃ : Nat) : List Instr :=
  [.logic .xor t₁ t₁ t₂, .shift .srl .d d d r₃, .logic .xor t₁ t₁ d]

/-- The last instructions of `bsig`: the `xor` of the two words of `t₁`. -/
def bsigFold (d t₁ : Reg) : List Instr := [.shift .srl .d d t₁ 32, .logic .xor d d t₁]

/-- `d := (x ⋙ r₁) ⊕ (x ⋙ r₂) ⊕ (x ⋙ r₃)` (a `Σ`) for a word `x`, with `t₁`
and `t₂` clobbered: in `(x ≪ 32) ≫ r`, the word's bits shifted right by `r`
are the high word, and those that wrap around the low word, so that the
`xor` of the three has the two parts of the result in its two words. -/
def bsig (d t₁ t₂ x : Reg) (r₁ r₂ r₃ : Nat) : List Instr :=
  bsigShifts d t₁ t₂ x r₁ r₂ ++ bsigXors d t₁ t₂ r₃ ++ bsigFold d t₁

/-- `d := (x ⋙ r₁) ⊕ (x ⋙ r₂) ⊕ (x ≫ r₃)` (a `σ`) for a zero-extended word
`x`, with `t` and `x` clobbered: `d` first holds `x` in both of its words, so
that the low word of `d ≫ r` is `x ⋙ r`. -/
def ssig (d t x : Reg) (r₁ r₂ r₃ : Nat) : List Instr :=
  [.shift .sll .d d x 32, .logic .or d d x, .shift .srl .d t d r₁, .shift .srl .d d d r₂,
   .logic .xor d d t, .shift .srl .d x x r₃, .logic .xor d d x]

/-- `x := (x ⋙ r₁) ⊕ (x ≫ r₃) ⊕ (x ⋙ r₂)` (a `σ`, in its low word) for a
zero-extended word `x` and `r₁ ≤ r₂`, with `d` clobbered: as `ssig`, with
the shift by `r₂` as one of `d ≫ r₁` by `r₂ - r₁` more, so that it needs
no third register. -/
def ssigIn (d x : Reg) (r₁ r₂ r₃ : Nat) : List Instr :=
  [.shift .sll .d d x 32, .logic .or d d x, .shift .srl .d x x r₃, .shift .srl .d d d r₁,
   .logic .xor x x d, .shift .srl .d d d (r₂ - r₁), .logic .xor x x d]

/-- Leave `Wₜ` in the low word of `T0` and in its slot. The additions are in
the order of the specification. -/
def schedule (t : Nat) : List Instr :=
  if t < 16 then loadBE32 T0 T1 .a1 (4 * t) ++ [.store .w T0 .a3 (slot t)]
  else
    -- T0 := σ₁(Wₜ₋₂)
    [.load .w T1 .a3 (slot (t + 14))] ++ ssig T0 T2 T1 17 19 10 ++
    -- T0 := T0 + Wₜ₋₇
    [.load .w T2 .a3 (slot (t + 9)), .add T0 T0 T2] ++
    -- T0 := T0 + σ₀(Wₜ₋₁₅)
    [.load .w T1 .a3 (slot (t + 1))] ++ ssigIn T2 T1 7 18 3 ++ [.add T0 T0 T1] ++
    -- T0 := T0 + Wₜ₋₁₆
    [.load .w T2 .a3 (slot t), .add T0 T0 T2, .store .w T0 .a3 (slot t)]

/-- Round `t`, with `Wₜ` in `T0`: `Wₜ` is added first, which frees `T0` for
the `Σ`s; the other additions are in the order of the specification. -/
def round (t : Nat) : List Instr :=
  let a := var t 0; let b := var t 1; let c := var t 2; let d := var t 3
  let e := var t 4; let f := var t 5; let g := var t 6; let h := var t 7
  -- h := h + Wₜ + Σ₁(e), `Wₜ` added once the first shifts have started
  [.shift .sll .d T1 e 32, .shift .srl .d T2 T1 6, .add h h T0, .shift .srl .d T0 T1 11] ++
    bsigXors T1 T2 T0 25 ++ bsigFold T1 T2 ++ [.add h h T1,
    -- h := h + Ch(e, f, g), as ((f ⊕ g) ∧ e) ⊕ g
    .logic .xor T1 f g, .logic .and T1 T1 e, .logic .xor T1 T1 g, .add h h T1] ++
  -- h := h + Kₜ, which is T₁
  li32 T1 (K t) ++ ([.add h h T1] : List Instr) ++
    -- with Σ₀(a) started, e' := d + T₁
    bsigShifts T1 T2 T0 a 2 13 ++ ([.add d d h] : List Instr) ++ bsigXors T1 T2 T0 22 ++
    bsigFold T1 T2 ++
  -- h := h + Σ₀(a)
  [.add h h T1,
    -- h := h + Maj(a, b, c), as ((a ∨ b) ∧ c) ∨ (a ∧ b); now h = a' = T₁ + T₂
    .logic .or T1 a b, .logic .and T1 T1 c, .logic .and T2 a b, .logic .or T1 T1 T2,
    .add h h T1]

/-- Rounds `0 … n-1`. -/
def rounds : Nat → Prog isa
  | 0 => .block []
  | n + 1 => .seq (rounds n) (.block (schedule n ++ round n))

/-- Load the hash value (`64 % 8 = 0`, so the variables are in the same
registers after the 64 rounds). -/
def load : List Instr := (List.range 8).flatMap fun k => loadLE32 (var 0 k) T0 .a0 (4 * k)

/-- Add word `k` of the hash value into its working variable, and store the
result. -/
def updateW (k : Nat) : List Instr :=
  loadLE32 T0 T1 .a0 (4 * k) ++ [.add (var 0 k) (var 0 k) T0] ++ storeLE32 (var 0 k) T0 .a0 (4 * k)

/-- Load the hash value from `state`, a multiple of 4. -/
def loadA : List Instr := (List.range 8).flatMap fun k => [.load .w (var 0 k) .a0 (4 * k)]

/-- `updateW k` for `state` a multiple of 4. -/
def updA (k : Nat) : List Instr :=
  [.load .w T0 .a0 (4 * k), .add (var 0 k) (var 0 k) T0, .store .w (var 0 k) .a0 (4 * k)]

/-- `load`, or `loadA` if `state` is a multiple of 4 (its low bits in `T0`). -/
def loadP : Prog isa :=
  .seq (.block [.logicImm .and T0 .a0 3]) (.ite (.zero T0) (.block loadA) (.block load))

/-- The updates, by `updA` if `state` is a multiple of 4 (its low bits in `T1`). -/
def updateP : Prog isa :=
  .seq (.block [.logicImm .and T1 .a0 3])
    (.ite (.zero T1) (.block ((List.range 8).flatMap updA)) (.block ((List.range 8).flatMap updateW)))

/-- Advance to the next block and decrement the count. -/
def advance : List Instr := [.addi .a1 .a1 64, .addi .a2 .a2 (-1)]

/-- One block. -/
def body : Prog isa := .seq loadP (.seq (rounds 64) (.seq updateP (.block advance)))

/-- The blocks. -/
def blocks : Prog isa := .ite (.zero .a2) (.block []) (.loop body (.nonzero .a2))

def compress : Prog isa := .seq (.block align) blocks

end VG.Impl.Sha256.RISCV64
