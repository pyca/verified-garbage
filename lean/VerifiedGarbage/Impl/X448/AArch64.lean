module

public import VerifiedGarbage.Impl.X448.AArch64.Tail

/-!
# X448: AArch64 implementation

`vg_x448(out = x0, scalar = x1, point = x2, scratch = x3)`.

Field elements are sixteen normalized 28-bit limbs in 64-bit words.
Multiplication packs them into eight 56-bit limbs, accumulates two-word product
coefficients in registers, folding with
`2^448 = 2^224 + 1`. Squaring computes each cross product once. One wide
carry pass and two narrow passes restore normalized 28-bit slots. Pointwise
operations fuse coefficient arithmetic with their first carry pass. The ladder and
inversion addition chain follow the same arithmetic as the x86-64 baseline.

`x3` holds the working space, `x1` the output pointer after scalar decoding,
`x19` the ladder or squaring counter. Multiplication uses caller-saved
registers for its operands and coefficients.
`x20` saves the output pointer during setup. The two callee-saved registers
are saved in the working space and restored before returning. `x12` holds
`2^28 - 1` throughout. Only pointers and counters affect addresses or branches.
-/

@[expose] public section

namespace VG.Impl.X448.AArch64

open VG.AArch64

/-- Copy the sixteen limbs. -/
def copy (o a : Nat) : List Instr :=
  (List.range 16).flatMap fun i => [ld .x4 (a + 8 * i), st .x4 (o + 8 * i)]

/-- One carry step, with the incoming carry in `x6`. -/
def carryStep (o a i : Nat) : List Instr :=
  [ld .x4 (a + 8 * i), .add .x .x4 .x4 .x6,
    .logic .and .x .x5 .x4 .x12, st .x5 (o + 8 * i), .lsr .x .x6 .x4 28]

def pass (o a : Nat) : List Instr :=
  .movz .x .x6 0 0 :: (List.range 16).flatMap (carryStep o a)

inductive Op
  | mul (o a b : Nat)
  | mulSmall (o a : Nat)
  | add (o a b : Nat)
  | sub (o a b : Nat)
  | copy (o a : Nat)
  deriving DecidableEq, Repr

/-- The seven bytes at `x2 + 7 i` into `x4`, the last chunk's from a word that starts one byte
before them, so that no read is past the input. -/
def limb56 (i : Nat) : List Instr :=
  if i < 7 then [.addImm .x .x7 .x2 (7 * i), .ldr .x .x4 .x7 0, .lsl .x .x4 .x4 8, .lsr .x .x4 .x4 8]
  else [.ldr .x .x4 .x2 48, .lsr .x .x4 .x4 8]

/-- The coordinate's eight limbs of 56 bits, to `X1` and `X3`. -/
def decode : List Instr :=
  (List.range 8).flatMap fun i => limb56 i ++ ([st .x4 (X1 + 8 * i), st .x4 (X3 + 8 * i)] : List Instr)

/-- One scalar byte, expanded into eight bits. -/
def bitsBody : List Instr :=
  [.add .x .x11 .x1 .x19, .ldrb .x4 .x11 0,
    .lsl .x .x11 .x19 3, .add .x .x11 .x3 .x11] ++
  (List.range 8).flatMap (fun j =>
    [.lsr .x .x5 .x4 j, .logic .and .x .x5 .x5 .x8, .strb .x5 .x11 (BITS + j)]) ++
  [.addImm .x .x19 .x19 1, .subImm .x .x11 .x19 56]

/-- Expand the scalar and apply the RFC 7748 clamp. -/
def bits : Prog isa :=
  .seq (.block [.movz .x .x19 0 0, .movz .x .x8 1 0])
    (.seq (.loop (.block bitsBody) (.nonzero .x .x11))
      (.block [.movz .x .x4 0 0, .strb .x4 .x3 BITS, .strb .x4 .x3 (BITS + 1),
        .movz .x .x4 1 0, .strb .x4 .x3 (BITS + 447)]))

/-- A pass of the loop that zeroes the slots: the eight words at `x4` (from `z`, zero), `x4` moved
past them, and `c = 0` once it reaches the end of the slots. -/
def zeroPass (z c : Reg) : List Instr :=
  (List.range 8).map (fun i => .str .x z .x4 (8 * i)) ++
    [.addImm .x .x4 .x4 64, .sub .x c .x4 .x3, .subImm .x c c (slot 22)]

/-- The registers saved, the output pointer in `x20`, and the mask. -/
def setupHead : List Instr :=
  [st .x19 0, st .x20 8, .addImm .x .x20 .x0 0,
    .movz .x .x12 0xffff 0, .movk .x .x12 0x0fff 1]

/-- Every slot zero, the coordinate in `X1` and `X3`, `X2 = Z3 = 1`, and no swap. -/
def setup : Prog isa :=
  .seq (.block (setupHead ++ [.movz .x .x5 0 0, .addImm .x .x4 .x3 (slot 0)])) <|
  .seq (.loop (.block (zeroPass .x5 .x6)) (.nonzero .x .x6)) <|
  .block (decode ++ [st .x5 SWAP, .movz .x .x4 1 0, st .x4 X2, st .x4 Z3])

/-! ## The canonical representative -/

/-- `x7 = 2^56 - 1`. -/
def mask56 : List Instr :=
  [.movz .x .x7 0xffff 0, .movk .x .x7 0xffff 1, .movk .x .x7 0xffff 2, .movk .x .x7 0x00ff 3]

/-- Limb `i` of `X2`'s eight plus the carry in `x6`: its low 56 bits stored, and the rest the carry. -/
def pass56Step (i : Nat) : List Instr :=
  [ld .x4 (X2 + 8 * i), .add .x .x4 .x4 .x6, .lsr .x .x6 .x4 56, .logic .and .x .x4 .x4 .x7,
    st .x4 (X2 + 8 * i)]

/-- The carry `x6` added to limbs 0 and 4: `2^448` is `2^224 + 1` modulo `p`. -/
def fold56Step (i : Nat) : List Instr :=
  [ld .x4 (X2 + 8 * (4 * i)), .add .x .x4 .x4 .x6, st .x4 (X2 + 8 * (4 * i))]

/-- The carry of limb `i` plus 1 (if it is limb 4) and the carry in `x6`. -/
def carry56Step (i : Nat) : List Instr :=
  (if i = 4 then [.addImm .x .x6 .x6 1] else []) ++
    [ld .x4 (X2 + 8 * i), .add .x .x4 .x4 .x6, .lsr .x .x6 .x4 56]

/-- Limb `7 - n` of `X2`'s eight split into limbs of 28 bits, the last first: each is read before
those of 28 bits overwrite it. -/
def splitStep (n : Nat) : List Instr :=
  [ld .x4 (X2 + 8 * (7 - n)), .logic .and .x .x5 .x4 .x12, .lsr .x .x4 .x4 28,
    st .x5 (X2 + 8 * (2 * (7 - n))), st .x4 (X2 + 8 * (2 * (7 - n) + 1))]

/-- `X2`'s eight limbs fully reduced, in place, to sixteen of 28 bits: a pass, its carry folded
in, so that the value is below `2 p`; the carry of that plus `1 + 2^224`, which is 1 exactly when
it is at least `p`, folded in, and a pass, whose carry is dropped; and the limbs split. -/
def freeze : List Instr :=
  mask56 ++ (([.movz .x .x6 0 0] : List Instr) ++ (List.range 8).flatMap pass56Step) ++ (List.range 2).flatMap fold56Step ++
    (([.movz .x .x6 1 0] : List Instr) ++ (List.range 8).flatMap carry56Step) ++ (List.range 2).flatMap fold56Step ++
    (([.movz .x .x6 0 0] : List Instr) ++ (List.range 8).flatMap pass56Step) ++ (List.range 8).flatMap splitStep

/-- Pack two limbs into seven output bytes. -/
def packPair (i : Nat) : List Instr :=
  [ld .x4 (X2 + 16 * i + 8), .lsl .x .x4 .x4 28,
    ld .x5 (X2 + 16 * i), .add .x .x4 .x4 .x5] ++
  (List.range 7).flatMap fun j => [.strb .x4 .x1 (7 * i + j), .lsr .x .x4 .x4 8]

end VG.Impl.X448.AArch64
