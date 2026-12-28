module

public import VerifiedGarbage.Impl.Mont.AArch64.P384Field

/-!
# P-384's field on AArch64, not in Montgomery's form

A product's twelve words `L + 2^384 H` are reduced from the top: `2^384 = c` modulo `p`, for
`c = 2^128 + 2^96 - 2^32 + 1`, so that `c H` is three sums of `H`'s words and of those of `2^32 H` (`fold`). That leaves three
words above the low six, which are reduced the same way (`fold3`), and then less than `2 p`.

A product's result can be negated, multiplied by `3 / 2`, or have numbers added to it before its reduction, so that the points'
formulas need few other operations. The operands are where `PA` and `PB` point to and the result goes to where lane 0 of
`OV` does, but for a number of twelve words, which is in the area that `x0` points to, at `WIDE`. The result's address is in a
vector register because no general-purpose register is free for it in every operation and its callers but `x28`, which code run
from Go must not write: Go keeps its goroutine there.
-/

@[expose] public section

namespace VG.Impl.P384.AArch64

open VG VG.AArch64
open VG.Impl.Mont.AArch64.P384Field (adds subs shl rows square bs tl th)

/-- The operands and the result. -/
abbrev PA : Reg := .x26
abbrev PB : Reg := .x27
/-- The result's address, in lane 0, which no P-384 code uses otherwise. -/
abbrev OV : VReg := .v22
/-- A sum's or a difference's result address, which their functions do not write. -/
abbrev PO : Reg := .x5

/-- Where a number of twelve words is. -/
def WIDE : Nat := 384

/-! ## Memory -/

/-- The words at `[p, #o]` in registers. -/
def ld2 (p : Reg) : List Reg → Nat → List Instr
  | r :: r' :: rs, o => .ldp r r' p o :: ld2 p rs (o + 16)
  | _, _ => []

/-- The registers to `[p, #o]`. -/
def st2 (p : Reg) : List Reg → Nat → List Instr
  | r :: r' :: rs, o => .stp r r' p o :: st2 p rs (o + 16)
  | _, _ => []

/-! ## Reduction -/

/-- Six words. -/
abbrev d6 : List Reg := [.x1, .x2, .x8, .x9, .x10, .x16]

/-- `ls = ls + c X + 2^192 (e - x₃)`, and its carry, for the number `X` in `x₀`, …, `x₃` and `c = 2^384 - p`: the sums are of
`X`'s words, of those of `2^32 X` less themselves, and of both again. -/
def timesC (ls : List Reg) (x₀ x₁ x₂ x₃ e : Reg) : List Instr :=
  match ls with
  | [l₀, l₁, l₂, l₃, l₄, l₅] =>
    shl 32 [.x1, .x2, .x3, .x8] [x₀, x₁, x₂, x₃] ++
    adds true [l₀, l₁, l₂, l₃, l₄] [l₀, l₁, l₂, l₃, l₄] [x₀, x₁, x₂, x₁, x₂] ++ ([.adc .x .x9 x₃ .x7] : List Instr) ++
    subs true [l₀, .x1, .x2, .x3] [l₀, .x1, .x2, .x3] [.x1, .x2, .x3, .x8] ++ ([.sbc .x .x8 .x8 .x7] : List Instr) ++
    adds true [.x2, .x3] [.x2, .x3] [x₀, e] ++ ([.adc .x .x8 .x8 .x7] : List Instr) ++
    adds true [l₁, l₂, l₃, l₄, l₅] [l₁, l₂, l₃, l₄, l₅] [.x1, .x2, .x3, .x8, .x9]
  | _ => []

/-- `(tl ++ th) + 2^768 u + 2^384 (x10 - u)` modulo `p` in `tl` and the carry, for small `u` and `x10`: its high words are
reduced twice. With one more than that number's `2^384`, what is left is `c` more than a number below `2 p`. -/
def fold (u : Reg) : List Instr :=
  timesC [.x11, .x12, .x13, .x14, .x15, .x21] .x4 .x5 .x6 u .x10 ++ ([.adc .x .x4 .x7 .x7] : List Instr) ++
  timesC tl .x14 .x15 .x21 .x4 .x4

/-- `x6 (2^384 - p)` added to `tl`, for a small `x6`. -/
def foldC : List Instr :=
  ([.lsl .x .x1 .x6 32, .sub .x .x2 .x1 .x6, .subs .x .x8 .x7 .x2, .sbc .x .x9 .x1 .x7] : List Instr) ++
  adds true tl tl [.x8, .x9, .x6, .x7, .x7, .x7]

/-- The words `p`, or zero, as `x24` is `-1` or zero. -/
abbrev ps : List Reg := [.x14, .x15, .x21, .x24, .x24, .x24]
def prime : List Instr := [.lsr .x .x14 .x24 32, .lsl .x .x15 .x24 32, .add .x .x21 .x24 .x24]

/-- `tl = tl - c`, unless there is a carry: that number, below `p`. -/
def fin : List Instr :=
  ([.sbc .x .x24 .x7 .x7, .lsr .x .x14 .x24 32, .sub .x .x15 .x7 .x14, .lsr .x .x21 .x24 63] : List Instr) ++
  subs true tl tl [.x15, .x14, .x21, .x7, .x7, .x7]

/-- `tl = p - tl` if there is a carry, and otherwise `-tl`: what `fin` leaves, from `p`. -/
def finN : List Instr :=
  ([.adc .x .x24 .x7 .x7, .sub .x .x24 .x7 .x24] : List Instr) ++ prime ++ subs true tl ps tl

/-- `tl = tl + 2^384 x6 - p`, unless that is negative. -/
def csub : List Instr :=
  .movn .x .x24 0 0 :: prime ++ subs true d6 tl ps ++ ([.sbcs .x .x6 .x6 .x7] : List Instr) ++
  List.zipWith (fun t d => .csel .x t d t) tl d6

/-- `tl = tl + 2^384 x6` modulo `p`, below `p`, for a small `x6`: less `(x6 + 1) p`, and `p` more if that is negative. -/
def red1 : List Instr :=
  .addImm .x .x6 .x6 1 :: foldC ++ ([.sbc .x .x24 .x7 .x7] : List Instr) ++ prime ++ adds true tl tl ps

/-- Half of `tl`, modulo `p`. -/
def halve : List Instr :=
  ([.movz .x .x5 1 0, .logic .and .x .x24 .x17 .x5, .sub .x .x24 .x7 .x24] : List Instr) ++ prime ++
  adds true tl tl ps ++ ([.adc .x .x3 .x7 .x7] : List Instr) ++
  List.zipWith (fun d e => .extr .x d e d 1) tl [.x22, .x23, .x11, .x12, .x13, .x3]

/-- `x10 = 1`. -/
def one10 : List Instr := [.movz .x .x10 1 0]

/-- Twice the number at `PB` added to `tl`, and one more than the word above in `x10`. -/
def more2 : List Instr :=
  ld2 PB d6 0 ++ adds true d6 d6 d6 ++ ([.adc .x .x24 .x7 .x7] : List Instr) ++ adds true tl tl d6 ++
  one10 ++ ([.adc .x .x10 .x10 .x24] : List Instr)

/-- The product doubled, with the bit above in `x20`: by shifts, which take no carry from word to word. -/
def twice : List Instr := shl 1 (tl ++ th ++ [.x20]) (tl ++ th)

/-- The number at `WIDE` added to the product, the carry and `u` in `x20`, and one more in `x10`. -/
def moreW (u : Reg) : List Instr :=
  ld2 .x0 d6 WIDE ++ adds true tl tl d6 ++ ld2 .x0 d6 (WIDE + 48) ++ adds false th th d6 ++ ([.adc .x .x20 u .x7] : List Instr) ++
  one10 ++ ([.add .x .x10 .x10 .x20] : List Instr)

/-! ## The functions -/

/-- An operation. -/
inductive Op where
  /-- `a b`. -/
  | mul
  /-- `-a b`. -/
  | muln
  /-- `a b` and the number at `WIDE`. -/
  | mulw
  /-- `2 a b` and the number at `WIDE`. -/
  | mul2w
  /-- `a b` to `WIDE`, not reduced. -/
  | wmul
  /-- `a²`. -/
  | sqr
  /-- `a² + 2 b`. -/
  | sqr2
  /-- `a²` to `WIDE`, not reduced. -/
  | wsqr
  | add
  | sub
  /-- `2 (a + b)`. -/
  | sum2
  /-- `4 (a + b)`. -/
  | sum4
  /-- `2 (a - b)`. -/
  | sub2
  /-- `a / 2`. -/
  | half
  deriving DecidableEq, Repr

def zero7 : List Instr := [.movz .x .x7 0 0]

/-- The product of the numbers at `PA` and `PB`, and the square of the one at `PA`. -/
def prodC : List Instr := zero7 ++ ld2 PB bs 0 ++ rows PA 0
def sqrC : List Instr := zero7 ++ ld2 PA bs 0 ++ square

/-- The sum of the numbers at `[ra, #a]` and `[rb, #b]`, `tl + 2^384 x6`, and the first less the second in `tl`, modulo `p`. -/
def sumCAt (ra : Reg) (a : Nat) (rb : Reg) (b : Nat) : List Instr :=
  zero7 ++ ld2 ra tl a ++ ld2 rb d6 b ++ adds true tl tl d6 ++ ([.adc .x .x6 .x7 .x7] : List Instr)
def subCAt (ra : Reg) (a : Nat) (rb : Reg) (b : Nat) : List Instr :=
  zero7 ++ ld2 ra tl a ++ ld2 rb d6 b ++ subs true tl tl d6 ++ ([.sbc .x .x24 .x7 .x7] : List Instr) ++ prime ++ adds true tl tl ps

/-- A function's result in `tl`, or in `tl` and `th`. -/
def Op.body : Op → List Instr
  | .mul => prodC ++ one10 ++ fold .x7 ++ fin
  | .muln => prodC ++ one10 ++ fold .x7 ++ finN
  | .mulw => prodC ++ moreW .x7 ++ fold .x20 ++ fin
  | .mul2w => prodC ++ twice ++ moreW .x20 ++ fold .x20 ++ fin
  | .wmul => prodC
  | .sqr => sqrC ++ one10 ++ fold .x7 ++ fin
  | .sqr2 => sqrC ++ more2 ++ fold .x7 ++ fin
  | .wsqr => sqrC
  | .add => sumCAt PA 0 PB 0 ++ csub
  | .sub => subCAt PA 0 PB 0
  | .sum2 => sumCAt PA 0 PB 0 ++ shl 1 (tl ++ [.x6]) (tl ++ [.x6]) ++ red1
  | .sum4 => sumCAt PA 0 PB 0 ++ shl 2 (tl ++ [.x6]) (tl ++ [.x6]) ++ red1
  | .sub2 => subCAt PA 0 PB 0 ++ shl 1 (tl ++ [.x6]) tl ++ red1
  | .half => zero7 ++ ld2 PA tl 0 ++ halve

/-- Whether the result is the twelve words at `WIDE`. -/
def Op.wide (k : Op) : Bool := k == .wmul || k == .wsqr

/-- Whether the operation is a sum or a difference, whose body leaves `PO` as it was. -/
def Op.lin (k : Op) : Bool := k == .add || k == .sub || k == .sum2 || k == .sum4 || k == .sub2

/-- The result stored: at `WIDE`, where `PO` points to, or where lane 0 of `OV` does, through `PA`, which the body no longer
needs. -/
def Op.tail (k : Op) : List Instr :=
  if k.wide then st2 .x0 (tl ++ th) WIDE else if k.lin then st2 PO tl 0 else .umov .x PA OV 0 :: st2 PA tl 0

def Op.code (k : Op) : List Instr := k.body ++ k.tail

/-- The function's name. -/
def Op.name : Op → String
  | .mul => "vg_p384_plain_mul"
  | .muln => "vg_p384_plain_mul_neg"
  | .mulw => "vg_p384_plain_mul_add"
  | .mul2w => "vg_p384_plain_mul_2_add"
  | .wmul => "vg_p384_plain_mul_wide"
  | .sqr => "vg_p384_plain_sqr"
  | .sqr2 => "vg_p384_plain_sqr_add"
  | .wsqr => "vg_p384_plain_sqr_wide"
  | .add => "vg_p384_plain_add"
  | .sub => "vg_p384_plain_sub"
  | .sum2 => "vg_p384_plain_sum_2"
  | .sum4 => "vg_p384_plain_sum_4"
  | .sub2 => "vg_p384_plain_sub_2"
  | .half => "vg_p384_plain_half"

/-! ## Steps

The area's slot `n` is its six words from `48 n`; slots 8 and 9 are the number at `WIDE`. -/

/-- `o = a k b`. -/
structure Step where
  k : Op
  o : Nat
  a : Nat
  b : Nat := 0
  deriving DecidableEq, Repr

def Step.ptrs (s : Step) : List Instr :=
  (if s.k.lin then [.addImm .x PO .x0 (48 * s.o)] else [.addImm .x PA .x0 (48 * s.o), .vop (.ins .d2 OV 0 PA)]) ++
    [.addImm .x PA .x0 (48 * s.a), .addImm .x PB .x0 (48 * s.b)]

def step (s : Step) : Prog isa := .seq (.block s.ptrs) (.call s.k.name (.block s.k.code))

/-- Steps, one after the other. -/
def steps : List Step → Prog isa
  | [] => .block []
  | [s] => step s
  | s :: ss => .seq (step s) (steps ss)

end VG.Impl.P384.AArch64
