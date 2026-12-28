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

/-- Seven words, and their low six. -/
abbrev ds : List Reg := [.x1, .x2, .x8, .x9, .x10, .x16, .x24]
abbrev d6 : List Reg := [.x1, .x2, .x8, .x9, .x10, .x16]

/-- The words that the first reduction leaves. -/
abbrev vs : List Reg := tl ++ [.x25, .x6, .x3]

/-- `vs = (tl ++ th) + 2^768 u` modulo `p`. -/
def fold (u : Reg) : List Instr :=
  shl 32 ds (th ++ [u]) ++
  adds true tl tl th ++ ([.adc .x .x25 u .x7] : List Instr) ++
  adds true th [.x2, .x8, .x9, .x10, .x16, .x24] th ++ ([.adc .x .x3 u .x7] : List Instr) ++
  adds true [.x22, .x23, .x11, .x12, .x13, .x25, .x6, .x3] [.x22, .x23, .x11, .x12, .x13, .x25, .x6, .x3]
    [.x1, .x14, .x15, .x21, .x4, .x5, .x7, .x7] ++
  subs true vs vs (ds ++ [.x7, .x7])

/-- `tl + 2^384 x6 = vs` modulo `p`, below `2 p`. -/
def fold3 : List Instr :=
  shl 32 [.x1, .x2, .x8] [.x25, .x6, .x3] ++
  adds true [.x9, .x10, .x16, .x24] [.x6, .x25, .x6, .x3] [.x1, .x2, .x8, .x7] ++ ([.sub .x .x8 .x8 .x3] : List Instr) ++
  subs true [.x25, .x9, .x10, .x16, .x24] [.x25, .x9, .x10, .x16, .x24] [.x1, .x2, .x8, .x7, .x7] ++
  adds true tl tl [.x25, .x9, .x10, .x16, .x24, .x7] ++ ([.adc .x .x6 .x7 .x7] : List Instr)

/-- `x6 (2^384 - p)` added to `tl`, for a small `x6`. -/
def foldC : List Instr :=
  ([.lsl .x .x1 .x6 32, .sub .x .x2 .x1 .x6, .subs .x .x8 .x7 .x2, .sbc .x .x9 .x1 .x7] : List Instr) ++
  adds true tl tl [.x8, .x9, .x6, .x7, .x7, .x7]

/-- `tl + 2^384 x6` modulo `p`, below `2 p`, for a small `x6`. -/
def fold1 : List Instr := foldC ++ ([.adc .x .x6 .x7 .x7] : List Instr)

/-- The words `p`, or zero, as `x24` is `-1` or zero. -/
abbrev ps : List Reg := [.x14, .x15, .x21, .x24, .x24, .x24]
def prime : List Instr := [.lsr .x .x14 .x24 32, .lsl .x .x15 .x24 32, .add .x .x21 .x24 .x24]

/-- `tl = tl + 2^384 x6 - p`, unless that is negative. -/
def csub : List Instr :=
  .movn .x .x24 0 0 :: prime ++ subs true d6 tl ps ++ ([.sbcs .x .x6 .x6 .x7] : List Instr) ++
  List.zipWith (fun t d => .csel .x t d t) tl d6

/-- `tl = tl + 2^384 x6` modulo `p`, below `p`, for a small `x6`: less `(x6 + 1) p`, and `p` more if that is negative. -/
def red1 : List Instr :=
  .addImm .x .x6 .x6 1 :: foldC ++ ([.sbc .x .x24 .x7 .x7] : List Instr) ++ prime ++ adds true tl tl ps

/-- `tl = p - (tl + 2^384 x6)`, and `p` more if that is negative. -/
def neg : List Instr :=
  .movn .x .x24 0 0 :: prime ++ subs true tl ps tl ++ ([.sbc .x .x24 .x7 .x6] : List Instr) ++ prime ++ adds true tl tl ps

/-- `tl + 2^384 x6` times `3 / 2`, modulo `p`. -/
def half3 : List Instr :=
  ([.movz .x .x5 1 0, .logic .and .x .x24 .x17 .x5, .sub .x .x24 .x7 .x24] : List Instr) ++ prime ++
  adds true d6 tl ps ++ ([.adc .x .x3 .x6 .x7] : List Instr) ++
  List.zipWith (fun d e => .extr .x d e d 1) d6 [.x2, .x8, .x9, .x10, .x16, .x3] ++ ([.lsr .x .x3 .x3 1] : List Instr) ++
  adds true tl tl d6 ++ ([.adc .x .x6 .x6 .x3] : List Instr) ++ fold1

/-- Twice the number at `PB` added to `vs`. -/
def more2 : List Instr :=
  ld2 PB d6 0 ++ adds true d6 d6 d6 ++ ([.adc .x .x24 .x7 .x7] : List Instr) ++ adds true vs vs (ds ++ [.x7, .x7])

/-- The number at `WIDE` added to the product, and the carry in `x20`. -/
def moreW : List Instr :=
  ld2 .x0 d6 WIDE ++ adds true tl tl d6 ++ ld2 .x0 d6 (WIDE + 48) ++ adds false th th d6 ++ ([.adc .x .x20 .x7 .x7] : List Instr)

/-! ## The functions -/

/-- An operation. -/
inductive Op where
  /-- `a b`. -/
  | mul
  /-- `-a b`. -/
  | muln
  /-- `3 a b / 2`. -/
  | mul32
  /-- `a b` and the number at `WIDE`. -/
  | mulw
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
  deriving DecidableEq, Repr

def zero7 : List Instr := [.movz .x .x7 0 0]
def prodC : List Instr := zero7 ++ ld2 PB bs 0 ++ rows PA 0
def sqrC : List Instr := zero7 ++ ld2 PA bs 0 ++ square

/-- The sum of the numbers at `[ra, #a]` and `[rb, #b]`, `tl + 2^384 x6`, and the first less the second in `tl`, modulo `p`. -/
def sumCAt (ra : Reg) (a : Nat) (rb : Reg) (b : Nat) : List Instr :=
  zero7 ++ ld2 ra tl a ++ ld2 rb d6 b ++ adds true tl tl d6 ++ ([.adc .x .x6 .x7 .x7] : List Instr)
def subCAt (ra : Reg) (a : Nat) (rb : Reg) (b : Nat) : List Instr :=
  zero7 ++ ld2 ra tl a ++ ld2 rb d6 b ++ subs true tl tl d6 ++ ([.sbc .x .x24 .x7 .x7] : List Instr) ++ prime ++ adds true tl tl ps

/-- A function's result in `tl`, or in `tl` and `th`. -/
def Op.body : Op → List Instr
  | .mul => prodC ++ fold .x7 ++ fold3 ++ csub
  | .muln => prodC ++ fold .x7 ++ fold3 ++ neg
  | .mul32 => prodC ++ fold .x7 ++ fold3 ++ half3 ++ csub
  | .mulw => prodC ++ moreW ++ fold .x20 ++ fold3 ++ csub
  | .wmul => prodC
  | .sqr => sqrC ++ fold .x7 ++ fold3 ++ csub
  | .sqr2 => sqrC ++ fold .x7 ++ more2 ++ fold3 ++ csub
  | .wsqr => sqrC
  | .add => sumCAt PA 0 PB 0 ++ csub
  | .sub => subCAt PA 0 PB 0
  | .sum2 => sumCAt PA 0 PB 0 ++ shl 1 (tl ++ [.x6]) (tl ++ [.x6]) ++ red1
  | .sum4 => sumCAt PA 0 PB 0 ++ shl 2 (tl ++ [.x6]) (tl ++ [.x6]) ++ red1
  | .sub2 => subCAt PA 0 PB 0 ++ shl 1 (tl ++ [.x6]) tl ++ red1

/-- Twice the number at `[rb, #b]` added to `vs` (`more2`'s, from another address). -/
def more2At (rb : Reg) (b : Nat) : List Instr :=
  ld2 rb d6 b ++ adds true d6 d6 d6 ++ ([.adc .x .x24 .x7 .x7] : List Instr) ++ adds true vs vs (ds ++ [.x7, .x7])

/-- The product of the numbers at `[ra, #a]` and `[rb, #b]`, and the square of the one at `[ra, #a]`. -/
def prodCAt (ra : Reg) (a : Nat) (rb : Reg) (b : Nat) : List Instr := zero7 ++ ld2 rb bs b ++ rows ra a
def sqrCAt (ra : Reg) (a : Nat) : List Instr := zero7 ++ ld2 ra bs a ++ square

/-- `Op.body` with its operands at `[ra, #a]` and `[rb, #b]` rather than where `PA` and `PB` point to: what a block of
operations inline runs, with no pointers to set. -/
def Op.bodyAt (ra : Reg) (a : Nat) (rb : Reg) (b : Nat) : Op → List Instr
  | .mul => prodCAt ra a rb b ++ fold .x7 ++ fold3 ++ csub
  | .muln => prodCAt ra a rb b ++ fold .x7 ++ fold3 ++ neg
  | .mul32 => prodCAt ra a rb b ++ fold .x7 ++ fold3 ++ half3 ++ csub
  | .mulw => prodCAt ra a rb b ++ moreW ++ fold .x20 ++ fold3 ++ csub
  | .wmul => prodCAt ra a rb b
  | .sqr => sqrCAt ra a ++ fold .x7 ++ fold3 ++ csub
  | .sqr2 => sqrCAt ra a ++ fold .x7 ++ more2At rb b ++ fold3 ++ csub
  | .wsqr => sqrCAt ra a
  | .add => sumCAt ra a rb b ++ csub
  | .sub => subCAt ra a rb b
  | .sum2 => sumCAt ra a rb b ++ shl 1 (tl ++ [.x6]) (tl ++ [.x6]) ++ red1
  | .sum4 => sumCAt ra a rb b ++ shl 2 (tl ++ [.x6]) (tl ++ [.x6]) ++ red1
  | .sub2 => subCAt ra a rb b ++ shl 1 (tl ++ [.x6]) tl ++ red1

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
  | .mul32 => "vg_p384_plain_mul_3_2"
  | .mulw => "vg_p384_plain_mul_add"
  | .wmul => "vg_p384_plain_mul_wide"
  | .sqr => "vg_p384_plain_sqr"
  | .sqr2 => "vg_p384_plain_sqr_add"
  | .wsqr => "vg_p384_plain_sqr_wide"
  | .add => "vg_p384_plain_add"
  | .sub => "vg_p384_plain_sub"
  | .sum2 => "vg_p384_plain_sum_2"
  | .sum4 => "vg_p384_plain_sum_4"
  | .sub2 => "vg_p384_plain_sub_2"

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
