module

public import VerifiedGarbage.Impl.Fe48.X86_64.P521Duo

/-!
# P-521 on x86-64 with AVX512_IFMA: the comb's columns, two products at a time

The chain `R ← 2 R + T_c` over the 87 columns of the six-base comb (`P521C6.lean`), on 512-bit vectors of two field
elements (`Duo.lean`, and the elements' limbs as in `P521Duo.lean`). The entries `T_c` are looked up in the table for
eight columns at once (`lookCode`), into *planes*: 11 rows, one for each limb, whose quadword `i` is that limb of the
`i`th column's entry. The steps then take an entry's coordinate from two columns' quadwords of the rows, and the rows'
address moves a quadword a step.

The state before the step of column `c` is `(U, X)` in `zmm0`–`zmm2`, `(e, z)` in `zmm3`–`zmm5`, `(j, K)` in
`zmm6`–`zmm8` and `(-, u)` in `zmm9`–`zmm11`: `R` in the slope plane is `(X, W, e, z)` with `W = K u + n' e`, `n'` the
`n` of the last entry added, and `U = x_c z`; `j` is not used. The instructions' order and registers are a generator's.

Nothing here is trusted or proved.
-/

@[expose] public section

namespace VG.Impl.Fe48.X86_64.P521Duo

open VG VG.X86_64
open VG.Impl.Rsa.X86_64.CrtIfma (at_ vreg)
open VG.Impl.Fe48.X86_64.Duo

/-! ## The columns -/

/-- Where the planes of the entries' `x` are in the working space. -/
def XB : Nat := 10496

/-- Where the planes of the entries' `n` are. -/
def NB : Nat := 6592

/-- Where the steps' own rows are. -/
def SB : Nat := 11648

/-- Where the state's rows are, before the steps and after them. -/
def IB : Nat := 4736

/-- The steps' rows: 14 of their own, and the planes from `r11`. -/
def layC : Lay :=
  ⟨fun r => if r < 14 then at_ .rdi (SB + 64 * r : Nat) else if r < 25 then at_ .r11 (64 * (r - 14) : Nat)
    else
    { base := .r11, disp := ((64 * (r - 25) : Nat) : Int) - (XB - NB : Nat) }, fun c => at_ .r10 (CB + 64 * c)⟩

def layI : Lay := ⟨fun r => at_ .rdi (IB + 64 * r), fun c => at_ .r10 (CB + 64 * c)⟩

/-- The state from the rows: `2 P` in the even quadwords of rows 0 to 2 (`x`) and 3 to 5 (`y`), and the first
column's `x` in the odd ones of rows 6 to 8. -/
def cIn : List DI :=
  [.ld 12 7, .ld 13 6, .ld 14 1, .ld 15 2, .ld 16 4, .ld 17 8, .ld 18 5, .ld 19 0, .ld 20 3, .ldc 4 33, .ldc 3 33,
   .ldc 7 33, .ldc 5 34, .ldc 6 33, .perm 21 12 177, .perm 22 15 160, .perm 23 17 177, .perm 24 19 160,
   .addc 25 21 31, .perm 26 14 160, .perm 27 13 177, .ldc 8 40, .addc 28 23 32, .perm 10 16 160, .blend true 2 28 22,
   .perm 9 20 160, .blend true 1 25 26, .addc 29 27 30, .perm 11 18 160, .blend true 0 29 24]

/-- One column's step. -/
def cBody : List DI :=
  List.flatten [
  [.st 0 2, .perm 12 4 160, .st 1 11, .perm 13 3 160, .perm 14 5 160, .st 2 0, .st 3 1, .st 4 7, .align 15 12 13 2,
   .st 5 8, .align 16 14 12 2, .st 6 6, .align 17 14 12 4, .st 7 10, .align 18 12 13 4, .align 19 12 13 6, .st 8 9,
   .st 9 4, .st 10 3, .add 20 13 13, .align 21 14 12 6, .st 11 5, .bc2 22 25 0, .bc2 23 33 0, .align 24 20 21 2,
   .bc2 25 30 0, .align 26 20 21 4, .align 27 20 21 6, .zero 28, .madd true 28 12 22, .ldc 29 24,
   .madd false 29 13 22, .ldc 30 26, .madd false 30 24 22, .zero 31, .madd true 31 13 22, .zero 14,
   .madd true 14 21 22, .ldc 20 25, .madd false 20 12 22, .bc2 22 27 0, .madd true 28 16 23, .madd false 29 15 23,
   .madd true 31 15 23, .madd false 30 26 23, .madd true 14 24 23, .madd false 20 16 23, .bc2 23 35 0, .add 13 13 13,
   .madd true 28 17 25, .madd false 29 18 25, .madd false 30 27 25, .madd true 31 18 25, .madd false 20 17 25,
   .madd true 14 26 25, .bc2 25 32 0, .add 15 15 15, .madd true 28 21 22, .madd false 29 19 22, .madd true 31 19 22,
   .madd false 30 13 22, .madd true 14 27 22, .madd false 20 21 22, .bc2 22 29 0],
  [.add 18 18 18, .madd true 28 24 23, .madd false 29 12 23, .madd true 31 12 23, .madd false 30 15 23,
   .madd true 14 13 23, .madd false 20 24 23, .bc2 23 26 0, .add 19 19 19, .madd false 29 16 25, .madd true 28 26 25,
   .madd false 30 18 25, .madd true 31 16 25, .madd false 20 26 25, .madd true 14 15 25, .bc2 25 34 0, .add 12 12 12,
   .madd true 28 27 22, .madd false 29 17 22, .madd true 31 17 22, .madd false 30 19 22, .madd true 14 18 22,
   .madd false 20 27 22, .bc2 22 31 0, .add 16 16 16, .madd false 29 21 23, .madd true 28 13 23, .madd false 30 12 23,
   .madd true 31 21 23, .madd true 14 19 23, .madd false 20 13 23, .bc2 13 28 0, .add 23 17 17, .madd false 29 24 25,
   .madd true 28 15 25, .madd true 31 24 25, .madd false 30 16 25, .madd false 20 15 25, .madd true 14 12 25,
   .add 17 21 21, .madd true 28 18 22, .madd false 29 26 22, .madd true 31 26 22, .madd false 30 23 22,
   .madd false 20 18 22, .madd true 14 16 22, .madd true 28 19 13, .madd false 29 27 13, .madd true 31 27 13,
   .madd false 30 17 13, .madd true 14 23 13, .madd false 20 19 13, .shl 24 28 5, .shl 15 31 5, .add 25 30 24,
   .add 12 20 15, .shl 21 14 4, .ldc 26 6, .ldc 18 28, .andor 26 12 18, .ldc 16 3, .shrv 22 12 16, .add 27 29 21,
   .ld 17 0],
  [.ld 23 3, .ldc 19 8, .ldc 13 29, .andor 19 25 13, .ld 28 2, .add 31 19 22, .shr 24 27 47, .add 30 26 24, .st 12 31,
   .ldc 20 4, .ldc 15 27, .andor 20 27 15, .st 13 30, .shr 14 25 48, .ld 18 6, .align 16 14 22 6, .ld 12 5, .ld 29 4,
   .perm 21 17 177, .perm 13 23 177, .perm 19 28 177, .add 24 20 16, .ld 26 7, .ld 31 8, .st 4 24, .ld 27 1,
   .subM false 12 17 21, .subM false 29 23 13, .subM false 18 28 19, .align 15 12 29 6, .add 30 18 18,
   .align 25 29 18 2, .subM false 26 23 13, .align 14 12 29 2, .subM false 27 17 21, .st 1 26, .align 22 30 15 2,
   .add 16 26 26, .align 20 30 15 4, .align 24 12 29 4, .subM false 31 28 19, .st 5 27, .st 6 16, .align 23 29 18 4,
   .add 13 31 31, .align 17 30 15 6, .st 7 13, .align 21 29 18 6, .st 8 31, .bc2 26 5 2, .bc2 19 5 1, .bc2 28 5 0,
   .zero 27, .madd true 27 18 26, .zero 16, .madd true 16 29 26, .ldc 30 36, .madd false 30 29 26, .ldc 13 37,
   .madd false 13 22 26, .zero 31, .madd true 31 15 26, .ldc 2 35, .madd false 2 18 26],
  [.bc2 26 1 3, .madd true 16 14 19, .madd true 27 25 19, .madd false 30 14 19, .madd false 13 20 19,
   .madd false 2 25 19, .madd true 31 22 19, .bc2 19 6 3, .bc2 11 6 2, .bc2 0 1 2, .madd true 16 24 28,
   .madd true 27 23 28, .madd false 13 17 28, .madd false 30 24 28, .madd false 2 23 28, .madd true 31 20 28,
   .bc2 28 6 1, .madd true 16 15 26, .madd true 27 21 26, .madd false 13 18 19, .madd false 30 15 26,
   .madd false 2 21 26, .madd true 31 17 26, .bc2 19 1 1, .bc2 26 6 0, .madd true 16 22 0, .madd true 27 29 0,
   .madd false 13 25 11, .madd false 30 22 0, .madd true 31 18 11, .bc2 1 1 0, .madd false 2 29 0, .bc2 7 7 3,
   .madd false 13 23 28, .madd true 16 20 19, .madd true 27 14 19, .madd false 30 20 19, .madd false 2 14 19,
   .madd true 31 25 28, .bc2 19 8 3, .bc2 28 7 2, .madd true 16 17 1, .madd false 13 21 26, .madd true 27 24 1,
   .madd false 30 17 1, .madd true 31 23 26, .bc2 26 8 2, .madd false 2 24 1, .bc2 8 7 1, .madd true 16 18 7,
   .madd false 13 29 7, .madd false 30 18 7, .madd true 27 15 19, .madd true 31 21 7, .bc2 6 8 1, .madd false 2 15 19,
   .bc2 19 7 0, .madd true 16 25 28, .madd false 13 14 28, .madd false 30 25 28, .madd true 27 22 26,
   .madd true 31 29 28, .bc2 25 8 0, .madd false 2 22 26],
  [.madd true 16 23 8, .madd false 13 24 8, .madd true 27 20 6, .madd false 30 23 8, .madd false 2 20 6,
   .madd true 31 14 8, .ld 28 4, .st 1 12, .st 4 29, .madd true 16 21 19, .madd false 13 15 19, .st 5 18,
   .madd true 27 17 25, .madd false 30 21 19, .madd true 31 24 19, .ld 22 12, .ld 26 13, .madd false 2 17 25,
   .shl 23 16 5, .shl 20 27 5, .add 14 13 23, .add 12 30 20, .shl 29 31 4, .subM true 12 12 26, .subM true 14 14 22,
   .ldc 15 3, .shrv 18 12 15, .shr 21 14 48, .add 19 2 29, .andc 24 14 8, .add 17 24 18, .subM true 19 19 28,
   .perm 25 22 177, .ldc 16 38, .shlv 27 17 16, .perm 13 26 177, .andc 23 12 6, .andc 20 19 4, .perm 30 28 177,
   .align 31 21 18 6, .shr 15 19 47, .st 6 27, .subM true 27 25 17, .add 29 23 15, .ldc 14 38, .shlv 24 29 14,
   .add 22 20 31, .ld 16 0, .ld 26 3, .mov 12 24, .subM true 12 13 29, .st 0 24, .ldc 28 38, .shlv 21 22 28, .ld 18 2,
   .mov 19 21, .subM true 19 30 22, .align 25 27 12 2, .st 2 21, .align 17 27 12 6, .add 23 19 19, .align 15 12 19 2,
   .perm 14 16 177, .align 20 23 17 2],
  [.perm 31 26 177, .add 13 14 14, .align 29 27 12 4, .mov 24 27, .addM false 24 16 13, .align 28 12 19 4,
   .add 30 31 31, .align 22 12 19 6, .mov 21 12, .addM false 21 26 30, .perm 14 18 177, .align 13 23 17 4,
   .align 16 23 17 6, .add 31 14 14, .add 30 21 21, .st 3 21, .mov 26 19, .addM false 26 18 31, .st 7 24, .st 8 30,
   .add 23 26 26, .st 12 26, .st 13 23, .bc2 14 7 2, .bc2 21 7 1, .bc2 18 7 0, .zero 31, .madd true 31 19 14,
   .ldc 24 1, .madd false 24 12 14, .zero 30, .madd true 30 12 14, .ldc 26 2, .madd false 26 20 14, .ldc 23 0,
   .madd false 23 19 14, .zero 10, .madd true 10 17 14, .bc2 14 3 3, .madd true 31 15 21, .madd false 24 25 21,
   .madd true 30 25 21, .madd false 26 13 21, .madd true 10 20 21, .madd false 23 15 21, .bc2 21 8 3, .bc2 9 8 2,
   .bc2 4 3 2, .madd false 24 29 18, .madd true 31 28 18, .madd true 30 29 18, .madd false 26 16 18,
   .madd true 10 13 18, .madd false 23 28 18, .bc2 18 8 1, .madd false 24 17 14, .madd true 31 22 14,
   .madd false 26 19 21, .madd true 30 17 14, .madd false 23 22 14, .madd true 10 16 14, .bc2 21 3 1, .bc2 14 8 0,
   .madd true 31 12 4],
  [.madd false 24 20 4, .madd true 30 20 4, .madd false 26 15 9, .madd true 10 19 9, .bc2 3 3 0, .madd false 23 12 4,
   .bc2 5 13 3, .madd true 30 13 21, .madd true 31 25 21, .madd false 24 13 21, .madd false 26 28 18,
   .madd true 10 15 18, .bc2 18 12 3, .madd false 23 25 21, .bc2 21 13 2, .madd true 31 29 3, .madd true 30 16 3,
   .madd false 26 22 14, .madd false 24 16 3, .madd true 10 28 14, .bc2 14 12 2, .madd false 23 29 3, .bc2 11 13 1,
   .madd true 30 19 5, .madd true 31 17 18, .madd false 24 19 5, .madd false 26 12 5, .madd false 23 17 18,
   .madd true 10 22 5, .bc2 18 12 1, .bc2 0 13 0, .madd true 30 15 21, .madd true 31 20 14, .madd false 24 15 21,
   .madd false 26 25 21, .madd false 23 20 14, .madd true 10 12 21, .bc2 15 12 0, .madd true 30 28 11,
   .madd false 24 28 11, .madd true 31 13 18, .madd false 26 29 11, .madd true 10 25 11, .madd false 23 13 18,
   .madd true 30 22 0, .madd false 24 22 0, .madd true 31 16 15, .madd false 26 17 0, .madd false 23 16 15,
   .madd true 10 29 0, .ld 20 2, .shl 14 30 5, .shl 21 31 5, .add 28 26 14, .ldc 25 8, .ldc 13 9, .andor 25 28 13,
   .shl 18 10 4, .ld 22 0, .add 17 24 21, .shr 16 28 48, .ldc 15 3, .shrv 29 17 15, .add 30 23 18],
  [.ld 31 1, .ld 26 6, .ld 14 4, .add 13 25 29, .shr 24 30 47, .ld 21 5, .align 28 16 29 6, .ldc 15 6, .ldc 23 7,
   .andor 15 17 23, .add 18 15 24, .align 25 22 20 2, .ldc 16 4, .ldc 29 5, .andor 16 30 29, .align 23 22 20 4,
   .align 17 26 22 6, .add 15 16 28, .st 0 31, .add 24 20 20, .st 1 14, .add 29 14 14, .align 30 26 22 2, .st 2 29,
   .add 16 21 21, .align 28 24 17 2, .st 3 21, .align 31 24 17 4, .st 4 16, .bc1 14 0 4, .align 29 24 17 6,
   .align 21 26 22 4, .align 16 22 20 6, .bc1 24 0 2, .bc1 1 0 0, .zero 7, .madd false 7 28 14, .zero 6,
   .madd true 6 20 14, .zero 8, .madd true 8 22 14, .zero 2, .madd false 2 22 14, .zero 9, .madd true 9 17 14,
   .zero 4, .madd false 4 20 14, .bc1 14 1 6, .madd true 6 25 24, .madd false 7 31 24, .madd true 8 30 24,
   .madd false 2 30 24, .madd false 4 25 24, .madd true 9 28 24, .bc1 24 2 6, .bc1 3 2 4, .bc1 5 1 4,
   .madd true 6 23 1, .madd false 7 29 1, .madd true 8 21 1, .madd false 2 21 1, .madd false 4 23 1,
   .madd true 9 31 1, .bc1 11 2 2],
  [.madd true 6 16 14, .madd false 7 20 24, .madd true 8 17 14, .madd false 2 17 14, .madd true 9 29 14, .bc1 24 1 2,
   .madd false 4 16 14, .bc1 14 2 0, .madd true 6 22 5, .madd true 8 28 5, .madd false 7 25 3, .madd true 9 20 3,
   .madd false 2 28 5, .bc1 0 1 0, .madd false 4 22 5, .bc1 10 4 6, .madd true 8 31 24, .madd false 7 23 11,
   .madd true 9 25 11, .madd true 6 30 24, .bc1 1 3 6, .madd false 4 30 24, .madd false 2 31 24, .bc1 24 4 4,
   .madd true 8 29 0, .madd false 7 16 14, .madd true 9 23 14, .madd true 6 21 0, .bc1 14 3 4, .madd false 2 29 0,
   .madd false 4 21 0, .bc1 3 4 2, .madd true 8 20 10, .madd false 7 22 10, .madd true 6 17 1, .madd true 9 16 10,
   .bc1 5 3 2, .madd false 4 17 1, .madd false 2 20 10, .bc1 11 4 0, .madd true 8 25 24, .madd false 7 30 24,
   .madd true 6 28 14, .madd true 9 22 24, .bc1 0 3 0, .madd false 2 25 24, .madd false 4 28 14, .madd true 8 23 3,
   .madd false 7 21 3, .madd true 6 31 5, .madd true 9 30 3, .madd false 2 23 3, .madd false 4 31 5,
   .madd true 8 16 11, .madd false 7 17 11, .madd true 6 29 0, .madd true 9 21 11, .madd false 4 29 0,
   .madd false 2 16 11, .shl 25 8 5, .shl 24 6 5, .shl 14 9 4, .add 28 2 24, .add 30 4 14],
  [.perm 23 13 177, .ldc 31 3, .shrv 17 28 31, .perm 21 18 177, .andc 29 28 6, .perm 16 15 177, .add 24 7 25,
   .shr 14 24 48, .andc 31 24 8, .align 28 14 17 6, .add 25 31 17, .subM false 19 16 15, .shr 24 30 47, .ld 14 9,
   .ld 31 10, .st 0 25, .subM false 27 23 13, .subM false 12 21 18, .add 17 29 24, .andc 16 30 4, .ld 15 11,
   .add 25 16 28, .st 1 17, .st 2 25, .add 13 12 12, .add 23 19 19, .ldc 21 39, .perm2 21 19 31, .st 3 27, .ldc 18 39,
   .perm2 18 12 14, .st 4 12, .ldc 29 39, .perm2 29 27 15, .st 5 13, .add 24 21 21, .st 6 19, .align 30 18 21 2,
   .st 7 23, .align 28 29 18 6, .bc1 16 3 4, .align 17 29 18 2, .align 25 29 18 4, .align 31 24 28 2,
   .align 14 24 28 4, .align 15 24 28 6, .align 13 18 21 4, .zero 23, .madd true 23 21 16, .zero 29,
   .madd false 29 21 16, .zero 24, .madd true 24 28 16, .align 1 18 21 6, .bc1 10 3 2, .bc1 3 3 0, .zero 5,
   .madd true 5 18 16, .zero 0, .madd false 0 18 16, .bc1 11 4 6, .zero 8, .madd false 8 31 16, .madd true 23 30 10],
  [.madd false 0 17 10, .madd false 8 14 10, .madd true 5 17 10, .madd false 29 30 10, .madd true 24 31 10,
   .bc1 16 5 6, .bc1 6 4 4, .bc1 9 5 4, .madd true 23 13 3, .madd false 0 25 3, .madd true 5 25 3, .madd false 8 15 3,
   .madd true 24 14 3, .madd false 29 13 3, .bc1 2 5 2, .madd true 23 1 11, .madd false 0 28 11, .madd false 8 21 16,
   .madd true 5 28 11, .madd false 29 1 11, .madd true 24 15 11, .bc1 16 4 2, .bc1 4 5 0, .madd false 0 31 6,
   .madd true 23 18 6, .madd false 8 30 9, .madd true 5 31 6, .madd true 24 21 9, .madd false 29 18 6, .bc1 7 4 0,
   .bc1 10 7 6, .madd true 5 14 16, .madd true 23 17 16, .madd false 8 13 2, .madd true 24 30 2, .bc1 3 6 6,
   .madd false 0 14 16, .madd false 29 17 16, .bc1 16 7 4, .madd true 5 15 7, .madd true 23 25 7, .madd false 8 1 4,
   .madd true 24 13 4, .bc1 11 6 4, .madd false 0 15 7, .madd false 29 25 7, .bc1 9 7 2, .madd true 23 28 3,
   .madd true 5 21 10, .madd false 8 18 10, .madd true 24 1 10, .bc1 6 6 2, .madd false 0 21 10, .madd false 29 28 3,
   .bc1 21 7 0, .madd true 23 31 11, .madd true 5 30 16, .madd true 24 18 16, .bc1 18 6 0, .madd false 8 17 16,
   .madd false 0 30 16, .madd false 29 31 11, .madd true 5 13 9, .madd true 23 14 6],
  [.madd false 8 25 9, .madd true 24 17 9, .madd false 0 13 9, .madd false 29 14 6, .madd true 5 1 21,
   .madd true 23 15 18, .madd true 24 25 21, .madd false 8 28 21, .madd false 0 1 21, .madd false 29 15 18, .ld 16 2,
   .shl 30 23 5, .shl 31 5 5, .add 17 8 31, .shl 13 24 4, .ld 14 1, .andc 25 17 8, .add 28 0 30, .ldc 21 3,
   .shrv 15 28 21, .shr 18 17 48, .add 23 25 15, .align 31 18 15 6, .add 24 29 13, .ld 30 0, .andc 21 28 6,
   .ldc 17 23, .perm2 17 12 14, .shr 25 24 47, .ldc 15 39, .perm2 15 27 26, .add 18 21 25, .ldc 13 39,
   .perm2 13 12 22, .andc 29 24 4, .add 28 29 31, .ldc 25 23, .perm2 25 19 16, .ldc 21 23, .perm2 21 27 30, .st 0 13,
   .add 12 13 13, .ldc 24 39, .perm2 24 19 20, .st 1 15, .add 29 25 25, .align 31 17 25 2, .align 27 21 17 6,
   .st 2 12, .align 13 21 17 2, .add 19 24 24, .st 3 24, .align 15 17 25 4, .st 4 19, .align 12 29 27 2, .bc2 24 1 2,
   .align 19 29 27 4, .align 21 21 17 4, .align 29 29 27 6, .align 2 17 25 6, .bc2 4 1 1, .bc2 7 1 0, .zero 10,
   .madd true 10 25 24],
  [.zero 3, .madd true 3 27 24, .zero 11, .madd true 11 17 24, .zero 9, .madd false 9 12 24, .zero 6,
   .madd false 6 17 24, .zero 1, .madd false 1 25 24, .bc2 24 0 3, .madd true 10 31 4, .madd true 3 12 4,
   .madd false 9 19 4, .madd true 11 13 4, .madd false 6 13 4, .madd false 1 31 4, .bc2 5 2 3, .bc2 8 2 2, .bc2 0 0 2,
   .madd true 10 15 7, .madd true 3 19 7, .madd true 11 21 7, .madd false 9 29 7, .madd false 1 15 7,
   .madd false 6 21 7, .bc2 4 2 1, .madd true 3 29 24, .madd true 10 2 24, .bc2 7 0 1, .madd false 9 25 5,
   .madd true 11 27 24, .madd false 1 2 24, .madd false 6 27 24, .bc2 24 2 0, .madd true 3 25 8, .madd true 10 17 0,
   .bc2 5 0 0, .madd false 9 31 8, .madd true 11 12 0, .madd false 6 12 0, .madd false 1 17 0, .bc2 8 4 3,
   .madd true 10 13 7, .madd true 3 31 4, .bc2 0 3 3, .madd false 9 15 4, .madd true 11 19 7, .madd false 6 19 7,
   .madd false 1 13 7, .bc2 4 4 2, .madd true 10 21 5, .madd true 3 15 24, .bc2 7 3 2, .madd false 9 2 24,
   .madd true 11 29 5, .madd false 6 29 5, .madd false 1 21 5, .bc2 24 4 1, .madd true 10 27 0, .madd true 3 2 8,
   .bc2 5 3 1, .madd true 11 25 8, .madd false 9 17 8],
  [.madd false 6 25 8, .madd false 1 27 0, .bc2 25 4 0, .madd true 3 17 4, .madd true 10 12 7, .bc2 17 3 0,
   .madd false 9 13 4, .madd true 11 31 4, .madd false 6 31 4, .madd false 1 12 7, .madd true 10 19 5,
   .madd true 3 13 24, .madd true 11 15 24, .madd false 9 21 24, .madd false 6 15 24, .madd false 1 19 5,
   .madd true 10 29 17, .madd true 3 21 25, .madd false 9 27 25, .madd true 11 2 25, .madd false 6 2 25,
   .madd false 1 29 17, .ld 31 10, .shl 12 10 5, .shl 13 3 4, .ld 24 9, .shl 15 11 5, .add 19 9 15, .add 21 1 13,
   .ld 27 11, .ldc 25 23, .perm2 25 28 31, .shr 17 21 47, .add 29 6 12, .shr 15 19 48, .ldc 13 23, .perm2 13 18 24,
   .ldc 31 3, .shrv 12 29 31, .andc 24 19 8, .andc 31 21 4, .ldc 19 23, .perm2 19 23 27, .add 21 24 12,
   .align 27 13 25 2, .andc 24 29 6, .align 29 13 25 4, .add 24 24 17, .align 17 19 13 2, .align 8 19 13 4,
   .align 15 15 12 6, .align 12 19 13 6, .align 19 13 25 6, .add 31 31 15, .st 0 23, .add 15 25 25, .align 0 15 12 2,
   .st 1 18, .add 4 18 18, .st 2 4, .align 7 15 12 4, .add 5 28 28, .align 15 15 12 6, .st 3 28],
  [.st 4 5, .bc1 2 0 4, .bc1 10 0 2, .bc1 3 0 0, .zero 11, .madd true 11 13 2, .zero 9, .madd false 9 0 2, .zero 1,
   .madd false 1 25 2, .zero 6, .madd true 6 25 2, .zero 4, .madd true 4 12 2, .zero 5, .madd false 5 13 2,
   .bc1 2 1 6, .madd true 11 17 10, .madd false 9 7 10, .madd true 6 27 10, .madd false 1 27 10, .madd true 4 0 10,
   .madd false 5 17 10, .bc1 10 2 6, .madd true 11 8 3, .madd false 9 15 3, .madd true 6 29 3, .madd false 1 29 3,
   .madd false 5 8 3, .madd true 4 7 3, .bc1 3 1 4, .madd true 11 12 2, .madd false 9 25 10, .madd true 6 19 2,
   .bc1 10 2 4, .madd false 5 12 2, .madd true 4 15 2, .madd false 1 19 2, .bc1 2 1 2, .madd true 11 0 3,
   .madd true 6 13 3, .madd false 5 0 3, .madd false 1 13 3, .bc1 3 2 2, .madd true 4 25 10, .madd false 9 27 10,
   .bc1 10 1 0, .madd true 11 7 2, .madd true 6 17 2, .madd false 5 7 2, .madd false 1 17 2, .bc1 2 2 0,
   .madd false 9 29 3, .madd true 4 27 3, .bc1 3 3 6, .madd true 11 15 10, .madd false 5 15 10, .madd true 6 8 10,
   .madd false 1 8 10, .bc1 10 4 6, .madd true 4 29 2, .madd false 9 19 2, .bc1 2 4 4, .madd true 6 12 3],
  [.madd false 1 12 3, .bc1 3 3 4, .madd true 11 25 10, .madd false 5 25 10, .bc1 25 4 2, .madd false 9 13 10,
   .madd true 4 19 10, .bc1 10 3 2, .madd false 5 27 2, .madd true 11 27 2, .bc1 27 4 0, .madd true 4 13 2,
   .madd false 9 17 2, .bc1 13 3 0, .madd false 1 0 3, .madd true 6 0 3, .madd true 11 29 25, .madd false 5 29 25,
   .madd true 4 17 25, .madd false 9 8 25, .madd true 6 7 10, .madd false 1 7 10, .madd true 11 19 27,
   .madd false 5 19 27, .madd false 9 12 27, .madd true 4 8 27, .madd true 6 15 13, .madd false 1 15 13,
   .perm 29 31 177, .shl 17 11 5, .add 25 9 17, .shl 19 4 4, .perm 12 24 177, .andc 27 25 8, .shl 15 6 5,
   .add 13 1 19, .perm 17 21 177, .shr 19 13 47, .add 15 5 15, .add 7 24 12, .ldc 24 3, .shrv 24 15 24, .shr 25 25 48,
   .add 8 21 17, .add 5 27 24, .align 21 25 24 6, .addM true 7 7 12, .andc 27 15 6, .andc 24 13 4, .ldc 25 23,
   .perm2 25 26 30, .add 4 27 19, .add 3 24 21, .addM true 8 8 17, .align 12 8 7 6, .add 6 31 29, .addM true 6 6 29,
   .ldc 15 23, .perm2 15 22 14, .add 13 6 6, .align 26 7 6 2, .align 30 13 12 2, .align 27 8 7 2, .st 0 15],
  [.add 19 15 15, .align 24 13 12 4, .align 21 7 6 4, .align 17 13 12 6, .align 31 8 7 4, .align 29 7 6 6, .ldc 14 23,
   .perm2 14 20 16, .st 1 25, .st 2 19, .add 22 14 14, .st 3 14, .st 4 22, .bc2 15 1 2, .bc2 13 1 1, .bc2 20 1 0,
   .zero 16, .madd true 16 7 15, .zero 25, .madd true 25 6 15, .zero 19, .madd false 19 7 15, .zero 14,
   .madd false 14 6 15, .zero 22, .madd true 22 12 15, .zero 2, .madd false 2 30 15, .bc2 15 0 3, .madd true 16 27 13,
   .madd true 25 26 13, .madd false 19 27 13, .madd false 14 26 13, .madd true 22 30 13, .madd false 2 24 13,
   .bc2 13 2 3, .bc2 0 0 2, .bc2 10 2 2, .madd true 25 21 20, .madd true 16 31 20, .madd false 14 21 20,
   .madd false 19 31 20, .madd false 2 17 20, .madd true 22 24 20, .bc2 20 2 1, .madd true 16 12 15,
   .madd true 25 29 15, .madd false 19 12 15, .madd false 14 29 15, .madd true 22 17 15, .madd false 2 6 13,
   .bc2 15 0 1, .bc2 13 2 0, .madd true 25 7 0, .madd true 16 30 0, .madd false 19 30 0, .madd false 14 7 0,
   .madd true 22 6 10, .madd false 2 26 10, .bc2 11 4 3, .bc2 9 0 0, .madd true 16 24 15, .madd true 25 27 15,
   .madd true 22 26 20],
  [.madd false 2 21 20, .bc2 20 3 3, .madd false 14 27 15, .madd false 19 24 15, .bc2 15 4 2, .madd true 25 31 9,
   .madd true 16 17 9, .madd true 22 21 13, .madd false 2 29 13, .bc2 13 3 2, .madd false 19 17 9,
   .madd false 14 31 9, .bc2 1 4 1, .madd true 16 6 11, .madd true 25 12 20, .madd false 2 7 11, .madd true 22 29 11,
   .bc2 0 3 1, .madd false 19 6 11, .madd false 14 12 20, .bc2 20 4 0, .madd true 16 26 15, .madd true 25 30 13,
   .madd false 2 27 15, .madd true 22 7 15, .bc2 10 3 0, .madd false 19 26 15, .madd false 14 30 13,
   .madd true 16 21 1, .madd true 25 24 0, .madd true 22 27 1, .madd false 2 31 1, .madd false 19 21 1,
   .madd false 14 24 0, .madd true 16 29 20, .madd true 25 17 10, .madd true 22 31 20, .madd false 2 12 20,
   .madd false 14 17 10, .madd false 19 29 20, .perm 15 3 245, .shl 26 16 5, .shl 13 25 5, .add 30 2 26, .shl 27 22 4,
   .perm 21 4 245, .add 24 19 13, .add 31 14 27, .perm 12 5 245, .shr 17 31 47, .andc 20 30 8, .align 29 21 15 2,
   .shr 16 30 48, .align 25 12 21 2, .ldc 26 3, .shrv 22 24 26, .align 13 12 21 6, .add 19 15 15, .align 27 12 21 4,
   .andc 14 24 6, .align 30 21 15 4, .add 26 14 17, .align 12 21 15 6, .add 24 20 22],
  [.align 17 16 22 6, .andc 14 31 4, .align 20 19 13 2, .align 22 19 13 4, .add 16 14 17, .bc2 31 14 0, .bc2 14 22 0,
   .align 17 19 13 6, .bc2 19 19 0, .zero 9, .madd true 9 15 31, .ldc 11 26, .madd false 11 20 31, .zero 1,
   .madd true 1 13 31, .zero 0, .madd true 0 21 31, .ldc 10 25, .madd false 10 21 31, .ldc 2 24, .madd false 2 15 31,
   .bc2 31 16 0, .madd true 9 29 14, .madd false 11 22 14, .madd true 0 25 14, .madd true 1 20 14,
   .madd false 10 25 14, .madd false 2 29 14, .bc2 14 24 0, .add 15 15 15, .madd false 11 17 19, .madd true 9 30 19,
   .madd true 0 27 19, .madd true 1 22 19, .madd false 10 27 19, .madd false 2 30 19, .bc2 19 21 0, .add 29 29 29,
   .madd true 9 12 31, .madd false 11 15 31, .madd true 0 13 31, .madd true 1 17 31, .madd false 10 13 31,
   .madd false 2 12 31, .bc2 31 18 0, .add 30 30 30, .madd true 9 21 14, .madd false 11 29 14, .madd true 1 15 14,
   .madd true 0 20 14, .madd false 10 20 14, .madd false 2 21 14, .bc2 14 15 0, .add 12 12 12, .madd true 9 25 19,
   .madd false 11 30 19, .madd true 0 22 19, .madd true 1 29 19, .madd false 2 25 19, .madd false 10 22 19,
   .bc2 19 23 0, .add 21 21 21, .madd false 11 12 31, .madd true 9 27 31],
  [.madd true 0 17 31, .madd true 1 30 31, .madd false 10 17 31, .madd false 2 27 31, .bc2 31 20 0, .add 25 25 25,
   .madd false 11 21 14, .madd true 9 13 14, .madd true 0 15 14, .madd true 1 12 14, .madd false 10 15 14,
   .madd false 2 13 14, .bc2 15 17 0, .add 14 27 27, .madd true 9 20 19, .madd false 11 25 19, .madd true 1 21 19,
   .madd true 0 29 19, .madd false 10 29 19, .madd false 2 20 19, .add 27 13 13, .madd true 9 22 31,
   .madd false 11 14 31, .madd true 1 25 31, .madd true 0 30 31, .madd false 10 30 31, .madd false 2 22 31,
   .madd true 9 17 15, .madd false 11 27 15, .madd true 0 12 15, .madd true 1 14 15, .madd false 10 12 15,
   .madd false 2 17 15, .shl 21 9 5, .shl 29 0 5, .shl 20 1 4, .add 19 10 21, .add 13 11 29, .addM true 19 19 26,
   .addM true 13 13 24, .ldc 25 3, .shrv 30 19 25, .shr 31 13 48, .ldc 22 8, .ldc 27 29, .andor 22 13 27,
   .align 14 31 30 6, .add 12 2 20, .add 15 18 26, .add 17 28 16, .add 21 23 24, .perm 9 17 160, .ldc 29 6,
   .ldc 25 28, .andor 29 19 25, .addM true 12 12 16, .perm 10 15 160, .perm 11 21 160, .add 2 22 30, .ldc 13 4,
   .ldc 27 27, .andor 13 12 27, .shr 31 12 47, .add 1 29 31],
  [.add 0 13 14]]

/-- The state to the rows. -/
def cOut : List DI := (List.range 12).map fun r => .st r r

/-- The slot rows of `2 P` (lane 0 of the slots at `x` and `y`) and of the first column's entry, to the state's rows. -/
def gatherC (x y : Nat) : List (Nat × Nat) := (List.range 11).flatMap fun i =>
  [(IB + 16 * i, x + 32 * slotRow i), (IB + 192 + 16 * i, y + 32 * slotRow i), (IB + 384 + 16 * i, XB + 16 + 64 * slotRow i)]

/-- The state's rows to the slots at `a`, `(U, X, e, z)`, and at `b`, `(j, K, -, u)`; and `n` of columns 0 and 1 to lanes 0
and 1 of the slot at `d`. -/
def scatterC (a b d : Nat) : List (Nat × Nat) := (List.range 11).flatMap fun i =>
  [(a + 32 * slotRow i, IB + 16 * i), (a + 32 * slotRow i + 16, IB + 192 + 16 * i),
   (b + 32 * slotRow i, IB + 384 + 16 * i), (b + 32 * slotRow i + 16, IB + 576 + 16 * i),
   (d + 32 * slotRow i, NB + 64 * slotRow i)]

/-- The steps of `r8` columns, from the planes at `r11`. -/
def colsCode : Prog isa :=
  .loop (.seq (.block (code layC cBody)) (.block [.alu .sub .r11 (.imm 8), .alu .sub .r8 (.imm 1)])) .ne

/-! ## The lookup -/

/-- The digits of columns `rbx - 1` to `rbx + 6` in `zmm30` and of columns `rbx` to `rbx + 7` in `zmm31` (bytes from `mk`),
one to a quadword, with their index's top bit in every bit of `zmm28` and `zmm29`, and the latter's sign in `zmm27`. -/
def lookPre (mk : Nat) : List Instr :=
  [.emem .vpbroadcastq (vreg 30) { base := .rdi, index := some .rbx, disp := (mk - 1 : Nat) },
   .emem .vpbroadcastq (vreg 31) { base := .rdi, index := some .rbx, disp := mk },
   .e5Load (vreg 26) (at_ .r10 (CB + 64 * 41)),
   .e5op (.vvar .vpsrlvq (vreg 30) (vreg 30) (vreg 26)), .e5op (.vvar .vpsrlvq (vreg 31) (vreg 31) (vreg 26)),
   .e5op (.shift .vpsllq (vreg 28) (vreg 30) 59), .e5op (.vpsraq (vreg 28) (vreg 28) 63),
   .e5op (.shift .vpsllq (vreg 29) (vreg 31) 59), .e5op (.vpsraq (vreg 29) (vreg 29) 63),
   .e5op (.shift .vpsllq (vreg 27) (vreg 31) 58), .e5op (.vpsraq (vreg 27) (vreg 27) 63),
   .lea .r11 (at_ .rdi 0), .lea .r9 (at_ .rdi XB), .mov32 .rcx (.imm 11)]

/-- One limb of the entries whose slots are `t`, at `r11`, chosen by the digits in `zmm ix` and `zmm sg`, to `zmm d`. -/
def lookSel (t : List Nat) (ix sg d : Nat) : List Instr :=
  ((List.range 4).flatMap fun i =>
    [.evLoad (vreg (16 + i)) (at_ .r11 (t.getD (2 * i) 0)),
     .e5InsertLoad (vreg (16 + i)) (vreg (16 + i)) (at_ .r11 (t.getD (2 * i + 1) 0)) 1]) ++
  [.e5op (.vmovdqa64 (vreg d) (vreg ix)), .e5op (.vmovdqa64 (vreg 22) (vreg ix)),
   .e5op (.vpermi2q (vreg d) (vreg 16) (vreg 17)), .e5op (.vpermi2q (vreg 22) (vreg 18) (vreg 19)),
   .e5op (.vpternlogq (vreg d) (vreg 22) (vreg sg) 0xD8)]

/-- One limb of eight columns' `x` and `n`, the latter from the broadcast bias at `cs` where the sign is clear. -/
def lookLimb (tab : List (Nat × Nat)) (cs : Nat) : List Instr :=
  lookSel (tab.map (·.1)) 30 28 20 ++ lookSel (tab.map (·.2)) 31 29 21 ++
  [.emem .vpbroadcastq (vreg 23) (at_ .r11 cs), .e5op (.bin .vpsubq (vreg 23) (vreg 23) (vreg 21)),
   .e5op (.vpternlogq (vreg 23) (vreg 21) (vreg 27) 0xD8),
   .e5Store (at_ .r9 0) (vreg 20), .e5Store { base := .r9, disp := -((XB - NB : Nat) : Int) } (vreg 23)]

/-- The planes of `x` for columns `rbx - 1` to `rbx + 6`, and of `n` for columns `rbx` to `rbx + 7`. -/
def lookCode (tab : List (Nat × Nat)) (cs mk : Nat) : Prog isa :=
  .seq (.block (lookPre mk))
    (.loop (.block (lookLimb tab cs ++
      [.alu .add .r11 (.imm 32), .alu .add .r9 (.imm 64), .alu .sub .rcx (.imm 1)])) .ne)

/-! ## The chain -/

/-- `n` of column 87 is 0. -/
def zeroN : List Instr := .alu32 .xor .rax (.reg .rax) :: (List.range 11).map fun l => .store (at_ .rdi (NB + 24 + 64 * l)) .rax

/-- The planes' address and the number of steps. -/
def colsPre (o n : Nat) : List Instr := [.lea .r11 (at_ .rdi (XB + o)), .mov32 .r8 (.imm (BitVec.ofNat 32 n))]

def callLook (tab : List (Nat × Nat)) (cs mk : Nat) : Prog isa := .call "vg_p521_comb_look8_ifma" (lookCode tab cs mk)

def callCols : Prog isa := .call "vg_p521_comb_cols_ifma" colsCode

/-- The 87 columns from `2 P`, in lane 0 of the slots at `x` and `y`: three, and then seven at a time. `rbx - 1` is the
lowest column looked up. The state goes to the slots at `a`, `b` and `d` (`scatterC`). -/
def chainCode (tab : List (Nat × Nat)) (cs mk x y a b d : Nat) : Prog isa :=
  .seq (.block (LanesK.setK .k6 0x55 ++ LanesK.setK .k7 0xAA ++ [.mov32 .rbx (.imm 84)])) <|
  .seq (callLook tab cs mk) <|
  .seq (.block (zeroN ++ (gatherC x y).flatMap cpy)) <| .seq (.block (code layI cIn)) <|
  .seq (.block (colsPre 16 3)) <| .seq callCols <|
  .seq (.loop (.seq (.block [.alu .sub .rbx (.imm 7)]) <| .seq (callLook tab cs mk) <|
    .seq (.block (colsPre 48 7)) <| .seq callCols (.block [.alu .test .rbx (.reg .rbx)])) .ne) <|
  .seq (.block (code layI cOut)) (.block ((scatterC a b d).flatMap cpy))

end VG.Impl.Fe48.X86_64.P521Duo
