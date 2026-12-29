module

public import VerifiedGarbage.Impl.Fe48.X86_64.Duo
public import VerifiedGarbage.Impl.Fe48.X86_64.P384LanesK

/-!
# P-521 on x86-64 with AVX512_IFMA: doublings in the slope plane, two products at a time

`n` doublings of the six-base comb's plane (`P521C6.lean`), on 512-bit vectors of two field elements (`Duo.lean`). The
state `(s, η, t, H)` is `(H - t, t)` in `zmm0`–`zmm2`, `(s, η')` in `zmm3`–`zmm5` and `(-, F)` in `zmm6`–`zmm8`, where
`η = η' F` is multiplied out a doubling later. An element is 11 limbs, not carried between instructions' blocks, in the
order in which a product's rows are rotations: limb `8 k` mod 11 at place `10 - k`, place `4 v + l` being quadword
`2 l + e` of register `v` for the element `e` (0 or 1). The instructions' order and registers are a generator's.

Nothing here is trusted or proved.
-/

@[expose] public section

namespace VG.Impl.Fe48.X86_64.P521Duo

open VG VG.X86_64
open VG.Impl.Rsa.X86_64.CrtIfma (at_)
open VG.Impl.Fe48.X86_64.Duo

/-- Where the rows are in the working space. -/
def RB : Nat := 8000

/-- Where the constant vectors are in the static at `r10`. -/
def CB : Nat := 512

def lay : Lay := ⟨fun r => at_ .rdi (RB + 64 * r), fun c => at_ .r10 (CB + 64 * c)⟩

/-- The constant vectors, of the doublings and then of the columns (`P521DuoCol.lean`). -/
def duoConsts : List (List Nat) :=
  [[0, 140737488355325, 0, 140737488355325, 0, 140737488355325, 0, 140737488355325],
   [0, 140737488355325, 0, 140737488355325, 0, 140737488355325, 0, 281474976710653],
   [0, 281474976710653, 0, 281474976710653, 0, 281474976710653, 0, 0], [47, 47, 47, 47, 47, 47, 48, 48],
   [140737488355327, 140737488355327, 140737488355327, 140737488355327, 140737488355327, 140737488355327, 140737488355327, 140737488355327],
   [0, 281474976710656, 0, 281474976710656, 0, 281474976710656, 0, 281474976710656],
   [140737488355327, 140737488355327, 140737488355327, 140737488355327, 140737488355327, 140737488355327, 281474976710655, 281474976710655],
   [0, 281474976710656, 0, 281474976710656, 0, 281474976710656, 0, 562949953421312],
   [281474976710655, 281474976710655, 281474976710655, 281474976710655, 281474976710655, 281474976710655, 0, 0],
   [0, 562949953421312, 0, 562949953421312, 0, 562949953421312, 0, 0],
   [0, 140737488355323, 0, 140737488355323, 0, 140737488355323, 0, 140737488355323],
   [0, 281474976710651, 0, 281474976710651, 0, 281474976710646, 0, 281474976710646],
   [0, 140737488355323, 0, 281474976710651, 0, 281474976710651, 0, 281474976710646], [0, 0, 0, 0, 1, 1, 1, 1],
   [5, 5, 4, 4, 4, 4, 4, 4], [1, 0, 13, 12, 3, 2, 15, 14], [3, 2, 9, 8, 5, 4, 11, 10], [5, 4, 9, 8, 7, 6, 11, 10],
   [1, 0, 13, 12, 3, 2, 0, 0], [5, 4, 9, 8, 7, 6, 0, 0],
   [562949953421312, 0, 562949953421312, 0, 562949953421312, 0, 562949953421312, 0],
   [562949953421312, 0, 562949953421312, 0, 562949953421312, 0, 1125899906842624, 0],
   [1125899906842624, 0, 1125899906842624, 0, 1125899906842624, 0, 0, 0], [1, 9, 3, 11, 5, 13, 7, 15],
   [140737488355325, 0, 140737488355325, 0, 140737488355325, 0, 140737488355325, 0],
   [140737488355325, 0, 140737488355325, 0, 140737488355325, 0, 281474976710653, 0],
   [281474976710653, 0, 281474976710653, 0, 281474976710653, 0, 0, 0],
   [281474976710656, 0, 281474976710656, 0, 281474976710656, 0, 281474976710656, 0],
   [281474976710656, 0, 281474976710656, 0, 281474976710656, 0, 562949953421312, 0],
   [562949953421312, 0, 562949953421312, 0, 562949953421312, 0, 0, 0],
   [422212465065981, 0, 422212465065981, 0, 422212465065981, 0, 422212465065981, 0],
   [422212465065981, 0, 422212465065981, 0, 422212465065981, 0, 844424930131965, 0],
   [844424930131965, 0, 844424930131965, 0, 844424930131965, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 1, 1, 0, 0], [0, 281474976710654, 0, 281474976710654, 0, 281474976710654, 0, 281474976710654],
   [0, 281474976710654, 0, 281474976710654, 0, 281474976710654, 0, 562949953421310],
   [0, 562949953421310, 0, 562949953421310, 0, 562949953421310, 0, 0], [2, 1, 2, 1, 2, 1, 2, 1],
   [0, 8, 2, 10, 4, 12, 6, 14], [0, 0, 0, 0, 0, 2, 0, 0], [0, 8, 16, 24, 32, 40, 48, 56]]

/-- Their words. -/
def duoWords : List (BitVec 64) := duoConsts.flatten.map (BitVec.ofNat 64)

/-- The state from the rows: `(s, η)` in rows 0 to 2 and `(t, H)` in rows 3 to 5. -/
def dIn : List DI :=
  [.ld 9 4, .ld 10 5, .ld 11 3, .ld 4 1, .ld 5 2, .ldc 6 33, .ld 3 0, .ldc 8 34, .ldc 7 33, .perm 12 9 177,
   .perm 13 11 177, .perm 14 10 177, .addc 1 12 31, .addc 0 13 30, .subM false 1 1 9, .subM false 0 0 11,
   .addc 2 14 32, .subM false 2 2 10]

/-- One doubling. -/
def dBody : List DI :=
  ([.perm 9 5 160, .st 0 8, .perm 10 4 160, .st 1 7, .perm 11 3 160, .st 2 6, .subM false 9 2 5, .perm 12 2 245,
   .st 3 9, .subM false 10 1 4, .perm 13 1 245, .align 14 9 10 6, .subM false 11 0 3, .st 4 10, .add 15 11 11,
   .add 16 10 10, .st 5 11, .align 17 10 11 2, .st 6 16, .addM false 12 9 12, .align 18 15 14 2, .addM false 13 10 13,
   .bc1 19 3 4, .bc1 20 3 2, .align 21 9 10 2, .add 22 11 11, .bc1 23 3 0, .align 24 15 14 4, .bc1 25 4 6, .st 3 22,
   .align 26 9 10 4, .bc1 27 4 4, .align 28 10 11 4, .bc1 29 6 6, .bc1 30 6 4, .align 31 15 14 6, .bc1 16 6 2,
   .align 22 10 11 6, .perm 9 0 245, .bc1 15 4 2, .zero 8, .madd true 8 11 19, .zero 7, .madd true 7 10 19, .ldc 6 2,
   .madd false 6 18 19, .ldc 2 1, .madd false 2 10 19, .addM false 9 11 9, .zero 1, .madd true 1 14 19, .ldc 0 0,
   .madd false 0 11 19, .madd true 7 21 20, .madd true 8 17 20, .madd false 6 24 20, .madd false 2 21 20,
   .madd true 1 18 20, .madd false 0 17 20, .bc1 19 4 0, .madd true 7 26 23, .madd true 8 28 23, .madd false 6 31 23,
   .madd false 2 26 23] : List DI) ++
  ([.madd true 1 24 23, .madd false 0 28 23, .bc1 20 6 0, .madd true 7 14 25, .madd true 8 22 25, .madd false 6 11 29,
   .madd false 2 14 25, .bc1 23 3 6, .madd true 1 31 25, .madd false 0 22 25, .bc1 29 5 6, .madd true 7 18 27,
   .madd true 8 10 27, .madd false 6 17 30, .madd false 2 18 27, .madd true 1 11 30, .bc1 25 5 4, .madd false 0 10 27,
   .align 30 12 13 2, .madd true 7 24 15, .madd true 8 21 15, .madd false 6 28 16, .madd false 2 24 15,
   .madd true 1 17 16, .align 27 12 13 4, .madd false 0 21 15, .align 16 12 13 6, .bc1 15 3 4, .madd true 7 31 19,
   .madd true 8 26 19, .madd false 2 31 19, .madd false 6 22 20, .madd true 1 28 20, .add 12 9 9, .madd false 0 26 19,
   .align 20 12 16 2, .madd true 7 11 23, .madd true 8 14 29, .madd false 2 11 23, .madd false 6 10 23, .bc1 19 5 2,
   .madd true 1 22 23, .align 11 12 16 4, .madd false 0 14 29, .align 23 12 16 6, .bc1 29 3 2, .madd true 7 17 15,
   .madd true 8 18 25, .madd false 2 17 15, .madd false 6 21 15, .bc1 12 3 0, .madd true 1 10 15, .add 17 16 16,
   .bc1 10 5 0, .madd false 0 18 25, .zero 15, .madd true 15 30 30, .madd true 8 24 19, .zero 18, .madd true 18 11 11,
   .madd true 1 21 29, .madd true 7 28 29, .madd false 0 24 19, .madd false 2 28 29] : List DI) ++
  ([.madd false 6 26 29, .zero 25, .madd true 25 20 17, .madd true 8 31 10, .ldc 21 11, .madd false 21 11 11,
   .madd true 1 26 12, .madd true 7 22 12, .madd false 0 31 10, .ldc 19 10, .madd false 19 30 30, .madd false 2 22 12,
   .ldc 24 12, .madd false 24 20 17, .madd false 6 14 12, .add 28 13 13, .add 29 20 20, .madd true 15 27 28,
   .madd true 18 23 29, .madd false 21 23 29, .add 26 27 27, .madd false 19 27 28, .align 10 13 9 6,
   .madd true 25 11 26, .madd false 24 11 26, .add 31 30 30, .shl 22 8 5, .shl 14 7 5, .add 12 6 14, .add 29 10 10,
   .align 27 13 9 4, .add 30 2 22, .madd true 25 23 31, .madd true 18 28 29, .madd true 15 16 29,
   .madd false 21 28 29, .madd false 24 23 31, .madd false 19 16 29, .add 14 27 27, .align 10 13 9 2,
   .madd true 25 27 14, .madd true 18 31 14, .madd true 15 20 14, .madd false 21 31 14, .madd false 24 27 14,
   .madd false 19 20 14, .add 22 10 10, .add 16 9 9, .madd true 18 26 22, .madd true 25 29 22, .madd true 15 11 22,
   .madd false 21 26 22, .madd false 19 11 22, .madd false 24 29 22, .ldc 13 8, .ldc 31 9, .andor 13 12 31, .ldc 27 3,
   .shrv 20 30 27, .add 14 13 20, .shl 10 1 4, .madd true 15 23 16, .add 9 0 10, .madd true 18 17 16] : List DI) ++
  ([.madd true 25 28 16, .madd false 21 17 16, .madd false 19 23 16, .madd false 24 28 16, .shr 26 12 48, .ldc 11 6,
   .ldc 29 7, .andor 11 30 29, .align 22 26 20 6, .shr 31 9 47, .shl 27 18 4, .shl 13 15 5, .ldc 10 13,
   .shrv 17 21 10, .ldc 23 14, .shlv 28 25 23, .add 16 11 31, .ldc 12 4, .ldc 30 5, .andor 12 9 30, .ldc 29 15,
   .perm2 29 19 17, .add 20 12 22, .ld 26 0, .ldc 18 18, .perm2 18 17 24, .ld 15 1, .ldc 10 17, .perm2 10 19 24,
   .blend true 21 14 5, .ld 25 2, .ldc 23 15, .perm2 23 13 27, .blend true 11 16 4, .ldc 31 19, .perm2 31 13 28,
   .blend true 30 20 3, .ldc 9 16, .perm2 9 28 27, .add 12 30 30, .add 22 10 23, .ldc 17 23, .perm2 17 14 26,
   .add 19 18 31, .ldc 24 3, .shrv 13 22 24, .ldc 27 8, .ldc 28 22, .andor 27 19 28, .add 10 29 9, .add 23 27 13,
   .shr 26 19 48, .st 0 17, .shr 18 10 47, .align 31 26 13 6, .ldc 24 6, .ldc 28 21, .andor 24 22 28, .ldc 29 4,
   .ldc 9 20, .andor 29 10 9, .add 27 24 18, .align 19 21 11 6, .add 17 29 31] : List DI) ++
  ([.ldc 26 23, .perm2 26 16 15, .bc2 13 0 2, .bc2 28 0 1, .align 22 11 30 2, .align 10 12 19 2, .bc2 9 0 0,
   .add 24 26 26, .st 0 26, .align 18 21 11 2, .st 1 24, .align 31 12 19 4, .align 29 21 11 4, .align 15 11 30 4,
   .align 26 12 19 6, .zero 24, .madd true 24 30 13, .zero 21, .madd true 21 11 13, .bc2 12 0 3, .bc2 8 0 2, .zero 7,
   .madd false 7 11 13, .zero 6, .madd false 6 10 13, .bc2 2 1 3, .bc2 1 1 2, .ldc 0 23, .perm2 0 20 25, .zero 25,
   .madd true 25 19 13, .bc2 5 0 1, .bc2 4 1 1, .zero 3, .madd false 3 30 13, .madd true 24 22 28,
   .madd true 21 18 28, .madd false 6 31 28, .madd false 7 18 28, .st 2 0, .madd true 25 10 28, .add 13 0 0,
   .madd false 3 22 28, .st 3 13, .align 28 11 30 6, .bc2 13 0 0, .madd true 24 15 9, .madd true 21 29 9,
   .madd false 6 26 9, .madd false 7 29 9, .madd true 25 31 9, .madd false 3 15 9, .bc2 9 1 0, .madd true 24 28 12,
   .madd true 21 19 12, .madd false 6 30 2, .madd false 7 19 12, .bc2 0 2 3, .madd true 25 26 12, .madd false 3 28 12,
   .bc2 12 3 3, .madd true 21 10 8, .madd true 24 11 8, .madd false 7 10 8] : List DI) ++
  ([.madd false 6 22 1, .madd true 25 30 1, .bc2 2 3 2, .madd false 3 11 8, .sub 16 16 27, .bc2 1 2 2, .sub 20 20 17,
   .madd true 24 18 5, .madd true 21 31 5, .madd false 6 15 4, .madd true 25 22 4, .sub 8 14 23, .bc2 14 2 1,
   .madd false 7 31 5, .madd false 3 18 5, .bc2 4 3 1, .madd true 24 29 13, .madd true 21 26 13, .madd false 6 28 9,
   .madd true 25 15 9, .perm 9 16 245, .madd false 7 26 13, .madd false 3 29 13, .bc2 13 3 0, .madd true 24 19 0,
   .subM false 9 27 9, .perm 27 8 245, .madd true 21 30 12, .madd false 6 11 12, .madd false 7 30 12,
   .madd true 25 28 12, .bc2 30 2 0, .subM false 27 23 27, .madd false 3 19 0, .st 0 8, .st 1 16, .perm 12 20 245,
   .add 23 16 16, .st 2 23, .align 23 27 9 6, .madd true 21 22 2, .madd false 7 22 2, .madd true 25 11 2, .st 3 20,
   .subM false 12 17 12, .madd false 6 18 2, .bc1 22 0 5, .add 11 12 12, .align 17 27 9 2, .align 27 27 9 4,
   .madd true 24 10 1, .madd false 3 10 1, .madd true 25 18 4, .bc1 10 0 3, .align 18 11 23 2, .madd true 21 15 4,
   .madd false 7 15 4, .madd false 6 29 4, .align 15 9 12 2, .madd true 24 31 14, .madd false 3 31 14, .bc1 14 0 1,
   .madd true 25 29 13, .zero 31] : List DI) ++
  ([.madd true 31 12 22, .zero 29, .madd true 29 9 22, .madd false 6 19 13, .ldc 19 25, .madd false 19 9 22, .ldc 5 26,
   .madd false 5 18 22, .align 0 11 23 4, .align 11 11 23 6, .zero 2, .madd true 2 23 22, .ldc 1 24,
   .madd false 1 12 22, .madd true 29 17 10, .madd true 31 15 10, .madd false 19 17 10, .madd false 5 0 10,
   .align 22 9 12 4, .madd true 2 18 10, .madd true 24 26 30, .madd false 1 15 10, .madd false 3 26 30,
   .madd true 31 22 14, .madd true 29 27 14, .madd false 19 27 14, .align 10 9 12 6, .madd true 2 0 14,
   .madd true 21 28 13, .madd false 7 28 13, .madd false 5 11 14, .bc1 26 1 7, .madd false 1 22 14, .shl 30 24 5,
   .add 28 20 20, .shl 13 25 4, .st 0 28, .add 14 3 13, .shl 24 21 5, .add 25 6 24, .add 28 7 30, .bc1 13 2 7,
   .ldc 21 3, .shrv 24 28 21, .andc 30 28 6, .shr 21 25 48, .andc 28 25 8, .madd true 29 23 26, .madd true 31 10 26,
   .madd false 19 23 26, .madd true 2 11 26, .madd false 1 10 26, .align 25 21 24 6, .add 26 28 24, .andc 21 14 4,
   .madd false 5 12 13, .shr 24 14 47, .bc1 28 1 5, .bc1 13 2 5, .add 4 30 24, .add 3 21 25, .bc1 14 1 3, .bc1 30 2 3,
   .bc1 24 1 1] : List DI) ++
  ([.bc1 21 2 1, .bc1 25 3 7, .bc1 6 0 7, .madd true 31 9 28, .madd true 29 18 28, .madd false 19 18 28,
   .madd false 1 9 28, .bc1 28 0 5, .madd false 5 15 13, .madd true 2 12 13, .bc1 13 3 5, .madd true 29 0 14,
   .madd true 31 17 14, .madd false 19 0 14, .madd false 1 17 14, .bc1 14 3 3, .madd false 5 22 30,
   .madd true 2 15 30, .bc1 30 0 3, .madd true 31 27 24, .madd true 29 11 24, .madd false 19 11 24,
   .madd false 1 27 24, .bc1 24 3 1, .madd false 5 10 21, .madd true 2 22 21, .bc1 21 0 1, .madd true 31 23 25,
   .madd true 29 12 6, .madd false 19 12 6, .madd false 1 23 25, .madd false 5 9 6, .madd true 2 10 6,
   .madd true 31 18 13, .madd true 29 15 28, .madd false 1 18 13, .madd false 19 15 28, .madd false 5 17 28,
   .madd true 2 9 28, .madd true 29 22 30, .madd true 31 0 14, .madd false 19 22 30, .madd false 1 0 14,
   .madd false 5 27 30, .madd true 2 17 30, .madd true 29 10 21, .madd true 31 11 24, .madd false 19 10 21,
   .madd false 1 11 24, .madd false 5 23 21, .madd true 2 27 21, .shl 12 31 5, .shl 25 29 5, .add 13 19 12,
   .add 18 5 25, .ldc 15 3, .shrv 28 13 15, .shr 9 18 48, .shl 22 2 4, .align 14 9 28 6, .add 17 1 22, .shr 30 17 47,
   .ldc 10 4, .ldc 11 27] : List DI) ++
  ([.andor 10 17 11, .ldc 24 6, .ldc 23 28, .andor 24 13 23, .ldc 27 8, .ldc 21 29, .andor 27 18 21, .add 2 27 28,
   .add 1 24 30, .add 0 10 14, .mov 5 26, .mov 6 20, .mov 7 16] : List DI)

/-- The state to the rows: `(s, η')`, `(t, H)` and `(1, F)`. -/
def dOut : List DI :=
  [.ldc 9 33, .ldc 10 33, .perm 11 1 177, .st 0 3, .perm 12 2 177, .ldc 13 34, .st 2 5, .perm 14 0 177, .st 1 4,
   .addM true 11 11 1, .addM true 12 12 2, .st 4 11, .blend true 15 9 7, .st 5 12, .addM true 14 14 0, .st 3 14,
   .blend true 16 13 8, .blend true 17 10 6, .st 6 17, .st 7 15, .st 8 16]

/-- The slot row of place `i`. -/
def slotRow (i : Nat) : Nat := 8 * (10 - i) % 11

/-- 16 bytes of the working space copied, from `c.2` to `c.1`. -/
def cpy (c : Nat × Nat) : List Instr :=
  [.vmovdquLoad .l128 .xmm0 (at_ .rdi c.2), .vmovdquStore .l128 (at_ .rdi c.1) .xmm0]

/-- Lanes `(0, 1)` and `(2, 3)` of the slot at `a`, limb by limb, to rows 0 to 5. -/
def gather (a : Nat) : List (Nat × Nat) := (List.range 11).flatMap fun i =>
  [(RB + 16 * i, a + 32 * slotRow i), (RB + 192 + 16 * i, a + 32 * slotRow i + 16)]

/-- Rows 0 to 5 to the lanes of the slot at `a`, and rows 6 to 8 to lanes `(0, 1)` of the slot at `b`. -/
def scatter (a b : Nat) : List (Nat × Nat) := (List.range 11).flatMap fun i =>
  [(a + 32 * slotRow i, RB + 16 * i), (a + 32 * slotRow i + 16, RB + 192 + 16 * i), (b + 32 * slotRow i, RB + 384 + 16 * i)]

/-- `rbx` doublings of the state in the slot at `a`, which gets `(s, η', t, H)`; `(1, F)` go to lanes 0 and 1 of the
slot at `b`. -/
def dblsCode (a b : Nat) : Prog isa :=
  .seq (.block (LanesK.setK .k6 0x55 ++ LanesK.setK .k7 0xAA)) <| .seq (.block ((gather a).flatMap cpy)) <|
  .seq (.block (code lay dIn)) <|
  .seq (.loop (.seq (.block (code lay dBody)) (.block [.alu .sub .rbx (.imm 1), .alu .test .rbx (.reg .rbx)])) .ne) <|
  .seq (.block (code lay dOut)) (.block ((scatter a b).flatMap cpy))

end VG.Impl.Fe48.X86_64.P521Duo
