module

public import VerifiedGarbage.Impl.AArch64Schedule
public import VerifiedGarbage.Impl.MlKem.AArch64.Ntt16

/-!
# ML-KEM on AArch64: the NTT of 16-bit coefficients

`code` is `NTT` (Algorithm 9) of the polynomial at `x0`, in place.

Its first four layers (`len = 128, 64, 32, 16`) run on the sixteen even vectors of eight
coefficients, then on the sixteen odd ones (`column`): `len` is then a distance of 8, 4, 2 and 1
registers. The last three run on one block of sixteen coefficients, two vectors, at a time
(`block`), which two transpositions arrange so that each butterfly is between two registers.
There are no reductions: an input is less than `q`, and each layer adds less than `q`, so the
coefficients that the code leaves, signed, are less than `8q` in absolute value.
-/

@[expose] public section

namespace VG.Impl.MlKem.AArch64.Ntt16.Forward

open VG.AArch64 VG.Impl.MlKem.AArch64 VG.Impl.MlKem.AArch64.Ntt16
open VG.Impl.AArch64Schedule (schedule)

/-- The name of the table. -/
def name : String := "VG_MLKEM16_NTT_ZETAS"

/-- The four rows of block `b`'s last two layers: the multipliers of the layer with `len = 4`, then
those of the layer with `len = 2`. -/
def blockRows (b : Nat) : List Nat :=
  let z6 := (List.range 8).map fun i => zeta (32 + 2 * b + i / 4)
  let z7 := (List.range 8).map fun i => zeta (64 + 4 * b + i / 2)
  z6.map cen ++ z6.map quo ++ z7.map cen ++ z7.map quo

/-- The 72 rows of the table. -/
def rows : List Nat :=
  headRows ++ ((List.range 24).flatMap fun k => pair (zeta (k + 8))) ++
    (List.range 16).flatMap blockRows

/-- The doublewords of the table. -/
def words : List (BitVec 64) := rowWords rows

/-- `u, v ← u + z v, u - z v`, with the temporaries `h` and `m`: the multiplier's quotient is `t`. -/
def butterfly (u v h m : VReg) (z t : Mul) : List Instr :=
  [mulBy .sqrdmulh h v t, mulBy .mul m v z, mulBy .mls m h qLane,
    .vop (.sub .h8 v u m), .vop (.add .h8 u u m)]

/-- The multiplier of butterfly `n` of layer `l` of a column, and its quotient (`i = 1`). -/
def columnMul (l n i : Nat) : Mul :=
  if l < 3 then at_ 0 (2 * (2 ^ l + n / (8 / 2 ^ l)) + i) else at_ 2 (2 * n + i)

/-- Layer `l` of the column in `v16 … v31`. -/
def columnLayer (l : Nat) : List Instr :=
  (List.range 8).flatMap fun n =>
    let d := 8 / 2 ^ l
    let u := 16 + upper d n
    butterfly (V u) (V (u + d)) .v4 .v5 (columnMul l n 0) (columnMul l n 1)

/-- The first four layers of the vectors `j, j + 2, …, j + 30`. -/
def column (j : Nat) : List Instr :=
  ((List.range 16).map fun i => ldv (V (16 + i)) (2 * i + j)) ++
    (List.range 4).flatMap columnLayer ++
    (List.range 16).map fun i => stv (V (16 + i)) (2 * i + j)

/-- As `butterfly`, with multipliers loaded from the rows `i` and `i + 1` of the table. -/
def rowButterfly (u v h m : VReg) (i : Nat) : List Instr :=
  [row h (i + 1), row m i] ++ butterfly u v h m (.all m) (.all h)

/-- The last three layers of block `b`, with the registers `A`, `B`, `C`, `D`. -/
def block (A B C D : VReg) (b : Nat) : List Instr :=
  [ldv A (2 * b), ldv B (2 * b + 1)] ++
    butterfly A B C D (at_ 1 (2 * b)) (at_ 1 (2 * b + 1)) ++
    [.vop (.perm .trn1 .d2 C A B), .vop (.perm .trn2 .d2 D A B)] ++
    rowButterfly C D A B (8 + 4 * b) ++
    [.vop (.perm .trn1 .s4 A C D), .vop (.perm .trn2 .s4 B C D)] ++
    rowButterfly A B C D (10 + 4 * b) ++
    [.vop (.perm .zip1 .s4 C A B), .vop (.perm .zip2 .s4 D A B), stv C (2 * b), stv D (2 * b + 1)]

/-- Block `b`, in the registers of its turn. -/
def turn (b : Nat) : List Instr :=
  let r := 16 + 4 * (b % 4)
  block (V r) (V (r + 1)) (V (r + 2)) (V (r + 3)) b

/-- The code in the order of the algorithm. -/
def plain : List Instr :=
  [row .v0 0, row .v1 1, row .v2 2, row .v3 3] ++ column 0 ++ column 1 ++
    [row .v1 4, row .v2 5, row .v3 6, row .v4 7] ++ stagger 12 ((List.range 16).map turn)


/-- The order the instructions run in (`schedule`), found by timing many on Neoverse cores. -/
def order : List Nat :=
  [17, 7, 4, 4, 11, 2, 0, 9, 7, 2, 6, 6, 6, 6, 3, 2, 2, 0, 1, 0, 0, 0, 0, 2, 0, 0, 0, 0, 2, 0, 0, 0, 0, 2, 0, 0,
    0, 0, 2, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 0, 0, 0,
    2, 0, 0, 0, 0, 0, 1, 0, 0, 0, 2, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0,
    0, 0, 0, 2, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 2, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 35,
    50, 34, 0, 47, 0, 2, 0, 0, 0, 29, 42, 28, 40, 0, 2, 0, 0, 24, 0, 23, 34, 0, 0, 0, 20, 1, 19, 29, 0, 27, 0, 2,
    0, 23, 16, 0, 14, 21, 0, 19, 0, 0, 12, 0, 0, 0, 8, 12, 12, 0, 0, 1, 0, 4, 0, 3, 6, 0, 0, 6, 0, 5, 0, 2, 0, 1,
    1, 1, 1, 2, 1, 1, 1, 2, 1, 1, 1, 3, 1, 1, 1, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 1, 0, 0, 0,
    2, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    1, 0, 0, 0, 1, 0, 0, 0, 2, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 2, 0, 0, 0, 0, 2, 0, 0, 0,
    0, 2, 0, 0, 0, 59, 0, 0, 0, 0, 0, 0, 2, 0, 36, 0, 34, 0, 50, 0, 0, 1, 0, 46, 0, 28, 28, 44, 0, 2, 41, 41, 0, 0,
    39, 25, 47, 0, 34, 23, 42, 35, 35, 35, 0, 2, 34, 0, 0, 20, 0, 36, 18, 33, 35, 28, 28, 0, 0, 17, 25, 0, 1, 46,
    28, 14, 41, 0, 21, 26, 0, 26, 27, 28, 2, 19, 19, 0, 18, 0, 0, 16, 16, 8, 8, 27, 20, 0, 2, 26, 28, 16, 18, 0, 0,
    11, 10, 23, 10, 0, 7, 4, 36, 3, 10, 31, 18, 21, 19, 23, 0, 0, 19, 9, 10, 4, 4, 0, 3, 4, 7, 6, 6, 11, 1, 5, 2,
    37, 1, 0, 12, 1, 6, 0, 6, 32, 10, 1, 0, 10, 11, 29, 12, 30, 5, 6, 0, 10, 11, 12, 6, 6, 11, 6, 6, 0, 0, 0, 18,
    19, 0, 35, 6, 31, 18, 7, 0, 0, 0, 15, 16, 19, 17, 19, 5, 24, 0, 0, 24, 4, 5, 15, 0, 6, 5, 6, 0, 1, 17, 10, 0,
    34, 2, 30, 0, 14, 15, 8, 9, 1, 15, 13, 15, 16, 1, 23, 8, 8, 0, 22, 24, 7, 7, 0, 0, 9, 10, 19, 0, 4, 4, 4, 0, 0,
    14, 29, 5, 0, 24, 13, 0, 13, 14, 4, 14, 5, 24, 21, 7, 0, 0, 0, 3, 9, 3, 3, 17, 8, 0, 34, 31, 16, 1, 0, 32, 0,
    5, 13, 0, 5, 29, 12, 13, 6, 13, 27, 14, 17, 8, 7, 8, 7, 0, 0, 0, 0, 18, 19, 0, 6, 2, 31, 19, 27, 2, 0, 5, 14,
    0, 29, 15, 16, 0, 23, 4, 0, 14, 4, 5, 5, 5, 11, 5, 18, 0, 0, 0, 1, 30, 0, 6, 13, 0, 28, 13, 0, 13, 14, 26, 17,
    5, 6, 8, 24, 7, 7, 10, 12, 7, 21, 0, 0, 0, 9, 4, 17, 0, 0, 32, 16, 17, 0, 1, 5, 15, 0, 15, 16, 0, 19, 4, 5, 24,
    21, 6, 6, 7, 0, 5, 9, 0, 0, 8, 16, 0, 34, 31, 0, 0, 0, 0, 12, 13, 4, 28, 5, 12, 13, 6, 26, 13, 0, 6, 25, 12, 6,
    6, 6, 10, 0, 0, 0, 18, 8, 0, 2, 32, 16, 19, 2, 0, 25, 0, 14, 16, 17, 18, 24, 0, 3, 4, 23, 5, 6, 0, 5, 6, 5, 10,
    5, 17, 0, 0, 0, 33, 30, 1, 0, 13, 31, 14, 15, 5, 0, 14, 5, 6, 15, 25, 7, 12, 0, 6, 6, 22, 11, 0, 0, 10, 19, 5,
    0, 1, 0, 16, 1, 1, 26, 5, 27, 29, 14, 0, 14, 17, 0, 0, 3, 4, 11, 5, 21, 5, 5, 5, 9, 0, 0, 8, 1, 15, 0, 0, 6, 0,
    12, 13, 0, 5, 12, 13, 6, 8, 12, 7, 12, 0, 0, 0, 4, 9, 10, 1, 3, 3, 3, 0, 1, 0, 4, 5, 0, 5, 0, 0, 0, 3, 3, 3, 3,
    3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1]

def body : List Instr := schedule order plain

/-- The function `vg_mlkem16_ntt`. -/
def code : Prog isa := .block (.adrSym .x2 name :: body)

end VG.Impl.MlKem.AArch64.Ntt16.Forward
