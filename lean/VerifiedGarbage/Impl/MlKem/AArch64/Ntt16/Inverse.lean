module

public import VerifiedGarbage.Impl.AArch64Schedule
public import VerifiedGarbage.Impl.MlKem.AArch64.Ntt16

/-!
# ML-KEM on AArch64: the inverse NTT of 16-bit coefficients

`code` is `NTT⁻¹` (Algorithm 10) of the polynomial at `x0`, in place.

Its first three layers (`len = 2, 4, 8`) run on one block of sixteen coefficients, two vectors, at
a time (`block`); the others on the sixteen even vectors of eight coefficients, then on the sixteen
odd ones (`column`), with `len` a distance of 1, 2, 4 and 8 registers.

The input's coefficients are the signed ones that the dot product leaves, between `-q / 14` and
`q + q / 14`. They are not reduced before the fourth layer, whose sums and differences are all multiplied
by `128⁻¹` (the differences by it times their zeta), which is both the scaling that ends
Algorithm 10 and the only reduction of the sums. The first two lanes of the even vectors, sums of
eight inputs, are up to `8q` then: `8q` is subtracted from their sums, which may wrap around, so
that they are in range again. The three other layers add up to eight products, less than `8q`. The
last one's sums are reduced as if multiplied by 1, so that the coefficients that the code leaves,
signed, are all less than `q` in absolute value.
-/

@[expose] public section

namespace VG.Impl.MlKem.AArch64.Ntt16.Inverse

open VG.AArch64 VG.Impl.MlKem.AArch64 VG.Impl.MlKem.AArch64.Ntt16
open VG.Impl.AArch64Schedule (schedule)

/-- The name of the table. -/
def name : String := "VG_MLKEM16_INTT_ZETAS"

/-- `128⁻¹ mod q`. -/
def scale : Nat := 3303

/-- The four rows of block `b`'s first two layers: the multipliers of the layer with `len = 2`, then
those of the layer with `len = 4`. -/
def blockRows (b : Nat) : List Nat :=
  let z7 := (List.range 8).map fun i => zeta (127 - 4 * b - i / 2)
  let z6 := (List.range 8).map fun i => zeta (63 - 2 * b - i / 4)
  z7.map cen ++ z7.map quo ++ z6.map cen ++ z6.map quo

/-- What is subtracted from the lanes of the even vectors' sums in the fourth layer. -/
def offsets : List Nat := [26632, 26632, 0, 0, 0, 0, 0, 0]

/-- The 75 rows of the table: those of the blocks' last layer, `qRow`, the columns' five, the offsets,
and the blocks' own. -/
def rows : List Nat :=
  ((List.range 16).flatMap fun b => pair (zeta (31 - b))) ++ qRow ++
    headRows ++ ((List.range 8).flatMap fun k => pair (zeta (8 + k) * scale % 3329)) ++
    (List.range 4).flatMap (fun _ => pair scale) ++ offsets ++
    (List.range 16).flatMap blockRows

/-- The doublewords of the table. -/
def words : List (BitVec 64) := rowWords rows

/-- `u ← u + v` and `d ← z (v - u)`, with the temporary `h` and `q` in the lane `q`. -/
def butterfly (u v d h : VReg) (z t q : Mul) : List Instr :=
  [.vop (.sub .h8 d v u), .vop (.add .h8 u u v),
    mulBy .sqrdmulh h d t, mulBy .mul d d z, mulBy .mls d h q]

/-- As `butterfly`, with multipliers loaded from the rows `i` and `i + 1` of the table into `z`
and `t`. -/
def rowButterfly (u v d h z t : VReg) (i : Nat) : List Instr :=
  [row z i, row t (i + 1)] ++ butterfly u v d h (.all z) (.all t) (.lane .v6 0)

/-- The first three layers of block `b`. -/
def block (A B C D z t : VReg) (b : Nat) : List Instr :=
  [ldv A (2 * b), ldv B (2 * b + 1),
    .vop (.perm .uzp1 .s4 C A B), .vop (.perm .uzp2 .s4 D A B)] ++
    rowButterfly C D A B z t (11 + 4 * b) ++
    [.vop (.perm .trn1 .s4 B C A), .vop (.perm .trn2 .s4 D C A)] ++
    rowButterfly B D A C z t (13 + 4 * b) ++
    [.vop (.perm .trn1 .d2 C B A), .vop (.perm .trn2 .d2 D B A)] ++
    butterfly C D A B (at_ 0 (2 * b)) (at_ 0 (2 * b + 1)) (.lane .v6 0) ++
    [stv C (2 * b), stv A (2 * b + 1)]

/-- Register `i` of the six of block `b`'s turn. -/
def turnReg (b i : Nat) : VReg :=
  let r := 6 * (b % 3) + i
  if r < 16 then V (16 + r) else V (r - 12)

/-- Block `b`, in the registers of its turn. -/
def turn (b : Nat) : List Instr :=
  block (turnReg b 0) (turnReg b 1) (turnReg b 2) (turnReg b 3) (turnReg b 4) (turnReg b 5) b

/-- The registers of butterfly `n` of the layer with `len = 16 d`. -/
def up (d n : Nat) : VReg := V (16 + upper d n)
def lo (d n : Nat) : VReg := V (16 + upper d n + d)

/-- The fourth layer, whose outputs are multiplied by `128⁻¹` too: of the even vectors if `even`. -/
def scaleLayer (even : Bool) : List Instr :=
  (List.range 8).flatMap fun n =>
    let u := up 1 n
    let v := lo 1 n
    [.vop (.sub .h8 .v5 v u), .vop (.add .h8 u u v)] ++
      (if even then [.vop (.sub .h8 u u .v7)] else []) ++
      [mulBy .sqrdmulh .v6 .v5 (at_ 2 (2 * (7 - n) + 1)), mulBy .mul v .v5 (at_ 2 (2 * (7 - n))),
        mulBy .mls v .v6 qLane,
        mulBy .sqrdmulh .v6 u (.lane .v4 1), mulBy .mul u u (.lane .v4 0), mulBy .mls u .v6 qLane]

/-- `u ← u + v` and `v ← z (v - u)`, `z` being `ζ_k`. -/
def columnButterfly (u v : VReg) (k : Nat) : List Instr :=
  [.vop (.sub .h8 .v5 v u), .vop (.add .h8 u u v),
    mulBy .sqrdmulh .v6 .v5 (at_ 0 (2 * k + 1)), mulBy .mul v .v5 (at_ 0 (2 * k)), mulBy .mls v .v6 qLane]

/-- The layers with `len = 32` and `64` (`d = 2` and `4`). -/
def columnLayer (d : Nat) : List Instr :=
  (List.range 8).flatMap fun n => columnButterfly (up d n) (lo d n) (16 / d - 1 - n / d)

/-- The last layer. -/
def lastLayer : List Instr :=
  (List.range 8).flatMap fun n =>
    let u := up 8 n
    let v := lo 8 n
    columnButterfly u v 1 ++
      [mulBy .sqrdmulh .v6 u (.lane .v0 1), mulBy .mls u .v6 qLane]

/-- The last four layers of the vectors `j, j + 2, …, j + 30`. -/
def column (j : Nat) : List Instr :=
  ((List.range 16).map fun i => ldv (V (16 + i)) (2 * i + j)) ++
    (if j = 0 then [row .v7 10] else []) ++
    scaleLayer (j = 0) ++ columnLayer 2 ++ columnLayer 4 ++ lastLayer ++
    (List.range 16).map fun i => stv (V (16 + i)) (2 * i + j)

/-- The code in the order of the algorithm. -/
def plain : List Instr :=
  [row .v0 0, row .v1 1, row .v2 2, row .v3 3, row .v6 4] ++ stagger 12 ((List.range 16).map turn) ++
    [row .v0 5, row .v1 6, row .v2 7, row .v3 8, row .v4 9] ++ column 0 ++ column 1


/-- The order the instructions run in (`schedule`), found by timing many on Neoverse cores. -/
def order : List Nat :=
  [5, 5, 44, 18, 40, 16, 7, 4, 6, 0, 47, 18, 19, 43, 4, 3, 0, 0, 12, 35, 10, 31, 1, 0, 466, 0, 11, 33, 0, 33, 11,
    0, 4, 3, 9, 10, 19, 27, 17, 0, 38, 26, 10, 33, 1, 0, 0, 23, 8, 9, 0, 0, 10, 0, 33, 18, 19, 29, 11, 11, 23, 55,
    25, 52, 0, 10, 23, 78, 23, 0, 0, 7, 7, 71, 7, 0, 0, 17, 0, 4, 2, 0, 2, 2, 12, 13, 3, 6, 0, 2, 10, 11, 12, 2,
    19, 0, 14, 12, 0, 2, 11, 9, 34, 1, 0, 12, 0, 27, 0, 7, 8, 0, 0, 4, 8, 3, 23, 8, 9, 23, 20, 10, 0, 16, 23, 24,
    25, 0, 0, 24, 35, 32, 8, 0, 0, 0, 38, 0, 35, 7, 5, 18, 9, 10, 0, 18, 16, 9, 9, 54, 21, 51, 0, 0, 21, 21, 0, 6,
    74, 0, 18, 70, 0, 0, 1, 3, 2, 303, 14, 2, 0, 1, 4, 1, 12, 10, 5, 2, 0, 9, 0, 9, 10, 12, 17, 0, 0, 11, 11, 0,
    34, 0, 7, 0, 0, 0, 9, 0, 4, 23, 3, 5, 3, 0, 6, 25, 7, 21, 8, 1, 25, 8, 15, 0, 15, 22, 0, 22, 0, 22, 33, 0, 0,
    28, 38, 36, 4, 5, 19, 20, 0, 5, 19, 8, 0, 0, 22, 7, 7, 22, 0, 6, 49, 0, 19, 45, 0, 73, 0, 1, 16, 2, 67, 0, 8,
    2, 13, 0, 0, 0, 13, 11, 13, 2, 0, 0, 0, 2, 9, 202, 10, 12, 17, 1, 1, 0, 10, 10, 1, 1, 1, 1, 0, 29, 5, 4, 7, 23,
    0, 2, 4, 2, 1, 5, 0, 23, 5, 19, 0, 5, 0, 22, 15, 5, 0, 20, 11, 0, 42, 40, 19, 4, 31, 5, 18, 0, 25, 5, 17, 0, 0,
    6, 7, 0, 6, 6, 13, 0, 51, 0, 48, 9, 0, 1, 14, 2, 15, 15, 15, 0, 68, 8, 2, 64, 0, 0, 0, 10, 2, 0, 0, 0, 2, 6, 7,
    2, 1, 6, 0, 13, 6, 1, 6, 8, 1, 11, 1, 0, 104, 0, 6, 3, 3, 3, 26, 0, 4, 4, 2, 19, 1, 0, 4, 5, 6, 0, 0, 5, 14, 0,
    11, 47, 0, 11, 13, 42, 17, 4, 17, 0, 17, 6, 4, 28, 16, 0, 23, 0, 6, 7, 0, 6, 0, 0, 9, 71, 0, 1, 2, 7, 8, 65, 0,
    13, 9, 14, 0, 0, 12, 12, 1, 45, 4, 0, 0, 9, 1, 0, 48, 0, 2, 2, 5, 1, 5, 41, 2, 5, 2, 0, 4, 1, 34, 1, 8, 8, 6,
    3, 31, 4, 0, 26, 0, 2, 1, 24, 0, 0, 0, 0, 19, 0, 17, 0, 15, 0, 1, 0, 0, 0, 0, 0, 1, 2, 0, 3, 3, 2, 0, 0, 1, 1,
    3, 2, 1, 5, 5, 7, 1, 4, 1, 1, 1, 1, 5, 5, 7, 1, 4, 1, 1, 1, 1, 1, 4, 4, 6, 4, 1, 1, 1, 1, 5, 5, 0, 6, 0, 3, 0,
    0, 0, 0, 4, 4, 6, 4, 0, 0, 0, 0, 0, 4, 4, 6, 0, 3, 0, 0, 0, 0, 0, 3, 3, 5, 3, 0, 0, 0, 0, 4, 4, 5, 0, 0, 0, 0,
    0, 1, 1, 2, 0, 0, 1, 1, 2, 0, 0, 1, 1, 0, 0, 0, 1, 1, 2, 0, 0, 1, 1, 2, 0, 0, 1, 1, 0, 0, 0, 1, 1, 2, 0, 0, 1,
    1, 0, 0, 0, 1, 1, 2, 0, 0, 1, 1, 2, 0, 0, 1, 1, 2, 0, 0, 1, 1, 0, 1, 0, 1, 1, 2, 0, 0, 1, 1, 2, 0, 0, 1, 1, 2,
    0, 0, 1, 1, 2, 0, 0, 3, 3, 4, 0, 0, 55, 70, 0, 0, 3, 3, 4, 42, 0, 55, 0, 47, 60, 0, 0, 3, 3, 36, 4, 0, 46, 0,
    39, 0, 49, 0, 3, 3, 4, 28, 0, 37, 0, 31, 0, 39, 0, 3, 3, 4, 21, 0, 28, 0, 23, 0, 18, 28, 0, 3, 3, 4, 0, 19, 0,
    15, 0, 19, 0, 3, 3, 4, 7, 0, 10, 0, 7, 0, 9, 0, 9, 9, 10, 0, 2, 4, 0, 2, 0, 2, 2, 6, 6, 7, 0, 1, 0, 0, 0, 0, 0,
    4, 4, 5, 0, 0, 0, 0, 0, 4, 4, 5, 0, 0, 0, 0, 0, 4, 4, 5, 0, 0, 0, 0, 0, 4, 4, 0, 0, 0, 0, 0, 0, 4, 4, 0, 0, 3,
    0, 0, 0, 4, 4, 5, 0, 0, 0, 0, 0, 4, 4, 0, 4, 0, 0, 0, 0, 1, 1, 2, 0, 0, 1, 1, 2, 0, 0, 1, 1, 2, 0, 0, 1, 1, 2,
    0, 0, 1, 1, 2, 0, 0, 1, 1, 2, 0, 0, 1, 1, 2, 0, 0, 1, 1, 2, 0, 0, 1, 1, 2, 0, 0, 1, 1, 2, 0, 0, 1, 1, 2, 0, 0,
    1, 1, 2, 0, 0, 1, 1, 2, 0, 0, 1, 1, 2, 0, 0, 1, 1, 2, 0, 0, 1, 1, 2, 0, 0, 3, 3, 4, 0, 0, 55, 0, 0, 3, 3, 4,
    42, 0, 0, 47, 0, 0, 3, 3, 36, 4, 0, 0, 39, 0, 0, 0, 2, 2, 28, 3, 0, 31, 0, 0, 3, 3, 4, 0, 25, 0, 0, 0, 0, 2, 2,
    3, 0, 13, 16, 0, 0, 3, 3, 4, 8, 0, 0, 8, 0, 0, 4, 0, 0, 0, 2, 1]

def body : List Instr := schedule order plain

/-- The function `vg_mlkem16_inv_ntt`. -/
def code : Prog isa := .block (.adrSym .x2 name :: body)

end VG.Impl.MlKem.AArch64.Ntt16.Inverse
