module
public import VerifiedGarbage.Impl.MlKem.AArch64.Ntt
public import VerifiedGarbage.Impl.MlKem.AArch64.Top

/-!
# ML-KEM on AArch64: the fused dot product of polynomials stored with 16 bits

`dotW bo bf bg out terms` is the sum of the products `f ×_T g` of `terms`, for
polynomials stored with 16-bit coefficients: each iteration takes 16 coefficients (8 pairs) of each
polynomial (the first of each term at `bf` plus its offset, the second at
`bg` plus its offset), two vectors, splits them into the even and odd coefficients of
the pairs (UZP1, UZP2 of halfwords), and accumulates the products of pairs
`0 … 3` (SMLAL) and `4 … 7` (SMLAL2) in words: `v21`–`v23` and
`v25`–`v27`. The second polynomials are as the NTT leaves them, signed. Each group is reduced
(`finishR`), narrowed to
halfwords (UZP1) and interleaved (ZIP1, ZIP2) into 16 output coefficients, at `bo + out`.
-/

@[expose] public section

namespace VG.Impl.MlKem.AArch64.DotW

open VG.AArch64 VG.Impl.MlKem.AArch64

/-- The products of the pairs of one term, accumulated: its polynomials are at `x1` and `x2`, but for `x12`. -/
def termW : List Instr :=
 [.add .x .x1 .x1 .x12,.add .x .x2 .x2 .x12,
 .ldrq .v0 .x1 0,.ldrq .v1 .x1 16,.ldrq .v4 .x2 0,.ldrq .v5 .x2 16,
 .vop (.perm .uzp1 .h8 .v6 .v0 .v1),.vop (.perm .uzp2 .h8 .v7 .v0 .v1),
 .vop (.perm .uzp1 .h8 .v19 .v4 .v5),.vop (.perm .uzp2 .h8 .v20 .v4 .v5),
 .vop (.smlalH false .v21 .v6 .v19),.vop (.smlalH true .v25 .v6 .v19),
 .vop (.smlalH false .v22 .v7 .v20),.vop (.smlalH true .v26 .v7 .v20),
 .vop (.smlalH false .v23 .v6 .v20),.vop (.smlalH true .v27 .v6 .v20),
 .vop (.smlalH false .v23 .v7 .v19),.vop (.smlalH true .v27 .v7 .v19)]
/-- `a + b · γ` and `c`, reduced to signed representatives of 13 bits, with the temporary `t`. -/
def finishR (a b c g t : VReg) : List Instr :=
 [.vop (.sqdmulh t b .v17),.vop (.mls b t .v16),.vop (.mla a b g),
 .vop (.sqdmulh t a .v17),.vop (.mls a t .v16),
 .vop (.sqdmulh t c .v17),.vop (.mls c t .v16)]
def clearW : List Instr :=
 [.vop (.movi0 .v21),.vop (.movi0 .v22),.vop (.movi0 .v23),
 .vop (.movi0 .v25),.vop (.movi0 .v26),.vop (.movi0 .v27)]
def storeW : List Instr :=
 [.vop (.perm .uzp1 .h8 .v0 .v21 .v25),.vop (.perm .uzp1 .h8 .v1 .v23 .v27),
 .vop (.perm .zip1 .h8 .v2 .v0 .v1),.vop (.perm .zip2 .h8 .v3 .v0 .v1),
 .strq .v2 .x0 0,.strq .v3 .x0 16]
/-- What an iteration does after its terms. -/
def restW : List Instr :=
 [.ldrq .v18 .x3 0,.ldrq .v28 .x3 16] ++
 finishR .v21 .v22 .v23 .v18 .v24 ++ finishR .v25 .v26 .v27 .v28 .v24 ++ storeW
def bumpW : List Instr :=
 [.addImm .x .x0 .x0 32,.addImm .x .x3 .x3 32,.addImm .x .x12 .x12 32,.subImm .x .x11 .x11 1]
/-- The pieces of an iteration that `order` puts in another order, in the order of the algorithm: each a single
instruction, or a whole `ptrTo`, whose length depends on the offset. -/
def pieces (bf bg : Reg) (terms : List (Nat × Nat)) : List (List Instr) :=
 clearW.map ([·]) ++
 terms.flatMap (fun fg => ptrTo .x1 bf fg.1 :: ptrTo .x2 bg fg.2 :: termW.map ([·])) ++
 restW.map ([·])
/-- The pieces `ps` in another order: each `k` of `ks` takes the next from the `k`th place of those that remain. -/
def arrange : List Nat → List (List Instr) → List Instr
  | [], ps => ps.flatten
  | k :: ks, ps =>
    match ps[k]? with
    | some p => p ++ arrange ks (ps.eraseIdx k)
    | none => ps.flatten
/-- The order of the pieces of an iteration over `n` products, found by timing many on Neoverse cores. -/
def order : Nat → List Nat
  | 3 =>
    [5, 2, 3, 4, 3, 3, 5, 1, 1, 58, 1, 3, 2, 5, 4, 13, 14, 1, 11, 11, 2, 4, 4, 11, 10, 23, 1, 7, 3, 6, 2, 0, 1, 1,
     33, 14, 14, 5, 1, 0, 2, 1, 0, 0, 0, 3, 5, 6, 2, 3, 5, 3, 2, 2, 0, 0, 3, 1, 4, 9, 0, 5, 0, 1, 0, 4, 4, 4, 0, 3,
     0, 0, 1, 1, 1, 1, 1, 1, 1, 3, 0, 0, 0, 0, 0, 1]
  | 4 =>
    [5, 3, 84, 5, 1, 3, 0, 2, 4, 2, 3, 2, 2, 4, 14, 15, 13, 13, 0, 3, 1, 7, 12, 6, 1, 7, 0, 7, 3, 19, 57, 5, 17, 2,
     1, 2, 5, 0, 0, 11, 0, 6, 0, 10, 4, 8, 0, 6, 7, 19, 6, 18, 1, 2, 3, 2, 0, 3, 1, 0, 1, 9, 0, 8, 9, 5, 3, 6, 3, 3,
     2, 2, 5, 2, 2, 4, 1, 5, 10, 0, 1, 0, 2, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 1, 2]
  | _ => []
def bodyW (bf bg : Reg) (terms : List (Nat × Nat)) : List Instr :=
 arrange (order terms.length) (pieces bf bg terms) ++ bumpW
def dotW (bo bf bg : Reg) (out : Nat) (terms : List (Nat × Nat)) : Prog isa :=
 .seq (.block (ptrTo .x0 bo out ++ vconsts ++
 [.adrSym .x3 "VG_MLKEM_GAMMA",.movz .x .x11 16 0,.movz .x .x12 0 0]))
 (.loop (.block (bodyW bf bg terms)) (.nonzero .x .x11))

/-- The terms of a row of `k` products: the first factors `sf` bytes apart, the second `sg`. -/
def rowTerms (k sf sg : Nat) : List (Nat × Nat) := (List.range k).map fun j => (sf * j, sg * j)

/-- The name of the function of `rowCall k sf sg`. -/
def rowName (k sf sg : Nat) : String := s!"vg_mlkem_dot{k}_{sf}_{sg}"

/-- `dotW` of a row as a function: the first factors at `x13`, the second at `x14`, the result at `x15`.
It calls nothing and leaves `x30` alone, so it returns by `x30`. -/
def rowCall (k sf sg : Nat) : Prog isa := .call (rowName k sf sg) (dotW .x15 .x13 .x14 0 (rowTerms k sf sg))

/-- A row of `k` products by `rowCall`: the first factors at `bf + f0`, the second at `bg + g0`, the result at
`bo + out`. -/
def dotRow (bo bf bg : Reg) (out f0 g0 k sf sg : Nat) : Prog isa :=
  .seq (.block (ptrTo .x13 bf f0 ++ ptrTo .x14 bg g0 ++ ptrTo .x15 bo out)) (rowCall k sf sg)

/-- A row of `k` products, `terms`: inline (`dotW`) for `k = 3`, by `dotRow` otherwise. ML-KEM-768 keeps
the inline products, which measured faster on Apple's cores. -/
def rowDot (bo bf bg : Reg) (out f0 g0 k sf sg : Nat) (terms : List (Nat × Nat)) : Prog isa :=
  if k = 3 then dotW bo bf bg out terms else dotRow bo bf bg out f0 g0 k sf sg

end VG.Impl.MlKem.AArch64.DotW
