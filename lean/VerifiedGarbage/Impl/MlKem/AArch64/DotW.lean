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

/-- The products of the pairs of one term, accumulated. -/
def termW (bf bg : Reg) (fg : Nat × Nat) : List Instr :=
 ptrTo .x1 bf fg.1 ++ ptrTo .x2 bg fg.2 ++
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
def bumpW : List Instr :=
 [.addImm .x .x0 .x0 32,.addImm .x .x3 .x3 32,.addImm .x .x12 .x12 32,.subImm .x .x11 .x11 1]
def bodyW (bf bg : Reg) (terms : List (Nat × Nat)) : List Instr :=
 clearW ++ terms.flatMap (termW bf bg) ++ [.ldrq .v18 .x3 0,.ldrq .v28 .x3 16] ++
 finishR .v21 .v22 .v23 .v18 .v24 ++ finishR .v25 .v26 .v27 .v28 .v24 ++ storeW ++ bumpW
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
