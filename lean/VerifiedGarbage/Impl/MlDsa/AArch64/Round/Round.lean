module

public import VerifiedGarbage.Impl.MlDsa.AArch64.Arith.Common

/-!
# ML-DSA on AArch64: `vg_mldsa_norm_lt`, and the constants of `Decompose`

`vg_mldsa_norm_lt(f = x0, bound = w1)` compares 16 coefficients at a time. A
coefficient `a < q` is out of bounds if `bound ≤ a ≤ q - bound`, which is
`(a - bound) mod 2³² ≤ q - 2 bound`: so `normLt` takes the minimum of
`(a - bound) mod 2³²` over all coefficients, with four lanes in each of
`v2`–`v5`, and compares it with `q - 2 bound` in 64 bits.

`Decompose` divides by `2γ₂` with a high multiplication (`sqdmulh`) and a
rounding shift: `f = ⌊(⌊a M / 2³¹⌋ + 2^(S-1)) / 2^S⌋` for `(M, S)` =
`(1074791425, 18)` if `γ₂ = (q - 1)/32` and `(1477838209, 17)` if
`γ₂ = (q - 1)/88` (`dMul`, `dShift`), which is `⌊(a + γ₂ - 1)/(2γ₂)⌋` for every
`-4096 ≤ a ≤ q + 4095`; then `r₁` is `f mod m` for
`m = (q - 1)/(2γ₂)` (`dMod`: 16 or 44). `γ₂` is a public argument: a
function that takes it zero-extends it (`zext`: it is a `u32`), compares it
with `(q - 1)/32` and branches on it once (`onGamma`).
-/

@[expose] public section

namespace VG.Impl.MlDsa.AArch64.Round

open VG.AArch64
open VG.Impl.MlKem.AArch64 (mov csub)
open VG.Impl.MlDsa.AArch64.Arith (movW qNat)

/-! ## `Decompose` -/

/-- The values of `γ₂`: `(q - 1)/32` and `(q - 1)/88`. -/
def g32 : Nat := 261888
def g88 : Nat := 95232

/-- The multiplier `M`. -/
def dMul (g : Nat) : Nat := if g = 261888 then 1074791425 else 1477838209

/-- The shift `S`. -/
def dShift (g : Nat) : Nat := if g = 261888 then 18 else 17

/-- `m = (q - 1)/(2γ₂)`. -/
def dMod (g : Nat) : Nat := if g = 261888 then 16 else 44

/-- The branch on `γ₂` (in `gr`, zero-extended), through `t`: `arm g32` if
it is `(q - 1)/32`, else `arm g88`. -/
def onGamma (gr t : Reg) (arm : Nat → Prog isa) : Prog isa :=
  .seq (.block (movW t (BitVec.ofNat 32 g32) ++ ([.sub .x t gr t] : List Instr))) (.ite (.zero .x t) (arm g32) (arm g88))

/-- `γ₂` in `gr` zero-extended first, then `main`. -/
def zext (gr : Reg) (main : Prog isa) : Prog isa := .seq (.block [.addImm .w gr gr 0]) main

/-! ## `normLt` -/

/-- Coefficients `4i` to `4i + 3`, into the minimum `m`. -/
def nlGroup (i : Nat) (m : VReg) : List Instr :=
  [.ldrq .v0 .x0 (16 * i), .vop (.sub .s4 .v0 .v0 .v1), .vop (.umin m m .v0)]

def nlBody : List Instr :=
  nlGroup 0 .v2 ++ nlGroup 1 .v3 ++ nlGroup 2 .v4 ++ nlGroup 3 .v5 ++
    ([.addImm .x .x0 .x0 64, .subImm .x .x11 .x11 1] : List Instr)

/-- The minima of the even and the odd lanes of `v2`. -/
def nlFold : List Instr :=
  [.vop (.perm .uzp1 .s4 .v0 .v2 .v2), .vop (.perm .uzp2 .s4 .v3 .v2 .v2), .vop (.umin .v2 .v0 .v3)]

def normLt : Prog isa :=
  .seq (.block (movW .x9 (BitVec.ofNat 32 qNat) ++ ([.addImm .w .x1 .x1 0, .movz .x .x11 16 0] : List Instr) ++
      ([.vop (.dup .s4 .v1 .x1), .vop (.movi0 .v0), .vop (.not .v2 .v0), .vop (.not .v3 .v0), .vop (.not .v4 .v0),
        .vop (.not .v5 .v0)] : List Instr)))
    (.seq (.loop (.block nlBody) (.nonzero .x .x11))
      (.block (([.vop (.umin .v2 .v2 .v3), .vop (.umin .v4 .v4 .v5), .vop (.umin .v2 .v2 .v4)] : List Instr) ++ nlFold ++
        nlFold ++ ([.umov .w .x10 .v2 0, .sub .x .x9 .x9 .x1, .sub .x .x9 .x9 .x1, .sub .x .x9 .x9 .x10,
          .lsr .x .x0 .x9 63] : List Instr))))

end VG.Impl.MlDsa.AArch64.Round
