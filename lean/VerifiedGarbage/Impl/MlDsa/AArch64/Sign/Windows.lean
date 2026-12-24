module

public import VerifiedGarbage.Impl.MlDsa.AArch64.Sign.Sign
public import VerifiedGarbage.Impl.MlDsa.AArch64.Optimized.Small
public import VerifiedGarbage.Spec.MlDsa

/-!
# ML-DSA signing on AArch64: multiplying by the challenge

`c · s` of a secret polynomial `s` with small coefficients is the sum of
windows of its table (`Optimized/Small.lean`), which two polynomials share:
`s₁ ‖ s₂` are the polynomials `0`, …, `ℓ + k - 1`, and `2j` and `2j + 1` share
table `j`. `windowsAt` writes the windows' offsets to 244 bytes at `sc oPS`, and
what their sums start from to 512 bytes at `sc oWB`, which stay there while an
attempt is checked.
-/

@[expose] public section

namespace VG.Impl.MlDsa.AArch64.Sign
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Impl.MlDsa.AArch64.Call

/-- The largest value of a packed coefficient of `s₁` and `s₂`. -/
def tabMax (p : Params) : Nat := if p.η = 2 then 7 else 15

/-- What the windows' sums start from. -/
def oWB : Nat := oPS + 256

/-- The packed polynomial `g` of `s₁ ‖ s₂`. -/
abbrev skS (p : Params) (g : Nat) : Nat := 128 + sLen p * g

/-- Table `j`. -/
abbrev tabP (p : Params) (j : Nat) : Ptr := s1P p j

/-- Table `j`, of the polynomials `2j` and `2j + 1` (`2j` again after the last). -/
def smallTableAt (p : Params) (j : Nat) : Prog isa :=
  callAt (if p.η = 2 then "vg_mldsa_small_table2" else "vg_mldsa_small_table4") (Optimized.Small.smallTable p.η)
    [(.x0, .ptr (.x25, skS p (2 * j))), (.x1, .ptr (.x25, skS p (if 2 * j + 1 < p.ℓ + p.k then 2 * j + 1 else 2 * j))), (.x2, .ptr (tabP p j))]

/-- The offsets of the windows of the challenge at `c`, and what their sums start from. -/
def windowsAt (p : Params) (c : Ptr) : Prog isa :=
  callAt "vg_mldsa_windows" Optimized.Small.windows
    [(.x0, .ptr c), (.x1, .ptr (sc oPS)), (.x2, .ptr (sc oWB)), (.x3, .imm (4096 - p.η * p.τ)), (.x4, .imm (tabMax p - 2 * p.η))]

/-- The polynomial that `c` times polynomial `g` is written to. -/
abbrev prodP (g : Nat) : Ptr := pS (1 + g % 2)

/-- The products of `c` and the polynomials of table `j`. -/
def sumWindowsAt (p : Params) (j : Nat) : Prog isa :=
  callAt (if p.η = 2 then "vg_mldsa_sum_windows2" else "vg_mldsa_sum_windows4") (Optimized.Small.sumWindows p.η)
    [(.x0, .ptr t1P), (.x1, .ptr (sc oPS)), (.x2, .ptr (tabP p j)), (.x3, .imm (if p.η = 2 then (p.τ + 1) / 2 else p.τ)), (.x4, .imm 17), (.x5, .ptr (sc oWB))]

/-- `c` times polynomial `g` to `prodP g`: it is there already if `g` is odd. -/
def prodAt (p : Params) (g : Nat) : Prog isa :=
  if g % 2 = 0 then sumWindowsAt p (g / 2) else .block []

end VG.Impl.MlDsa.AArch64.Sign
