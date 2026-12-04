module

public import VerifiedGarbage.Impl.MlDsa.AArch64.Sign.Frag
public import VerifiedGarbage.Impl.MlDsa.AArch64.Optimized.Small
public import VerifiedGarbage.Spec.MlDsa

/-!
# ML-DSA signing on AArch64: multiplying by the challenge

`c · s` of a secret polynomial `s` with small coefficients is the sum of
windows of its table (`Optimized/Small.lean`): `windowsAt` writes the windows'
offsets to 244 bytes at `sc oPS`, which stay there while an attempt is checked.
-/

@[expose] public section

namespace VG.Impl.MlDsa.AArch64.Sign
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Impl.MlDsa.AArch64.Call

/-- The constant added to the coefficients in a table. -/
def tabBias (p : Params) : Nat := if p.η = 2 then 5 else 11

/-- The table of the polynomial packed at `v` to `t`. -/
def smallTableAt (p : Params) (v t : Ptr) : Prog isa :=
  callAt (if p.η = 2 then "vg_mldsa_small_table2" else "vg_mldsa_small_table4") (Optimized.Small.smallTable p.η)
    [(.x0, .ptr v), (.x1, .ptr t)]

/-- The offsets of the windows of the challenge at `c`. -/
def windowsAt (c : Ptr) : Prog isa :=
  callAt "vg_mldsa_windows" Optimized.Small.windows [(.x0, .ptr c), (.x1, .ptr (sc oPS))]

/-- The arguments of `vg_mldsa_sum_windows`. -/
abbrev sumWindowsArgs (p : Params) (f t : Ptr) : List (Reg × Arg) :=
  [(.x0, .ptr f), (.x1, .ptr (sc oPS)), (.x2, .ptr t), (.x3, .imm p.τ), (.x4, .imm (255 / (2 * tabBias p))),
    (.x5, .imm (tabBias p * p.τ))]

/-- `f ← c · s`, as signed coefficients, for the table of `s` at `t`. -/
def sumWindowsAt (p : Params) (f t : Ptr) : Prog isa :=
  callAt "vg_mldsa_sum_windows" Optimized.Small.sumWindows (sumWindowsArgs p f t)

end VG.Impl.MlDsa.AArch64.Sign
