module

public import VerifiedGarbage.Impl.Weierstrass.X86_64.TCombGeneral
public import VerifiedGarbage.Impl.Weierstrass.X86_64.TCombJ

/-!
# Hamburg's signed comb with Jacobian mixed additions and doublings

The signed comb of `Impl/Weierstrass/X86_64/TCombGeneral.lean` (`combH`:
`J / s` combs of `w` teeth `s` bits apart in `s` rounds, its digits and
their entries selected and negated by `hdigit`, `selectL` and `hnegY`), but
for a curve with `a = -3`, with the cheaper formulas of
`Impl/Weierstrass/X86_64/TCombJ.lean`: `A` holds a Jacobian triple, each
entry (affine) is added by the mixed addition (`maddJ`: 8 products and 3
squares), and each round but the first starts by doubling `A` (`dblJ`: 3
products and 5 squares). The mixed addition fails for `A = O` and for
equal points: with two rounds, the sums never are but at the last
addition, for two scalars (`Proof/Weierstrass/HambSafeTwo.lean`), whose result
the caller sets. At the end, `A = (XZ : Y : Z³)` in projective coordinates,
with `Y = 1` where `Z = 0` (`outFix`, `outOps`).
-/

@[expose] public section

namespace VG.Impl.Weierstrass.X86_64.TCombCfg

open VG.X86_64 VG.Impl.Mont VG.Impl.Mont.X86_64 VG.Impl.Weierstrass

variable (K : TCombCfg)

/-- Comb `rbx - 1` of round `i` (with `rbx` counting down): its entry,
negated if its top tooth is clear, added to `A` by the mixed addition into
`D`, then `A = D` and `ZF` for `rbx = 0`. -/
def stepHJ (s i : Nat) : Prog isa :=
  .seq (.block ([.alu .sub .rbx (.imm 1)] ++ K.hdigit s i)) <|
  .seq K.selectL <|
  .seq (.block (K.hnegY s i)) <|
  .seq (fprogB K.M (maddJ K.S K.A K.E K.D)) <|
  .block (copyPt K.M.n K.A K.D ++ [.alu .test .rbx (.reg .rbx)])

/-- `A = 2 A`: the doubling into `D`, then `A = D`. -/
def dblHJ : Prog isa := .seq (fprogB K.M (dblJ K.S K.A K.D)) (.block (copyPt K.M.n K.A K.D))

/-- The rounds `i - 1` down to `0`, each after a doubling: the `J / s` combs
of the round from the last down (`stepHJ`). -/
def roundsHJ (s : Nat) : Nat → Prog isa
  | 0 => .block []
  | i + 1 => .seq K.dblHJ <| .seq (.block [.mov32 .rbx (.imm (BitVec.ofNat 32 (K.J / s)))]) <|
      .seq (.loop (K.stepHJ s i) .ne) (roundsHJ s i)

/-- The signed comb: `A` the entry of the last comb of round `s - 1` (affine,
so a Jacobian triple), the others added from the last down, each later round
adding its combs' entries to `A` doubled; then `A` in projective
coordinates (`outFix`, `outOps`, as `combJ0`). -/
def combHJ (s : Nat) : Prog isa :=
  .seq (.block ([.mov32 .rbx (.imm (BitVec.ofNat 32 (K.J / s - 1)))] ++ K.hdigit s (s - 1))) <|
  .seq K.selectL <|
  .seq (.block (K.hnegY s (s - 1) ++ copyPt K.M.n K.A K.E)) <|
  .seq (.loop (K.stepHJ s (s - 1)) .ne) <|
  .seq (K.roundsHJ s (s - 1)) <|
  .seq (.block K.outFix) (fprogB K.cold K.outOps)

end VG.Impl.Weierstrass.X86_64.TCombCfg
