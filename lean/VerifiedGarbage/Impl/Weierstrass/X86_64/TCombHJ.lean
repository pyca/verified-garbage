module

public import VerifiedGarbage.Impl.Weierstrass.X86_64.TCombGeneral
public import VerifiedGarbage.Impl.Weierstrass.X86_64.TCombJ

/-!
# Hamburg's signed comb with XYZZ mixed additions and doublings

The signed comb of `Impl/Weierstrass/X86_64/TCombGeneral.lean` (`combH`:
`J / s` combs of `w` teeth `s` bits apart in `s` rounds, its digits and
their entries selected and negated by `hdigit`, `selectL` and `hnegY`), but
for a curve with `a = -3`, with cheaper formulas in XYZZ coordinates
(`(X, Y, ZZ, ZZZ)` for `(X / ZZ, Y / ZZZ)`, `ZZ³ = ZZZ²`): `A` holds
`(X, Y, ZZ)` and `S.t5` holds `ZZZ`; each entry (affine) is added by the
mixed addition (`maddZ`: 8 products and 2 squares), and each round but the
first starts by doubling `A` (`dblZ`: 7 products and 2 squares). Both write
their `ZZZ` to `neg`, the negation's temporary, which is copied to `S.t5`
with `D` to `A`. The mixed addition fails for `A = O` and for equal points:
with two rounds, the sums never are but at the last addition, for two
scalars (`Proof/Weierstrass/HambSafeTwo.lean`), whose result the caller
sets. At the end, `A = (X·ZZZ : Y·ZZ : ZZ·ZZZ)` in projective coordinates,
with `Y = 1` where `Z = 0` (`outOpsZ`, `outFix`).
-/
@[expose] public section

namespace VG.Impl.Weierstrass

/-- `o = p + q` in XYZZ coordinates (`(X, Y, ZZ, ZZZ)` for `(X / ZZ, Y / ZZZ)`,
`ZZ³ = ZZZ²`) for an affine `q` (madd-2008-s: 8 products and 2 squares), with
`p = (X, Y, ZZ)`, `q = (x₂, y₂, ZZZ)` (`p`'s `ZZZ` in `q.z`), the sum's
`(X, Y, ZZ)` in `o` and its `ZZZ` in `S.t5`: `P = x₂ZZ - X`, `R = y₂ZZZ - Y`,
`X₃ = R² - P³ - 2XP²`, `Y₃ = R(XP² - X₃) - YP³`, `ZZ₃ = ZZ P²`,
`ZZZ₃ = ZZZ P³`. It fails for equal points, as `maddJ` does. -/
def maddZ (S : RcbSlots) (p q o : Pt) : List FOp :=
  [.mul S.t0 q.x p.z, .mul S.t1 q.y q.z, .sub S.t0 S.t0 p.x, .sub S.t1 S.t1 p.y, .mul S.t2 S.t0 S.t0,
    .mul S.t3 S.t0 S.t2, .mul S.t4 p.x S.t2, .mul o.z p.z S.t2, .mul S.t5 q.z S.t3, .mul o.x S.t1 S.t1,
    .sub o.x o.x S.t3, .sub o.x o.x S.t4, .sub o.x o.x S.t4, .sub S.t4 S.t4 o.x, .mul S.t4 S.t1 S.t4,
    .mul S.t3 p.y S.t3, .sub o.y S.t4 S.t3]

/-- `o = 2p` in XYZZ coordinates for a curve with `a = -3` (dbl-2008-s-1:
7 products and 2 squares), `p = (X, Y, ZZ)` and its `ZZZ` in `q.z` (`q.x`,
`q.y` not read), the double's `(X, Y, ZZ)` in `o` and its `ZZZ` in `S.t5`:
`U = 2Y`, `V = U²`, `W = UV`, `S = XV`, `M = 3(X - ZZ)(X + ZZ)`,
`X₃ = M² - 2S`, `Y₃ = M(S - X₃) - WY`, `ZZ₃ = V ZZ`, `ZZZ₃ = W ZZZ`. -/
def dblZ (S : RcbSlots) (p q o : Pt) : List FOp :=
  [.add S.t0 p.y p.y, .mul S.t1 S.t0 S.t0, .mul S.t2 S.t0 S.t1, .mul S.t3 p.x S.t1, .sub S.t4 p.x p.z,
    .add o.x p.x p.z, .mul S.t4 S.t4 o.x, .add o.x S.t4 S.t4, .add S.t4 o.x S.t4, .mul o.z S.t1 p.z,
    .mul S.t5 S.t2 q.z, .mul o.x S.t4 S.t4, .sub o.x o.x S.t3, .sub o.x o.x S.t3, .sub S.t3 S.t3 o.x,
    .mul S.t3 S.t4 S.t3, .mul S.t2 S.t2 p.y, .sub o.y S.t3 S.t2]

/-- `o = 2p` in XYZZ coordinates for any `a` (dbl-2008-s-1 with `a` read from
`S.a`: 6 products and 4 squares), `p = (X, Y, ZZ)` and its `ZZZ` in `q.z`, the
double's `(X, Y, ZZ)` in `o` and its `ZZZ` in `S.t5`: `U = 2Y`, `V = U²`,
`W = UV`, `S = XV`, `M = 3X² + a ZZ²`, `X₃ = M² - 2S`, `Y₃ = M(S - X₃) - WY`,
`ZZ₃ = V ZZ`, `ZZZ₃ = W ZZZ`. -/
def dblZA (S : RcbSlots) (p q o : Pt) : List FOp :=
  [.add S.t0 p.y p.y, .mul S.t1 S.t0 S.t0, .mul S.t2 S.t0 S.t1, .mul S.t3 p.x S.t1,
    .mul S.t4 p.x p.x, .add o.x S.t4 S.t4, .add S.t4 o.x S.t4, .mul o.y p.z p.z, .mul o.y S.a o.y,
    .add S.t4 S.t4 o.y, .mul o.z S.t1 p.z, .mul S.t5 S.t2 q.z, .mul o.x S.t4 S.t4,
    .sub o.x o.x S.t3, .sub o.x o.x S.t3, .sub S.t3 S.t3 o.x, .mul S.t3 S.t4 S.t3,
    .mul S.t2 S.t2 p.y, .sub o.y S.t3 S.t2]

end VG.Impl.Weierstrass

namespace VG.Impl.Weierstrass.X86_64.TCombCfg

open VG.X86_64 VG.Impl.Mont VG.Impl.Mont.X86_64 VG.Impl.Weierstrass

variable (K : TCombCfg)

/-- The slots of the XYZZ formulas: the comb's, but `neg` for the temporary
`t5`, where they write the result's `ZZZ`. -/
def SZ : RcbSlots := { K.S with t5 := K.neg }

/-- The entry, with `A`'s `ZZZ` (in `S.t5`) for its `z`. -/
def EZ : Pt := ⟨K.E.x, K.E.y, K.S.t5⟩

/-- `A`'s `ZZZ` (in `S.t5`) as the second point's `z` of the doubling. -/
def AZ : Pt := ⟨K.A.x, K.A.y, K.S.t5⟩

/-- `A = D` and `ZZZ = neg`. -/
def copyZ : List Instr := copyPt K.M.n K.A K.D ++ copy K.M.n K.S.t5 K.neg

/-- Comb `rbx - 1` of round `i` (with `rbx` counting down): its entry,
negated if its top tooth is clear, added to `A` by the mixed addition into
`D` (and `neg`), then `A = D` (and `ZZZ = neg`) and `ZF` for `rbx = 0`. -/
def stepHJ (s i : Nat) : Prog isa :=
  .seq (.block ([.alu .sub .rbx (.imm 1)] ++ K.hdigit s i)) <|
  .seq K.selectL <|
  .seq (.block (K.hnegY s i)) <|
  .seq (fprogB K.M (maddZ K.SZ K.A K.EZ K.D)) <|
  .block (K.copyZ ++ [.alu .test .rbx (.reg .rbx)])

/-- The doubling's formulas: those for any `a` (`dblZA`) if `K.dblA`, else
those for `a = -3` (`dblZ`). -/
def dblZK (S : RcbSlots) (p q o : Pt) : List FOp := if K.dblA then dblZA S p q o else dblZ S p q o

/-- `A = 2 A`: the doubling into `D` (and `neg`), then `A = D` (and `ZZZ = neg`). -/
def dblHJ : Prog isa := .seq (fprogB K.M (K.dblZK K.SZ K.A K.AZ K.D)) (.block K.copyZ)

/-- The rounds `i - 1` down to `0`, each after a doubling: the `J / s` combs
of the round from the last down (`stepHJ`). -/
def roundsHJ (s : Nat) : Nat → Prog isa
  | 0 => .block []
  | i + 1 => .seq K.dblHJ <| .seq (.block [.mov32 .rbx (.imm (BitVec.ofNat 32 (K.J / s)))]) <|
      .seq (.loop (K.stepHJ s i) .ne) (roundsHJ s i)

/-- `A = (X·ZZZ : Y·ZZ : ZZ·ZZZ)`, through `t0`. -/
def outOpsZ : List FOp := [.mul K.A.x K.A.x K.S.t5, .mul K.A.y K.A.y K.A.z, .mul K.A.z K.A.z K.S.t5]

/-- The signed comb: `A` the entry of the last comb of round `s - 1` (affine,
so `ZZ = ZZZ = 1`), the others added from the last down, each later round
adding its combs' entries to `A` doubled; then `A` in projective
coordinates (`outOpsZ`), with `Y = 1` where `Z = 0` (`outFix`). -/
def combHJ (s : Nat) : Prog isa :=
  .seq (.block ([.mov32 .rbx (.imm (BitVec.ofNat 32 (K.J / s - 1)))] ++ K.hdigit s (s - 1))) <|
  .seq K.selectL <|
  .seq (.block (K.hnegY s (s - 1) ++ copyPt K.M.n K.A K.E ++ copy K.M.n K.S.t5 K.E.z)) <|
  .seq (.loop (K.stepHJ s (s - 1)) .ne) <|
  .seq (K.roundsHJ s (s - 1)) <|
  .seq (fprogB K.cold K.outOpsZ) (.block K.outFix)

/-! ## A narrower top comb

The combs of `K` are the `J / s` full ones, of `K.w` teeth; above them, a top
comb of `t` teeth (#7307's `HambShort`), its table of `2^(t - 1)` entries at
the static `tsym`. Its configuration (`topCfg`) is `K`'s with `t` teeth, its
bits from the top comb's first, and its table at `tsym`: with `rbx = 0`, its
digit, selection and negation (`hdigit`, `selectL`, `hnegY`) are the top
comb's. -/

/-- The top comb's configuration: `t` teeth, one comb a round (`J = s`, its `t s`
bits), its bits from the top comb's (`J / s` full combs of `w s` bits below
it), its table at `tsym`. -/
def topCfg (s t : Nat) (tsym : String) : TCombCfg :=
  { K with w := t, J := s, kbytes := t * s, bits := K.bits + K.J / s * (K.w * s), tsym := tsym }

/-- The top comb of round `i` (`Kt`, `rbx = 0`): its entry, negated if its top tooth
is clear, added to `A` by the mixed addition, then `A = D` (and `ZZZ = neg`). -/
def stepTop (Kt : TCombCfg) (s i : Nat) : Prog isa :=
  .seq (.block ([.mov32 .rbx (.imm 0)] ++ Kt.hdigit s i)) <|
  .seq Kt.selectL <|
  .seq (.block (Kt.hnegY s i)) <|
  .seq (fprogB K.M (maddZ K.SZ K.A K.EZ K.D)) <|
  .block K.copyZ

/-- `roundsHJ` with a top comb (`Kt`): each round, after its doubling, adds the
top comb's entry, then the `J / s` full combs' from the last down. -/
def roundsHJT (Kt : TCombCfg) (s : Nat) : Nat → Prog isa
  | 0 => .block []
  | i + 1 => .seq K.dblHJ <| .seq (K.stepTop Kt s i) <|
      .seq (.block [.mov32 .rbx (.imm (BitVec.ofNat 32 (K.J / s)))]) <|
      .seq (.loop (K.stepHJ s i) .ne) (roundsHJT Kt s i)

/-- The signed comb with a top comb (`Kt`): `A` the top comb's entry of round
`s - 1`, then the full combs' from the last down, each later round adding the
top comb's entry and then the full combs' to `A` doubled; then `A` in
projective coordinates (`outOpsZ`, `outFix`). -/
def combHJT (Kt : TCombCfg) (s : Nat) : Prog isa :=
  .seq (.block ([.mov32 .rbx (.imm 0)] ++ Kt.hdigit s (s - 1))) <|
  .seq Kt.selectL <|
  .seq (.block (Kt.hnegY s (s - 1) ++ copyPt K.M.n K.A K.E ++ copy K.M.n K.S.t5 K.E.z ++
    [.mov32 .rbx (.imm (BitVec.ofNat 32 (K.J / s)))])) <|
  .seq (.loop (K.stepHJ s (s - 1)) .ne) <|
  .seq (K.roundsHJT Kt s (s - 1)) <|
  .seq (fprogB K.cold K.outOpsZ) (.block K.outFix)

end VG.Impl.Weierstrass.X86_64.TCombCfg
