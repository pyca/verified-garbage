module

public import VerifiedGarbage.Impl.Weierstrass.AArch64.TCombGeneral
public import VerifiedGarbage.Impl.Weierstrass.AArch64.TCombJ
public import VerifiedGarbage.Impl.Weierstrass.XyzzIP

/-!
# Hamburg's signed comb with XYZZ additions, on AArch64: its steps

What the signed combs with one XYZZ accumulator (`(X, Y, ZZ)` in `A`, `ZZZ` in `D.x`) share
(`TCombLoop.lean`, `TCombHW.lean`), their digits and entries those of
`Impl/Weierstrass/AArch64/TCombGeneral.lean`: each entry (affine) is added in place by the
incomplete mixed addition (`maddZIP`, madd-2008-s, any `a`), and a round starts by doubling the
accumulator (`dblZAIP`, dbl-2008-s-1, `a` at `S.a`). The mixed addition fails for `A = O` and for
equal points, which the caller's scalars rule out. At the end, `A = (X·ZZZ : Y·ZZ : ZZ·ZZZ)` in
homogeneous coordinates (`ztohIP`), with `Y = 1` where `Z = 0` (`outFix`).

A narrower top comb of `t` teeth may follow the full combs of `w`: its row follows theirs in the
same table. Read in rows of the top comb's `2^(t - 1)` entries, it is row `(J / s) 2^(w - t)`
(`topRow`). Its configuration (`topCfg`) is the full combs' with `t` teeth and its bits past
theirs: its digit and its sign read the bits with `x19 = 0`, and its selection the table's row
`x19 = topRow`.
-/

@[expose] public section

namespace VG.Impl.Weierstrass.AArch64.TCombCfg

open VG.AArch64 VG.Impl.Mont VG.Impl.Mont.AArch64 VG.Impl.Weierstrass

variable (K : TCombCfg)

/-- The accumulator's `ZZZ`: `D.x`, which nothing else of the comb writes. -/
def zzz : Nat := K.D.x

/-- `A = A + E` in place, `E` affine, by the incomplete mixed addition. -/
def maddHJ : Prog isa := fprogB K.M (maddZIP K.S K.A K.E K.zzz) true

/-- `A = 2 A` in place, by the doubling for any `a`. -/
def dblHJ : Prog isa := fprogB K.M (dblZAIP K.S K.A K.zzz) true

/-- The top comb's configuration: `t` teeth, one comb a round (`J = s`, its `t s` bits),
its bits past the `J / s` full combs' `w s` each, the same table. -/
def topCfg (s t : Nat) : TCombCfg :=
  { K with w := t, J := s, kbytes := t * s, bits := K.bits + K.J / s * (K.w * s) }

/-- The top comb's row, in rows of its `2^(t - 1)` entries: past the `J / s` full combs'
rows of `2^(w - 1)`. -/
def topRow (s t : Nat) : Nat := K.J / s * 2 ^ (K.w - t)

/-- The top comb's entry of round `i`, negated if its top tooth is clear, in `E`: its digit
and sign from its bits (`x19 = 0`), its entry from row `topRow` (`x19`). -/
def topEntry (s t i : Nat) : Prog isa :=
  .seq (.block ([.movz .x .x19 0 0] ++ (K.topCfg s t).hdigit s i ++
    [.movz .x .x19 (BitVec.ofNat 16 (K.topRow s t)) 0])) <|
  .seq (K.topCfg s t).selectL <|
  .block ([.movz .x .x19 0 0] ++ (K.topCfg s t).hnegY s i)

end VG.Impl.Weierstrass.AArch64.TCombCfg
