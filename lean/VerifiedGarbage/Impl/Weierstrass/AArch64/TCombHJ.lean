module

public import VerifiedGarbage.Impl.Weierstrass.AArch64.TCombGeneral
public import VerifiedGarbage.Impl.Weierstrass.AArch64.TCombJ
public import VerifiedGarbage.Impl.Weierstrass.XyzzIP

/-!
# Hamburg's signed comb with XYZZ additions and a narrower top comb, on AArch64

The signed comb of `Impl/Weierstrass/AArch64/TCombGeneral.lean` (`combH`: its digits, and
their entries selected and negated by `hdigit`, `selectL` and `hnegY`), in two rounds of
`J / s` full combs of `w` teeth and a top comb of `t` teeth (#7307's `HambShort`), with
one XYZZ accumulator (`(X, Y, ZZ)` in `A`, `ZZZ` in `D.x`), in place: each entry
(affine) is added by the incomplete mixed addition (`maddZIP`, madd-2008-s, any `a`),
and the second round starts by doubling the accumulator (`dblZAIP`, dbl-2008-s-1, `a` at
`S.a`). The mixed addition fails for `A = O` and for equal points: with two rounds and
`2^N < 2 n`, never but perhaps at the last addition, which the caller's scalars rule out
(`Proof/Weierstrass/HambTop.lean`). At the end, `A = (X·ZZZ : Y·ZZ : ZZ·ZZZ)` in
homogeneous coordinates (`ztohIP`), with `Y = 1` where `Z = 0` (`outFix`).

The top comb's row follows the full combs' rows in the same table: read in rows of the top
comb's `2^(t - 1)` entries, it is row `(J / s) 2^(w - t)` (`topRow`). Its configuration
(`topCfg`) is the full combs' with `t` teeth and its bits past theirs: its digit and its
sign read the bits with `x19 = 0`, and its selection the table's row `x19 = topRow`.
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

/-- Comb `x19 - 1` of round `i` (with `x19` counting down): its entry, negated if its top
tooth is clear, added to `A` in place. -/
def stepHJ (s i : Nat) : Prog isa :=
  .seq (.block (decCounter :: K.hdigit s i)) <| .seq K.selectL <| .seq (.block (K.hnegY s i)) K.maddHJ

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

/-- Round `i`'s combs after its top comb's: `x19 = J / s`, then the full combs from the last
down. -/
def fullHJ (s i : Nat) : Prog isa :=
  .seq (.block [.movz .x .x19 (BitVec.ofNat 16 (K.J / s)) 0]) (.loop (K.stepHJ s i) (.nonzero .x .x19))

/-- The rounds `i - 1` down to `0`: the accumulator doubled, the top comb's entry added,
then the full combs'. -/
def roundsHJT (s t : Nat) : Nat → Prog isa
  | 0 => .block []
  | i + 1 => .seq K.dblHJ <| .seq (K.topEntry s t i) <| .seq K.maddHJ <| .seq (K.fullHJ s i) (roundsHJT s t i)

/-- The signed comb with a top comb of `t` teeth: `A` the top comb's entry of round
`s - 1` (`ZZ = ZZZ = 1`), the full combs' added from the last down, each later round adding
the top comb's and then the full combs' entries to `A` doubled; then `A` in homogeneous
coordinates (`ztohIP`), with `Y = 1` where `Z = 0` (`outFix`). -/
def combHJT (s t : Nat) : Prog isa :=
  .seq (K.topEntry s t (s - 1)) <|
  .seq (.block (copyPt K.M.n K.A K.E ++ copy K.M.n K.zzz K.E.z)) <|
  .seq (K.fullHJ s (s - 1)) <|
  .seq (K.roundsHJT s t (s - 1)) <|
  .seq (fprogB K.M (ztohIP K.A K.zzz) true) (.block K.outFix)

end VG.Impl.Weierstrass.AArch64.TCombCfg
