module

public import VerifiedGarbage.Impl.Weierstrass.AArch64.TCombHJ

/-!
# Hamburg's signed comb with XYZZ additions, as one loop of rounds, on AArch64

The signed comb (`TCombGeneral.lean`'s digits and entries) with the XYZZ accumulator and
the incomplete additions of `TCombHJ.lean`, for any number of rounds `s` of `J / s` combs: more
rounds take fewer combs, so a smaller table, for more doublings. Its code is a loop over the
rounds (`x21`, counting down) around a loop over the combs of a round (`x19`, counting down),
each written once: the round is part of the bits' address (`x16 = x0 + w s x19 + x21`), not of the
instructions, and what is special about the first round (nothing to double) and the first addition
(`A` is the entry) are branches on the counters, which are public. The field programs are `ar`'s.
The functions a point's addition and doubling call save and restore `x21`, which makes it secret to
the constant-time analysis, but never write `x19`: it keeps the round through them (`packR`).
-/

@[expose] public section

namespace VG.Impl.Weierstrass.AArch64.TCombCfg

open VG.AArch64 VG.Impl.Mont VG.Impl.Mont.AArch64 VG.Impl.Weierstrass

variable (K : TCombCfg)

/-- `x16 = x0 + w x19 + x21`. -/
def winIndexR (w : Nat) : List Instr := winIndex w ++ [.add .x .x16 .x16 .x21]

/-- The entry, from 1, of comb `x19` in round `x21`, into `x2` (`hdigit`). -/
def hdigitR (s : Nat) : List Instr := winIndexR (K.w * s) ++ K.hdigitAt s 0

/-- `x3` all ones if the top tooth of comb `x19` in round `x21` is clear (`hsignMask`). -/
def hsignMaskR (s : Nat) : List Instr := winIndexR (K.w * s) ++ K.hsignAt s 0

/-- `x5 = x19 + x21 - (J / s + s - 2)`: zero for the last comb of round `s - 1`, the first of all. -/
def isFirst (s : Nat) : List Instr := [.add .x .x5 .x19 .x21, .subImm .x .x5 .x5 (K.J / s + s - 2)]

/-- `x19 = x19 + 2¹² x21`: both counters in `x19`. -/
def packR : List Instr := [.addShift .lsl .x .x19 .x19 .x21 12]

/-- Both counters out of `x19` again (`packR`). -/
def unpackR : List Instr := [.lsr .x .x21 .x19 12, .ubfx .x19 .x19 0 12]

/-- `A = E`, for an affine `E` (`ZZ = ZZZ = 1`, the entry's `Z`). -/
def loadE : List Instr := copyPt K.M.n K.A K.E ++ copy K.M.n K.zzz K.E.z

/-- Comb `x19 - 1` of round `x21` (with `x19` counting down): its entry, negated if its top tooth is
clear, added to `A`, or for the first addition loaded into it. -/
def stepL (ar : Mod → List FOp → Prog isa) (s : Nat) : Prog isa :=
  .seq (.block (decCounter :: K.hdigitR s)) <| .seq K.selectL <|
    .seq (.block (K.negYBy (K.hsignMaskR s) ++ (K.isFirst s ++ packR))) <|
      .seq (.ite (.zero .x .x5) (.block K.loadE) (ar K.M (maddZIP K.S K.A K.E K.zzz))) (.block unpackR)

/-- Round `x21 - 1` (with `x21` counting down): `A` doubled, but in the first round, and its combs'
entries added, from the last down. `x19` keeps `x21` through the doubling. -/
def roundL (ar : Mod → List FOp → Prog isa) (s : Nat) : Prog isa :=
  .seq (.block [.subImm .x .x21 .x21 1, .subImm .x .x5 .x21 (s - 1), .addImm .x .x19 .x21 0]) <|
  .seq (.ite (.zero .x .x5) (.block []) (ar K.M (dblZAIP K.S K.A K.zzz))) <|
  .seq (.block [.addImm .x .x21 .x19 0, .movz .x .x19 (BitVec.ofNat 16 (K.J / s)) 0]) <|
  (.loop (K.stepL ar s) (.nonzero .x .x19))

/-- The signed comb of `s` rounds of `J / s` combs of `w` teeth: `A = [k]G` in homogeneous
coordinates (`ztohIP`), with `Y = 1` where `Z = 0` (`outFix`). -/
def combL (ar : Mod → List FOp → Prog isa) (s : Nat) : Prog isa :=
  .seq (.block [.movz .x .x21 (BitVec.ofNat 16 s) 0]) <|
  .seq (.loop (K.roundL ar s) (.nonzero .x .x21)) <|
  .seq (ar K.M (ztohIP K.A K.zzz)) (.block K.outFix)

end VG.Impl.Weierstrass.AArch64.TCombCfg
