module

public import VerifiedGarbage.Impl.Weierstrass.AArch64.TCombHJ

/-!
# Hamburg's signed comb with XYZZ additions, as one loop of rounds, on AArch64: its steps

The signed comb (`TCombGeneral.lean`'s digits and entries) with the XYZZ accumulator and
the incomplete additions of `TCombHJ.lean`, for any number of rounds `s` of `J / s` combs: more
rounds take fewer combs, so a smaller table, for more doublings. Its code (`TCombLoopW.lean`) is a loop over the
rounds (`x21`, counting down) around a loop over the combs of a round (`x19`, counting down),
each written once: the round is part of the bits' address (`x16 = x0 + w s x19 + x21`), not of the
instructions.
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

/-- `x19 = x19 + 2¹² x21`: both counters in `x19`. -/
def packR : List Instr := [.addShift .lsl .x .x19 .x19 .x21 12]

/-- Both counters out of `x19` again (`packR`). -/
def unpackR : List Instr := [.lsr .x .x21 .x19 12, .ubfx .x19 .x19 0 12]

/-- `A = E`, for an affine `E` (`ZZ = ZZZ = 1`, the entry's `Z`). -/
def loadE : List Instr := copyPt K.M.n K.A K.E ++ copy K.M.n K.zzz K.E.z

end VG.Impl.Weierstrass.AArch64.TCombCfg
