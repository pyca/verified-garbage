module

public import VerifiedGarbage.Impl.Weierstrass.Arm.TCombHI

/-!
# Hamburg's signed comb with the top combs undoubled, on 32-bit ARM

`TCombH.lean`'s `combB` and `TCombHI.lean`'s `combBI` (one Jacobian
accumulator `A` for every comb but the top one of its round, another, `T`,
for the top combs), but `T` is never doubled: round `i`'s top entry is read,
already `2^i` times comb `J - 1`'s, from the table's row `J - 1 + i`
(`Impl/<curve>/HComb4Table.lean`'s `hcomb4S` after the combs' rows), and
added to `T` in place, so that `T` is `Σ 2^i` of the top digits, which is
what the doublings of `combB` make of it. Only `A` is doubled between the
rounds.

The entry's code is in the program once for all combs: the selection reads
the row from `r6` (`selectR`), which each step sets first (`hrow`): `c` for
comb `c`, `J - 1 + i` for the top comb of round `i`.
-/

@[expose] public section

namespace VG.Impl.Weierstrass.Arm

open VG.Arm VG.Impl.Weierstrass VG.Impl.Mont.Arm
open Point

namespace TCombCfg

variable (K : TCombCfg)

/-- `selectSetup`, for the row in `r6` (`selectSetup` takes it from `r11`). -/
def selectSetupR : List Instr :=
  [.adrSym .r8 K.tsym, .mov .r4 (.imm (BitVec.ofNat 32 (16 * K.L.M.n * K.H))),
    .mul .r4 .r4 .r6, .dp .add .r8 .r8 (.reg .r4)] ++
  setConst K.L.M.n K.Q.x 0 ++ setConst K.L.M.n K.Q.y 0 ++ [.mov .r7 (.imm 1)]

/-- `select`, of the row in `r6`. -/
def selectR : Prog isa :=
  .seq (.block K.selectSetupR) (.seq (.loop (.block K.selectBody) .ne) (.block K.selectTail))

/-- `hentry`, from the row in `r6`. -/
def hentryR (hb s : Nat) : Prog isa :=
  .seq (.block (K.hdigit hb s)) <| .seq K.selectR <|
  .seq (Mont.subCall K.F K.neg K.zero K.Q.y K.u) <|
  .seq (.block (K.hsignMask hb s)) (.block (sel (2 * K.L.M.n) K.Q.y K.Q.y K.neg))

/-- `hentryF`, from the row in `r6`. -/
def hentryFR (hb s : Nat) : Prog isa :=
  .seq (.block (K.hdigitF hb s)) <| .seq K.selectR <|
  .seq (Mont.subCall K.F K.neg K.zero K.Q.y K.u) <|
  .seq (.block (K.hsignMaskF hb s)) (.block (sel (2 * K.L.M.n) K.Q.y K.Q.y K.neg))

/-- The row of comb `c` in round `i` (`r11 = c + 2²² i`) to `r6`: `J - 1 + i`
for the top comb, else `c`. -/
def hrow : Prog isa :=
  .seq (.block (hcIs (K.J - 1))) <| .ite .eq
    (.block [.mov .r6 (.shifted .r11 .lsr 22), .dp .add .r6 .r6 (.imm (BitVec.ofNat 32 (K.J - 1)))])
    (.block [.dp .and .r6 .r11 (.imm 255)])

/-- Comb `c` of round `i` (`r11 = c + 2²² i`): its signed entry to `Q`, from
its row (`hrow`); the top comb loaded to `T` (the point functions' `O`) in
round `s - 1`, else added to it; any other loaded to `A` (their `P`) for
comb `0` of round `s - 1`, else added to it; then `r11 += 1`, and `Z` for
`c + 1 = J`. -/
def stepC (hb s : Nat) : Prog isa :=
  .seq K.hrow <| .seq (K.hentryR hb s) <| .seq (.block (hcIs (K.J - 1))) <|
  .seq (.ite .eq
    (.seq (.block (hIs (K.J - 1) (s - 1))) (.ite .eq (.block (copyPt K.L.M.n K.O K.Q))
      (opsCall K.F "jmadd_o" (jmaddIP sId oId qId) K.u)))
    (.seq (.block (hIs 0 (s - 1))) (.ite .eq (.block (copyPt K.L.M.n K.P K.Q))
      (opsCall K.F "jmadd" (jmaddIP sId pId qId) K.u)))) <|
  .block ([.dp .add .r11 .r11 (.imm 1)] ++ hcIs K.J)

/-- Round `i`, from `r11 = 2²² (i + 1)`: `r11 = 2²² i`; `A` doubled but
before round `s - 1`; its combs (`stepC`); then `r11 = 2²² i`, and `Z` for
round `0`. -/
def roundC (hb s : Nat) : Prog isa :=
  .seq (.block (.dp .sub .r11 .r11 (.imm (BitVec.ofNat 32 4194304)) :: hIs 0 (s - 1))) <|
  .seq (.ite .eq (.block []) (opsCall K.F "jdbl" (dblJMulT sId pId) K.u)) <|
  .seq (.loop (K.stepC hb s) .ne) <|
  .block [.dp .sub .r11 .r11 (.imm (BitVec.ofNat 32 K.J)), testCounter]

/-- Hamburg's signed comb with the top combs undoubled, by the form `f`
(`a = -3`): `a` and `3b` (`b`, `bm`) to the point functions' slots, the
rounds `s - 1` down to `0` (`roundC`) from `r11 = 2²² s`, then `R = A + T`
(`sumB`). -/
def combC (hb s : Nat) (f : CombForm) (bm : Nat) : Prog isa :=
  .seq (.block (ladderSetup K.L ++ K.formSetup f bm ++ [.mov .r11 (.imm (BitVec.ofNat 32 (4194304 * s)))])) <|
  .seq (.loop (K.roundC hb s) .ne) (K.sumB f)

/-- `stepC` with the formulas inlined (`stepBI`'s): `T` in the ladder's `R`,
`A` at `A`. -/
def stepCI (hb s : Nat) (A : Pt) : Prog isa :=
  .seq K.hrow <| .seq (K.hentryFR hb s) <| .seq (.block (hcIs (K.J - 1))) <|
  .seq (.ite .eq
    (.seq (.block (hIs (K.J - 1) (s - 1))) (.ite .eq (.block (copyPt K.L.M.n K.L.R K.Q))
      (fprog K.F (jmaddIP K.L.S K.L.R K.Q) K.u)))
    (.seq (.block (hIs 0 (s - 1))) (.ite .eq (.block (copyPt K.L.M.n A K.Q))
      (fprog K.F (jmaddIP K.L.S A K.Q) K.u)))) <|
  .block ([.dp .add .r11 .r11 (.imm 1)] ++ hcIs K.J)

/-- `roundC` with the formulas inlined: only `A` doubled, in place. -/
def roundCI (hb s : Nat) (A : Pt) : Prog isa :=
  .seq (.block (.dp .sub .r11 .r11 (.imm (BitVec.ofNat 32 4194304)) :: hIs 0 (s - 1))) <|
  .seq (.ite .eq (.block []) (fprog K.F (dblJMulT K.L.S A) K.u)) <|
  .seq (.loop (K.stepCI hb s A) .ne) <|
  .block [.dp .sub .r11 .r11 (.imm (BitVec.ofNat 32 K.J)), testCounter]

/-- `combBI` with the top combs undoubled (`roundCI`). -/
def combCI (hb s : Nat) (f : CombForm) (bAt bm : Nat) (A : Pt) : Prog isa :=
  .seq (.block (K.formSetupI f bAt bm ++ [.mov .r11 (.imm (BitVec.ofNat 32 (4194304 * s)))])) <|
  .seq (.loop (K.roundCI hb s A) .ne) <|
  .seq (fprog K.F (jtohIP K.L.S A ++ jtohIP K.L.S K.L.R ++ f.ops false (K.formSI f bAt) A K.L.R K.L.D) K.u)
    (.block (copyPt K.L.M.n K.L.R K.L.D))

end TCombCfg

end VG.Impl.Weierstrass.Arm
