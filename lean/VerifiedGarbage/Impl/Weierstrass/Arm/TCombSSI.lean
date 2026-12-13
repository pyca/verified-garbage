module

public import VerifiedGarbage.Impl.Weierstrass.Arm.TCombSS
public import VerifiedGarbage.Impl.Weierstrass.Arm.TCombHI
public import VerifiedGarbage.Impl.Weierstrass.Arm.TCombHC
public import VerifiedGarbage.Impl.Weierstrass.XyzzIP
public import VerifiedGarbage.Impl.Weierstrass.XyzzM3IP

/-!
# The one-accumulator comb with a narrower top comb, the formulas inlined, on 32-bit ARM

`TCombSS.lean`'s `combSS` for curves whose coordinates do not fit the point
functions' slots (`TCombHI.lean`): the bits of `B` at `hb`, which may be past
the first 4096 bytes (`hentryF`), the entry selected to `qBase`, the
accumulator three slots `A` of the caller's, and its additions, doubling and
change of coordinates inlined on the ladder's slots (`fprog`).
-/

@[expose] public section

namespace VG.Impl.Weierstrass.Arm

open VG.Arm VG.Impl.Weierstrass VG.Impl.Mont.Arm
open Point

namespace TCombCfg

variable (K : TCombCfg)

/-- `hentryF` of the row at the byte offset `off`. -/
def hentryTF (hb s off : Nat) : Prog isa :=
  .seq (.block (K.hdigitF hb s)) <| .seq (K.selectT off) <|
  .seq (Mont.subCall K.F K.neg K.zero K.Q.y K.u) <|
  .seq (.block (K.hsignMaskF hb s)) (.block (sel (2 * K.L.M.n) K.Q.y K.Q.y K.neg))

/-- `A = A + Q` in place, inlined: for `xyzz` in XYZZ coordinates, `A`'s `ZZZ`
in `R`'s `z`, which the entry leaves alone and `R` takes only at the end. -/
def accAddI (A : Pt) : Prog isa :=
  if K.xyzz then fprog K.F (maddZIP K.L.S A K.Q K.L.R.z) K.u else fprog K.F (jmaddIP K.L.S A K.Q) K.u

/-- `A = Q`, an affine entry: for `xyzz` also `ZZZ = 1`. -/
def accLoadI (A : Pt) : List Instr :=
  copyPt K.L.M.n A K.Q ++ (if K.xyzz then copy (2 * K.L.M.n) K.L.R.z K.Q.z else [])

/-- `A` to homogeneous coordinates in place. -/
def accTohI (A : Pt) : Prog isa :=
  if K.xyzz then fprog K.F (ztohIP A K.L.R.z) K.u else fprog K.F (jtohIP K.L.S A) K.u

/-- Round `i`'s top comb (`r11 = J + 2²² i`): its signed entry to `Q`, loaded
to `A` in round `1`, else added to it in place. -/
def topSSI (hb w' : Nat) (A : Pt) : Prog isa :=
  .seq ((K.topK w').hentryTF (hb + 2 * K.J * (K.w - w')) 2 K.topOff) <| .seq (.block K.topFirst) <|
  .ite .eq (.block (K.accLoadI A)) (K.accAddI A)

/-- Comb `c` of round `i`, from `r11 = c + 1 + 2²² i`: `r11 -= 1`, its signed
entry added to `A` in place, and `Z` for `c = 0`. -/
def stepSSI (hb : Nat) (A : Pt) : Prog isa :=
  .seq (.block [decCounter]) <| .seq (K.hentryF hb 2) <|
  .seq (K.accAddI A) (.block hlast)

/-- `A = 2 A` in place, by the form `f`: for `a = -3` `dblZM3IP` (XYZZ) or `dblJMulT`, else `dblZAIP` or
`dblJAIP`. -/
def dblOfI (f : CombForm) (A : Pt) : Prog isa :=
  match f with
  | .m3 => if K.xyzz then fprog K.F (dblZM3IP K.L.S A K.L.R.z) K.u else fprog K.F (dblJMulT K.L.S A) K.u
  | _ => if K.xyzz then fprog K.F (dblZAIP K.L.S A K.L.R.z) K.u else fprog K.F (dblJAIP K.L.S A) K.u

/-- Round `i` (`r11 = J + 2²² i`): its top comb, its combs from `J - 1` down,
then for round `1` `A` doubled and `r11 = J`, and `Z` for round `0`. -/
def roundSSI (hb w' : Nat) (f : CombForm) (A : Pt) : Prog isa :=
  .seq (K.topSSI hb w' A) <| .seq (.loop (K.stepSSI hb A) .ne) <| .seq (.block [testCounter]) <|
  .ite .eq (.block []) <| .seq (K.dblOfI f A) <|
  .block [.dp .sub .r11 .r11 (.imm (BitVec.ofNat 32 4194304)), .dp .add .r11 .r11 (.imm (BitVec.ofNat 32 K.J)),
    testCounter]

/-- The comb, by the form `f` (for `a = -3`, `b`, `bm`, to `bAt`): round `1`,
then round `0`, then `A` to homogeneous coordinates in place, and `R = A`. -/
def combSSI (hb w' : Nat) (f : CombForm) (bAt bm : Nat) (A : Pt) : Prog isa :=
  .seq (.block (K.formSetupI f bAt bm ++ [.mov .r11 (.imm (BitVec.ofNat 32 4194304)),
    .dp .add .r11 .r11 (.imm (BitVec.ofNat 32 K.J))])) <|
  .seq (.loop (K.roundSSI hb w' f A) .ne) <|
  .seq (K.accTohI A) (.block (copyPt K.L.M.n K.L.R A))

/-! ## Every comb as wide

The comb of `TCombH.lean`'s `combS`, inlined: `st` rounds of `J` combs of
`w` teeth, each round's combs from `J - 1` down, the first entry (comb `J - 1`
of round `st - 1`) loaded into `A`, every other added to it in place, `A`
doubled between the rounds. Each entry's row is `c`, from `r6` (`hentryFR`), so that
the rows need not let the round's bits of `r11` wrap out of their offset. -/

/-- Comb `c` of round `i`, from `r11 = c + 1 + 2²² i`: `r11 -= 1`, the row `c`
to `r6`, its signed entry loaded to `A` if it is the first, else added to it in
place, and `Z` for `c = 0`. -/
def stepUI (hb st : Nat) (A : Pt) : Prog isa :=
  .seq (.block [decCounter, .dp .and .r6 .r11 (.imm 255)]) <| .seq (K.hentryFR hb st) <|
  .seq (.block (K.hfirst st)) <|
  .seq (.ite .eq (.block (K.accLoadI A)) (K.accAddI A)) (.block hlast)

/-- Round `i` (`r11 = J + 2²² i`): its combs from `J - 1` down, then but for
round `0` `A` doubled and `r11 = J + 2²² (i - 1)`, and `Z` for round `0`. -/
def roundUI (hb st : Nat) (f : CombForm) (A : Pt) : Prog isa :=
  .seq (.loop (K.stepUI hb st A) .ne) <| .seq (.block [testCounter]) <|
  .ite .eq (.block []) <| .seq (K.dblOfI f A) <|
  .block [.dp .sub .r11 .r11 (.imm (BitVec.ofNat 32 4194304)), .dp .add .r11 .r11 (.imm (BitVec.ofNat 32 K.J)),
    testCounter]

/-- The comb of `st` rounds, by the form `f` (for `a = -3`, `b`, `bm`, to
`bAt`): rounds `st - 1` down to `0`, then `A` to homogeneous coordinates in
place, and `R = A`. -/
def combUI (hb st : Nat) (f : CombForm) (bAt bm : Nat) (A : Pt) : Prog isa :=
  .seq (.block (K.formSetupI f bAt bm ++ [.mov .r11 (.imm (BitVec.ofNat 32 (4194304 * (st - 1)))),
    .dp .add .r11 .r11 (.imm (BitVec.ofNat 32 K.J))])) <|
  .seq (.loop (K.roundUI hb st f A) .ne) <|
  .seq (K.accTohI A) (.block (copyPt K.L.M.n K.L.R A))

end TCombCfg

end VG.Impl.Weierstrass.Arm
