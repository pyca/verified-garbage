module

public import VerifiedGarbage.Impl.Weierstrass.Arm.TCombH
public import VerifiedGarbage.Impl.Weierstrass.Arm.TCombI

/-!
# Hamburg's signed comb, with the addition inlined, on 32-bit ARM

Hamburg's comb of `Impl/Weierstrass/Arm/TCombH.lean` (its digits, entry and
sign, and its one counter `r11 = c + 2²² i` of comb and round) for curves
whose coordinates do not fit the point functions' slots (more than 6
words), as `Impl/Weierstrass/Arm/TCombI.lean` adds: the entry selected to
three of the ladder's slots (`qBase`), and `R = R + Q` by the complete
addition (Algorithm 1 of Renes, Costello and Batina, `rcb`) inlined into the
ladder's `D`, then copied to `R` (`addFI`), by the curve's `CombForm`:
Algorithm 1 (`addI`), or for `a = -3` Algorithm 5 to add an entry, whose `Z`
is one, and Algorithm 4 to double, which read `b` (at `bAt`, which the comb
writes first) in place of `3b`. The bits of `B` may be past the
first 4096 bytes of the working space (`hb`): the window's address then
adds 4096 (`far`), and the loads take `hb mod 4096`, which their offsets
encode. `R` is the entry of the last comb of round `s - 1`, then the others
are added, from the last down (`stepHI`), and each later round adds its
combs' entries to `R` doubled (`dblHI`: `Q = R`, then `R + Q`). `a` and `3b`
are the ladder's, which the setup writes.

The only branches are on counters, and every address is `r12` plus a
constant and a public counter, or the table's address plus one: only the
pointers may affect timing.
-/

-- separate module: only the comb of the curves of more than 6 words uses it.

@[expose] public section

namespace VG.Impl.Weierstrass.Arm

open VG.Arm VG.Impl.Weierstrass VG.Impl.Mont.Arm
open Point

namespace TCombCfg

variable (K : TCombCfg)

/-- `r4 = r12 + w s c + i`, plus 4096 for bits past the first 4096 bytes
(`hb`), for `r11 = c + 2²² i`, through `r10`. -/
def hwinF (hb s : Nat) : List Instr := K.hwin s ++ far .r4 hb

/-- `hdigit` over the bits at `hb`, which may be past the first 4096 bytes. -/
def hdigitF (hb s : Nat) : List Instr :=
  K.hwinF hb s ++ hhorner s (hb % 4096) (K.w - 1) ++
  [.ldrb .r10 .r4 (hb % 4096 + (K.w - 1) * s), .dp .sub .r10 .r10 (.imm 1),
    .mov .r10 (.shifted .r10 .lsr (33 - K.w)), .dp .eor .r9 .r9 (.reg .r10), .dp .add .r9 .r9 (.imm 1)]

/-- `hsignMask` over the bits at `hb`, which may be past the first 4096 bytes. -/
def hsignMaskF (hb s : Nat) : List Instr :=
  K.hwinF hb s ++ [.ldrb .r4 .r4 (hb % 4096 + (K.w - 1) * s), .dp .sub .r10 .r4 (.imm 1)]

/-- The signed entry of comb `c` in round `i` (`r11 = c + 2²² i`) into `Q`,
from the bits at `hb`: its row's entry selected, and `y = -y` for a clear
top tooth. -/
def hentryF (hb s : Nat) : Prog isa :=
  .seq (.block (K.hdigitF hb s)) <| .seq K.select <|
  .seq (Mont.subCall K.F K.neg K.zero K.Q.y K.u) <|
  .seq (.block (K.hsignMaskF hb s)) (.block (sel (2 * K.L.M.n) K.Q.y K.Q.y K.neg))

/-- The slots of the form `f`'s addition: the ladder's, but for `a = -3`
(`CombForm.m3`), `b` (in Montgomery's form) at `bAt` in place of `3b`. -/
def formSI (f : CombForm) (bAt : Nat) : RcbSlots :=
  match f with
  | .m3 => { K.L.S with b3 := bAt }
  | _ => K.L.S

/-- `R = R + Q` by the form `f`'s formula inlined (`Q` affine if `aff`) into
`D`, then `R = D`: `addI` for Algorithm 1. -/
def addFI (f : CombForm) (aff : Bool) (bAt : Nat) : Prog isa :=
  .seq (fprog K.F (f.ops aff (K.formSI f bAt) K.L.R K.Q K.L.D) K.u) (.block (copyPt K.L.M.n K.L.R K.L.D))

/-- For `a = -3`, `b` (`bm`, in Montgomery's form) to `bAt`. -/
def formSetupI (f : CombForm) (bAt bm : Nat) : List Instr :=
  match f with
  | .m3 => setConst K.L.M.n bAt bm
  | _ => []

/-- The next comb `c` of round `i`, from `r11 = c + 1 + 2²² i`: `r11 -= 1`, its
signed entry to `R` if it is the first, else added to `R`, and `Z` for `c = 0`. -/
def stepHI (hb s : Nat) (f : CombForm) (bAt : Nat) : Prog isa :=
  .seq (.block [decCounter]) <| .seq (K.hentryF hb s) <| .seq (.block (K.hfirst s)) <|
  .seq (.ite .eq (.block (copyPt K.L.M.n K.L.R K.Q)) (K.addFI f true bAt)) (.block hlast)

/-- `R = 2 R`: `Q = R`, then `R = R + Q`. -/
def dblHI (f : CombForm) (bAt : Nat) : Prog isa :=
  .seq (.block (copyPt K.L.M.n K.Q K.L.R)) (K.addFI f false bAt)

/-- Round `i`, from `r11 = J + 2²² i`: its combs from the last down (`stepHI`),
then, but for round `0`, `R = 2 R` and `r11 = J + 2²² (i - 1)`, with `Z` for
round `0`. -/
def roundHI (hb s : Nat) (f : CombForm) (bAt : Nat) : Prog isa :=
  .seq (.loop (K.stepHI hb s f bAt) .ne) <| .seq (.block [testCounter]) <|
  .ite .eq (.block []) <| .seq (K.dblHI f bAt) <|
  .block [.dp .sub .r11 .r11 (.imm (BitVec.ofNat 32 4194304)), .dp .add .r11 .r11 (.imm (BitVec.ofNat 32 K.J)),
    testCounter]

/-- Hamburg's signed comb with the addition inlined, by the form `f`: for
`a = -3`, `b` to `bAt`; the rounds `s - 1` down to `0` (`roundHI`), from
`r11 = J + 2²² (s - 1)`: `R` the entry of comb `J - 1` of round `s - 1`, then
the others added. The code of an entry is in the program once. -/
def combHI (hb s : Nat) (f : CombForm) (bAt bm : Nat) : Prog isa :=
  .seq (.block (K.formSetupI f bAt bm ++ [.mov .r11 (.imm (BitVec.ofNat 32 (4194304 * (s - 1)))),
    .dp .add .r11 .r11 (.imm (BitVec.ofNat 32 K.J))])) (.loop (K.roundHI hb s f bAt) .ne)


/-! ## One Jacobian accumulator over the rounds

`combBI`: `TCombH.lean`'s `combB` for the comb with the formulas inlined.
The accumulator `A` (three slots `A`, apart from the ladder's) takes every
comb but the top one of its round, `R` the top combs; each comb but the
first of each is added in place by the incomplete mixed addition
(`jmaddIP`), both are doubled in place between rounds (`dblJMulT`, for
`a = -3`), and at the end both go to homogeneous coordinates in place
(`jtohIP`) and `D = A + R` by the form's complete addition, then `R = D`. -/

/-- Comb `c` of round `i` (`r11 = c + 2²² i`): its signed entry to `Q`; the
top comb loaded to `R` in round `s - 1`, else added to it; any other loaded
to `A` for comb `0` of round `s - 1`, else added to it; then `r11 += 1`, and
`Z` for `c + 1 = J`. -/
def stepBI (hb s : Nat) (A : Pt) : Prog isa :=
  .seq (K.hentryF hb s) <| .seq (.block (hcIs (K.J - 1))) <|
  .seq (.ite .eq
    (.seq (.block (hIs (K.J - 1) (s - 1))) (.ite .eq (.block (copyPt K.L.M.n K.L.R K.Q))
      (fprog K.F (jmaddIP K.L.S K.L.R K.Q) K.u)))
    (.seq (.block (hIs 0 (s - 1))) (.ite .eq (.block (copyPt K.L.M.n A K.Q))
      (fprog K.F (jmaddIP K.L.S A K.Q) K.u)))) <|
  .block ([.dp .add .r11 .r11 (.imm 1)] ++ hcIs K.J)

/-- Round `i`, from `r11 = 2²² (i + 1)`: `r11 = 2²² i`; `A` and `R` doubled
in place but before round `s - 1`; its combs (`stepBI`); then `r11 = 2²² i`,
and `Z` for round `0`. -/
def roundBI (hb s : Nat) (A : Pt) : Prog isa :=
  .seq (.block (.dp .sub .r11 .r11 (.imm (BitVec.ofNat 32 4194304)) :: hIs 0 (s - 1))) <|
  .seq (.ite .eq (.block []) (fprog K.F (dblJMulT K.L.S A ++ dblJMulT K.L.S K.L.R) K.u)) <|
  .seq (.loop (K.stepBI hb s A) .ne) <|
  .block [.dp .sub .r11 .r11 (.imm (BitVec.ofNat 32 K.J)), testCounter]

/-- Hamburg's signed comb with the formulas inlined and one Jacobian
accumulator `A`, by the form `f` (`a = -3`): `b` to `bAt`, the rounds
`s - 1` down to `0` (`roundBI`) from `r11 = 2²² s`, then both accumulators
to homogeneous coordinates, `D = A + R`, and `R = D`. -/
def combBI (hb s : Nat) (f : CombForm) (bAt bm : Nat) (A : Pt) : Prog isa :=
  .seq (.block (K.formSetupI f bAt bm ++ [.mov .r11 (.imm (BitVec.ofNat 32 (4194304 * s)))])) <|
  .seq (.loop (K.roundBI hb s A) .ne) <|
  .seq (fprog K.F (jtohIP K.L.S A ++ jtohIP K.L.S K.L.R ++ f.ops false (K.formSI f bAt) A K.L.R K.L.D) K.u)
    (.block (copyPt K.L.M.n K.L.R K.L.D))

end TCombCfg

end VG.Impl.Weierstrass.Arm
