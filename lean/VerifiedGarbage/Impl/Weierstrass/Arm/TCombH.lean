module

public import VerifiedGarbage.Impl.Weierstrass.Arm.TComb
public import VerifiedGarbage.Impl.Weierstrass.CombForm
public import VerifiedGarbage.Impl.Weierstrass.JacMul
public import VerifiedGarbage.Impl.Weierstrass.JacIP
public import VerifiedGarbage.Impl.Weierstrass.XyzzIP
public import VerifiedGarbage.Impl.Weierstrass.XyzzM3IP
public import VerifiedGarbage.Impl.Weierstrass.DblAny

/-!
# `[k]G` by Hamburg's signed comb, on 32-bit ARM

The comb of `Impl/Weierstrass/Arm/TComb.lean` (its selection and negation),
over the signs of the bits of
`B = k + c₀` (`Proof/Weierstrass/Hamburg.lean`), the caller's, at `hb` from
`r12`: `J` combs of `w` teeth `s` bits apart, in `s` rounds. In round `i`,
comb `c`'s teeth are the bits `w s c + i + j s` (`j < w`), each a sign `±1`;
the top tooth is the digit's sign, and the other `w - 1` (complemented for a
clear top tooth) index the comb's row of `H = 2^(w-1)` entries, which hold
the points of the top tooth set. `R` is the entry of the last comb of round
`s - 1`, then the others are added, from the last down (`stepH`), and each
later round adds its combs' entries to `R` doubled (`dblH`, `R + R`). The
additions are calls of the point function of the curve's `CombForm`
(`formCall`): an entry, whose `Z` is one, by the mixed addition for `a = -3`
(`vg_<curve>_point_a3_add_affine`), else, and for the doubling, by
`vg_<curve>_point_add` (`vg_<curve>_point_a3_add` for `a = -3`, whose `3b`
slot then holds `b`). One counter, `r11 = c + 2²² i`, holds both the comb and the
round, so that the code of an entry is in the program once.

The only branches are on counters, and every address is `r12` plus a
constant and a public counter, or the table's address plus one: only the
pointers may affect timing.
-/

@[expose] public section

namespace VG.Impl.Weierstrass.Arm

open VG.Arm VG.Impl.Weierstrass VG.Impl.Mont.Arm

/-- The point function of the form `f`'s addition, of an affine `Q` if `aff`
(with `umaal` if `u`). -/
def formName (S : Impl.Weierstrass.Mont.Modulus) (f : CombForm) (aff u : Bool) : String :=
  match f, aff with
  | .m3, true => s!"vg_{S.curve}_point_a3_add_affine{if u then "_umaal" else ""}"
  | .m3, false => s!"vg_{S.curve}_point_a3_add{if u then "_umaal" else ""}"
  | .m0, true => Point.ptName S true false u
  | .gen, true => s!"vg_{S.curve}_point_add_affine{if u then "_umaal" else ""}"
  | _, _ => Point.ptName S false false u

/-- A call of it on the working space at `r12`, keeping `lr` in `r10`. -/
def formCall (S : Impl.Weierstrass.Mont.Modulus) (f : CombForm) (aff u : Bool) : Prog isa :=
  .seq (.block [.mov .r10 (.reg .lr), .mov .r0 (.reg wb)]) <|
    .seq (.call (formName S f aff u) (Point.fnOps S false (f.ops aff Point.sId Point.pId Point.qId Point.oId) u))
      (.block [.mov .lr (.reg .r10)])
open Point

namespace TCombCfg

variable (K : TCombCfg)

/-- `R = R + Q` by a call of the form `f`'s addition (`Q` affine if `aff`). -/
def addF (f : CombForm) (aff : Bool) : Prog isa :=
  .seq (.block (copyPt K.L.M.n K.P K.L.R)) <|
  .seq (formCall K.F f aff K.u) (.block (copyPt K.L.M.n K.L.R K.O))

/-- The point functions' `3b` slot for the form `f`: `b` (`bm`, in
Montgomery's form) for `a = -3`, over the `3b` of `ladderSetup`. -/
def formSetup (f : CombForm) (bm : Nat) : List Instr :=
  match f with
  | .m3 => setConst K.L.M.n (Impl.Weierstrass.Point.b3At K.L.M.n) bm
  | _ => []

/-- The counter `r11` of comb `c` of round `i`: `c + 2²² i`. The table's
row of comb `r11` is at `16 n H r11`, which is `16 n H c` modulo `2³²` (the
selection's, `TComb.lean`). -/
def hctr (c i : Nat) : Nat := c + 4194304 * i

/-- `r4 = r12 + w s c + i`, for `r11 = c + 2²² i` and `c < 256`, through `r10`:
comb `c`'s teeth in round `i` are at `hb + j s` from it. -/
def hwin (s : Nat) : List Instr :=
  [.mov .r4 (.imm (BitVec.ofNat 32 (K.w * s))), .dp .and .r10 .r11 (.imm 255), .mul .r4 .r4 .r10,
    .dp .add .r4 wb (.reg .r4), .dp .add .r4 .r4 (.shifted .r11 .lsr 22)]

/-- `r9 = Σ_{j<k} 2^j [r4 + d + j s]`, through `r5`. -/
def hhorner (s : Nat) : Nat → Nat → List Instr
  | _, 0 => [.mov .r9 (.imm 0)]
  | d, k + 1 => hhorner s (d + s) k ++ [.dp .add .r9 .r9 (.reg .r9), .ldrb .r5 .r4 d, .dp .add .r9 .r9 (.reg .r5)]

/-- The entry, from 1, of comb `c` in round `i` (`r11 = c + 2²² i`), into
`r9`: the low `w - 1` teeth `l`, then `l + 1` if the top tooth is set, else
`H - l` (`l` complemented in `w - 1` bits, by the mask of the top tooth's
complement in `r10`), through `r4`, `r5` and `r10`. -/
def hdigit (hb s : Nat) : List Instr :=
  K.hwin s ++ hhorner s hb (K.w - 1) ++
  [.ldrb .r10 .r4 (hb + (K.w - 1) * s), .dp .sub .r10 .r10 (.imm 1),
    .mov .r10 (.shifted .r10 .lsr (33 - K.w)), .dp .eor .r9 .r9 (.reg .r10), .dp .add .r9 .r9 (.imm 1)]

/-- `r10` all ones if the top tooth of comb `c` in round `i` (`r11 = c + 2²² i`)
is clear (the entry is negated), through `r4`. -/
def hsignMask (hb s : Nat) : List Instr :=
  K.hwin s ++ [.ldrb .r4 .r4 (hb + (K.w - 1) * s), .dp .sub .r10 .r4 (.imm 1)]

/-- The signed entry of comb `c` in round `i` (`r11 = c + 2²² i`) into `Q`:
its row's entry selected, and `y = -y` for a clear top tooth. -/
def hentry (hb s : Nat) : Prog isa :=
  .seq (.block (K.hdigit hb s)) <| .seq K.select <|
  .seq (Mont.subCall K.F K.neg K.zero K.Q.y K.u) <|
  .seq (.block (K.hsignMask hb s)) (.block (sel (2 * K.L.M.n) K.Q.y K.Q.y K.neg))

/-- `Z` for the first entry, comb `J - 1` of round `s - 1`: whether `r11` is its
counter, through `r4`. -/
def hfirst (s : Nat) : List Instr :=
  [.mov .r4 (.imm (BitVec.ofNat 32 (4194304 * (s - 1)))), .dp .add .r4 .r4 (.imm (BitVec.ofNat 32 (K.J - 1))),
    .cmp .r11 (.reg .r4)]

/-- `Z` for the round's last comb: whether `c = 0` in `r11 = c + 2²² i`,
through `r4`. -/
def hlast : List Instr := [.dp .and .r4 .r11 (.imm 255), .cmp .r4 (.imm 0)]

/-- The next comb `c` of round `i`, from `r11 = c + 1 + 2²² i`: `r11 -= 1`, its
signed entry to `R` if it is the first, else added to `R`, and `Z` for `c = 0`. -/
def stepH (hb s : Nat) (f : CombForm) : Prog isa :=
  .seq (.block [decCounter]) <| .seq (K.hentry hb s) <| .seq (.block (K.hfirst s)) <|
  .seq (.ite .eq (.block (copyPt K.L.M.n K.L.R K.Q)) (K.addF f true)) (.block hlast)

/-- `R = 2 R`: `Q = R`, then `R = R + Q`. -/
def dblH (f : CombForm) : Prog isa := .seq (.block (copyPt K.L.M.n K.Q K.L.R)) (K.addF f false)

/-- Round `i`, from `r11 = J + 2²² i`: its combs from the last down (`stepH`),
then, but for round `0`, `R = 2 R` and `r11 = J + 2²² (i - 1)`, with `Z` for
round `0`. -/
def roundH (hb s : Nat) (f : CombForm) : Prog isa :=
  .seq (.loop (K.stepH hb s f) .ne) <| .seq (.block [testCounter]) <|
  .ite .eq (.block []) <| .seq (K.dblH f) <|
  .block [.dp .sub .r11 .r11 (.imm (BitVec.ofNat 32 4194304)), .dp .add .r11 .r11 (.imm (BitVec.ofNat 32 K.J)),
    testCounter]

/-- Hamburg's signed comb by the form `f`: `a` and `3b` (`b`, `bm`, for
`a = -3`) to the point functions' slots, then the
rounds `s - 1` down to `0` (`roundH`), from `r11 = J + 2²² (s - 1)`: `R` the
entry of comb `J - 1` of round `s - 1`, then the others added. The code of an
entry is in the program once. -/
def combH (hb s : Nat) (f : CombForm) (bm : Nat) : Prog isa :=
  .seq (.block (ladderSetup K.L ++ K.formSetup f bm ++ [.mov .r11 (.imm (BitVec.ofNat 32 (4194304 * (s - 1)))),
    .dp .add .r11 .r11 (.imm (BitVec.ofNat 32 K.J))])) (.loop (K.roundH hb s f) .ne)

end TCombCfg

/-! ## One Jacobian accumulator, with incomplete additions

The rounds `s - 1` down to `0`, each round's combs from the first up, into
two Jacobian accumulators: `A`, in the point functions' `P`, for every comb
but the top one of its round, and `T`, in their `O`, for the top combs.
Round `s - 1`'s comb `0` and its top comb are loaded; every other comb is
added in place by the incomplete mixed addition (`vg_<curve>_point_jmadd`
into `P`, `vg_<curve>_point_jmadd_o` into `O`), which
`Proof/Weierstrass/HambSafe.lean` (`hamb_acc_ne`, `hamb_top_ne`) shows exact.
Between the rounds, both are doubled in place by the `a = -3` Jacobian
doubling (`vg_<curve>_point_jdbl`, `_jdbl_o`), exact on every point. At the
end both go to homogeneous coordinates in place (`vg_<curve>_point_jtoh`,
`_jtoh_o`), `Q = T`, and `R = A + T` by the complete addition. -/

/-- The point function `vg_<curve>_point_<nm>` made of `ops`, called on the
working space at `r12`, keeping `lr` in `r10`. -/
def opsCall (S : Impl.Weierstrass.Mont.Modulus) (nm : String) (ops : List FOp) (u : Bool) : Prog isa :=
  .seq (.block [.mov .r10 (.reg .lr), .mov .r0 (.reg wb)]) <|
    .seq (.call s!"vg_{S.curve}_point_{nm}{if u then "_umaal" else ""}" (Point.fnOps S false ops u))
      (.block [.mov .lr (.reg .r10)])

namespace TCombCfg

variable (K : TCombCfg)

/-- The one accumulator `A` (in `P`) plus the entry `Q` in place:
`vg_<curve>_point_jmadd`, or for `xyzz` `vg_<curve>_point_zmadd`, its `ZZZ` in
`O`'s `z` (slot `2`). -/
def accAdd : Prog isa :=
  if K.xyzz then opsCall K.F "zmadd" (maddZIP sId pId qId 2) K.u
  else opsCall K.F "jmadd" (jmaddIP sId pId qId) K.u

/-- `A = 2 A` in place for `a = -3`: `vg_<curve>_point_jdbl`, or for `xyzz`
`vg_<curve>_point_zdbl`. -/
def accDbl3 : Prog isa :=
  if K.xyzz then opsCall K.F "zdbl" (dblZM3IP sId pId 2) K.u
  else opsCall K.F "jdbl" (dblJMulT sId pId) K.u

/-- `A = 2 A` in place for any `a`, read from the point functions' slot:
`vg_<curve>_point_jdbla`, or for `xyzz` `vg_<curve>_point_zdbla`. -/
def accDblA : Prog isa :=
  if K.xyzz then opsCall K.F "zdbla" (dblZAIP sId pId 2) K.u
  else opsCall K.F "jdbla" (dblJAIP sId pId) K.u

/-- `A` to homogeneous coordinates in place: `vg_<curve>_point_jtoh`, or for
`xyzz` `vg_<curve>_point_ztoh`. -/
def accToh : Prog isa :=
  if K.xyzz then opsCall K.F "ztoh" (ztohIP pId 2) K.u
  else opsCall K.F "jtoh" (jtohIP sId pId) K.u

/-- `A = Q`, an affine entry (`Z = 1`): for `xyzz` also `ZZZ = 1`. -/
def accLoad : List Instr :=
  copyPt K.L.M.n K.P K.Q ++ (if K.xyzz then copy (2 * K.L.M.n) K.O.z K.Q.z else [])

end TCombCfg

/-- `Z` for `c = v`, in `r11 = c + 2²² i`, through `r4`. -/
def hcIs (v : Nat) : List Instr := [.dp .and .r4 .r11 (.imm 255), .cmp .r4 (.imm (BitVec.ofNat 32 v))]

/-- `Z` for `r11 = c + 2²² i`, through `r4`. -/
def hIs (c i : Nat) : List Instr :=
  [.mov .r4 (.imm (BitVec.ofNat 32 (4194304 * i))), .dp .add .r4 .r4 (.imm (BitVec.ofNat 32 c)),
    .cmp .r11 (.reg .r4)]

namespace TCombCfg

variable (K : TCombCfg)

/-- Comb `c` of round `i` (`r11 = c + 2²² i`): its signed entry to `Q`; the
top comb loaded to `T` in round `s - 1`, else added to it; any other loaded
to `A` for comb `0` of round `s - 1`, else added to it; then `r11 += 1`, and
`Z` for `c + 1 = J`. -/
def stepB (hb s : Nat) : Prog isa :=
  .seq (K.hentry hb s) <| .seq (.block (hcIs (K.J - 1))) <|
  .seq (.ite .eq
    (.seq (.block (hIs (K.J - 1) (s - 1))) (.ite .eq (.block (copyPt K.L.M.n K.O K.Q))
      (opsCall K.F "jmadd_o" (jmaddIP sId oId qId) K.u)))
    (.seq (.block (hIs 0 (s - 1))) (.ite .eq (.block (copyPt K.L.M.n K.P K.Q))
      (opsCall K.F "jmadd" (jmaddIP sId pId qId) K.u)))) <|
  .block ([.dp .add .r11 .r11 (.imm 1)] ++ hcIs K.J)

/-- `A = 2 A` and `T = 2 T`, in place. -/
def dblB : Prog isa :=
  .seq (opsCall K.F "jdbl" (dblJMulT sId pId) K.u) (opsCall K.F "jdbl_o" (dblJMulT sId oId) K.u)

/-- Round `i`, from `r11 = 2²² (i + 1)`: `r11 = 2²² i`; `A` and `T` doubled
but before round `s - 1`; its combs (`stepB`); then `r11 = 2²² i`, and `Z`
for round `0`. -/
def roundB (hb s : Nat) : Prog isa :=
  .seq (.block (.dp .sub .r11 .r11 (.imm (BitVec.ofNat 32 4194304)) :: hIs 0 (s - 1))) <|
  .seq (.ite .eq (.block []) K.dblB) <|
  .seq (.loop (K.stepB hb s) .ne) <|
  .block [.dp .sub .r11 .r11 (.imm (BitVec.ofNat 32 K.J)), testCounter]

/-- `R = A + T`: both to homogeneous coordinates in place, `Q = T`, then the
complete addition of the form `f`. -/
def sumB (f : CombForm) : Prog isa :=
  .seq (opsCall K.F "jtoh" (jtohIP sId pId) K.u) <|
  .seq (opsCall K.F "jtoh_o" (jtohIP sId oId) K.u) <|
  .seq (.block (copyPt K.L.M.n K.Q K.O)) <|
  .seq (formCall K.F f false K.u) (.block (copyPt K.L.M.n K.L.R K.O))

/-- Hamburg's signed comb with one Jacobian accumulator, by the form `f`
(`a = -3`): `a` and `3b` (`b`, `bm`) to the point functions' slots, the
rounds `s - 1` down to `0` (`roundB`) from `r11 = 2²² s`, then `R = A + T`. -/
def combB (hb s : Nat) (f : CombForm) (bm : Nat) : Prog isa :=
  .seq (.block (ladderSetup K.L ++ K.formSetup f bm ++ [.mov .r11 (.imm (BitVec.ofNat 32 (4194304 * s)))])) <|
  .seq (.loop (K.roundB hb s) .ne) (K.sumB f)

end TCombCfg

/-! ## One Jacobian accumulator over the rounds, no tail

The rounds `s - 1` down to `0`, each round's combs from the top down, into one
Jacobian accumulator `A` in the point functions' `P`: the first entry (comb
`J - 1` of round `s - 1`) loaded, every other added in place by the
incomplete mixed addition (`vg_<curve>_point_jmadd`), and `A` doubled in place
between the rounds (`vg_<curve>_point_jdbl`). For `s = 2` and `N` bits with
`2^N < 2 n`, `Proof/Weierstrass/HambSafeTwo.lean` shows every addition exact
but the last, for which the caller sets the result of the scalars it fails
for. At the end `A` goes to homogeneous coordinates in place
(`vg_<curve>_point_jtoh`), and `R = A`.

With `K.xyzz`, `A` is in XYZZ coordinates instead, its `ZZZ` in `O`'s `z`:
`vg_<curve>_point_zmadd` adds (madd-2008-s), `vg_<curve>_point_zdbl`
doubles (`a = -3`) or `vg_<curve>_point_zdbla` (any `a`), and
`vg_<curve>_point_ztoh` goes to homogeneous coordinates. -/

namespace TCombCfg

variable (K : TCombCfg)

/-- The next comb `c` of round `i`, from `r11 = c + 1 + 2²² i`: `r11 -= 1`, its
signed entry to `Q`, loaded to `A` if it is the first, else added to it in
place, and `Z` for `c = 0`. -/
def stepS (hb s : Nat) : Prog isa :=
  .seq (.block [decCounter]) <| .seq (K.hentry hb s) <| .seq (.block (K.hfirst s)) <|
  .seq (.ite .eq (.block K.accLoad) K.accAdd) (.block hlast)

/-- Round `i`, from `r11 = J + 2²² i`: its combs from the top down
(`stepS`), then, but for round `0`, `A = 2 A` and `r11 = J + 2²² (i - 1)`,
with `Z` for round `0`. -/
def roundS (hb s : Nat) : Prog isa :=
  .seq (.loop (K.stepS hb s) .ne) <| .seq (.block [testCounter]) <|
  .ite .eq (.block []) <| .seq K.accDbl3 <|
  .block [.dp .sub .r11 .r11 (.imm (BitVec.ofNat 32 4194304)), .dp .add .r11 .r11 (.imm (BitVec.ofNat 32 K.J)),
    testCounter]

/-- Hamburg's signed comb with one Jacobian accumulator and no tail: the
point functions' slots set up as `combH`'s, the rounds `s - 1` down to `0`
(`roundS`) from `r11 = J + 2²² (s - 1)`, then `A` to homogeneous coordinates
and `R = A`. -/
def combS (hb s : Nat) (f : CombForm) (bm : Nat) : Prog isa :=
  .seq (.block (ladderSetup K.L ++ K.formSetup f bm ++ [.mov .r11 (.imm (BitVec.ofNat 32 (4194304 * (s - 1)))),
    .dp .add .r11 .r11 (.imm (BitVec.ofNat 32 K.J))])) <|
  .seq (.loop (K.roundS hb s) .ne) <|
  .seq K.accToh (.block (copyPt K.L.M.n K.L.R K.P))

end TCombCfg

end VG.Impl.Weierstrass.Arm
