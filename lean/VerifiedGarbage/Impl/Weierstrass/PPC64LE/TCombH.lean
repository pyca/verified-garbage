module

public import VerifiedGarbage.Impl.Weierstrass.PPC64LE.TComb
public import VerifiedGarbage.Impl.Weierstrass.CombForm
public import VerifiedGarbage.Impl.Weierstrass.JacIP
public import VerifiedGarbage.Impl.Weierstrass.JacMul

/-!
# `[k]G` by Hamburg's signed comb, on PPC64LE

The comb of `Impl/Weierstrass/PPC64LE/TComb.lean` (its selection, negation and
addition by a call of `vg_<curve>_point_add`), over the signs of the bits of
`B = k + c₀` (`Proof/Weierstrass/Hamburg.lean`), the caller's, at `hb` from
`r3`: `J` combs of `w` teeth `s` bits apart, in `s` rounds. In round `i`,
comb `c`'s teeth are the bits `w s c + i + j s` (`j < w`), each a sign `±1`;
the top tooth is the digit's sign, and the other `w - 1` (complemented for a
clear top tooth) index the comb's row of `H = 2^(w-1)` entries, which hold
the points of the top tooth set. `R` is the entry of the last comb of round
`s - 1`, then the others are added, from the last down (`stepH`), and each
later round adds its combs' entries to `R` doubled (`dblH`, `R + R`). The
additions are calls of the point function of the curve's `CombForm`
(`formCall`): an entry, whose `Z` is one, by the mixed addition for `a = -3`
(`vg_<curve>_point_a3_add_affine`) or `a = 0`
(`vg_<curve>_point_a0_add_affine`), else, and for the doubling, by
`vg_<curve>_point_add` (`vg_<curve>_point_a3_add` for `a = -3`, whose `3b`
slot then holds `b`).

The only branches are on counters, and every address is `r3` plus a constant
and a public counter, or the table's address plus one: only the pointers may
affect timing.
-/

@[expose] public section

namespace VG.Impl.Weierstrass.PPC64LE

open VG.PPC64LE VG.Impl.Weierstrass VG.Impl.Mont.PPC64LE
open Point

namespace Point

/-- The point function of the form `f`'s addition, of an affine `Q` if
`aff`. -/
def formName (S : Impl.Weierstrass.Mont.Modulus) : CombForm → Bool → String
  | .m3, true => s!"vg_{S.curve}_point_a3_add_affine"
  | .m3, false => s!"vg_{S.curve}_point_a3_add"
  | .m0, true => ptName S true false
  | .gen, true => s!"vg_{S.curve}_point_add_affine"
  | _, _ => ptName S false false

/-- A call of it, on the working space in `r3`. -/
def formCall (S : Impl.Weierstrass.Mont.Modulus) (f : CombForm) (aff : Bool) : Prog isa :=
  .call (formName S f aff) (fnOps S false (f.ops aff sId pId qId oId))

end Point

namespace TCombCfg

variable (K : TCombCfg)

/-- `R = R + Q` by a call of the form `f`'s addition (`Q` affine if `aff`). -/
def addF (f : CombForm) (aff : Bool) : Prog isa :=
  .seq (.block (copyPt K.L.M.n K.P K.L.R)) <|
  .seq (formCall K.F f aff) (.block (copyPt K.L.M.n K.L.R K.O))

/-- The point functions' `3b` slot for the form `f`: `b` (`bm`, in
Montgomery's form) for `a = -3`, over the `3b` of `ladderSetup`. -/
def formSetup (f : CombForm) (bm : Nat) : List Instr :=
  match f with
  | .m3 => setConst K.L.M.n (b3At K.L.M.n) bm
  | _ => []

/-- `r4 = r3 + w s r31`: comb `r31`'s teeth are at `hb + i + j s` from it. -/
def hwin (s : Nat) : List Instr := [.li .r4 (K.w * s), .mul .r4 .r4 .r31, .add .r4 wb .r4]

/-- `r9 = Σ_{j<k} 2^j [r4 + d + j s]`, through `r5`. -/
def hhorner (s : Nat) : Nat → Nat → List Instr
  | _, 0 => [.li .r9 0]
  | d, k + 1 => hhorner s (d + s) k ++ [.add .r9 .r9 .r9, .lbz .r5 .r4 d, .add .r9 .r9 .r5]

/-- The entry, from 1, of comb `r31` in round `i`, into `r9`: the low `w - 1`
teeth `l`, then `l + 1` if the top tooth is set, else `H - l` (`l`
complemented in `w - 1` bits, by the mask of the top tooth's complement in
`r10`), through `r4`, `r5` and `r10`. -/
def hdigit (hb s i : Nat) : List Instr :=
  K.hwin s ++ hhorner s (hb + i) (K.w - 1) ++
  [.lbz .r10 .r4 (hb + i + (K.w - 1) * s), .subi .r10 .r10 1, .lsr .d .r10 .r10 (65 - K.w),
    .logic .xor .r9 .r9 .r10, .addi .r9 .r9 1]

/-- `r10` all ones if the top tooth of comb `r31` in round `i` is clear (the
entry is negated), through `r4`. -/
def hsignMask (hb s i : Nat) : List Instr :=
  K.hwin s ++ [.lbz .r4 .r4 (hb + i + (K.w - 1) * s), .subi .r10 .r4 1]

/-- Comb `r31`'s signed entry of round `i` into `Q`: its row's entry
selected, and `y = -y` for a clear top tooth. -/
def hentry (hb s i : Nat) : Prog isa :=
  .seq (.block (K.hdigit hb s i)) <| .seq K.select <|
  .seq (subCall K.F K.neg K.zero K.Q.y) <|
  .seq (.block (K.hsignMask hb s i)) (.block (sel K.L.M.n K.Q.y K.Q.y K.neg))

/-! ### The round at run time

For a loop over the rounds: `r30` holds the round plus one, which `hwinR` adds to `r4`, so
that the digits read the bits from `hb - 1` (`hb ≥ 1`) rather than `hb + i`. -/

/-- `r4 = r3 + w s r31 + r30`. -/
def hwinR (s : Nat) : List Instr := K.hwin s ++ [.add .r4 .r4 .r30]

/-- `hdigit` of round `r30 - 1`. -/
def hdigitR (hb s : Nat) : List Instr :=
  K.hwinR s ++ hhorner s (hb - 1) (K.w - 1) ++
  [.lbz .r10 .r4 (hb - 1 + (K.w - 1) * s), .subi .r10 .r10 1, .lsr .d .r10 .r10 (65 - K.w),
    .logic .xor .r9 .r9 .r10, .addi .r9 .r9 1]

/-- `hsignMask` of round `r30 - 1`. -/
def hsignMaskR (hb s : Nat) : List Instr :=
  K.hwinR s ++ [.lbz .r4 .r4 (hb - 1 + (K.w - 1) * s), .subi .r10 .r4 1]

/-- `hentry` of round `r30 - 1`. -/
def hentry30 (hb s : Nat) : Prog isa :=
  .seq (.block (K.hdigitR hb s)) <| .seq K.select <|
  .seq (subCall K.F K.neg K.zero K.Q.y) <|
  .seq (.block (K.hsignMaskR hb s)) (.block (sel K.L.M.n K.Q.y K.Q.y K.neg))

/-- Comb `r31 - 1` of round `i`: `r31 -= 1`, its signed entry added to `R`. -/
def stepH (hb s i : Nat) (f : CombForm) : Prog isa :=
  .seq (.block [decCounter]) (.seq (K.hentry hb s i) (K.addF f true))

/-- `R = 2 R`: `Q = R`, then `R = R + Q`. -/
def dblH (f : CombForm) : Prog isa := .seq (.block (copyPt K.L.M.n K.Q K.L.R)) (K.addF f false)

/-- The rounds `i - 1` down to `0`, each after a doubling: the `J` combs of
the round from the last down (`stepH`). -/
def roundsH (hb s : Nat) (f : CombForm) : Nat → Prog isa
  | 0 => .block []
  | i + 1 => .seq (K.dblH f) <| .seq (.block [.li .r31 K.J]) <|
      .seq (.loop (K.stepH hb s i f) more) (roundsH hb s f i)

/-- Hamburg's signed comb by the form `f`: `a` and `3b` (`b`, `bm`, for
`a = -3`) to the point functions' slots, `R` the entry of comb `J - 1` of
round `s - 1`, then the other combs of that round, and the rounds below it. -/
def combH (hb s : Nat) (f : CombForm) (bm : Nat) : Prog isa :=
  .seq (.block (ladderSetup K.L ++ K.formSetup f bm ++ [.li .r31 (K.J - 1)])) <|
  .seq (K.hentry hb s (s - 1)) <|
  .seq (.block (copyPt K.L.M.n K.L.R K.Q)) <|
  .seq (.loop (K.stepH hb s (s - 1) f) more) (K.roundsH hb s f (s - 1))

end TCombCfg

/-! ## One Jacobian accumulator, with incomplete additions

The rounds `s - 1` down to `0`, each round's combs from the first up
(`r31 = c`), into two Jacobian accumulators: `A`, in the point functions'
`P`, for every comb but the top one of its round, and `T`, in their `O`,
for the top combs. Round `s - 1`'s comb `0` and its top comb are loaded;
every other comb is added in place by the incomplete mixed addition
(`vg_<curve>_point_jmadd` into `P`, `vg_<curve>_point_jmadd_o` into `O`),
which `Proof/Weierstrass/HambSafe.lean` (`hamb_acc_ne`, `hamb_top_ne`) shows
exact. Between the rounds, both are doubled in place by the `a = -3`
Jacobian doubling (`vg_<curve>_point_jdbl`, `_jdbl_o`), exact on every
point. At the end both go to homogeneous coordinates in place
(`vg_<curve>_point_jtoh`, `_jtoh_o`), `Q = T`, and `R = A + T` by the
complete addition. -/

/-- The point function `vg_<curve>_point_<nm>` made of `ops`, called on the
working space in `r3`. -/
def opsCall (S : Impl.Weierstrass.Mont.Modulus) (nm : String) (ops : List FOp) : Prog isa :=
  .call s!"vg_{S.curve}_point_{nm}" (fnOps S false ops)

/-- `r6 = r31 - v`: zero for comb `v`. -/
def cIs (v : Nat) : List Instr := [.subi .r6 .r31 v]

/-- `r31 += 1`, then `r6 = r31 - J`: zero after the last comb. -/
def cNext (J : Nat) : List Instr := [.addi .r31 .r31 1, .subi .r6 .r31 J]

namespace TCombCfg

variable (K : TCombCfg)

/-- Comb `c = r31` of round `i` (the first, `s - 1`, if `fst`): its signed
entry to `Q`; the top comb loaded to `T` in the first round, else added to
it; any other loaded to `A` for comb `0` of the first round, else added to
it; then `r31 += 1`, and `r6 = r31 - J`. -/
def stepB (hb s i : Nat) (fst : Bool) : Prog isa :=
  .seq (K.hentry hb s i) <| .seq (.block (cIs (K.J - 1))) <|
  .seq (.ite (.zero .d .r6)
    (if fst then .block (copyPt K.L.M.n K.O K.Q) else opsCall K.F "jmadd_o" (jmaddIP sId oId qId))
    (if fst then .ite (.zero .d .r31) (.block (copyPt K.L.M.n K.P K.Q)) (opsCall K.F "jmadd" (jmaddIP sId pId qId))
      else opsCall K.F "jmadd" (jmaddIP sId pId qId))) <|
  .block (cNext K.J)

/-- `A = 2 A` and `T = 2 T`, in place. -/
def dblB : Prog isa :=
  .seq (opsCall K.F "jdbl" (dblJMulT sId pId)) (opsCall K.F "jdbl_o" (dblJMulT sId oId))

/-- Round `i`: `A` and `T` doubled but before the first round, `s - 1`;
then its combs from `r31 = 0` up (`stepB`). -/
def roundB (hb s i : Nat) : Prog isa :=
  .seq (if i + 1 = s then .block [] else K.dblB) <| .seq (.block [.li .r31 0]) <|
    .loop (K.stepB hb s i (decide (i + 1 = s))) (.nonzero .d .r6)

/-- The rounds `i - 1` down to `0`. -/
def roundsB (hb s : Nat) : Nat → Prog isa
  | 0 => .block []
  | i + 1 => .seq (K.roundB hb s i) (roundsB hb s i)

/-- `R = A + T`: both to homogeneous coordinates in place, `Q = T`, then the
complete addition of the form `f`. -/
def sumB (f : CombForm) : Prog isa :=
  .seq (opsCall K.F "jtoh" (jtohIP sId pId)) <|
  .seq (opsCall K.F "jtoh_o" (jtohIP sId oId)) <|
  .seq (.block (copyPt K.L.M.n K.Q K.O)) <|
  .seq (formCall K.F f false) (.block (copyPt K.L.M.n K.L.R K.O))

/-- Hamburg's signed comb with one Jacobian accumulator, by the form `f`
(`a = -3`): `a` and `3b` (`b`, `bm`) to the point functions' slots, the
rounds `s - 1` down to `0` (`roundB`), then `R = A + T`. -/
def combB (hb s : Nat) (f : CombForm) (bm : Nat) : Prog isa :=
  .seq (.block (ladderSetup K.L ++ K.formSetup f bm)) <| .seq (K.roundsB hb s s) (K.sumB f)

end TCombCfg

end VG.Impl.Weierstrass.PPC64LE
