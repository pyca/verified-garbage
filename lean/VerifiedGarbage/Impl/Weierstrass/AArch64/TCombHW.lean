module

public import VerifiedGarbage.Impl.Weierstrass.AArch64.TCombHJ
public import VerifiedGarbage.Impl.Weave

/-!
# Hamburg's signed comb with XYZZ additions, each woven with the next entry's selection, on AArch64

`TCombHJ.lean`'s comb (`combHJT`: two rounds of `J / s` full combs of `w` teeth and a top comb of
`t`, one XYZZ accumulator, the incomplete mixed addition `maddZIP`), with every mixed addition
woven with the selection of the entry added next, as the Booth comb's `TCombJ.stepJP`: the
addition's code (scalar, reading `E` and writing `A`, `zzz` and the temporaries) and the pass of
the selection (`selPass`, vector code reading only the table at `x21`) interleaved
(`maddW`). Before it, the next comb's digit, its table's address in `x21` and the broadcasts of
its magnitude (`prepW`); after it, the selection's accumulators stored to `E` and the entry
negated if its top tooth is clear (`finW`).

`combHW s t madd ar` runs `madd`, that woven addition inline or as a call (the caller's choice),
for every mixed addition: the full combs' (`stepHW`), each round's top comb's (woven with the
selection of the round's last full comb, `topHW`), and comb `0`'s, whose woven selection is
unused (`fullHW`). The first round's last full comb's entry is selected alone (`selectL`), as
the top comb's entries are; the doubling and the conversion are `ar`'s field programs.
-/

@[expose] public section

namespace VG.Impl.Weierstrass.AArch64.TCombCfg

open VG.AArch64 VG.Impl.Mont VG.Impl.Mont.AArch64 VG.Impl.Weierstrass

variable (K : TCombCfg)

/-- `x21` = table `x19`'s address, from the static `tsym`'s, through `x17`. -/
def selSetupW : List Instr :=
  [.adrSym .x21 K.tsym, .movz .x .x17 (BitVec.ofNat 16 K.tblBytes) 0, .mul .x .x17 .x19 .x17,
    .add .x .x21 .x21 .x17]

/-- `A = A + E` in place (`maddZIP`, by the forwarded field program `mc`), woven with the pass of
the selection of the table at `x21`. -/
def maddW (mc : List Instr) : List Instr := Impl.Weave.weave mc (K.selPass 0 K.M.n .x21)

/-- The woven addition as a call of the function `name`, `x30` in lane 0 of `v29` around it. -/
def maddCallW (name : String) (mc : List Instr) : Prog isa :=
  .seq (.block [.vop (.ins .d2 .v29 0 .x30)]) <|
  .seq (.call name (.block (K.maddW mc))) (.block [.umov .x .x30 .v29 0])

/-- Comb `x19`'s digit in round `i` (in `x2`), its table's address in `x21` and the broadcasts
of its magnitude, for the woven selection. -/
def prepW (s i : Nat) : List Instr :=
  K.hdigit s i ++ K.selSetupW ++ [.movz .x .x5 1 0] ++ selBcast

/-- The selection's accumulators stored to `E`, and comb `x19`'s entry negated in round `i` if
its top tooth is clear. -/
def finW (s i : Nat) : List Instr :=
  selStore K.M.n 0 (K.M.n / 2) K.E.x ++ selStore K.M.n (K.M.n / 2) (K.M.n / 2) K.E.y ++ K.hnegY s i

/-- With comb `x19`'s entry in `E`: `x19 -= 1`, then comb `x19`'s selection woven with
`A = A + E` (`madd`), stored to `E` and negated. -/
def stepHW (s i : Nat) (madd : Prog isa) : Prog isa :=
  .seq (.block (.subImm .x .x19 .x19 1 :: K.prepW s i)) <| .seq madd (.block (K.finW s i))

/-- Round `i`'s full combs, the last's entry in `E`: the steps down to comb `0`, then its
addition (its woven selection unused). -/
def fullHW (s i : Nat) (madd : Prog isa) : Prog isa :=
  .seq (.loop (K.stepHW s i madd) (.nonzero .x .x19)) madd

/-- Round `i`'s top comb's entry in `E`, then `A = A + E` woven with the selection of the round's
last full comb, stored to `E` and negated. -/
def topHW (s t i : Nat) (madd : Prog isa) : Prog isa :=
  .seq (K.topEntry s t i) <|
  .seq (.block (.movz .x .x19 (BitVec.ofNat 16 (K.J / s - 1)) 0 :: K.prepW s i)) <|
  .seq madd (.block (K.finW s i))

/-- The rounds `i - 1` down to `0`: the accumulator doubled (by `ar`'s program), the top comb's
entry added, then the full combs'. -/
def roundsHW (s t : Nat) (madd : Prog isa) (ar : Mod → List FOp → Prog isa) : Nat → Prog isa
  | 0 => .block []
  | i + 1 => .seq (ar K.M (dblZAIP K.S K.A K.zzz)) <| .seq (K.topHW s t i madd) <|
      .seq (K.fullHW s i madd) (roundsHW s t madd ar i)

/-- The comb (`combHJT`'s), its mixed additions `madd` woven with the selections: `A` the top
comb's entry of round `s - 1` (`ZZ = ZZZ = 1`), the round's last full comb's entry selected,
the full combs' added, then the later rounds (`roundsHW`); then `A` in homogeneous coordinates
(`ztohIP`, by `ar`'s program), with `Y = 1` where `Z = 0` (`outFix`). -/
def combHW (s t : Nat) (madd : Prog isa) (ar : Mod → List FOp → Prog isa) : Prog isa :=
  .seq (K.topEntry s t (s - 1)) <|
  .seq (.block (copyPt K.M.n K.A K.E ++ copy K.M.n K.zzz K.E.z)) <|
  .seq (.block (.movz .x .x19 (BitVec.ofNat 16 (K.J / s - 1)) 0 :: K.hdigit s (s - 1))) <|
  .seq K.selectL <| .seq (.block (K.hnegY s (s - 1))) <|
  .seq (K.fullHW s (s - 1) madd) <|
  .seq (K.roundsHW s t madd ar (s - 1)) <|
  .seq (ar K.M (ztohIP K.A K.zzz)) (.block K.outFix)

end VG.Impl.Weierstrass.AArch64.TCombCfg
