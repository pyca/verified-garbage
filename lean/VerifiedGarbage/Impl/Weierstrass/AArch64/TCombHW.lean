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

end VG.Impl.Weierstrass.AArch64.TCombCfg

namespace VG.Impl.Weierstrass.AArch64

open VG.AArch64 VG.Impl.Mont VG.Impl.Mont.AArch64 VG.Impl.Weierstrass

/-- A group of full combs of the comb: its configuration (its teeth `w`, its `J = s · count`
combs of all rounds, its first bit `bits`, the bytes of its bits `kbytes`; the field, slots and
table `tsym` the comb's), and its first row in the table, in rows of its own `2^(w - 1)`
entries. -/
structure TCombGroup where
  K : TCombCfg
  row : Nat

namespace TCombGroup

variable (g : TCombGroup)

/-- `x21` = the address of the group's row `x19` (the table's row `row + x19`), from the static
`tsym`'s, through `x17` (and `x16`, for a row past the first). -/
def selSetupG : List Instr :=
  if g.row = 0 then g.K.selSetupW
  else [.adrSym .x21 g.K.tsym, .movz .x .x17 (BitVec.ofNat 16 g.K.tblBytes) 0, .addImm .x .x16 .x19 g.row,
    .mul .x .x17 .x16 .x17, .add .x .x21 .x21 .x17]

/-- Comb `x19`'s digit in round `i` (in `x2`), its row's address in `x21` and the broadcasts of
its magnitude, for the woven selection. -/
def prepG (s i : Nat) : List Instr := g.K.hdigit s i ++ g.selSetupG ++ [.movz .x .x5 1 0] ++ selBcast

/-- The selection's accumulators stored to `E`, and comb `x19`'s entry negated in round `i` if
its top tooth is clear. -/
def finG (s i : Nat) : List Instr :=
  selStore g.K.M.n 0 (g.K.M.n / 2) g.K.E.x ++ selStore g.K.M.n (g.K.M.n / 2) (g.K.M.n / 2) g.K.E.y ++
    g.K.hnegY s i

/-- With comb `x19`'s entry in `E`: `x19 -= 1`, then comb `x19`'s selection woven with
`A = A + E` (`madd`), stored to `E` and negated. -/
def stepG (s i : Nat) (madd : Prog isa) : Prog isa :=
  .seq (.block (.subImm .x .x19 .x19 1 :: g.prepG s i)) <| .seq madd (.block (g.finG s i))

/-- The group's last comb's entry, in round `i`, into `E` (negated), by the selection alone
(`selectL`): its digit and sign with `x19` the comb, its row with `x19` the table's row. -/
def firstG (s i : Nat) : Prog isa :=
  if g.row = 0 then
    .seq (.block (.movz .x .x19 (BitVec.ofNat 16 (g.K.J / s - 1)) 0 :: g.K.hdigit s i)) <|
    .seq g.K.selectL (.block (g.K.hnegY s i))
  else
    .seq (.block (.movz .x .x19 (BitVec.ofNat 16 (g.K.J / s - 1)) 0 :: g.K.hdigit s i ++
      [.movz .x .x19 (BitVec.ofNat 16 (g.row + g.K.J / s - 1)) 0])) <|
    .seq g.K.selectL
      (.block (.movz .x .x19 (BitVec.ofNat 16 (g.K.J / s - 1)) 0 :: g.K.hnegY s i))

/-- `A = A + E` woven with the selection of the group's last comb in round `i`, stored to `E`
and negated. -/
def nextG (s i : Nat) (madd : Prog isa) : Prog isa :=
  .seq (.block (.movz .x .x19 (BitVec.ofNat 16 (g.K.J / s - 1)) 0 :: g.prepG s i)) <|
  .seq madd (.block (g.finG s i))

/-- The top comb's entry of round `i` (a group of one comb), negated if its top tooth is clear,
in `E`: its digit and sign with `x19 = 0`, its entry from its row (`x19 = row`). -/
def topEntryG (s i : Nat) : Prog isa :=
  .seq (.block ([.movz .x .x19 0 0] ++ g.K.hdigit s i ++ [.movz .x .x19 (BitVec.ofNat 16 g.row) 0])) <|
  .seq g.K.selectL <|
  .block ([.movz .x .x19 0 0] ++ g.K.hnegY s i)

end TCombGroup

/-- The groups' full combs of round `i`, the first group's last comb's entry in `E`: each group's
steps down to its comb `0`, whose addition is woven with the next group's last comb's
selection, or, for the last group, with a selection left unused. -/
def groupsHW (s i : Nat) (madd : Prog isa) : List TCombGroup → Prog isa
  | [] => .block []
  | g :: gs =>
    .seq (.loop (g.stepG s i madd) (.nonzero .x .x19)) <|
    match gs with
    | [] => madd
    | h :: _ => .seq (h.nextG s i madd) (groupsHW s i madd gs)

/-- The rounds `i - 1` down to `0`: the accumulator doubled (by `ar`'s program), the top comb's
entry added, woven with the first group's last comb's selection, then the groups' combs. -/
def roundsHW (A : Pt) (M : Mod) (S : RcbSlots) (zzz : Nat) (gs : List TCombGroup) (top : TCombGroup)
    (s : Nat) (madd : Prog isa) (ar : Mod → List FOp → Prog isa) : Nat → Prog isa
  | 0 => .block []
  | i + 1 =>
    .seq (ar M (dblZAIP S A zzz)) <| .seq (top.topEntryG s i) <|
    .seq (match gs with | [] => .block [] | g :: _ => g.nextG s i madd) <|
    .seq (groupsHW s i madd gs) (roundsHW A M S zzz gs top s madd ar i)

/-- Hamburg's signed comb (`TCombHJ.combHJT`'s), in groups of full combs `gs` (the last starting
at bit 0) and a top comb `top`, its mixed additions `madd` woven with the selections: `A` the top
comb's entry of round `s - 1` (`ZZ = ZZZ = 1`), the first group's last comb's entry selected,
the groups' combs added, then the later rounds (`roundsHW`); then `A` in homogeneous coordinates
(`ztohIP`, by `ar`'s program), with `Y = 1` where `Z = 0` (`outFix`). The field, slots and table
are the top comb's configuration's, which every group's shares. -/
def combHW (gs : List TCombGroup) (top : TCombGroup) (s : Nat) (madd : Prog isa)
    (ar : Mod → List FOp → Prog isa) : Prog isa :=
  .seq (top.topEntryG s (s - 1)) <|
  .seq (.block (copyPt top.K.M.n top.K.A top.K.E ++ copy top.K.M.n top.K.zzz top.K.E.z)) <|
  .seq (match gs with | [] => .block [] | g :: _ => g.firstG s (s - 1)) <|
  .seq (groupsHW s (s - 1) madd gs) <|
  .seq (roundsHW top.K.A top.K.M top.K.S top.K.zzz gs top s madd ar (s - 1)) <|
  .seq (ar top.K.M (ztohIP top.K.A top.K.zzz)) (.block top.K.outFix)

end VG.Impl.Weierstrass.AArch64
