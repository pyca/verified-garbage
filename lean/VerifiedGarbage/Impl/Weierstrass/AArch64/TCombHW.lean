module

public import VerifiedGarbage.Impl.Weierstrass.AArch64.TCombHJ
public import VerifiedGarbage.Impl.Weave

/-!
# The step of Hamburg's signed comb with its addition woven with the next entry's selection, on AArch64

For the signed comb of `TCombHJ.lean`'s steps (one XYZZ accumulator, the incomplete mixed addition
`maddZIP`), every mixed addition is woven with the selection of the entry added next, as the Booth
comb's `TCombJ.stepJP`: the addition's code (scalar, reading `E` and writing `A`, `zzz` and the
temporaries) and the pass of the selection (`selPass`, vector code reading only the table at `x21`)
interleaved (`maddW`), inline or as a call (`maddCallW`). Before it, the next comb's digit, its
table's address in `x21` and the broadcasts of its magnitude (`prepG`); after it, the selection's
accumulators stored to `E` and the entry negated if its top tooth is clear (`finG`). `stepG` is the
step; `TCombLoopW.lean` makes the comb of it.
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
`tsym`'s, through `x17`: row `x19`'s address, then `row` rows further for a group past the first. -/
def selSetupG : List Instr :=
  g.K.selSetupW ++ if g.row = 0 then [] else
    [.movz .x .x17 (BitVec.ofNat 16 (g.row * g.K.tblBytes)) 0, .add .x .x21 .x21 .x17]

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

end TCombGroup

end VG.Impl.Weierstrass.AArch64
