module

public import VerifiedGarbage.Impl.Weierstrass.AArch64.TCombHW
public import VerifiedGarbage.Impl.Weierstrass.AArch64.TCombLoop

/-!
# Hamburg's signed comb as one loop of rounds, its additions woven with the selections, on AArch64

`TCombLoop.lean`'s comb of `s` rounds of `J / s` combs, with `TCombHW.lean`'s woven additions: every
mixed addition runs with the selection of the entry added next, across the rounds too (the last
addition of a round selects the first entry of the next, which the doubling leaves alone). The
entries of the first two combs are selected alone. `x19` is the comb and `x21` the round, except
in the addition, which reads the table's row at `x21`, and in the doubling: there `x19` keeps both
(`packR`), which is the one register that they never write.
-/

@[expose] public section

namespace VG.Impl.Weierstrass.AArch64.TCombCfg

open VG.AArch64 VG.Impl.Mont VG.Impl.Mont.AArch64 VG.Impl.Weierstrass

variable (K : TCombCfg)

/-- `x19 = x19 + 2¹² x3`. -/
def packX3 : List Instr := [.addShift .lsl .x .x19 .x19 .x3 12]

/-- Comb `x19`'s digit in round `x21` (in `x2`), its row's address in `x21`, the broadcasts of its
magnitude, and both counters in `x19`, for the woven selection. -/
def prepR (s : Nat) : List Instr :=
  K.hdigitR s ++ ([.addImm .x .x3 .x21 0] ++ (K.selSetupW ++ ([.movz .x .x5 1 0] ++ (selBcast ++ packX3))))

/-- The selection's accumulators stored to `E`, both counters out of `x19` again, and the entry
negated if its top tooth is clear. -/
def finR (s : Nat) : List Instr :=
  (selStore K.M.n 0 (K.M.n / 2) K.E.x ++ selStore K.M.n (K.M.n / 2) (K.M.n / 2) K.E.y) ++
    (unpackR ++ K.negYBy (K.hsignMaskR s))

/-- `A = A + E` (`madd`), woven with the selection of comb `x19`'s entry of round `x21`, then in `E`. -/
def weaveR (s : Nat) (madd : Prog isa) : Prog isa :=
  .seq (.block (K.prepR s)) <| .seq madd (.block (K.finR s))

/-- The next comb of the round, its woven addition `wv` (`weaveR`). -/
def stepR (wv : Prog isa) : Prog isa := .seq (.block [decCounter]) wv

/-- Comb `x19`'s entry of round `x21` in `E`, by the selection alone. -/
def entryR (s : Nat) : Prog isa :=
  .seq (.block (K.hdigitR s)) <| .seq K.selectL (.block (K.negYBy (K.hsignMaskR s)))

/-- The rest of round `x21`, from the entry of comb `x19` in `E`, and the doubling, with the first
entry of the round below in `E`. -/
def roundR (ar : Mod → List FOp → Prog isa) (s : Nat) (wv : Prog isa) : Prog isa :=
  .seq (.loop (stepR wv) (.nonzero .x .x19)) <|
  .seq (.block [.subImm .x .x21 .x21 1, .movz .x .x19 (BitVec.ofNat 16 (K.J / s - 1)) 0]) <|
  .seq wv <|
  .seq (.block packR) <| .seq (ar K.M (dblZAIP K.S K.A K.zzz)) (.block unpackR)

/-- The signed comb of `s ≥ 2` rounds of `J / s ≥ 3` combs of `w` teeth: `A = [k]G` in homogeneous
coordinates (`ztohIP`), with `Y = 1` where `Z = 0` (`outFix`). The last addition's selection is
unused. Every addition but the first is `wv`, which adds the entry in `E` and leaves comb `x19`'s of
round `x21` there. -/
def combLWith (ar : Mod → List FOp → Prog isa) (wv : Prog isa) (s : Nat) : Prog isa :=
  .seq (.block [.movz .x .x21 (BitVec.ofNat 16 (s - 1)) 0, .movz .x .x19 (BitVec.ofNat 16 (K.J / s - 1)) 0]) <|
  .seq (K.entryR s) <| .seq (.block K.loadE) <|
  .seq (.block [decCounter]) <| .seq (K.entryR s) <|
  .seq (.loop (K.roundR ar s wv) (.nonzero .x .x21)) <|
  .seq (.loop (stepR wv) (.nonzero .x .x19)) <|
  .seq wv <|
  .seq (ar K.M (ztohIP K.A K.zzz)) (.block K.outFix)

/-- `combLWith`, its additions `madd` woven with the selections (`weaveR`). -/
def combLW (ar : Mod → List FOp → Prog isa) (madd : Prog isa) (s : Nat) : Prog isa :=
  K.combLWith ar (K.weaveR s madd) s

end VG.Impl.Weierstrass.AArch64.TCombCfg
