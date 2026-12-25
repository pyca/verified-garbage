module

public import VerifiedGarbage.Impl.P384.AArch64.Tree
public import VerifiedGarbage.Proof.P384.AArch64.Steps
public import VerifiedGarbage.Proof.P384.AArch64.TreeCol

/-! # The tree comb's column steps compute a column -/

@[expose] public section

namespace VG.Proof.P384.AArch64.TreeSteps

open VG.Proof.P384.AArch64 VG.Proof.P384.AArch64.TreeCol VG.Impl.P384.AArch64.Tree

variable {q : Nat} [NeZero q]

theorem first_ev {h : Fin q} (E : Nat → Fin q) (X Y W : Fin q) :
    let E' := evs h E firstSteps
    let R := colF true (fun i => E i) (fun i => E (4 + i)) X Y W
    E' 10 = R.1 ∧ E' 11 = R.2.1 ∧ E' 12 = R.2.2 := by
  simp only [evs, firstSteps, upd, evS, Nat.reduceEqDiff, colF, leavesF, chordF, pairF,
    Nat.reduceAdd, ↓reduceIte]
  refine ⟨?_, ?_, ?_⟩ <;> grind -lia

theorem col_ev {h : Fin q} (E : Nat → Fin q) :
    let E' := evs h E colSteps
    let R := colF false (fun i => E i) (fun i => E (4 + i)) (E 10) (E 11) (E 12)
    E' 10 = R.1 ∧ E' 11 = R.2.1 ∧ E' 12 = R.2.2 := by
  simp only [evs, colSteps, upd, evS, Nat.reduceEqDiff, colF, leavesF, chordF, pairF,
    Nat.reduceAdd, ↓reduceIte, Bool.false_eq_true]
  refine ⟨?_, ?_, ?_⟩ <;> grind -lia

end VG.Proof.P384.AArch64.TreeSteps
