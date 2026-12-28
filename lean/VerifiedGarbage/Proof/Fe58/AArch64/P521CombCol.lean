module

-- separate module: the columns' identities (by `grind`) read only the steps, so a change to the code around them does not check them again

public import VerifiedGarbage.Proof.Fe58.AArch64.Steps
public import VerifiedGarbage.Impl.Fe58.AArch64.P521Comb
public import VerifiedGarbage.Proof.P521.TreeCol

/-!
# The P-521 comb's columns over the field (AArch64)

What the parts of a column (`Impl/Fe58/AArch64/P521Comb.lean`) do to the elements in the slots (`evI`), and that the
columns' lists are the sums of `Proof/P521/TreeCol.lean`.
-/

@[expose] public section

namespace VG.Proof.Fe58.AArch64.Comb

open VG.Impl.Fe58.AArch64 VG.Impl.Fe58.AArch64.Comb VG.Proof.P521.TreeCol

variable {p : Nat} [NeZero p]

/-- The slots' elements after a part of a column, and how many entries it has stored, where the `i`th is `ent i`. -/
def evI (ent : Nat → Fin p × Fin p) (E : Nat → Fin p) (i : Nat) : Item → (Nat → Fin p) × Nat
  | .st s | .sel s => (upd E s.o (Step.ev E s), i)
  | .scan => (E, i)
  | .pick => (upd (upd E (15 + 2 * (i % 4)) (ent i).1) (16 + 2 * (i % 4)) (ent i).2, i + 1)
  | .cp n o => (upd E o (E n), i)

def evIs (ent : Nat → Fin p × Fin p) (E : Nat → Fin p) (i : Nat) : List Item → (Nat → Fin p) × Nat
  | [] => (E, i)
  | x :: xs => evIs ent (evI ent E i x).1 (evI ent E i x).2 xs

/-- The two points and the scale in slots 4 to 8. -/
def two5 (E : Nat → Fin p) : Fin p × Fin p × Fin p × Fin p × Fin p := (E 4, E 5, E 6, E 7, E 8)

/-! The steps' numbers without the units that their form adds: what is left is the columns' formulas word for word. -/

theorem one_mul_ (x : Fin p) : 1 * x = x := by grind
theorem add_zero_ (x : Fin p) : x + 0 = x := by grind
theorem add_neg_ (x y : Fin p) : x + -y = x - y := by grind

theorem first_ev (ent : Nat → Fin p × Fin p) (E : Nat → Fin p) :
    two5 (evIs ent E 0 firstI).1 = firstF (fun i => E (15 + 2 * i)) (fun i => E (16 + 2 * i)) := by
  have o1 : Fin.ofNat p 1 = 1 := rfl
  have o2 : Fin.ofNat p 2 = 2 := rfl
  simp only [evIs, firstI, evI, upd, Step.ev, Fo.ev, Ad.ev, Nat.reduceEqDiff, ite_true, ite_false, o1, o2, two5, firstF, leavesF, sumF,
    Nat.reduceMul, Nat.reduceAdd, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> grind -lia

theorem last_ev (ent : Nat → Fin p × Fin p) (E : Nat → Fin p) :
    let E' := (evIs ent E 0 lastI).1
    (E' 7, E' 5, E' 9) = lastF (two5 E) := by
  have o1 : Fin.ofNat p 1 = 1 := rfl
  simp only [evIs, lastI, evI, upd, Step.ev, Fo.ev, Ad.ev, Nat.reduceEqDiff, ite_true, ite_false, o1, two5, lastF, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> grind -lia

theorem col_ev (ent : Nat → Fin p × Fin p) (E : Nat → Fin p) :
    two5 (evIs ent E 0 colI).1 = colF (fun i => E (15 + 2 * i)) (fun i => E (16 + 2 * i)) (two5 E) := by
  have o1 : Fin.ofNat p 1 = 1 := rfl
  have o2 : Fin.ofNat p 2 = 2 := rfl
  simp only [evIs, colI, evI, upd, Step.ev, Fo.ev, Ad.ev, Nat.reduceEqDiff, ite_true, ite_false, o1, o2, two5, colF, leavesF, chordF, sumF,
    Nat.reduceMul, Nat.reduceAdd, Nat.reduceMod, one_mul_, add_zero_, add_neg_]

theorem col_ent (ent : Nat → Fin p × Fin p) (E : Nat → Fin p) (k : Nat) (hk : k < 4) :
    (evIs ent E 0 colI).1 (15 + 2 * k) = (ent k).1 ∧ (evIs ent E 0 colI).1 (16 + 2 * k) = (ent k).2 := by
  match k, hk with
  | 0, _ | 1, _ | 2, _ | 3, _ =>
    simp only [evIs, colI, evI, upd, Nat.reduceEqDiff, ite_true, ite_false, Nat.reduceMul, Nat.reduceAdd, Nat.reduceMod, and_self]

end VG.Proof.Fe58.AArch64.Comb
