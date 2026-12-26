module

public import VerifiedGarbage.Proof.Fe48.X86_64.FldSym

/-!
# The values of a symbolic run's atoms, from its inputs

A symbolic run (`FldSym.lean`) gives each product an atom and an obligation `(k, a, b)`: atom `k` is the product of
the linear combinations `a` and `b`. Given the inputs' values, `envO` gives every product atom its value, in the
order of the obligations; when each obligation's atoms come before its own and the atoms increase (`OkO`), the
values meet every obligation (`envO_ok`), which is what `seqX_sym` needs.
-/

@[expose] public section

namespace VG.Proof.Fe48.X86_64

variable {m : Nat} [NeZero m]

/-- `E` with atom `k` set to `v`. -/
def upd (E : Nat → Fin m) (k : Nat) (v : Fin m) (a : Nat) : Fin m := if a = k then v else E a

/-- The obligations' products, in order, from the inputs' values `E`. -/
def envO (E : Nat → Fin m) : List (Nat × List Tm × List Tm) → Nat → Fin m
  | [] => E
  | q :: O => envO (upd E q.1 (evF E q.2.1 * evF E q.2.2)) O

/-- Every atom of `l` is below `k`. -/
def belowT (k : Nat) (l : List Tm) : Bool := l.all fun t => decide (t.i < k)

/-- The obligations' atoms increase from `lo`, and each obligation's factors use only earlier atoms. -/
def OkO : Nat → List (Nat × List Tm × List Tm) → Bool
  | _, [] => true
  | lo, q :: O => decide (lo ≤ q.1) && belowT q.1 q.2.1 && belowT q.1 q.2.2 && OkO (q.1 + 1) O

theorem evF_one (E : Nat → Fin m) (i : Nat) : evF E [⟨i, 1, false⟩] = E i := by
  simp only [evF, Bool.cond_false, fin1]
  grind

theorem envO_low : ∀ (O : List (Nat × List Tm × List Tm)) (lo : Nat) (E : Nat → Fin m), OkO lo O = true →
    ∀ a < lo, envO E O a = E a
  | [], _, _, _, _, _ => rfl
  | q :: O, lo, E, h, a, ha => by
    simp only [OkO, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [envO, envO_low O (q.1 + 1) _ h.2 a (by omega), upd, ite_eq_right_iff.2 (fun h' => by omega)]

theorem below_mem {k : Nat} {l : List Tm} (h : belowT k l = true) : ∀ t ∈ l, t.i < k := by
  intro t ht
  simp only [belowT, List.all_eq_true, decide_eq_true_eq] at h
  exact h t ht

theorem envO_ok : ∀ (O : List (Nat × List Tm × List Tm)) (lo : Nat) (E : Nat → Fin m), OkO lo O = true →
    ∀ q ∈ O, envO E O q.1 = evF (envO E O) q.2.1 * evF (envO E O) q.2.2
  | [], _, _, _, _, h => absurd h List.not_mem_nil
  | q :: O, lo, E, h, r, hr => by
    simp only [OkO, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨_, ha⟩, hb⟩, hO⟩ := h
    rcases List.mem_cons.1 hr with rfl | hr
    · have keep : ∀ l : List Tm, belowT r.1 l = true →
          evF (envO (upd E r.1 (evF E r.2.1 * evF E r.2.2)) O) l = evF E l := fun l hl => by
        rw [evF_congr fun t ht => envO_low O (r.1 + 1) _ hO t.i (by have := below_mem hl t ht; omega)]
        exact evF_congr fun t ht => by
          rw [upd, ite_eq_right_iff.2 (fun h' => by have := below_mem hl t ht; omega)]
      rw [envO, keep _ ha, keep _ hb, envO_low O (r.1 + 1) _ hO r.1 (by omega), upd, ite_eq_left_iff.2 (fun h' => absurd rfl h')]
    · exact envO_ok O (q.1 + 1) _ hO r hr

end VG.Proof.Fe48.X86_64
