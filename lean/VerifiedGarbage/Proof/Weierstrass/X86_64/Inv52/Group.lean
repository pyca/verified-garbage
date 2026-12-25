module

public import VerifiedGarbage.Impl.Weierstrass.X86_64.Inv52
public import VerifiedGarbage.Proof.Framework.Semantics
import VerifiedGarbage.Proof.Framework.Block

/-!
# The P-384 IFMA inversion on x86-64: a group of steps with its side work

`group` interleaves `n` steps with a list of side items. If each step keeps
the side work's invariant and each item keeps the steps' invariant, the
group as a whole ends with both (`group_ok`): no instruction has to be
moved past another.
-/

@[expose] public section

namespace VG.Proof.Weierstrass.X86_64.Inv52

open VG VG.X86_64 VG.Impl.Weierstrass.X86_64.Inv52

theorem block_flatten_cons (x : List Instr) (xs : List (List Instr)) {s : State} {Q : State → Prop}
    (h : WP isa (.block x) s fun s' => WP isa (.block xs.flatten) s' Q) :
    WP isa (.block (x :: xs).flatten) s Q := by
  rw [List.flatten_cons]; exact WP.block_append h

/-- The rotation after `m` steps. -/
def rotN : Nat → Rot → Rot
  | 0, r => r
  | k + 1, r => rotN k r.step.2

/-- A group's rotation is its steps' alone. -/
theorem group_snd : ∀ m n r L, (group m n r L).2 = rotN m r := by
  intro m
  induction m with
  | zero => intro n r L; rfl
  | succ m ih => intro n r L; simp only [group, rotN, ih]

section
variable (L : List (List Instr)) (S : Nat → State → Prop) (C : Nat → Rot → State → Prop)

/-- Items `j, j + 1, …` (at most `q` of them) end in `S` at the index after the last. -/
theorem items_ok
    (hside : ∀ j a r s, (h : j < L.length) → S j s → C a r s →
      WP isa (.block L[j]) s fun s' => S (j + 1) s' ∧ C a r s') :
    ∀ q j a r s, S j s → C a r s →
      WP isa (.block ((L.drop j).take q).flatten) s fun s' =>
        S (min (j + q) (max j L.length)) s' ∧ C a r s' := by
  intro q
  induction q with
  | zero =>
    intro j a r s hS hC
    simp only [List.take_zero, List.flatten_nil, Nat.add_zero]
    exact WP.block_nil ⟨by rw [Nat.min_eq_left (Nat.le_max_left _ _)]; exact hS, hC⟩
  | succ q ih =>
    intro j a r s hS hC
    by_cases hj : j < L.length
    · rw [List.drop_eq_getElem_cons hj, List.take_succ_cons]
      apply block_flatten_cons
      refine (hside j a r s hj hS hC).mono fun s' ⟨hS', hC'⟩ => (ih (j + 1) a r s' hS' hC').mono ?_
      intro t ⟨h1, h2⟩
      refine ⟨?_, h2⟩
      rwa [show min (j + 1 + q) (max (j + 1) L.length) = min (j + (q + 1)) (max j L.length) by omega] at h1
    · rw [List.drop_eq_nil_of_le (by omega)]
      simp only [List.take_nil, List.flatten_nil]
      exact WP.block_nil ⟨by rw [show min (j + (q + 1)) (max j L.length) = j by omega]; exact hS, hC⟩

/-- A group: `m` steps from the `a`-th, with the items from the `j`-th spread among them. -/
theorem group_ok
    (hstep : ∀ a r j s, S j s → C a r s →
      WP isa (.block r.step.1) s fun s' => S j s' ∧ C (a + 1) r.step.2 s')
    (hside : ∀ j a r s, (h : j < L.length) → S j s → C a r s →
      WP isa (.block L[j]) s fun s' => S (j + 1) s' ∧ C a r s') :
    ∀ m n r j a s, j ≤ L.length → S j s → C a r s →
      WP isa (.block (group m n r (L.drop j)).1) s fun s' =>
        S L.length s' ∧ C (a + m) (group m n r (L.drop j)).2 s' := by
  intro m
  induction m with
  | zero =>
    intro n r j a s hj hS hC
    have := items_ok L S C hside (L.length - j) j a r s hS hC
    simp only [group, Nat.add_zero]
    rw [List.take_of_length_le (by simp)] at this
    refine this.mono fun s' ⟨h1, h2⟩ => ⟨?_, h2⟩
    rwa [show min (j + (L.length - j)) (max j L.length) = L.length by omega] at h1
  | succ m ih =>
    intro n r j a s hj hS hC
    simp only [group, List.append_assoc]
    apply WP.block_append
    refine (hstep a r j s hS hC).mono fun s₁ ⟨hS₁, hC₁⟩ => ?_
    apply WP.block_append
    generalize hq : (if L.drop j = [] then 0 else max ((L.drop j).length / (m + 1)) 1) = q
    refine (items_ok L S C hside q j (a + 1) r.step.2 s₁ hS₁ hC₁).mono fun s₂ ⟨hS₂, hC₂⟩ => ?_
    rw [List.drop_drop]
    by_cases hl : j + q ≤ L.length
    · have := ih n r.step.2 (j + q) (a + 1) s₂ hl
        (by rwa [show min (j + q) (max j L.length) = j + q by omega] at hS₂) hC₂
      refine this.mono fun t ⟨h1, h2⟩ => ⟨h1, ?_⟩
      rwa [show a + 1 + m = a + (m + 1) by omega] at h2
    · rw [List.drop_eq_nil_of_le (by omega)]
      have := ih n r.step.2 L.length (a + 1) s₂ (Nat.le_refl _)
        (by rwa [show min (j + q) (max j L.length) = L.length by omega] at hS₂) hC₂
      rw [List.drop_length] at this
      refine this.mono fun t ⟨h1, h2⟩ => ⟨h1, ?_⟩
      rwa [show a + 1 + m = a + (m + 1) by omega] at h2

end

end VG.Proof.Weierstrass.X86_64.Inv52
