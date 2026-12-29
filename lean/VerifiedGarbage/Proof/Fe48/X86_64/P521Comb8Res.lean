module

public import VerifiedGarbage.Proof.Fe48.X86_64.P521Digits
public import VerifiedGarbage.Proof.Fe48.X86_64.P521Tree8

-- separate module: the result's algebra builds in parallel with the code's proofs (`P521Comb8Out`), which `P521Comb8Run` also imports

/-!
# The P-521 comb of eight lanes' result

Half `r` sums its leaves of each lane in a tree (`P521Tree8.half_pts`), with the chords of `P521Digits.roundOk_pts`; the tail joins the halves' sums as the four-lane comb does after its trees
(`P521Tree8.tail_pts`), so its exceptional cases are `P521Digits`'s.
-/

@[expose] public section

namespace VG.Proof.Fe48.X86_64.P521Digits

open VG.Proof.Weierstrass VG.Proof.Weierstrass.Terms
open Spec.Weierstrass VG.Proof.Fe48.X86_64.P384Tree VG.Proof.Fe48.X86_64.P521Tree
open VG.Proof.Fe48.X86_64.P521Tree8 (half_pts tail_pts)

variable {C : Curve}

section Joins
variable {P : Point C} (h : Half C P) (B : Nat) {T0 T1 : Nat → Point C}
  (hR0 : ∀ l < 4, T0 l = zmul (wsum B (W.RP l 0)) P) (hR1 : ∀ l < 4, T1 l = zmul (wsum B (W.RP l 1)) P)
include h hR0 hR1

omit h in
theorem PU8_pt (k : Nat) : P521Tree8.TlP.PU T0 T1 k = zmul (wsum B (W.PU k)) P := by
  have hl : [0, 2].getD (k % 2) 0 < 4 := getD4_lt _ (by decide) _
  unfold P521Tree8.TlP.PU W.PU
  by_cases hk2 : k < 2
  · simp only [hk2, ↓reduceIte]; exact hR0 _ hl
  · simp only [hk2, ↓reduceIte]; exact hR1 _ hl

omit h in
theorem PO8_pt (k : Nat) : P521Tree8.TlP.PO T0 T1 k = zmul (wsum B (W.PO k)) P := by
  have hl : [1, 3].getD (k % 2) 0 < 4 := getD4_lt _ (by decide) _
  unfold P521Tree8.TlP.PO W.PO
  by_cases hk2 : k < 2
  · simp only [hk2, ↓reduceIte]; exact hR0 _ hl
  · simp only [hk2, ↓reduceIte]; exact hR1 _ hl

/-- Twice the points that count four times. -/
theorem PO28_pt (k : Nat) : Spec.Weierstrass.add (P521Tree8.TlP.PO T0 T1 k) (P521Tree8.TlP.PO T0 T1 k) =
    zmul (2 * wsum B (W.PO k)) P := by
  rw [PO8_pt B hR0 hR1, h.law.add_zmul h.onP, Int.two_mul]

theorem PV8_pt (k : Nat) : P521Tree8.TlP.PV T0 T1 k = zmul (wsum B (W.PV k)) P := by
  rw [P521Tree8.TlP.PV, P521Tree8.quadPt, PO28_pt h B hR0 hR1, h.law.add_zmul h.onP, W.PV, wsum_quad]
  congr 1; omega_using []

theorem PS8_pt (k : Nat) : P521Tree8.TlP.PS T0 T1 k = zmul (wsum B (W.PS k)) P :=
  h.naddW B (PU8_pt B hR0 hR1 k) (PV8_pt h B hR0 hR1 k)

theorem PU28_pt {k : Nat} (hk : k < 2) : P521Tree8.TlP.PU2 T0 T1 k = zmul (wsum B (W.PS (2 * k))) P := by
  match k, hk with
  | 0, _ => exact PS8_pt h B hR0 hR1 _
  | 1, _ => exact PS8_pt h B hR0 hR1 _

theorem PV28_pt {k : Nat} (hk : k < 2) : P521Tree8.TlP.PV2 T0 T1 k = zmul (wsum B (W.PS (2 * k + 1))) P := by
  match k, hk with
  | 0, _ => exact PS8_pt h B hR0 hR1 _
  | 1, _ => exact PS8_pt h B hR0 hR1 _

/-- Lane `i`'s point after the second join: half `i`'s sum of every comb. -/
theorem PW8_pt {i : Nat} (hi : i < 2) : P521Tree8.TlP.PW T0 T1 i = zmul (hLo B 6 i 44) P := by
  rw [P521Tree8.TlP.PW, h.naddW B (PU28_pt h B hR0 hR1 hi) (PV28_pt h B hR0 hR1 hi), nadd, wsum_neg, wsum_append,
    PS_sum B hi, isum_neg_one, Int.neg_neg, cd_sum B hi]

end Joins

/-- The comb's result, from leaves that are the digits of `B = k + c₀` times `P = G / 2`, and a tail whose inputs
are the halves' results: `[k]G` in projective coordinates, for `0 < k < n`. -/
theorem comb8_result {P : Point C} (h : Half C P) (hordP : mul C.n P = .infinity)
    (ha : (Fin.ofNat C.p C.a : Fe C) = -3) (h2 : (2 : Fe C) ≠ 0) (hn : Spec.P521.curve.n = C.n)
    {k : Nat} (hk0 : 0 < k) (hk : k < C.n) {E₀ E₁ : Nat → Nat → Fe C}
    (hT0 : ∀ l < 4, ∀ t < 11, LP (P521Tree8.HV.o E₀) l t = zmul (wsum (k + P521.hc0) (W.leaf l 0 t)) P)
    (hT1 : ∀ l < 4, ∀ t < 11, LP (P521Tree8.HV.o E₁) l t = zmul (wsum (k + P521.hc0) (W.leaf l 1 t)) P)
    {Et : Nat → Nat → Fe C}
    (h0 : ∀ l < 4, Et 0 l = (P521Tree8.HV.D E₀ 0 l).1 ∧ Et 1 l = (P521Tree8.HV.D E₀ 0 l).2 ∧
      Et 2 l = P521Tree8.HV.G4 E₀ l)
    (h1 : ∀ l < 4, Et 3 l = (P521Tree8.HV.D E₁ 0 l).1 ∧ Et 4 l = (P521Tree8.HV.D E₁ 0 l).2 ∧
      Et 5 l = P521Tree8.HV.G4 E₁ l) :
    ∃ W : Fe C, W ≠ 0 ∧ (∀ i < 3, P521Tree8.Tl.fin Et i = [afx (mul k (G C)) * W, afy (mul k (G C)) * W, W].getD i 0) ∧
      mul k (G C) = .affine (afx (mul k (G C))) (afy (mul k (G C))) := by
  generalize hB : k + P521.hc0 = B at hT0 hT1
  have hk' : k < Spec.P521.curve.n := by rw [hn]; exact hk
  have ndv : ∀ {x : Int}, ¬ (Spec.P521.curve.n : Int) ∣ x → ¬ (C.n : Int) ∣ x := fun hx => by rw [← hn]; exact hx
  have hRk : ∀ l < 4, ∀ r < 2, W.roundOk C.n l r = true := fun l hl r hr => by rw [← hn]; exact roundOk_all l r hl hr
  have hJk : W.joinOk C.n = true := by rw [← hn]; exact joinOk_p521
  simp only [W.joinOk, List.all_eq_true, List.mem_range, Bool.and_eq_true] at hJk
  -- the halves
  have s0 : ∀ l < 4, Scl C (Et 0 l) (Et 1 l) (Et 2 l) (RP (P521Tree8.HV.o E₀) l) := fun l hl => by
    obtain ⟨e0, e1, e2⟩ := h0 l hl
    rw [e0, e1, e2]
    exact (half_pts h.law h2 E₀ l (roundOk_pts h B (hT0 l hl) (hRk l hl 0 (by decide)))).2
  have s1 : ∀ l < 4, Scl C (Et 3 l) (Et 4 l) (Et 5 l) (RP (P521Tree8.HV.o E₁) l) := fun l hl => by
    obtain ⟨e0, e1, e2⟩ := h1 l hl
    rw [e0, e1, e2]
    exact (half_pts h.law h2 E₁ l (roundOk_pts h B (hT1 l hl) (hRk l hl 1 (by decide)))).2
  have hR0 : ∀ l < 4, RP (P521Tree8.HV.o E₀) l = zmul (wsum B (W.RP l 0)) P := fun l hl => RP_pt h B (hT0 l hl)
  have hR1 : ∀ l < 4, RP (P521Tree8.HV.o E₁) l = zmul (wsum B (W.RP l 1)) P := fun l hl => RP_pt h B (hT1 l hl)
  -- the two sums of rounds two apart, and `2 A₁ + A₀`
  have a0 := ndv (P521.hcomb6Up B 0 (j := 44) (by decide) (by decide)).1
  have a1 := ndv (P521.hcomb6Up B 1 (j := 44) (by decide) (by decide)).1
  have hdiff : ¬ (C.n : Int) ∣ (hLo B 6 1 44 + hLo B 6 1 44) - hLo B 6 0 44 := fun d => by
    refine ndv (hB ▸ P521.hcomb6Diff hk') ?_
    have := Int.dvd_neg.mpr d
    rwa [show -((hLo B 6 1 44 + hLo B 6 1 44) - hLo B 6 0 44) = hLo B 6 0 44 - 2 * hLo B 6 1 44 by omega_using []]
      at this
  have hsum : hLo B 6 1 44 + hLo B 6 1 44 + hLo B 6 0 44 = 2 * (k : Int) - C.n := by
    have e := P521.hHi_zero_k hk'
    rw [P521.hB_eq hk', hB, ← hamb2_two] at e
    rw [← hn, ← e, hLo_round, hLo_round]; omega_using []
  have hs : ¬ (C.n : Int) ∣ hLo B 6 1 44 + hLo B 6 1 44 + hLo B 6 0 44 := by
    rw [hsum]; exact not_dvd_of_odd (by omega_using [h.odd]) (by omega_using [hk0]) (by omega_using [hk])
  have hJ : P521Tree8.TlP.JP (fun l => RP (P521Tree8.HV.o E₀) l) (fun l => RP (P521Tree8.HV.o E₁) l) = mul k (G C) := by
    rw [P521Tree8.TlP.JP, PW8_pt h B hR0 hR1 (by decide), PW8_pt h B hR0 hR1 (by decide), h.law.add_zmul h.onP,
      h.law.add_zmul h.onP, hsum]
    have hf0 := hamb_final (N := 528) h.law h.onP h.dbl hordP hk (by rw [← hn]; exact Nat.le_of_lt P521.n_lt_528)
      (by decide) h.odd
    have hc : (2 ^ 528 - 1 - C.n) / 2 = P521.hc0 := by unfold P521.hc0; rw [hn]
    rw [hc] at hf0
    have e := P521.hHi_zero_k hk'
    rw [hHi_zero, show 44 * 6 * 2 = 528 from rfl, Nat.mod_mod] at e
    rw [e] at hf0
    rw [← hn]; exact hf0
  obtain ⟨W, hW, hf, hJa⟩ := tail_pts h.law ha h2 Et (fun l => RP (P521Tree8.HV.o E₀) l)
    (fun l => RP (P521Tree8.HV.o E₁) l) s0 s1
    (fun l hl => by rw [PO8_pt B hR0 hR1]; exact h.afy_ne (wchk_ok h.odd (hJk l hl).2 B))
    (fun l hl => by
      rw [PO28_pt h B hR0 hR1]; exact h.afy_ne fun d => wchk_ok h.odd (hJk l hl).2 B (hdvd_two h.odd d))
    (fun l hl => by rw [PU8_pt B hR0 hR1, PV8_pt h B hR0 hR1]; exact h.pairW (hJk l hl).1.1 B)
    (fun i hi => by
      rw [PU28_pt h B hR0 hR1 hi, PV28_pt h B hR0 hR1 hi]
      refine h.afx_ne (wchk_ok h.odd (hJk _ (by omega)).1.2 B) (wchk_ok h.odd (hJk _ (by omega)).1.2 B) ?_ ?_
      · rw [PS_diff B hi]; exact ndv (ndvd_sgn B i fun c => by split <;> simp)
      · rw [PS_sum B hi]; exact ndv (ndvd_sgn B i fun _ => by simp))
    (by rw [PW8_pt h B hR0 hR1 (by decide)]; exact h.afy_ne a1)
    (by
      rw [PW8_pt h B hR0 hR1 (by decide), PW8_pt h B hR0 hR1 (by decide), h.law.add_zmul h.onP]
      refine h.afx_ne (fun d => a1 (hdvd_two h.odd (by rwa [Int.two_mul]))) a0 hdiff hs)
  rw [hJ] at hf hJa
  exact ⟨W, hW, hf, hJa⟩

end VG.Proof.Fe48.X86_64.P521Digits
