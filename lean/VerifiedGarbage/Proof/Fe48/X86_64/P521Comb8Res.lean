module

public import VerifiedGarbage.Proof.Fe48.X86_64.P521Digits
public import VerifiedGarbage.Proof.Fe48.X86_64.P521Tree8

/-!
# The P-521 comb of eight lanes' result

Half `r` sums round `r`'s leaves of each lane in a tree (`P521Tree8.half_pts`), with the four-lane comb's
chords (`P521Digits.roundOk_pts`); the tail joins the halves' sums as the four-lane comb does after its trees
(`P521Tree8.tail_pts`), so its exceptional cases are `P521Digits`'s.
-/

@[expose] public section

namespace VG.Proof.Fe48.X86_64.P521Digits

open VG.Proof.Weierstrass VG.Proof.Weierstrass.Terms
open Spec.Weierstrass VG.Proof.Fe48.X86_64.P384Tree VG.Proof.Fe48.X86_64.P521Tree
open VG.Proof.Fe48.X86_64.P521Tree8 (half_pts tail_pts)

variable {C : Curve}

/-- Half 1's leaves are the four-lane comb's round 1. -/
theorem o1_eq (E₀ : Nat → Nat → Fe C) : P521Tree8.HV.o (fun v => E₀ (v + 22)) = TV.o1 E₀ := by
  funext j k
  simp only [P521Tree8.HV.o, TV.o1]
  rw [show 2 * (11 + j) = 2 * j + 22 by omega, show 2 * j + 22 + 1 = 2 * j + 1 + 22 by omega]

/-- The comb's result, from leaves that are the digits of `B = k + c₀` times `P = G / 2`, and a tail whose inputs
are the halves' results: `[k]G` in projective coordinates, for `0 < k < n`. -/
theorem comb8_result {P : Point C} (h : Half C P) (hordP : mul C.n P = .infinity)
    (ha : (Fin.ofNat C.p C.a : Fe C) = -3) (h2 : (2 : Fe C) ≠ 0) (hn : Spec.P521.curve.n = C.n)
    {k : Nat} (hk0 : 0 < k) (hk : k < C.n) {E₀ : Nat → Nat → Fe C}
    (hT0 : ∀ l < 4, ∀ t < 11, LP (TV.o0 E₀) l t = zmul (wsum (k + P521.hc0) (W.leaf l 0 t)) P)
    (hT1 : ∀ l < 4, ∀ t < 11, LP (TV.o1 E₀) l t = zmul (wsum (k + P521.hc0) (W.leaf l 1 t)) P)
    {Et : Nat → Nat → Fe C}
    (h0 : ∀ l < 4, Et 0 l = (P521Tree8.HV.D E₀ 0 l).1 ∧ Et 1 l = (P521Tree8.HV.D E₀ 0 l).2 ∧ Et 2 l = P521Tree8.HV.G4 E₀ l)
    (h1 : ∀ l < 4, Et 3 l = (P521Tree8.HV.D (fun v => E₀ (v + 22)) 0 l).1 ∧ Et 4 l = (P521Tree8.HV.D (fun v => E₀ (v + 22)) 0 l).2 ∧
      Et 5 l = P521Tree8.HV.G4 (fun v => E₀ (v + 22)) l) :
    ∃ W : Fe C, W ≠ 0 ∧ (∀ i < 3, P521Tree8.Tl.fin Et i = [afx (mul k (G C)) * W, afy (mul k (G C)) * W, W].getD i 0) ∧
      mul k (G C) = .affine (afx (mul k (G C))) (afy (mul k (G C))) := by
  generalize hB : k + P521.hc0 = B at hT0 hT1
  have hk' : k < Spec.P521.curve.n := by rw [hn]; exact hk
  have ndv : ∀ {x : Int}, ¬ (Spec.P521.curve.n : Int) ∣ x → ¬ (C.n : Int) ∣ x := fun hx => by rw [← hn]; exact hx
  have hRk : ∀ l < 4, ∀ r < 2, W.roundOk C.n l r = true := fun l hl r hr => by rw [← hn]; exact roundOk_all l r hl hr
  have hJk : W.joinOk C.n = true := by rw [← hn]; exact joinOk_p521
  simp only [W.joinOk, List.all_eq_true, List.mem_range, Bool.and_eq_true] at hJk
  -- the halves
  have s0 : ∀ l < 4, Scl C (Et 0 l) (Et 1 l) (Et 2 l) (TVP.T0 E₀ l) := fun l hl => by
    obtain ⟨e0, e1, e2⟩ := h0 l hl
    rw [e0, e1, e2]
    exact (half_pts h.law h2 E₀ l (roundOk_pts h B (hT0 l hl) (hRk l hl 0 (by decide)))).2
  have s1 : ∀ l < 4, Scl C (Et 3 l) (Et 4 l) (Et 5 l) (TVP.T1 E₀ l) := fun l hl => by
    obtain ⟨e0, e1, e2⟩ := h1 l hl
    rw [e0, e1, e2]
    have r := (half_pts h.law h2 (fun v => E₀ (v + 22)) l (by
      rw [o1_eq]; exact roundOk_pts h B (hT1 l hl) (hRk l hl 1 (by decide)))).2
    rw [o1_eq] at r
    exact r
  -- the two rounds' sums, and `2 A₁ + A₀`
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
  have hJ : TVP.JP E₀ = mul k (G C) := by
    rw [TVP.JP, PW_pt h B hT0 hT1 (by decide), PW_pt h B hT0 hT1 (by decide), h.law.add_zmul h.onP,
      h.law.add_zmul h.onP, hsum]
    have hf0 := hamb_final (N := 528) h.law h.onP h.dbl hordP hk (by rw [← hn]; exact Nat.le_of_lt P521.n_lt_528)
      (by decide) h.odd
    have hc : (2 ^ 528 - 1 - C.n) / 2 = P521.hc0 := by unfold P521.hc0; rw [hn]
    rw [hc] at hf0
    have e := P521.hHi_zero_k hk'
    rw [hHi_zero, show 44 * 6 * 2 = 528 from rfl, Nat.mod_mod] at e
    rw [e] at hf0
    rw [← hn]; exact hf0
  obtain ⟨W, hW, hf, hJa⟩ := tail_pts h.law ha h2 Et (TVP.T0 E₀) (TVP.T1 E₀) s0 s1
    (fun l hl => by
      show afx (TVP.PU E₀ l) ≠ afx (TVP.PV E₀ l)
      rw [PU_pt h B hT0 hT1, PV_pt h B hT0 hT1]; exact h.pairW (hJk l hl).1 B)
    (fun i hi => by
      show afx (TVP.PU2 E₀ i) ≠ afx (TVP.PV2 E₀ i)
      rw [PU2_pt h B hT0 hT1 hi, PV2_pt h B hT0 hT1 hi]
      refine h.afx_ne (wchk_ok h.odd (hJk _ (by omega)).2 B) (wchk_ok h.odd (hJk _ (by omega)).2 B) ?_ ?_
      · rw [PS_diff B hi]; exact ndv (ndvd_sgn B i fun c => by split <;> simp)
      · rw [PS_sum B hi]; exact ndv (ndvd_sgn B i fun _ => by simp))
    (by show afy (TVP.PW E₀ 1) ≠ 0; rw [PW_pt h B hT0 hT1 (by decide)]; exact h.afy_ne a1)
    (by
      show afx (Spec.Weierstrass.add (TVP.PW E₀ 1) (TVP.PW E₀ 1)) ≠ afx (TVP.PW E₀ 0)
      rw [PW_pt h B hT0 hT1 (by decide), PW_pt h B hT0 hT1 (by decide), h.law.add_zmul h.onP]
      refine h.afx_ne (fun d => a1 (hdvd_two h.odd (by rwa [Int.two_mul]))) a0 hdiff hs)
  have hJ' : P521Tree8.TlP.JP (TVP.T0 E₀) (TVP.T1 E₀) = mul k (G C) := hJ
  rw [hJ'] at hf hJa
  exact ⟨W, hW, hf, hJa⟩

end VG.Proof.Fe48.X86_64.P521Digits
