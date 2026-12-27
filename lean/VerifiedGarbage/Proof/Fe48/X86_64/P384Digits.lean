module

public import VerifiedGarbage.Proof.Fe48.X86_64.P384Tree
public import VerifiedGarbage.Proof.Weierstrass.HambSafe
public import VerifiedGarbage.Proof.Weierstrass.TreeTerms
public import VerifiedGarbage.Spec.P384

-- separate module: the kernel's checks of the comb's exceptional cases (tens of seconds), built in parallel with the items

/-!
# The P-384 comb's points as signed digits

Every point of the comb's tree is a multiple of `P` that is a signed sum of the scalar's digits: `wsum B l`, for a list
`l` of terms `(b, e, c)`, each `c ε_b 2^e` with `ε_b = ±1` the sign of bit `b` of `B`. A chord's two points have distinct
abscissas when neither multiple, nor their sum or difference, is a multiple of `n`, and `wchk` checks that of a list
of terms whatever the scalar: its lowest power of two has an odd coefficient, and the sum of every term's magnitude
is below `n` times that power.
-/

@[expose] public section

namespace VG.Proof.Fe48.X86_64.P384Digits

open VG.Proof.Weierstrass VG.Proof.Weierstrass.Terms
/-! ## The comb's terms -/

namespace W

/-- The sign of leaf `i`: the leaves of the second row negated, in every lane. -/
def sgn (i : Nat) : Int := if 8 ≤ i then -1 else 1

/-- The comb of leaf `i` of lane `k`, and its round. -/
def cmb (k i : Nat) : Nat := 8 * (k / 2) + i % 8
def rnd (k i : Nat) : Nat := i / 8 + 2 * (k % 2)

/-- Leaf `i` of lane `k`: the digit of comb `cmb k i` in round `rnd k i`, `hDig B 6 4 (cmb k i) (rnd k i)`. -/
def leaf (k i : Nat) : List (Nat × Nat × Int) :=
  (List.range 6).map fun j => ((cmb k i * 6 + j) * 4 + rnd k i, (cmb k i * 6 + j) * 4, sgn i)

def S1 (k j : Nat) := nadd (leaf k (8 + 2 * j + 0)) (leaf k (8 + 2 * j + 1))
def S2 (k j : Nat) := nadd (S1 k (2 * j + 0)) (S1 k (2 * j + 1))
def R1 (k j : Nat) := nadd (leaf k (0 + 2 * j + 0)) (leaf k (0 + 2 * j + 1))
def A (k : Nat) := nadd (S2 k 0) (S2 k 1)
def UV (k j : Nat) := nadd (R1 k (2 * j + 0)) (R1 k (2 * j + 1))
def LL (k j : Nat) := nadd (A k) (UV k j)
def Bp (k : Nat) := nadd (LL k 0) (LL k 1)

/-- `−(4 r + t)`. -/
def join (r t : List (Nat × Nat × Int)) : List (Nat × Nat × Int) := wneg (wdbl (wdbl r) ++ t)

/-- Lanes `k` and `k + 2` joined, and the join, `−(4 M₁ + M₀)`. -/
def M (k : Nat) := nadd (Bp k) (Bp (k + 2))
def J := join (M 1) (M 0)

/-- Every chord of lane `k`. -/
def laneOk (n k : Nat) : Bool :=
  (List.range 4).all (fun j => pairOk n (leaf k (8 + 2 * j + 0)) (leaf k (8 + 2 * j + 1)) &&
    pairOk n (leaf k (0 + 2 * j + 0)) (leaf k (0 + 2 * j + 1))) &&
  (List.range 2).all (fun j => pairOk n (S1 k (2 * j + 0)) (S1 k (2 * j + 1)) &&
    pairOk n (R1 k (2 * j + 0)) (R1 k (2 * j + 1)) && pairOk n (A k) (UV k j)) &&
  pairOk n (S2 k 0) (S2 k 1) && pairOk n (LL k 0) (LL k 1)

/-- What a join needs, but the multiple of its result. -/
def joinOk (n : Nat) (r t : List (Nat × Nat × Int)) : Bool :=
  wchk n r && pairOk n (wdbl r) t && wchk n (wdbl r ++ t)

/-- Every check of the comb. -/
def combOk (n : Nat) : Bool :=
  (List.range 4).all (laneOk n) && pairOk n (Bp 0) (Bp 2) && pairOk n (Bp 1) (Bp 3) && joinOk n (M 1) (M 0)

end W

/-! ## The comb's sum -/

theorem wsum_leaf (B k i : Nat) : wsum B (W.leaf k i) = W.sgn i * hDig B 6 4 (W.cmb k i) (W.rnd k i) := by
  rw [W.leaf, wsum_range]; rfl

/-- The comb's terms are every bit's sign, the scalar `2 B + 1 − 2^384`. -/
theorem wsum_J (B : Nat) : wsum B W.J = hHi B 6 4 16 0 := by
  simp only [W.J, W.M, W.join, W.Bp, W.LL, W.A, W.UV, W.S2, W.S1, W.R1, nadd, wsum_neg, wsum_dbl,
    wsum_append, wsum_leaf, W.sgn, W.cmb, W.rnd, hHi, hRound, isum, Nat.reduceAdd, Nat.reduceMul, Nat.reduceMod,
    Nat.reduceDiv, Nat.reduceSub, Nat.zero_add]
  simp only [Nat.reduceLeDiff, ↓reduceIte, Int.pow_zero, Int.reducePow]
  omega

/-! ## The checks for P-384 -/

theorem laneOk_p384_0 : W.laneOk Spec.P384.n 0 = true := by decide +kernel
theorem laneOk_p384_1 : W.laneOk Spec.P384.n 1 = true := by decide +kernel
theorem laneOk_p384_2 : W.laneOk Spec.P384.n 2 = true := by decide +kernel
theorem laneOk_p384_3 : W.laneOk Spec.P384.n 3 = true := by decide +kernel
theorem pairOk_p384 : (pairOk Spec.P384.n (W.Bp 0) (W.Bp 2) && pairOk Spec.P384.n (W.Bp 1) (W.Bp 3)) = true := by
  decide +kernel
theorem joinOk_p384 : W.joinOk Spec.P384.n (W.M 1) (W.M 0) = true := by decide +kernel

theorem combOk_p384 : W.combOk Spec.P384.n = true := by
  have hl : (List.range 4).all (W.laneOk Spec.P384.n) = true := by
    simp only [List.all_eq_true, List.mem_range]
    intro k hk
    match k, hk with
    | 0, _ => exact laneOk_p384_0
    | 1, _ => exact laneOk_p384_1
    | 2, _ => exact laneOk_p384_2
    | 3, _ => exact laneOk_p384_3
  simp only [W.combOk, hl, joinOk_p384, Bool.and_true, Bool.true_and]
  exact pairOk_p384

/-! ## As points -/

section Points
open Spec.Weierstrass VG.Proof.Fe48.X86_64.P384Tree
variable {C : Curve}

theorem Half.joinW {P : Point C} (h : Half C P) (B : Nat) {R T : Point C} {r t : List (Nat × Nat × Int)}
    (hR : R = zmul (wsum B r) P) (hT : T = zmul (wsum B t) P) : joinPt R T = zmul (wsum B (W.join r t)) P := by
  rw [joinPt, hR, hT, h.dblW, h.law.add_zmul h.onP, h.law.add_zmul h.onP, ← zmul_neg, W.join, wsum_neg,
    wsum_append, wsum_dbl B (wdbl r), wsum_dbl B r]
  congr 1; omega_using []

/-- A join meets no exceptional case, for the checks and a result that is not a multiple of `n`. -/
theorem Half.joinOk {P : Point C} (h : Half C P) (B : Nat) {R T : Point C} {r t : List (Nat × Nat × Int)}
    (hR : R = zmul (wsum B r) P) (hT : T = zmul (wsum B t) P) (hj : W.joinOk C.n r t = true)
    (hJ : ¬ (C.n : Int) ∣ wsum B (W.join r t)) : JoinOk R T := by
  simp only [W.joinOk, Bool.and_eq_true] at hj
  obtain ⟨⟨h1, h2⟩, h3⟩ := hj
  have hp := h2
  simp only [pairOk, Bool.and_eq_true] at hp
  obtain ⟨⟨⟨p1, p2⟩, -⟩, -⟩ := hp
  subst hR hT
  refine ⟨h.afy_ne (wchk_ok h.odd h1 B), ?_, ?_⟩
  · rw [h.dblW]; exact h.pairW h2 B
  · rw [h.dblW, h.law.add_zmul h.onP, ← wsum_append]
    refine h.afx_ne (wchk_ok h.odd h3 B) (wchk_ok h.odd p1 B) ?_ ?_
    · rw [wsum_append]; have := wchk_ok h.odd p2 B; rwa [show ∀ x y : Int, x + y - x = y from fun _ _ => by omega_using []]
    · rw [W.join, wsum_neg, wsum_append, wsum_dbl B (wdbl r)] at hJ
      rw [wsum_append]; intro hd; exact hJ ((Int.dvd_neg).mpr (by
        rwa [show ∀ x y : Int, x + y + x = 2 * x + y from fun _ _ => by omega_using []] at hd))

section Tree
variable {P : Point C} (h : Half C P) (B : Nat) {E₀ : Nat → Nat → Fe C}
  (hT : ∀ k < 4, ∀ i < 16, CVP.T E₀ k i = zmul (wsum B (W.leaf k i)) P)
include h hT

theorem S1_pt {k : Nat} (hk : k < 4) {j : Nat} (hj : j < 4) : CVP.S1 E₀ k j = zmul (wsum B (W.S1 k j)) P :=
  h.naddW B (hT k hk _ (by omega)) (hT k hk _ (by omega))

theorem S2_pt {k : Nat} (hk : k < 4) {j : Nat} (hj : j < 2) : CVP.S2 E₀ k j = zmul (wsum B (W.S2 k j)) P :=
  h.naddW B (S1_pt h B hT hk (by omega)) (S1_pt h B hT hk (by omega))

theorem R1_pt {k : Nat} (hk : k < 4) {j : Nat} (hj : j < 4) : CVP.R1 E₀ k j = zmul (wsum B (W.R1 k j)) P :=
  h.naddW B (hT k hk _ (by omega)) (hT k hk _ (by omega))

theorem A_pt {k : Nat} (hk : k < 4) : CVP.A E₀ k = zmul (wsum B (W.A k)) P :=
  h.naddW B (S2_pt h B hT hk (by omega)) (S2_pt h B hT hk (by omega))

theorem UV_pt {k : Nat} (hk : k < 4) {j : Nat} (hj : j < 2) : CVP.UV E₀ k j = zmul (wsum B (W.UV k j)) P :=
  h.naddW B (R1_pt h B hT hk (by omega)) (R1_pt h B hT hk (by omega))

theorem LL_pt {k : Nat} (hk : k < 4) {j : Nat} (hj : j < 2) : CVP.LL E₀ k j = zmul (wsum B (W.LL k j)) P :=
  h.naddW B (A_pt h B hT hk) (UV_pt h B hT hk hj)

theorem Bp_pt {k : Nat} (hk : k < 4) : CVP.Bp E₀ k = zmul (wsum B (W.Bp k)) P :=
  h.naddW B (LL_pt h B hT hk (by omega)) (LL_pt h B hT hk (by omega))

/-- A lane's chords meet no exceptional case. -/
theorem laneOk_pts {k : Nat} (hk : k < 4) (hl : W.laneOk C.n k = true) : LaneOk E₀ k := by
  simp only [W.laneOk, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hl
  obtain ⟨⟨⟨h14, h12⟩, h4⟩, h7⟩ := hl
  refine ⟨fun j hj => ?_, fun j hj => ?_, fun j hj => ?_, ?_, fun j hj => ?_, fun j hj => ?_, ?_⟩
  · show afx (CVP.T E₀ k (8 + 2 * j + 0)) ≠ afx (CVP.T E₀ k (8 + 2 * j + 1))
    rw [hT k hk _ (by omega), hT k hk _ (by omega)]; exact h.pairW (h14 j hj).1 B
  · rw [S1_pt h B hT hk (by omega), S1_pt h B hT hk (by omega)]; exact h.pairW (h12 j hj).1.1 B
  · show afx (CVP.T E₀ k (0 + 2 * j + 0)) ≠ afx (CVP.T E₀ k (0 + 2 * j + 1))
    rw [hT k hk _ (by omega), hT k hk _ (by omega)]; exact h.pairW (h14 j hj).2 B
  · rw [S2_pt h B hT hk (by omega), S2_pt h B hT hk (by omega)]; exact h.pairW h4 B
  · rw [R1_pt h B hT hk (by omega), R1_pt h B hT hk (by omega)]; exact h.pairW (h12 j hj).1.2 B
  · rw [A_pt h B hT hk, UV_pt h B hT hk hj]; exact h.pairW (h12 j hj).2 B
  · rw [LL_pt h B hT hk (by omega), LL_pt h B hT hk (by omega)]; exact h.pairW h7 B

theorem M_pt {k : Nat} (hk : k < 2) : CVP.M E₀ k = zmul (wsum B (W.M k)) P :=
  h.naddW B (Bp_pt h B hT (by omega)) (Bp_pt h B hT (by omega))

theorem J_pt : CVP.J E₀ = zmul (wsum B W.J) P :=
  Half.joinW h B (M_pt h B hT (by decide)) (M_pt h B hT (by decide))

end Tree

/-- The scalar of the comb's terms: `2 k − n` for `B = k + (2^384 − 1 − n) / 2`. -/
theorem hHi_384 {n k : Nat} (hk : k < n) (hN : n ≤ 2 ^ 384) (hodd : n % 2 = 1) :
    hHi (k + (2 ^ 384 - 1 - n) / 2) 6 4 16 0 = 2 * (k : Int) - n := by
  rw [hHi_zero]
  have hB : k + (2 ^ 384 - 1 - n) / 2 < 2 ^ (16 * 6 * 4) := by
    rw [show 16 * 6 * 4 = 384 by rfl]; omega_using [hk, hN, hodd]
  rw [Nat.mod_eq_of_lt hB, show 16 * 6 * 4 = 384 by rfl]
  have e0 : 2 * (k + (2 ^ 384 - 1 - n) / 2) + 1 + n = 2 * k + 2 ^ 384 := by omega_using [hk, hN, hodd]
  generalize k + (2 ^ 384 - 1 - n) / 2 = B at e0 ⊢
  have := congrArg (fun x : Nat => (x : Int)) e0
  simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow] at this
  omega_using [this]

/-- The comb's result, from leaves that are the signed digits of `B = k + (2^384 − 1 − n) / 2` times `P = G / 2`:
`[k]G` in projective coordinates, for `0 < k < n`. -/
theorem comb_result {P : Point C} (h : Half C P) (hordP : mul C.n P = .infinity)
    (ha : (Fin.ofNat C.p C.a : Fe C) = -3) (h2 : (2 : Fe C) ≠ 0) (hN : C.n ≤ 2 ^ 384) (hchk : W.combOk C.n = true)
    {k : Nat} (hk0 : 0 < k) (hk : k < C.n) {E₀ : Nat → Nat → Fe C}
    (hT : ∀ l < 4, ∀ i < 16, CVP.T E₀ l i = zmul (wsum (k + (2 ^ 384 - 1 - C.n) / 2) (W.leaf l i)) P) :
    ∃ W : Fe C, W ≠ 0 ∧ CV.fin E₀ = [afx (mul k (G C)) * W, afy (mul k (G C)) * W, W] ∧
      mul k (G C) = .affine (afx (mul k (G C))) (afy (mul k (G C))) := by
  have hfin : zmul (2 * (k : Int) - C.n) P = mul k (G C) := by
    have hf0 := hamb_final (N := 384) h.law h.onP h.dbl hordP hk hN (by decide) h.odd
    have e := hHi_zero (k + (2 ^ 384 - 1 - C.n) / 2) 6 4 16
    rw [hHi_384 hk hN h.odd, show 16 * 6 * 4 = 384 from rfl] at e
    rwa [← e] at hf0
  generalize hB : k + (2 ^ 384 - 1 - C.n) / 2 = B at hT
  have hc := hchk
  simp only [W.combOk, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hc
  obtain ⟨⟨⟨hl, hp0⟩, hp1⟩, hj⟩ := hc
  have hv : wsum B W.J = 2 * (k : Int) - C.n := by rw [wsum_J, ← hB, hHi_384 hk hN h.odd]
  have hR : CVP.J E₀ = mul k (G C) := by
    rw [J_pt h B hT, hv, hfin]
  have hJ : ¬ (C.n : Int) ∣ wsum B W.J := by
    rw [hv]; exact not_dvd_of_odd (by omega_using [h.odd]) (by omega_using [hk0]) (by omega_using [hk])
  obtain ⟨W, hW, hf, ha'⟩ := comb_pts h.law ha h2 E₀ (fun l hl' => laneOk_pts h B hT hl' (hl l hl'))
    (fun l hl' => by
      rw [Bp_pt h B hT (by omega), Bp_pt h B hT (by omega)]
      match l, hl' with
      | 0, _ => exact h.pairW hp0 B
      | 1, _ => exact h.pairW hp1 B)
    (Half.joinOk h B (M_pt h B hT (by decide)) (M_pt h B hT (by decide)) hj hJ)
  rw [hR] at hf ha'
  exact ⟨W, hW, hf, ha'⟩

end Points

end VG.Proof.Fe48.X86_64.P384Digits
