module

public import VerifiedGarbage.Proof.Fe48.X86_64.P521Tree
public import VerifiedGarbage.Proof.Weierstrass.TreeTerms
public import VerifiedGarbage.Proof.P521.HComb6Safe
public import VerifiedGarbage.Spec.P521

-- separate module: the kernel's checks of the comb's exceptional cases, built in parallel with the code

/-!
# The P-521 four-lane comb's points as signed digits

Every point of the comb's trees is a multiple of `P` that is a signed sum of the scalar's digits (`wsum B l`, as in
`P384Digits.lean`). Lane `l` sums combs `l + 4 t` (`t < 11`) of each round in a tree, whose chords `pairOk`
checks; so are the first joins, of lanes `0 + 1` and `2 + 3`. The second join's sum and difference have a digit `±1`
for every tooth (`HComb6Safe.lean`'s `ndvdU`), and the last steps, `2 A₁ + A₀`, are `hcomb6Diff`'s and `2 k − n`.
-/

@[expose] public section

namespace VG.Proof.Fe48.X86_64.P521Digits

open VG.Proof.Weierstrass VG.Proof.Weierstrass.Terms

namespace W

/-- Leaf `t` of lane `l` in round `r`: the digit of comb `l + 4 t`, `hDig B 6 2 (l + 4 t) r`. -/
def leaf (l r t : Nat) : List (Nat × Nat × Int) :=
  (List.range 6).map fun j => (((l + 4 * t) * 6 + j) * 2 + r, ((l + 4 * t) * 6 + j) * 2, 1)

/-- A level of a round's tree, as `P521Tree.nxt`. -/
def nxt (L : Nat → List (Nat × Nat × Int)) (n j : Nat) : List (Nat × Nat × Int) :=
  if j < n / 2 then nadd (L (2 * j)) (L (2 * j + 1)) else wneg (L (n - 1))

def L1 (l r : Nat) := nxt (leaf l r) 11
def L2 (l r : Nat) := nxt (L1 l r) 6
def L3 (l r : Nat) := nxt (L2 l r) 3
def RP (l r : Nat) := nxt (L3 l r) 2 0

def PU (k : Nat) := RP ([0, 2].getD (k % 2) 0) (if k < 2 then 0 else 1)
def PV (k : Nat) := RP ([1, 3].getD (k % 2) 0) (if k < 2 then 0 else 1)
def PS (k : Nat) := nadd (PU k) (PV k)

/-- Every chord of round `r`'s tree in lane `l`. -/
def roundOk (n l r : Nat) : Bool :=
  (List.range 5).all (fun j => pairOk n (leaf l r (2 * j)) (leaf l r (2 * j + 1))) &&
  (List.range 3).all (fun j => pairOk n (L1 l r (2 * j)) (L1 l r (2 * j + 1))) &&
  pairOk n (L2 l r 0) (L2 l r 1) && pairOk n (L3 l r 0) (L3 l r 1)

/-- The first joins, and the second's points. -/
def joinOk (n : Nat) : Bool :=
  (List.range 4).all (fun k => pairOk n (PU k) (PV k) && wchk n (PS k))

end W

theorem roundOk_0_0 : W.roundOk Spec.P521.n 0 0 = true := by decide +kernel
theorem roundOk_0_1 : W.roundOk Spec.P521.n 0 1 = true := by decide +kernel
theorem roundOk_1_0 : W.roundOk Spec.P521.n 1 0 = true := by decide +kernel
theorem roundOk_1_1 : W.roundOk Spec.P521.n 1 1 = true := by decide +kernel
theorem roundOk_2_0 : W.roundOk Spec.P521.n 2 0 = true := by decide +kernel
theorem roundOk_2_1 : W.roundOk Spec.P521.n 2 1 = true := by decide +kernel
theorem roundOk_3_0 : W.roundOk Spec.P521.n 3 0 = true := by decide +kernel
theorem roundOk_3_1 : W.roundOk Spec.P521.n 3 1 = true := by decide +kernel
theorem joinOk_p521 : W.joinOk Spec.P521.n = true := by decide +kernel

/-! ## The sums -/

theorem wsum_leaf (B l r t : Nat) : wsum B (W.leaf l r t) = hDig B 6 2 (l + 4 * t) r := by
  rw [W.leaf, wsum_range, Int.one_mul]; rfl

/-- A round's tree in lane `l`: its combs `l + 4 t`. -/
def tsum (B l r : Nat) : Int := isum (fun t => hDig B 6 2 (l + 4 * t) r) 11

theorem wsum_RP (B l r : Nat) : wsum B (W.RP l r) = tsum B l r := by
  simp (config := { decide := true }) only [W.RP, W.L3, W.L2, W.L1, W.nxt, nadd, wsum_neg, wsum_append, wsum_leaf,
    tsum, isum, ↓reduceIte, Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub]
  omega_using []

theorem qsum_mul_left (c : Int) (f : Nat → Int) (M : Nat) : qsum (fun q => c * f q) M = c * qsum f M := by
  unfold qsum
  rw [← isum_mul_left]
  exact isum_congr fun q _ => by rw [Int.mul_assoc]

/-- A signed sum of round `i`'s combs, as digits of the teeth. -/
theorem sgn_qsum (B i : Nat) (σ : Nat → Int) : ∀ j, j * 6 ≤ 264 →
    isum (fun c => σ c * hDig B 6 2 c i) j = qsum (fun q => if q < j * 6 then σ (q / 6) * hEps B (q * 2 + i) else 0) 264
  | 0, _ => (qsum_zero fun q _ => by rw [Nat.zero_mul, ite_eq_right (Nat.not_lt_zero q)]).symm
  | j + 1, hj => by
    rw [Nat.succ_mul] at hj
    show isum (fun c => σ c * hDig B 6 2 c i) j + σ j * hDig B 6 2 j i = _
    rw [sgn_qsum B i σ j (by omega_using [hj]), hDig_qsumN B 6 j i hj, ← qsum_mul_left, ← qsum_add]
    refine qsum_congr fun q _ => ?_
    rw [Nat.succ_mul]
    by_cases h1 : q < j * 6
    · rw [ite_eq_left h1, ite_eq_right (by omega_using [h1]), ite_eq_left (by omega_using [h1]), Int.mul_zero,
        Int.add_zero]
    · by_cases h2 : q < j * 6 + 6
      · rw [ite_eq_right h1, ite_eq_left ⟨by omega_using [h1], h2⟩, ite_eq_left h2, Int.zero_add,
          show q / 6 = j by omega_using [h1, h2]]
      · rw [ite_eq_right h1, ite_eq_right (by omega_using [h2]), ite_eq_right h2, Int.mul_zero, Int.add_zero]

/-- No signed sum of a round's combs, every sign `±1`, is a multiple of `n`. -/
theorem ndvd_sgn (B i : Nat) {σ : Nat → Int} (hσ : ∀ c, σ c = 1 ∨ σ c = -1) :
    ¬ (Spec.P521.curve.n : Int) ∣ isum (fun c => σ c * hDig B 6 2 c i) 44 := by
  rw [sgn_qsum B i σ 44 (by decide)]
  refine P521.ndvdU (c := 43) (by decide) fun q => ?_
  unfold P521.hu
  by_cases hq : q < 264
  · rw [ite_eq_left (show q < 43 * 6 + 6 by omega_using [hq]), ite_eq_left (show q < 44 * 6 by omega_using [hq])]
    rcases hσ (q / 6) with a | a <;> rcases hEps_pm B (q * 2 + i) with b | b <;> rw [a, b] <;> decide
  · rw [ite_eq_right (show ¬ q < 43 * 6 + 6 by omega_using [hq]), ite_eq_right (show ¬ q < 44 * 6 by omega_using [hq])]
    decide

/-- The second join's sum and difference, for lanes `0` (round `0`) and `1` (round `1`). -/
theorem PS_sum (B : Nat) {i : Nat} (hi : i < 2) :
    wsum B (W.PS (2 * i)) + wsum B (W.PS (2 * i + 1)) = isum (fun c => (-1) * hDig B 6 2 c i) 44 := by
  match i, hi with
  | 0, _ =>
    simp (config := { decide := true }) only [W.PS, W.PU, W.PV, nadd, wsum_neg, wsum_append, wsum_RP, tsum, isum,
      ↓reduceIte, Nat.reduceMul, Nat.reduceAdd, Nat.reduceMod, List.getD_cons_zero, List.getD_cons_succ]
    omega_using []
  | 1, _ =>
    simp (config := { decide := true }) only [W.PS, W.PU, W.PV, nadd, wsum_neg, wsum_append, wsum_RP, tsum, isum,
      ↓reduceIte, Nat.reduceMul, Nat.reduceAdd, Nat.reduceMod, List.getD_cons_zero, List.getD_cons_succ]
    omega_using []

theorem PS_diff (B : Nat) {i : Nat} (hi : i < 2) :
    wsum B (W.PS (2 * i)) - wsum B (W.PS (2 * i + 1)) =
      isum (fun c => (if c % 4 < 2 then -1 else 1) * hDig B 6 2 c i) 44 := by
  match i, hi with
  | 0, _ =>
    simp (config := { decide := true }) only [W.PS, W.PU, W.PV, nadd, wsum_neg, wsum_append, wsum_RP, tsum, isum,
      ↓reduceIte, Nat.reduceMul, Nat.reduceAdd, Nat.reduceMod, List.getD_cons_zero, List.getD_cons_succ]
    omega_using []
  | 1, _ =>
    simp (config := { decide := true }) only [W.PS, W.PU, W.PV, nadd, wsum_neg, wsum_append, wsum_RP, tsum, isum,
      ↓reduceIte, Nat.reduceMul, Nat.reduceAdd, Nat.reduceMod, List.getD_cons_zero, List.getD_cons_succ]
    omega_using []

theorem isum_neg_one (f : Nat → Int) (k : Nat) : isum (fun c => (-1) * f c) k = -isum f k := by
  rw [isum_mul_left]; omega_using []

theorem roundOk_all (l r : Nat) (hl : l < 4) (hr : r < 2) : W.roundOk Spec.P521.curve.n l r = true := by
  match l, hl, r, hr with
  | 0, _, 0, _ => exact roundOk_0_0
  | 0, _, 1, _ => exact roundOk_0_1
  | 1, _, 0, _ => exact roundOk_1_0
  | 1, _, 1, _ => exact roundOk_1_1
  | 2, _, 0, _ => exact roundOk_2_0
  | 2, _, 1, _ => exact roundOk_2_1
  | 3, _, 0, _ => exact roundOk_3_0
  | 3, _, 1, _ => exact roundOk_3_1

/-! ## As points -/

section Points
open Spec.Weierstrass VG.Proof.Fe48.X86_64.P384Tree VG.Proof.Fe48.X86_64.P521Tree
variable {C : Curve}

theorem nxt_pt {P : Point C} (h : Half C P) (B : Nat) {Pt : Nat → Point C} {L : Nat → List (Nat × Nat × Int)} {n : Nat}
    (hP : ∀ j < n, Pt j = zmul (wsum B (L j)) P) :
    ∀ j < n / 2 + n % 2, P521Tree.nxt Pt n j = zmul (wsum B (W.nxt L n j)) P := by
  intro j hj
  unfold P521Tree.nxt W.nxt
  split
  · exact h.naddW B (hP _ (by omega)) (hP _ (by omega))
  · rw [hP _ (by omega), wsum_neg, zmul_neg]

section Round
variable {P : Point C} (h : Half C P) (B : Nat) {o : Nat → Nat → Fe C × Fe C} {l r : Nat}
  (hL : ∀ t < 11, LP o l t = zmul (wsum B (W.leaf l r t)) P)
include h hL

theorem L1_pt : ∀ j < 6, L1 o l j = zmul (wsum B (W.L1 l r j)) P := nxt_pt h B hL
theorem L2_pt : ∀ j < 3, L2 o l j = zmul (wsum B (W.L2 l r j)) P := nxt_pt h B (L1_pt h B hL)
theorem L3_pt : ∀ j < 2, L3 o l j = zmul (wsum B (W.L3 l r j)) P := nxt_pt h B (L2_pt h B hL)
theorem RP_pt : RP o l = zmul (wsum B (W.RP l r)) P := nxt_pt h B (L3_pt h B hL) 0 (by decide)

theorem roundOk_pts (hr : W.roundOk C.n l r = true) : RoundOk o l := by
  simp only [W.roundOk, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hr
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hr
  refine ⟨fun j hj => ?_, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_⟩
  · show afx (LP o l (2 * j)) ≠ afx (LP o l (2 * j + 1))
    rw [hL _ (by omega), hL _ (by omega)]; exact h.pairW (h1 j hj) B
  · rw [L1_pt h B hL _ (by omega), L1_pt h B hL _ (by omega)]; exact h.pairW (h2 j hj) B
  · obtain rfl : j = 0 := by omega
    rw [L2_pt h B hL _ (by omega), L2_pt h B hL _ (by omega)]; exact h.pairW h3 B
  · obtain rfl : j = 0 := by omega
    rw [L3_pt h B hL _ (by omega), L3_pt h B hL _ (by omega)]; exact h.pairW h4 B

end Round

section Joins
variable {P : Point C} (h : Half C P) (B : Nat) {E₀ : Nat → Nat → Fe C}
  (hT0 : ∀ l < 4, ∀ t < 11, LP (TV.o0 E₀) l t = zmul (wsum B (W.leaf l 0 t)) P)
  (hT1 : ∀ l < 4, ∀ t < 11, LP (TV.o1 E₀) l t = zmul (wsum B (W.leaf l 1 t)) P)
include h hT0 hT1

theorem PU_pt (k : Nat) : TVP.PU E₀ k = zmul (wsum B (W.PU k)) P := by
  have hl : [0, 2].getD (k % 2) 0 < 4 := getD4_lt _ (by decide) _
  unfold TVP.PU W.PU
  by_cases hk2 : k < 2
  · simp only [hk2, ↓reduceIte, TVP.T0]; exact RP_pt h B (hT0 _ hl)
  · simp only [hk2, ↓reduceIte, TVP.T1]; exact RP_pt h B (hT1 _ hl)

theorem PV_pt (k : Nat) : TVP.PV E₀ k = zmul (wsum B (W.PV k)) P := by
  have hl : [1, 3].getD (k % 2) 0 < 4 := getD4_lt _ (by decide) _
  unfold TVP.PV W.PV
  by_cases hk2 : k < 2
  · simp only [hk2, ↓reduceIte, TVP.T0]; exact RP_pt h B (hT0 _ hl)
  · simp only [hk2, ↓reduceIte, TVP.T1]; exact RP_pt h B (hT1 _ hl)

theorem PS_pt (k : Nat) : TVP.PS E₀ k = zmul (wsum B (W.PS k)) P :=
  h.naddW B (PU_pt h B hT0 hT1 k) (PV_pt h B hT0 hT1 k)

theorem PU2_pt {k : Nat} (hk : k < 2) : TVP.PU2 E₀ k = zmul (wsum B (W.PS (2 * k))) P := by
  match k, hk with
  | 0, _ => exact PS_pt h B hT0 hT1 _
  | 1, _ => exact PS_pt h B hT0 hT1 _

theorem PV2_pt {k : Nat} (hk : k < 2) : TVP.PV2 E₀ k = zmul (wsum B (W.PS (2 * k + 1))) P := by
  match k, hk with
  | 0, _ => exact PS_pt h B hT0 hT1 _
  | 1, _ => exact PS_pt h B hT0 hT1 _

/-- Lane `i`'s point after the second join: round `i`'s sum of every comb. -/
theorem PW_pt {i : Nat} (hi : i < 2) : TVP.PW E₀ i = zmul (hLo B 6 i 44) P := by
  rw [TVP.PW, h.naddW B (PU2_pt h B hT0 hT1 hi) (PV2_pt h B hT0 hT1 hi), nadd, wsum_neg, wsum_append, PS_sum B hi,
    isum_neg_one, Int.neg_neg]
  rfl


end Joins

/-- The comb's result, from leaves that are the digits of `B = k + c₀` times `P = G / 2`: `[k]G` in projective
coordinates, for `0 < k < n`. -/
theorem comb_result {P : Point C} (h : Half C P) (hordP : mul C.n P = .infinity)
    (ha : (Fin.ofNat C.p C.a : Fe C) = -3) (h2 : (2 : Fe C) ≠ 0) (hn : Spec.P521.curve.n = C.n)
    {k : Nat} (hk0 : 0 < k) (hk : k < C.n) {E₀ : Nat → Nat → Fe C}
    (hT0 : ∀ l < 4, ∀ t < 11, LP (TV.o0 E₀) l t = zmul (wsum (k + P521.hc0) (W.leaf l 0 t)) P)
    (hT1 : ∀ l < 4, ∀ t < 11, LP (TV.o1 E₀) l t = zmul (wsum (k + P521.hc0) (W.leaf l 1 t)) P) :
    ∃ W : Fe C, W ≠ 0 ∧ (∀ i < 3, TV.fin E₀ i = [afx (mul k (G C)) * W, afy (mul k (G C)) * W, W].getD i 0) ∧
      mul k (G C) = .affine (afx (mul k (G C))) (afy (mul k (G C))) := by
  generalize hB : k + P521.hc0 = B at hT0 hT1
  have hk' : k < Spec.P521.curve.n := by rw [hn]; exact hk
  have ndv : ∀ {x : Int}, ¬ (Spec.P521.curve.n : Int) ∣ x → ¬ (C.n : Int) ∣ x := fun hx => by rw [← hn]; exact hx
  have hRk : ∀ l < 4, ∀ r < 2, W.roundOk C.n l r = true := fun l hl r hr => by rw [← hn]; exact roundOk_all l r hl hr
  have hJk : W.joinOk C.n = true := by rw [← hn]; exact joinOk_p521
  simp only [W.joinOk, List.all_eq_true, List.mem_range, Bool.and_eq_true] at hJk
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
  obtain ⟨W, hW, hf, hJa⟩ := comb_pts h.law ha h2 E₀
    (fun l hl => ⟨roundOk_pts h B (hT0 l hl) (hRk l hl 0 (by decide)), roundOk_pts h B (hT1 l hl) (hRk l hl 1 (by decide))⟩)
    (fun l hl => by rw [PU_pt h B hT0 hT1, PV_pt h B hT0 hT1]; exact h.pairW (hJk l hl).1 B)
    (fun i hi => by
      rw [PU2_pt h B hT0 hT1 hi, PV2_pt h B hT0 hT1 hi]
      refine h.afx_ne (wchk_ok h.odd (hJk _ (by omega)).2 B) (wchk_ok h.odd (hJk _ (by omega)).2 B) ?_ ?_
      · rw [PS_diff B hi]; exact ndv (ndvd_sgn B i fun c => by split <;> simp)
      · rw [PS_sum B hi]; exact ndv (ndvd_sgn B i fun _ => by simp))
    (by rw [PW_pt h B hT0 hT1 (by decide)]; exact h.afy_ne a1)
    (by
      rw [PW_pt h B hT0 hT1 (by decide), PW_pt h B hT0 hT1 (by decide), h.law.add_zmul h.onP]
      refine h.afx_ne (fun d => a1 (hdvd_two h.odd (by rwa [Int.two_mul]))) a0 hdiff hs)
  rw [hJ] at hf hJa
  exact ⟨W, hW, hf, hJa⟩

end Points

end VG.Proof.Fe48.X86_64.P521Digits
