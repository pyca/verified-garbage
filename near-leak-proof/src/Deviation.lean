import RejOrder

/-! # How far a function of `A y` is from one of a uniform vector

`Dev` is that distance, for a function of `w = A y` summed over a set of nonces. `dev_sq_le` bounds its mean
square over `A` where the function is the indicator of a product set, from the covariance bound of
mldsa-rejorder's `RejOrder.lean` (`cov_le` there). -/

open Finset Matrix RejOrder

noncomputable section

set_option linter.unusedSectionVars false

namespace RejNear

variable {q : ℕ} [NeZero q] [Fact q.Prime] {n K L m : ℕ}

/-- The indicator of a product set. -/
def ind (g : Fin m → Finset (ZMod q)) (w : Fin m → ZMod q) : ℚ :=
  if w ∈ Fintype.piFinset g then 1 else 0

omit [Fact q.Prime] in
lemma avg_ind (g : Fin m → Finset (ZMod q)) : avg (ind g) = ∏ r, ((g r).card : ℚ) / q := by
  unfold avg ind
  rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter, Fintype.card_piFinset,
    Finset.prod_div_distrib]
  simp [ZMod.card]

/-- How far `f (A y)`, summed over the nonces of `B'`, is from what it would be if `A y` were
uniform and independent of `y`. -/
def Dev (mulmat : (Fin n → ZMod q) → Matrix (Fin n) (Fin n) (ZMod q)) (γ₁ : ℕ)
    (B' : Finset (Fin (L * n) → ℤ)) (f : (Fin (K * n) → ZMod q) → ℚ)
    (a : Fin K → Fin L → Fin n → ZMod q) : ℚ :=
  |(∑ y ∈ B', (f (modMat mulmat a *ᵥ zc y) - avg f)) / (box γ₁ (L * n)).card|

variable {ζ : Fin n → ZMod q} {mulmat : (Fin n → ZMod q) → Matrix (Fin n) (Fin n) (ZMod q)}

lemma abs_ind_sub_le (g : Fin m → Finset (ZMod q)) (w : Fin m → ZMod q) :
    |ind g w - avg (ind g)| ≤ 1 := by
  have h0 : 0 ≤ avg (ind g) := avg_nonneg fun w => by unfold ind; split_ifs <;> norm_num
  have h1 : avg (ind g) ≤ 1 := by
    rw [← avg_const (P := Fin m → ZMod q) 1]
    exact avg_mono fun w => by unfold ind; split_ifs <;> norm_num
  unfold ind at *
  split_ifs <;> rw [abs_le] <;> constructor <;> linarith

lemma abs_avg_le {P : Type*} [Fintype P] [Nonempty P] {f : P → ℚ} (h : ∀ a, |f a| ≤ 1) :
    |avg f| ≤ 1 := by
  have h1 : avg f ≤ avg fun _ => 1 := avg_mono fun a => (abs_le.mp (h a)).2
  have h2 : avg (fun _ => (-1 : ℚ)) ≤ avg f := avg_mono fun a => (abs_le.mp (h a)).1
  rw [avg_const] at h1 h2
  exact abs_le.mpr ⟨h2, h1⟩

/-- The bound on the covariance of a pair of nonces with `d` degenerate slots. -/
def Hb (dm : ℕ) (Eb : ℕ → ℚ) (d : ℕ) : ℚ :=
  ∑ e ∈ Icc 1 dm, (if e ≤ d then Eb e ^ 2 else 0) + if dm + 1 ≤ d then 1 else 0

lemma cov_pair (h : IsNTTMul ζ mulmat) (g : Fin (K * n) → Finset (ZMod q)) (bt : ℚ) (hbt : 0 ≤ bt)
    (hne : ∀ r, (g r).Nonempty) (hbad : ∀ r, (q : ℚ) - (g r).card ≤ bt * (g r).card)
    (dm : ℕ) (Eb : ℕ → ℚ)
    (hEb : ∀ S : Finset (Fin n), 1 ≤ S.card → S.card ≤ dm →
      ∑ ξ ∈ (univ : Finset (Fin (K * n) → ZMod q)).erase 0,
        (if DualIn ζ S ξ then bt ^ (supp ξ).card else 0) ≤ Eb S.card)
    (y y' : Fin (L * n) → ℤ) :
    |avg fun a : Fin K → Fin L → Fin n → ZMod q =>
        (ind g (modMat mulmat a *ᵥ zc y) - avg (ind g))
          * (ind g (modMat mulmat a *ᵥ zc y') - avg (ind g))|
      ≤ Hb dm Eb (degS ζ y y').card := by
  set S := degS ζ y y'
  have hs : 0 ≤ ∑ e ∈ Icc 1 dm, (if e ≤ S.card then Eb e ^ 2 else 0) :=
    Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
  -- many degenerate slots: the trivial bound
  by_cases hbig : dm + 1 ≤ S.card
  · refine (abs_avg_le fun a => ?_).trans (b := (1 : ℚ)) ?_
    · rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (abs_ind_sub_le _ _)).trans (abs_ind_sub_le _ _)
    · unfold Hb; rw [ite_eq_left hbig]; linarith
  -- few of them: the Fourier bound
  set W : ℚ := ∑ ξ ∈ (univ : Finset (Fin (K * n) → ZMod q)).erase 0,
    (if DualIn ζ S ξ then bt ^ (supp ξ).card else 0)
  have hW0 : 0 ≤ W := Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
  have hcov := cov_le (phiHom (K := K) h (zc y)) (phiHom h (zc y')) g hne bt hbt hbad
  rw [← avg_ind] at hcov
  have hμ : avg (ind g) ^ 2 ≤ 1 := by
    have h0 : 0 ≤ avg (ind g) := avg_nonneg fun w => by unfold ind; split_ifs <;> norm_num
    have h1 : avg (ind g) ≤ 1 := by
      rw [← avg_const (P := Fin (K * n) → ZMod q) 1]
      exact avg_mono fun w => by unfold ind; split_ifs <;> norm_num
    nlinarith
  have hpairs : (∑ ξ ∈ (univ : Finset (Fin (K * n) → ZMod q)).erase 0,
      ∑ ξ' ∈ (univ : Finset (Fin (K * n) → ZMod q)).erase 0,
        if (∀ a, ξ ⬝ᵥ phiHom h (zc y) a + ξ' ⬝ᵥ phiHom h (zc y') a = 0) then
          bt ^ ((univ.filter fun r => ξ r ≠ 0).card + (univ.filter fun r => ξ' r ≠ 0).card)
        else 0) ≤ W * W := by
    rw [Finset.sum_mul_sum]
    refine Finset.sum_le_sum fun ξ _ => Finset.sum_le_sum fun ξ' _ => ?_
    by_cases ho : ∀ a, ξ ⬝ᵥ phiHom h (zc y) a + ξ' ⬝ᵥ phiHom h (zc y') a = 0
    · obtain ⟨d1, d2⟩ := dualIn_of_orth h y y' ξ ξ' ho
      rw [ite_eq_left ho, ite_eq_left d1, ite_eq_left d2, pow_add]; rfl
    · rw [ite_eq_right ho]
      exact mul_nonneg (by split_ifs <;> positivity) (by split_ifs <;> positivity)
  have hle : |avg fun a : Fin K → Fin L → Fin n → ZMod q =>
        (ind g (modMat mulmat a *ᵥ zc y) - avg (ind g))
          * (ind g (modMat mulmat a *ᵥ zc y') - avg (ind g))| ≤ W ^ 2 := by
    refine hcov.trans ?_
    rw [sq W]
    refine (mul_le_of_le_one_left ?_ hμ).trans hpairs
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
  refine hle.trans ?_
  unfold Hb
  rw [ite_eq_right hbig, add_zero]
  rcases Nat.eq_zero_or_pos S.card with h0 | h0
  · have : W = 0 := Finset.sum_eq_zero fun ξ hξ => ite_eq_right fun hd => by
      rw [Finset.card_eq_zero.mp h0] at hd
      exact (Finset.mem_erase.mp hξ).1 (dualIn_empty h.inj ξ hd)
    rw [this]; simpa using hs
  · have hm : S.card ∈ Icc 1 dm := Finset.mem_Icc.mpr ⟨h0, by omega⟩
    calc W ^ 2 ≤ Eb S.card ^ 2 := pow_le_pow_left₀ hW0 (hEb S h0 (by omega)) 2
      _ = if S.card ≤ S.card then Eb S.card ^ 2 else 0 := by rw [ite_eq_left le_rfl]
      _ ≤ _ := Finset.single_le_sum (f := fun e => if e ≤ S.card then Eb e ^ 2 else 0)
          (fun _ _ => by split_ifs <;> positivity) hm

/-- **Second moment** of the deviation of any product of dense sets. -/
theorem dev_sq_le (h : IsNTTMul ζ mulmat) {γ₁ : ℕ} (hγ1 : 0 < γ₁) (hγ : 2 * γ₁ ≤ q)
    (B' : Finset (Fin (L * n) → ℤ)) (hB' : B' ⊆ box γ₁ (L * n))
    (g : Fin (K * n) → Finset (ZMod q)) (bt : ℚ) (hbt : 0 ≤ bt)
    (hne : ∀ r, (g r).Nonempty) (hbad : ∀ r, (q : ℚ) - (g r).card ≤ bt * (g r).card)
    (dm : ℕ) (Eb : ℕ → ℚ)
    (hEb : ∀ S : Finset (Fin n), 1 ≤ S.card → S.card ≤ dm →
      ∑ ξ ∈ (univ : Finset (Fin (K * n) → ZMod q)).erase 0,
        (if DualIn ζ S ξ then bt ^ (supp ξ).card else 0) ≤ Eb S.card) :
    avg (fun a : Fin K → Fin L → Fin n → ZMod q => Dev mulmat γ₁ B' (ind g) a ^ 2)
      ≤ ∑ d ∈ Icc 1 dm, (n.choose d * (((q : ℚ) + 1) / (2 * γ₁ : ℚ) ^ L) ^ d) * Eb d ^ 2
        + n.choose (dm + 1) * (((q : ℚ) + 1) / (2 * γ₁ : ℚ) ^ L) ^ (dm + 1) := by
  set Bx := box γ₁ (L * n)
  set N : ℚ := (Bx.card : ℚ)
  have hN : 0 ≤ N := Nat.cast_nonneg _
  set X : (Fin K → Fin L → Fin n → ZMod q) → (Fin (L * n) → ℤ) → ℚ := fun a y =>
    ind g (modMat mulmat a *ᵥ zc y) - avg (ind g)
  -- the square is a sum over pairs
  have hsq : avg (fun a : Fin K → Fin L → Fin n → ZMod q => Dev mulmat γ₁ B' (ind g) a ^ 2)
      = (∑ p ∈ B' ×ˢ B', avg fun a => X a p.1 * X a p.2) / N ^ 2 := by
    rw [← avg_finset_sum, div_eq_inv_mul, ← avg_mul_left]
    congr 1; funext a
    unfold Dev
    rw [sq_abs, div_pow, sq (∑ y ∈ B', _), Finset.sum_mul_sum, Finset.sum_product, div_eq_inv_mul]
  -- how likely pairs with many degenerate slots are
  have hprob : ∀ e, (((Bx ×ˢ Bx).filter fun p => e ≤ (degS ζ p.1 p.2).card).card : ℚ) / N ^ 2
      ≤ n.choose e * (((q : ℚ) + 1) / (2 * γ₁ : ℚ) ^ L) ^ e := by
    intro e
    have := deg_card_prob (L := L) h.inj hγ1 hγ e
    unfold prob at this
    rw [Finset.card_product] at this
    push_cast at this
    rw [div_pow, ← pow_mul, ← mul_div_assoc, sq]
    exact this
  rw [hsq]
  calc (∑ p ∈ B' ×ˢ B', avg fun a => X a p.1 * X a p.2) / N ^ 2
      ≤ (∑ p ∈ Bx ×ˢ Bx, Hb dm Eb (degS ζ p.1 p.2).card) / N ^ 2 := by
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        calc _ ≤ ∑ p ∈ B' ×ˢ B', Hb dm Eb (degS ζ p.1 p.2).card :=
              Finset.sum_le_sum fun p _ => (le_abs_self _).trans
                (cov_pair h g bt hbt hne hbad dm Eb hEb p.1 p.2)
          _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.product_subset_product hB' hB')
              fun p _ _ => by
                unfold Hb
                exact add_nonneg (Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)
                  (by split_ifs <;> norm_num)
    _ = ∑ e ∈ Icc 1 dm, Eb e ^ 2
            * ((((Bx ×ˢ Bx).filter fun p => e ≤ (degS ζ p.1 p.2).card).card : ℚ) / N ^ 2)
          + (((Bx ×ˢ Bx).filter fun p => dm + 1 ≤ (degS ζ p.1 p.2).card).card : ℚ) / N ^ 2 := by
        unfold Hb
        rw [Finset.sum_add_distrib, Finset.sum_comm, Finset.sum_boole, add_div, Finset.sum_div]
        congr 1
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ _ := by
        refine add_le_add (Finset.sum_le_sum fun e _ => ?_) (hprob _)
        rw [mul_comm (_ * _) (Eb e ^ 2)]
        exact mul_le_mul_of_nonneg_left (hprob e) (sq_nonneg _)

/-- The kernel-checked inequality, as one about the bound of `dev_sq_le`. -/
lemma numR_bound (e q n K Dc rd dm j : ℕ) (Bd : ℕ) (hDc : 0 < Dc) (hrd : 0 < rd)
    (hnum : 2 ^ (2 * j) * numR e q n K Bd Dc (q + 1) rd dm ≤ rd ^ (dm + 1) * Dc ^ (2 * (K * n))) :
    ∑ d ∈ Icc 1 dm, (n.choose d * (((q : ℚ) + 1) / rd) ^ d)
          * ((ENr e q n K Bd Dc d : ℚ) / (Dc : ℚ) ^ (K * n)) ^ 2
        + n.choose (dm + 1) * (((q : ℚ) + 1) / rd) ^ (dm + 1) ≤ (1 / 2 ^ j) ^ 2 := by
  have hD : (0 : ℚ) < Dc := by exact_mod_cast hDc
  have hR : (0 : ℚ) < rd := by exact_mod_cast hrd
  have h1 : ((numR e q n K Bd Dc (q + 1) rd dm : ℕ) : ℚ)
      = (∑ d ∈ Icc 1 dm, (n.choose d * (((q : ℚ) + 1) / rd) ^ d)
          * ((ENr e q n K Bd Dc d : ℚ) / (Dc : ℚ) ^ (K * n)) ^ 2
        + n.choose (dm + 1) * (((q : ℚ) + 1) / rd) ^ (dm + 1))
        * ((rd : ℚ) ^ (dm + 1) * (Dc : ℚ) ^ (2 * (K * n))) := by
    unfold numR
    rw [sumF_eq]
    push_cast [chooseC_eq, apply_ite (Nat.cast : ℕ → ℚ)]
    rw [sumF_ite_Icc, add_mul, Finset.sum_mul]
    congr 1
    · refine Finset.sum_congr rfl fun d hd => ?_
      obtain ⟨_, hd2⟩ := Finset.mem_Icc.mp hd
      rw [show (rd : ℚ) ^ (dm + 1) = (rd : ℚ) ^ d * (rd : ℚ) ^ (dm + 1 - d) by
        rw [← pow_add]; congr 1; omega, div_pow, div_pow, ← pow_mul, mul_comm (K * n) 2]
      field_simp
    · rw [div_pow]; field_simp
  have h2 := (Nat.cast_le (α := ℚ)).mpr hnum
  rw [Nat.cast_mul, h1] at h2
  push_cast at h2
  rw [one_div, inv_pow, ← one_div, ← pow_mul, mul_comm j 2, le_div_iff₀ (by positivity)]
  refine le_of_mul_le_mul_right ?_ (by positivity : (0 : ℚ) < (rd : ℚ) ^ (dm + 1) * (Dc : ℚ) ^ (2 * (K * n)))
  rw [one_mul]
  refine le_trans (le_of_eq ?_) h2
  ring

/-- If the squares average to at most `η²`, the values average to at most `η`. -/
lemma avg_le_of_sq {P : Type*} [Fintype P] [Nonempty P] {f : P → ℚ} {η : ℚ} (hη : 0 < η)
    (h : avg (fun a => f a ^ 2) ≤ η ^ 2) : avg f ≤ η := by
  have h1 : avg (fun a => 2 * η * f a) ≤ avg fun a => f a ^ 2 + η ^ 2 :=
    avg_mono fun a => by nlinarith [sq_nonneg (f a - η)]
  rw [avg_mul_left, avg_add, avg_const] at h1
  nlinarith

end RejNear
end
