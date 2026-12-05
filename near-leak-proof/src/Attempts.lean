import Bounds

/-! # Many attempts with one key

`mldsa44`, `mldsa65` and `mldsa87`: for all but a small fraction of the matrices `A`, what `2^80` attempts with random
challenges reveal is within a small distance of what a simulator makes of the public key alone (`Safe`). -/

open Finset Matrix RejOrder

noncomputable section

set_option linter.unusedSectionVars false
set_option maxRecDepth 100000

namespace RejNear

/-! ## Keys and challenges -/

variable {K L : ℕ}

/-- `c · s`, over the integers. -/
def cmul (c : Fin 256 → ℤ) (s : Fin L → Fin 256 → ℤ) : Fin (L * 256) → ℤ := fun r =>
  (negacyclic c *ᵥ s (finProdFinEquiv.symm r).1) (finProdFinEquiv.symm r).2

/-- The public `t = A s₁ + s₂`. -/
def tOf (A : Matrix (Fin K) (Fin L) Rq) (s₁ : Fin L → Fin 256 → ℤ) (s₂ : Fin K → Fin 256 → ℤ) :
    Fin K → Rq := fun i => (A *ᵥ fun j => ofInt (s₁ j)) i + ofInt (s₂ i)

/-- The coefficients of `c · t`. -/
def ctOf (c : Fin 256 → ℤ) (t : Fin K → Rq) : Fin (K * 256) → ZMod 8380417 := fun r =>
  coeffs (ofInt c * t (finProdFinEquiv.symm r).1) (finProdFinEquiv.symm r).2

/-- The challenges: `τ` coefficients are `±1`, the others 0. -/
def Chal (τ : ℕ) : Finset (Fin 256 → ℤ) :=
  (Fintype.piFinset fun _ => {-1, 0, 1}).filter fun c => ∑ a, |c a| = τ

lemma chal_nonempty {τ : ℕ} (h : τ ≤ 256) : (Chal τ).Nonempty := by
  refine ⟨fun a => if (a : ℕ) < τ then 1 else 0, mem_filter.mpr ⟨?_, ?_⟩⟩
  · rw [Fintype.mem_piFinset]; intro a; split_ifs <;> simp
  · simp only [apply_ite abs, abs_one, abs_zero]
    rw [Finset.sum_boole, Fin.card_filter_val_lt]
    simp [h]

/-- No coefficient of `c · s` exceeds `τ η`. -/
lemma cmul_bounded {τ η : ℕ} {c : Fin 256 → ℤ} (hc : c ∈ Chal τ) {s : Fin L → Fin 256 → ℤ}
    (hs : ∀ j t, |s j t| ≤ η) : Bounded (τ * η) (cmul c s) := by
  intro r
  unfold cmul
  set x := s (finProdFinEquiv.symm r).1
  set a := (finProdFinEquiv.symm r).2
  calc |(negacyclic c *ᵥ x) a| ≤ ∑ t, |negacyclic c a t * x t| := by
        simp only [Matrix.mulVec, dotProduct]; exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ t, |c (a - t)| * η := by
        refine Finset.sum_le_sum fun t _ => ?_
        rw [abs_mul]
        refine mul_le_mul (le_of_eq ?_) (hs _ t) (abs_nonneg _) (abs_nonneg _)
        unfold negacyclic; split_ifs <;> simp
    _ = ((τ * η : ℕ) : ℤ) := by
        rw [← Finset.sum_mul, show ∑ t, |c (a - t)| = ∑ t, |c t| from
          Equiv.sum_comp (Equiv.subLeft a) fun t => |c t|, (mem_filter.mp hc).2]
        push_cast; ring

lemma ofCoeffs_cmul (c : Fin 256 → ℤ) (s : Fin L → Fin 256 → ℤ) (j : Fin L) :
    ofCoeffs (blk (zc (cmul c s)) j) = ofInt c * ofInt (s j) := by
  rw [← ofCoeffs_coeffs (ofInt c * ofInt (s j))]
  congr 1
  unfold ofInt
  rw [coeffs_mul]
  funext t
  simp only [blk, zc, cmul, Equiv.symm_apply_apply, Matrix.mulVec, dotProduct, negacyclic]
  push_cast
  exact Finset.sum_congr rfl fun a _ => by split_ifs <;> simp

lemma wOf_eq {q m l : ℕ} (M : Matrix (Fin m) (Fin l) (ZMod q)) (y : Fin l → ℤ) :
    wOf q M y = M *ᵥ fun k => (y k : ZMod q) := rfl

lemma coeffs_add (a b : Rq) (s : Fin 256) : coeffs (a + b) s = coeffs a s + coeffs b s := by
  simp only [coeffs, map_add, Polynomial.coeff_add]

/-- What the simulator is given is public: `c · t`. -/
lemma pub_eq (A : Matrix (Fin K) (Fin L) Rq) (c : Fin 256 → ℤ) (s₁ : Fin L → Fin 256 → ℤ)
    (s₂ : Fin K → Fin 256 → ℤ) :
    pub (ringMat A) (cmul c s₁) (cmul c s₂) = ctOf c (tOf A s₁ s₂) := by
  funext r
  obtain ⟨⟨i, s⟩, rfl⟩ := finProdFinEquiv.surjective r
  have h1 : wOf 8380417 (ringMat A) (cmul c s₁) (finProdFinEquiv (i, s))
      = coeffs (ofInt c * (A *ᵥ fun j => ofInt (s₁ j)) i) s := by
    refine (ringMat_mulVec A (zc (cmul c s₁)) i s).trans (congrArg (coeffs · s) ?_)
    rw [funext (ofCoeffs_cmul c s₁), show (fun j => ofInt c * ofInt (s₁ j))
      = ofInt c • fun j => ofInt (s₁ j) from rfl, Matrix.mulVec_smul]
    rfl
  have h2 : ((cmul c s₂ (finProdFinEquiv (i, s)) : ℤ) : ZMod 8380417)
      = coeffs (ofInt c * ofInt (s₂ i)) s := by
    rw [← ofCoeffs_cmul, coeffs_ofCoeffs, blk, zc]
  simp only [pub, ctOf, tOf]
  rw [h1, h2, Equiv.symm_apply_apply, mul_add, coeffs_add]

/-! ## Many attempts -/

lemma abs_prod_sub_le {ι : Type*} (S : Finset ι) (p s : ι → ℚ) (hp : ∀ i ∈ S, 0 ≤ p i) :
    |∏ i ∈ S, p i - ∏ i ∈ S, s i| ≤ ∏ i ∈ S, (p i + |p i - s i|) - ∏ i ∈ S, p i := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    have hS : ∀ j ∈ S, 0 ≤ p j := fun j hj => hp j (mem_insert_of_mem hj)
    have h0 := hp i (mem_insert_self i S)
    have ih := ih hS
    simp only [Finset.prod_insert hi]
    set P := ∏ j ∈ S, p j
    set Q := ∏ j ∈ S, s j
    set R := ∏ j ∈ S, (p j + |p j - s j|)
    have hP : 0 ≤ P := Finset.prod_nonneg hS
    have hs : |s i| ≤ p i + |p i - s i| := by
      have := abs_sub_abs_le_abs_sub (s i) (p i)
      rw [abs_of_nonneg h0, abs_sub_comm] at this; linarith
    have e : p i * P - s i * Q = (p i - s i) * P + s i * (P - Q) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hP]
    have h1 := mul_le_mul hs ih (abs_nonneg _) (by positivity : 0 ≤ p i + |p i - s i|)
    nlinarith

/-- The distance of `N` independent attempts. -/
lemma joint {Ω : Type*} (T : Finset Ω) (p s : Ω → ℚ) (hp : ∀ o ∈ T, 0 ≤ p o)
    (h1 : ∑ o ∈ T, p o = 1) {lam : ℚ} (hd : ∑ o ∈ T, |p o - s o| ≤ lam) (N : ℕ) :
    ∑ x ∈ Fintype.piFinset fun _ : Fin N => T, |∏ i, p (x i) - ∏ i, s (x i)| ≤ (1 + lam) ^ N - 1 := by
  refine (Finset.sum_le_sum fun x hx => abs_prod_sub_le univ (fun i => p (x i)) (fun i => s (x i))
    fun i _ => hp _ (Fintype.mem_piFinset.mp hx i)).trans ?_
  rw [Finset.sum_sub_distrib, ← Finset.prod_univ_sum (fun _ => T) fun _ o => p o + |p o - s o|,
    ← Finset.prod_univ_sum (fun _ => T) fun _ o => p o]
  simp only [Finset.prod_const, card_univ, Fintype.card_fin, Finset.sum_add_distrib, h1, one_pow]
  have : 0 ≤ ∑ o ∈ T, |p o - s o| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have := pow_le_pow_left₀ (by linarith) (add_le_add_right hd 1) N
  linarith

lemma pow_bound {lam : ℚ} (h0 : 0 ≤ lam) (N : ℕ) (h : N * lam ≤ 1 / 2) :
    (1 + lam) ^ N - 1 ≤ 2 * N * lam := by
  induction N with
  | zero => simp
  | succ N ih =>
    push_cast at h ⊢
    have := ih (by linarith)
    rw [pow_succ]
    nlinarith [mul_nonneg h0 h0]

/-- What one attempt reveals, with its challenge. -/
def att (γ₁ γ₂ β : ℕ) (A : Matrix (Fin K) (Fin L) Rq) (s₁ : Fin L → Fin 256 → ℤ)
    (s₂ : Fin K → Fin 256 → ℤ) (p : (Fin 256 → ℤ) × (Fin (L * 256) → ℤ)) :
    (Fin 256 → ℤ) × Obs L K (L * 256) :=
  (p.1, obs γ₁ γ₂ β (ringMat A) (cmul p.1 s₁) (cmul p.1 s₂) p.2)

/-- The coins of one attempt: a challenge and a nonce. -/
def coins (τ γ₁ L : ℕ) : Finset ((Fin 256 → ℤ) × (Fin (L * 256) → ℤ)) := Chal τ ×ˢ box γ₁ (L * 256)

/-- The simulator for one attempt with its challenge, from the public key only. -/
def simAtt (τ γ₁ γ₂ β : ℕ) (A : Matrix (Fin K) (Fin L) Rq) (t : Fin K → Rq)
    (x : (Fin 256 → ℤ) × Obs L K (L * 256)) : ℚ :=
  if x.1 ∈ Chal τ then sim γ₁ γ₂ β (ringMat A) (ctOf x.1 t) x.2 / (Chal τ).card else 0

/-- The leak of an attempt with a random challenge. -/
def leakC (τ γ₁ γ₂ β : ℕ) (A : Matrix (Fin K) (Fin L) Rq) (s₁ : Fin L → Fin 256 → ℤ)
    (s₂ : Fin K → Fin 256 → ℤ) : ℚ :=
  (∑ c ∈ Chal τ, leak γ₁ γ₂ β (ringMat A) (cmul c s₁) (cmul c s₂)) / (Chal τ).card

/-- `N` attempts are at most `ε` from what the simulator makes of the public key alone. -/
def Safe (τ γ₁ γ₂ β : ℕ) (A : Matrix (Fin K) (Fin L) Rq) (s₁ : Fin L → Fin 256 → ℤ)
    (s₂ : Fin K → Fin 256 → ℤ) (N : ℕ) (ε : ℚ) : Prop :=
  ∀ X : Finset (Fin N → (Fin 256 → ℤ) × Obs L K (L * 256)),
    ∑ x ∈ X, |prob (Fintype.piFinset fun _ : Fin N => coins τ γ₁ L)
          (fun ω => (fun i => att γ₁ γ₂ β A s₁ s₂ (ω i)) = x)
        - ∏ i, simAtt τ γ₁ γ₂ β A (tOf A s₁ s₂) (x i)| ≤ ε

variable {τ η γ₁ γ₂ mb : ℕ}

lemma att_dist (hp : Params 8380417 γ₁ γ₂ (τ * η) mb) (A : Matrix (Fin K) (Fin L) Rq)
    {s₁ : Fin L → Fin 256 → ℤ} {s₂ : Fin K → Fin 256 → ℤ} (h1 : ∀ j t, |s₁ j t| ≤ η)
    (h2 : ∀ i t, |s₂ i t| ≤ η) (T : Finset ((Fin 256 → ℤ) × Obs L K (L * 256))) :
    ∑ x ∈ T, |prob (coins τ γ₁ L) (fun p => att γ₁ γ₂ (τ * η) A s₁ s₂ p = x)
        - simAtt τ γ₁ γ₂ (τ * η) A (tOf A s₁ s₂) x| ≤ leakC τ γ₁ γ₂ (τ * η) A s₁ s₂ := by
  classical
  -- each challenge's share
  have hx : ∀ x : (Fin 256 → ℤ) × Obs L K (L * 256),
      |prob (coins τ γ₁ L) (fun p => att γ₁ γ₂ (τ * η) A s₁ s₂ p = x)
        - simAtt τ γ₁ γ₂ (τ * η) A (tOf A s₁ s₂) x|
      = if x.1 ∈ Chal τ then |prob (box γ₁ (L * 256)) (fun y =>
            obs γ₁ γ₂ (τ * η) (ringMat A) (cmul x.1 s₁) (cmul x.1 s₂) y = x.2)
          - sim γ₁ γ₂ (τ * η) (ringMat A) (pub (ringMat A) (cmul x.1 s₁) (cmul x.1 s₂)) x.2|
            / (Chal τ).card else 0 := by
    rintro ⟨c, o⟩
    by_cases hc : c ∈ Chal τ
    · have : (coins τ γ₁ L).filter (fun p => att γ₁ γ₂ (τ * η) A s₁ s₂ p = (c, o))
          = {c} ×ˢ (box γ₁ (L * 256)).filter fun y =>
              obs γ₁ γ₂ (τ * η) (ringMat A) (cmul c s₁) (cmul c s₂) y = o := by
        ext ⟨c', y⟩
        simp only [coins, att, mem_filter, mem_product, Prod.mk.injEq, mem_singleton]
        constructor
        · rintro ⟨⟨_, hy⟩, rfl, h⟩; exact ⟨rfl, hy, h⟩
        · rintro ⟨rfl, hy, h⟩; exact ⟨⟨hc, hy⟩, rfl, h⟩
      simp only [simAtt, hc, ite_true, prob, this, card_product, card_singleton, one_mul, pub_eq]
      rw [coins, card_product]
      push_cast
      rw [mul_comm ((Chal τ).card : ℚ), ← div_div, ← sub_div, abs_div, Nat.abs_cast]
    · have : (coins τ γ₁ L).filter (fun p => att γ₁ γ₂ (τ * η) A s₁ s₂ p = (c, o)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        rintro ⟨c', y⟩ hp' h
        simp only [att, Prod.mk.injEq] at h
        exact hc (h.1 ▸ (mem_product.mp hp').1)
      simp [simAtt, hc, prob, this]
  simp only [hx]
  -- cover `T` by challenges and observations
  set O := T.image Prod.snd
  have hT : T.filter (fun x => x.1 ∈ Chal τ) ⊆ Chal τ ×ˢ O := fun x hx =>
    mem_product.mpr ⟨(mem_filter.mp hx).2, mem_image_of_mem _ (mem_filter.mp hx).1⟩
  rw [← Finset.sum_filter]
  refine (Finset.sum_le_sum_of_subset_of_nonneg hT fun _ _ _ => by positivity).trans ?_
  rw [Finset.sum_product, leakC, Finset.sum_div]
  refine Finset.sum_le_sum fun c hc => ?_
  rw [← Finset.sum_div]
  exact div_le_div_of_nonneg_right
    (sim_dist hp (ringMat A) (cmul_bounded hc h1) (cmul_bounded hc h2) O) (Nat.cast_nonneg _)

/-- **Many attempts**, for a matrix whose leak is small. -/
theorem safe_of_leak (hp : Params 8380417 γ₁ γ₂ (τ * η) mb) (hτ : τ ≤ 256)
    (A : Matrix (Fin K) (Fin L) Rq)
    {s₁ : Fin L → Fin 256 → ℤ} {s₂ : Fin K → Fin 256 → ℤ} (h1 : ∀ j t, |s₁ j t| ≤ η)
    (h2 : ∀ i t, |s₂ i t| ≤ η) {lam : ℚ} (hl : leakC τ γ₁ γ₂ (τ * η) A s₁ s₂ ≤ lam) (N : ℕ)
    (hN : N * lam ≤ 1 / 2) : Safe τ γ₁ γ₂ (τ * η) A s₁ s₂ N (2 * N * lam) := by
  classical
  intro X
  set V := att γ₁ γ₂ (τ * η) A s₁ s₂
  set C := coins τ γ₁ L
  have hC : C.Nonempty := by
    refine (chal_nonempty hτ).product ?_
    rw [← card_pos, card_box_nat]
    have := hp.β_lt_γ₁
    exact Nat.pow_pos (by omega)
  set p : (Fin 256 → ℤ) × Obs L K (L * 256) → ℚ := fun x => prob C fun ω => V ω = x
  set T := C.image V ∪ X.biUnion fun x => univ.image x
  have hXT : X ⊆ Fintype.piFinset fun _ => T := fun x hx => Fintype.mem_piFinset.mpr fun i =>
    mem_union_right _ (mem_biUnion.mpr ⟨x, hx, mem_image_of_mem _ (mem_univ i)⟩)
  have hp1 : ∑ x ∈ T, p x = 1 := by
    have := prob_fiber C V (fun _ => True) T fun ω hω => mem_union_left _ (mem_image_of_mem _ hω)
    simp only [ite_true] at this
    rw [← this]; exact prob_true C hC
  have hp0 : ∀ o, 0 ≤ p o := fun o => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hd := att_dist (γ₂ := γ₂) hp A h1 h2 T
  have hl0 : 0 ≤ lam := (Finset.sum_nonneg fun _ _ => abs_nonneg _).trans (hd.trans hl)
  refine le_trans ?_ ((joint T p _ (fun o _ => hp0 o) hp1 (hd.trans hl) N).trans (pow_bound hl0 N hN))
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum_of_subset_of_nonneg hXT fun _ _ _ => abs_nonneg _)
  refine Finset.sum_congr rfl fun x _ => ?_
  congr 2
  exact prob_pi _ (fun i ω => V ω = x i) _ fun ω _ => funext_iff

lemma leakC_nonneg (τ γ₁ γ₂ β : ℕ) (A : Matrix (Fin K) (Fin L) Rq) (s₁ : Fin L → Fin 256 → ℤ)
    (s₂ : Fin K → Fin 256 → ℤ) : 0 ≤ leakC τ γ₁ γ₂ β A s₁ s₂ := by
  unfold leakC leak; positivity

open Classical in
/-- **Few matrices are unsafe.** -/
theorem unsafe_frac (hp : Params 8380417 γ₁ γ₂ (τ * η) mb) (hτ : τ ≤ 256)
    {s₁ : Fin L → Fin 256 → ℤ} {s₂ : Fin K → Fin 256 → ℤ} (h1 : ∀ j t, |s₁ j t| ≤ η)
    (h2 : ∀ i t, |s₂ i t| ≤ η) {ε lam : ℚ} (hlam : 0 < lam)
    (hε : ∀ (u : Fin (L * 256) → ℤ) (v : Fin (K * 256) → ℤ), Bounded (τ * η) u → Bounded (τ * η) v →
      avg (fun A : Matrix (Fin K) (Fin L) Rq => leak γ₁ γ₂ (τ * η) (ringMat A) u v) ≤ ε)
    (N : ℕ) (hN : N * lam ≤ 1 / 2) :
    ((univ.filter fun A : Matrix (Fin K) (Fin L) Rq =>
        ¬Safe τ γ₁ γ₂ (τ * η) A s₁ s₂ N (2 * N * lam)).card : ℚ)
      / Fintype.card (Matrix (Fin K) (Fin L) Rq) ≤ ε / lam := by
  have havg : avg (fun A : Matrix (Fin K) (Fin L) Rq => leakC τ γ₁ γ₂ (τ * η) A s₁ s₂) ≤ ε := by
    have hc : (0 : ℚ) < (Chal τ).card := by exact_mod_cast (chal_nonempty hτ).card_pos
    unfold leakC
    simp only [div_eq_inv_mul]
    rw [avg_mul_left, avg_finset_sum, inv_mul_le_iff₀ hc]
    refine (Finset.sum_le_sum fun c hc => hε _ _ (cmul_bounded hc h1) (cmul_bounded hc h2)).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
  refine le_trans ?_ (markov (leakC_nonneg τ γ₁ γ₂ (τ * η) · s₁ s₂) hlam havg)
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  refine Nat.cast_le.mpr (card_le_card fun A hA => ?_)
  simp only [mem_filter, mem_univ, true_and] at hA ⊢
  by_contra hlt
  exact hA (safe_of_leak hp hτ A h1 h2 (not_le.mp hlt).le N hN)

lemma Safe.mono {τ β N : ℕ} {A : Matrix (Fin K) (Fin L) Rq} {s₁ : Fin L → Fin 256 → ℤ}
    {s₂ : Fin K → Fin 256 → ℤ} {ε ε' : ℚ} (h : Safe τ γ₁ γ₂ β A s₁ s₂ N ε) (hε : ε ≤ ε') :
    Safe τ γ₁ γ₂ β A s₁ s₂ N ε' := fun X => (h X).trans hε

lemma half_bound {d : ℕ} (hd : 81 ≤ d) : ((2 ^ 80 : ℕ) : ℚ) * (1 / 2 ^ d) ≤ 1 / 2 := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hd
  rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), pow_add]
  push_cast
  nlinarith [one_le_pow₀ (M₀ := ℚ) (a := 2) (by norm_num) (n := e)]

open Classical in
/-- **ML-DSA-44, 2^80 attempts.** `τ = 39`, `η = 2`. -/
theorem mldsa44 {s₁ : Fin 4 → Fin 256 → ℤ} {s₂ : Fin 4 → Fin 256 → ℤ} (h1 : ∀ j t, |s₁ j t| ≤ 2)
    (h2 : ∀ i t, |s₂ i t| ≤ 2) :
    ((univ.filter fun A : Matrix (Fin 4) (Fin 4) Rq =>
        ¬Safe 39 (2 ^ 17) 95232 78 A s₁ s₂ (2 ^ 80) (1 / 2 ^ 129)).card : ℚ)
      / Fintype.card (Matrix (Fin 4) (Fin 4) Rq) ≤ 1 / 2 ^ 129 := by
  have h := unsafe_frac (τ := 39) (η := 2) (mb := 44) params_mldsa44 (by norm_num) h1 h2
    (lam := 1 / 2 ^ 210) (by positivity) (fun u v hu hv => leak_mldsa44 hu hv) (2 ^ 80) (by norm_num)
  rw [show 2 * ((2 ^ 80 : ℕ) : ℚ) * (1 / 2 ^ 210) = 1 / 2 ^ 129 by norm_num,
    show (1 : ℚ) / 2 ^ 339 / (1 / 2 ^ 210) = 1 / 2 ^ 129 by
      rw [show 339 = 129 + 210 from rfl, pow_add]; field_simp] at h
  exact h

open Classical in
/-- **ML-DSA-65, 2^80 attempts.** `τ = 49`, `η = 4`. -/
theorem mldsa65 {s₁ : Fin 5 → Fin 256 → ℤ} {s₂ : Fin 6 → Fin 256 → ℤ} (h1 : ∀ j t, |s₁ j t| ≤ 4)
    (h2 : ∀ i t, |s₂ i t| ≤ 4) :
    ((univ.filter fun A : Matrix (Fin 6) (Fin 5) Rq =>
        ¬Safe 49 (2 ^ 19) 261888 196 A s₁ s₂ (2 ^ 80) (1 / 2 ^ 186)).card : ℚ)
      / Fintype.card (Matrix (Fin 6) (Fin 5) Rq) ≤ 1 / 2 ^ 185 := by
  have h := unsafe_frac (τ := 49) (η := 4) (mb := 16) params_mldsa65 (by norm_num) h1 h2
    (lam := 1 / 2 ^ 267) (by positivity) (fun u v hu hv => leak_mldsa65 hu hv) (2 ^ 80) (half_bound (by norm_num))
  rw [show 2 * ((2 ^ 80 : ℕ) : ℚ) * (1 / 2 ^ 267) = 1 / 2 ^ 186 by
      rw [show 267 = 186 + 81 from rfl, pow_add]; push_cast; field_simp; norm_num,
    show (1 : ℚ) / 2 ^ 452 / (1 / 2 ^ 267) = 1 / 2 ^ 185 by
      rw [show 452 = 185 + 267 from rfl, pow_add]; field_simp] at h
  exact h

open Classical in
/-- **ML-DSA-87, 2^80 attempts.** `τ = 60`, `η = 2`. -/
theorem mldsa87 {s₁ : Fin 7 → Fin 256 → ℤ} {s₂ : Fin 8 → Fin 256 → ℤ} (h1 : ∀ j t, |s₁ j t| ≤ 2)
    (h2 : ∀ i t, |s₂ i t| ≤ 2) :
    ((univ.filter fun A : Matrix (Fin 8) (Fin 7) Rq =>
        ¬Safe 60 (2 ^ 19) 261888 120 A s₁ s₂ (2 ^ 80) (1 / 2 ^ 261)).card : ℚ)
      / Fintype.card (Matrix (Fin 8) (Fin 7) Rq) ≤ 1 / 2 ^ 262 := by
  have h := unsafe_frac (τ := 60) (η := 2) (mb := 16) params_mldsa87 (by norm_num) h1 h2
    (lam := 1 / 2 ^ 342) (by positivity) (fun u v hu hv => leak_mldsa87 hu hv) (2 ^ 80) (half_bound (by norm_num))
  rw [show 2 * ((2 ^ 80 : ℕ) : ℚ) * (1 / 2 ^ 342) = 1 / 2 ^ 261 by
      rw [show 342 = 261 + 81 from rfl, pow_add]; push_cast; field_simp; norm_num,
    show (1 : ℚ) / 2 ^ 604 / (1 / 2 ^ 342) = 1 / 2 ^ 262 by
      rw [show 604 = 262 + 342 from rfl, pow_add]; field_simp] at h
  exact h

end RejNear
end
