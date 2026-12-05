import States

/-! # One attempt, and its simulator

`obs` is what an attempt reveals: the state of every polynomial of `z` and of `r₀` if one of them fails, and `z` if
none does. `sim` computes probabilities of that from public values only. `sim_dist` says that they are at most `leak`
away from those of the attempt, and `avg_leak_le` bounds `leak` on average over `A`. -/

open Finset Matrix RejOrder

noncomputable section

set_option linter.unusedSectionVars false

namespace RejNear

variable {q : ℕ} [NeZero q] {n K L l m : ℕ} {γ₁ γ₂ β mb : ℕ}

/-! ## The model: one attempt, with the challenge fixed -/

variable (γ₁ β) in
/-- The class of a coefficient of `z = y + u`, from that of `y`. -/
def zcl (u : Fin l → ℤ) (r : Fin l) (t : ℤ) : Cls :=
  if (γ₁ : ℤ) - β ≤ |t + u r| then .fail else if (γ₁ : ℤ) - 2 * β ≤ |t| then .pass else .far

variable (q γ₂ β) in
/-- The class of a coefficient of `r₀ = LowBits (w - v)`, from that of `w`. -/
def rcl (v : Fin m → ℤ) (r : Fin m) (x : ZMod q) : Cls :=
  if (γ₂ : ℤ) - β ≤ |lowBits q γ₂ x - v r| then .fail
  else if (γ₂ : ℤ) - 2 * β ≤ |lowBits q γ₂ x| then .pass else .far

/-- What one attempt reveals: the state of every polynomial if it is rejected by the checks of
`z` and `r₀`, and `z` if it is not. -/
inductive Obs (L K l : ℕ)
  | rej (z : Fin L → St) (r : Fin K → St)
  | pass (z : Fin l → ℤ)
  deriving DecidableEq

/-- The states of the polynomials of `z`. -/
def zst (γ₁ β : ℕ) (u y : Fin (L * n) → ℤ) : Fin L → St := sts fun r => zcl γ₁ β u r (y r)

/-- The states of the polynomials of `r₀`. -/
def rst (γ₂ β : ℕ) (v : Fin (K * n) → ℤ) (w : Fin (K * n) → ZMod q) : Fin K → St :=
  sts fun r => rcl q γ₂ β v r (w r)

/-- What the attempt with nonce `y` reveals, where `u = c s₁` and `v = c s₂`. -/
def obs (γ₁ γ₂ β : ℕ) (M : Matrix (Fin (K * n)) (Fin (L * n)) (ZMod q)) (u : Fin (L * n) → ℤ)
    (v : Fin (K * n) → ℤ) (y : Fin (L * n) → ℤ) : Obs L K (L * n) :=
  if (∀ j, zst γ₁ β u y j = .ok) ∧ ∀ i, rst γ₂ β v (wOf q M y) i = .ok then .pass (y + u)
  else .rej (zst γ₁ β u y) (rst γ₂ β v (wOf q M y))

variable (q γ₁ γ₂ β n) in
/-- How likely a rejection is to reveal `a` and `b`, if `w` were uniform and independent of `y`,
and the secrets 0. -/
def simRej (a : Fin L → St) (b : Fin K → St) : ℚ :=
  if (∀ j, a j = .ok) ∧ ∀ i, b i = .ok then 0
  else prob (box γ₁ (L * n)) (fun y => zst γ₁ β 0 y = a)
    * prob (univ : Finset (Fin (K * n) → ZMod q)) fun w => rst γ₂ β 0 w = b

/-- The probabilities of what an attempt reveals as anyone could compute them, from the matrix and
the public `t = M u + v`: no secret is in them. -/
def sim (γ₁ γ₂ β : ℕ) (M : Matrix (Fin (K * n)) (Fin (L * n)) (ZMod q))
    (t : Fin (K * n) → ZMod q) : Obs L K (L * n) → ℚ
  | .rej a b => simRej q n γ₁ γ₂ β a b
  | .pass z => if (∀ k, |z k| < (γ₁ : ℤ) - β) ∧
      (∀ i, |lowBits q γ₂ (wOf q M z i - t i)| < (γ₂ : ℤ) - β) then 1 / ((2 * γ₁ : ℚ) ^ (L * n)) else 0

/-- What the rejections leak: how far their probabilities are from those of `simRej`. -/
def leak (γ₁ γ₂ β : ℕ) (M : Matrix (Fin (K * n)) (Fin (L * n)) (ZMod q)) (u : Fin (L * n) → ℤ)
    (v : Fin (K * n) → ℤ) : ℚ :=
  ∑ p : (Fin L → St) × (Fin K → St),
    |prob (box γ₁ (L * n)) (fun y => obs γ₁ γ₂ β M u v y = .rej p.1 p.2)
      - simRej q n γ₁ γ₂ β p.1 p.2|

/-- The public value of a secret. -/
def pub (M : Matrix (Fin (K * n)) (Fin (L * n)) (ZMod q)) (u : Fin (L * n) → ℤ)
    (v : Fin (K * n) → ℤ) : Fin (K * n) → ZMod q := fun i => wOf q M u i + (v i : ZMod q)

/-! ## The classes are as in the contract -/

lemma zcl_fail {u : Fin l → ℤ} {r : Fin l} {t : ℤ} :
    zcl γ₁ β u r t = .fail ↔ (γ₁ : ℤ) - β ≤ |t + u r| := by
  unfold zcl; split_ifs <;> simp_all

lemma rcl_fail {v : Fin m → ℤ} {r : Fin m} {x : ZMod q} :
    rcl q γ₂ β v r x = .fail ↔ (γ₂ : ℤ) - β ≤ |lowBits q γ₂ x - v r| := by
  unfold rcl; split_ifs <;> simp_all

/-- A coefficient that is not near its bound cannot fail. -/
lemma zcl_far {u : Fin l → ℤ} {r : Fin l} (hu : |u r| ≤ β) {t : ℤ} :
    zcl γ₁ β u r t = .far ↔ |t| < (γ₁ : ℤ) - 2 * β := by
  unfold zcl
  have := abs_add_le t (u r)
  split_ifs <;> simp <;> omega

lemma rcl_far {v : Fin m → ℤ} {r : Fin m} (hv : |v r| ≤ β) {x : ZMod q} :
    rcl q γ₂ β v r x = .far ↔ |lowBits q γ₂ x| < (γ₂ : ℤ) - 2 * β := by
  unfold rcl
  have := abs_sub (lowBits q γ₂ x) (v r)
  split_ifs <;> simp <;> omega

/-! ## The classes of a coefficient do not depend on the secrets -/

lemma card_fail_of_pass {α : Type*} (S : Finset α) (P : α → Prop) [DecidablePred P] {N : ℕ}
    (h : (S.filter fun x => ¬P x).card = N) : (S.filter P).card = S.card - N := by
  have := Finset.card_filter_add_card_filter_not (s := S) P
  omega

lemma zcl_card (hp : Params q γ₁ γ₂ β mb) {u : Fin l → ℤ} (hu : Bounded β u) (r : Fin l) (k : Cls) :
    ((Ioc (-(γ₁ : ℤ)) γ₁).filter fun t => zcl γ₁ β u r t = k).card
      = ((Ioc (-(γ₁ : ℤ)) γ₁).filter fun t => zcl γ₁ β (0 : Fin l → ℤ) r t = k).card := by
  have h0 : Bounded β (0 : Fin l → ℤ) := fun k => by simp
  refine cls_card _ _ _ ?_ ?_ k
  · simp only [zcl_fail]
    rw [card_fail_of_pass _ _ (by simp only [not_le]; exact z_pass_count hp _ (hu r)),
      card_fail_of_pass _ _ (by simp only [not_le]; exact z_pass_count hp _ (h0 r))]
  · simp only [zcl_far (hu r), zcl_far (h0 r)]

lemma rcl_card (hp : Params q γ₁ γ₂ β mb) {v : Fin m → ℤ} (hv : Bounded β v) (r : Fin m) (k : Cls) :
    ((univ : Finset (ZMod q)).filter fun x => rcl q γ₂ β v r x = k).card
      = ((univ : Finset (ZMod q)).filter fun x => rcl q γ₂ β (0 : Fin m → ℤ) r x = k).card := by
  have h0 : Bounded β (0 : Fin m → ℤ) := fun k => by simp
  refine cls_card _ _ _ ?_ ?_ k
  · simp only [rcl_fail]
    rw [card_fail_of_pass _ _ (by simp only [not_le]; exact r_pass_count hp _ (hv r)),
      card_fail_of_pass _ _ (by simp only [not_le]; exact r_pass_count hp _ (h0 r))]
  · simp only [rcl_far (hv r), rcl_far (h0 r)]

lemma prob_zst (hp : Params q γ₁ γ₂ β mb) {u : Fin (L * n) → ℤ} (hu : Bounded β u)
    (a : Fin L → St) : prob (box γ₁ (L * n)) (fun y => zst γ₁ β u y = a)
      = prob (box γ₁ (L * n)) fun y => zst γ₁ β 0 y = a :=
  prob_cls _ _ _ (fun r k => zcl_card hp hu r k) fun κ => sts κ = a

lemma prob_rst (hp : Params q γ₁ γ₂ β mb) {v : Fin (K * n) → ℤ} (hv : Bounded β v)
    (b : Fin K → St) :
    prob (univ : Finset (Fin (K * n) → ZMod q)) (fun w => rst γ₂ β v w = b)
      = prob univ fun w : Fin (K * n) → ZMod q => rst γ₂ β 0 w = b := by
  have := prob_cls (fun _ : Fin (K * n) => (univ : Finset (ZMod q))) _ _
    (fun r k => rcl_card hp hv r k) fun κ => sts κ = b
  rwa [Fintype.piFinset_univ] at this

/-! ## The simulator is off by the leak -/

lemma zst_ok {u y : Fin (L * n) → ℤ} : (∀ j, zst γ₁ β u y j = .ok) ↔ RejOrder.J γ₁ β u y = none := by
  unfold zst RejOrder.J
  rw [sts_eq_ok, firstIdx_eq_none]
  simp only [ne_eq, zcl_fail]; rfl

lemma rst_ok {M : Matrix (Fin (K * n)) (Fin (L * n)) (ZMod q)} {v : Fin (K * n) → ℤ}
    {y : Fin (L * n) → ℤ} : (∀ i, rst γ₂ β v (wOf q M y) i = .ok) ↔ I q γ₂ β M v y = none := by
  unfold rst I
  rw [sts_eq_ok, firstIdx_eq_none]
  simp only [ne_eq, rcl_fail]; rfl

/-- What passes both checks is exactly as the simulator says: `z` is uniform, and which `z` are
possible depends only on public values. -/
lemma obs_pass (hp : Params q γ₁ γ₂ β mb) (M : Matrix (Fin (K * n)) (Fin (L * n)) (ZMod q))
    {u : Fin (L * n) → ℤ} {v : Fin (K * n) → ℤ} (hu : Bounded β u) (hv : Bounded β v)
    (z : Fin (L * n) → ℤ) :
    prob (box γ₁ (L * n)) (fun y => obs γ₁ γ₂ β M u v y = .pass z)
      = sim γ₁ γ₂ β M (pub M u v) (.pass z) := by
  refine Eq.trans (prob_congr _ fun y _ => ?_) (view_pass hp M hu hv z)
  rw [view_eq_pass, ← zst_ok, ← rst_ok]
  unfold obs
  split_ifs with h
  · simp [h.1, h.2]
  · simp only [false_iff]; exact fun h' => h ⟨h'.2.1, h'.1⟩

/-- **The simulator.** The total distance between the probabilities of what an attempt reveals and
those that `sim` computes from public values is at most the leak. -/
theorem sim_dist (hp : Params q γ₁ γ₂ β mb) (M : Matrix (Fin (K * n)) (Fin (L * n)) (ZMod q))
    {u : Fin (L * n) → ℤ} {v : Fin (K * n) → ℤ} (hu : Bounded β u) (hv : Bounded β v)
    (X : Finset (Obs L K (L * n))) :
    ∑ o ∈ X, |prob (box γ₁ (L * n)) (fun y => obs γ₁ γ₂ β M u v y = o)
        - sim γ₁ γ₂ β M (pub M u v) o| ≤ leak γ₁ γ₂ β M u v := by
  set F : Obs L K (L * n) → ℚ := fun o => |prob (box γ₁ (L * n)) (fun y => obs γ₁ γ₂ β M u v y = o)
        - sim γ₁ γ₂ β M (pub M u v) o|
  set R : Finset (Obs L K (L * n)) :=
    univ.image fun p : (Fin L → St) × (Fin K → St) => .rej p.1 p.2
  have h1 : ∑ o ∈ X, F o ≤ ∑ o ∈ R, F o := by
    rw [← Finset.sum_filter_add_sum_filter_not X (· ∈ R), Finset.sum_eq_zero (s := X.filter (· ∉ R)), add_zero]
    · exact Finset.sum_le_sum_of_subset_of_nonneg (fun o ho => (mem_filter.mp ho).2)
        fun o _ _ => abs_nonneg _
    · intro o ho
      cases o with
      | rej a b => exact absurd (mem_image_of_mem _ (mem_univ (a, b))) (mem_filter.mp ho).2
      | pass z => simp only [F, obs_pass hp M hu hv z, sub_self, abs_zero]
  refine h1.trans (le_of_eq ?_)
  rw [Finset.sum_image]
  · rfl
  · rintro ⟨a, b⟩ _ ⟨a', b'⟩ _ h; simp_all

/-- **Two secrets.** Two secrets with the same public value are at most as far apart as their
leaks together. -/
theorem two_secrets (hp : Params q γ₁ γ₂ β mb) (M : Matrix (Fin (K * n)) (Fin (L * n)) (ZMod q))
    {u u' : Fin (L * n) → ℤ} {v v' : Fin (K * n) → ℤ} (hu : Bounded β u) (hv : Bounded β v)
    (hu' : Bounded β u') (hv' : Bounded β v') (hpub : pub M u v = pub M u' v')
    (X : Finset (Obs L K (L * n))) :
    ∑ o ∈ X, |prob (box γ₁ (L * n)) (fun y => obs γ₁ γ₂ β M u v y = o)
        - prob (box γ₁ (L * n)) (fun y => obs γ₁ γ₂ β M u' v' y = o)|
      ≤ leak γ₁ γ₂ β M u v + leak γ₁ γ₂ β M u' v' := by
  refine le_trans ?_ (add_le_add (sim_dist hp M hu hv X) (sim_dist hp M hu' hv' X))
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun o _ => ?_
  rw [hpub, abs_sub_comm (prob _ fun y => obs γ₁ γ₂ β M u' v' y = o)]
  exact abs_sub_le _ _ _

/-! ## The leak on average over the matrix -/

section Avg

variable [Fact q.Prime] {mulmat : (Fin n → ZMod q) → Matrix (Fin n) (Fin n) (ZMod q)}

/-- The leak is a sum of deviations. -/
theorem leak_le_dev (hp : Params q γ₁ γ₂ β mb) {u : Fin (L * n) → ℤ} {v : Fin (K * n) → ℤ}
    (hu : Bounded β u) (hv : Bounded β v) (a : Fin K → Fin L → Fin n → ZMod q) :
    leak γ₁ γ₂ β (modMat mulmat a) u v ≤ ∑ p : (Fin L → St) × (Fin K → St),
      Dev mulmat γ₁ ((box γ₁ (L * n)).filter fun y => zst γ₁ β u y = p.1)
        (fun w => if rst γ₂ β v w = p.2 then 1 else 0) a := by
  refine Finset.sum_le_sum fun p _ => ?_
  obtain ⟨s, t⟩ := p
  simp only
  by_cases hok : (∀ j, s j = .ok) ∧ ∀ i, t i = .ok
  · have : prob (box γ₁ (L * n)) (fun y => obs γ₁ γ₂ β (modMat mulmat a) u v y = .rej s t) = 0 := by
      unfold prob
      rw [Finset.filter_eq_empty_iff.mpr, card_empty, Nat.cast_zero, zero_div]
      intro y _ h
      unfold obs at h
      split_ifs at h with hc
      simp only [Obs.rej.injEq] at h
      exact hc (by rw [h.1, h.2]; exact hok)
    rw [this, simRej, ite_eq_left hok, sub_zero, abs_zero]
    exact abs_nonneg _
  · refine le_of_eq ?_
    have e1 : prob (box γ₁ (L * n)) (fun y => obs γ₁ γ₂ β (modMat mulmat a) u v y = .rej s t)
        = (∑ y ∈ (box γ₁ (L * n)).filter (fun y => zst γ₁ β u y = s),
            if rst γ₂ β v (modMat mulmat a *ᵥ zc y) = t then (1 : ℚ) else 0)
          / (box γ₁ (L * n)).card := by
      unfold prob
      rw [Finset.sum_boole, Finset.filter_filter]
      congr 3
      refine Finset.filter_congr fun y _ => ?_
      change _ ↔ _ ∧ rst γ₂ β v (wOf q (modMat mulmat a) y) = t
      unfold obs
      split_ifs with hc
      · simp only [false_iff]
        rintro ⟨rfl, rfl⟩; exact hok hc
      · simp
    have e2 : avg (fun w : Fin (K * n) → ZMod q => if rst γ₂ β v w = t then (1 : ℚ) else 0)
        = prob univ fun w : Fin (K * n) → ZMod q => rst γ₂ β 0 w = t := by
      rw [← prob_rst hp hv]
      unfold avg prob
      rw [Finset.sum_boole, card_univ]
    rw [simRej, ite_eq_right hok, e1, ← prob_zst hp hu, Dev, e2, Finset.sum_sub_distrib, sub_div,
      Finset.sum_const, nsmul_eq_mul]
    congr 2
    unfold prob; ring

lemma interior_card (hp : Params q γ₁ γ₂ (2 * β) mb) :
    ((univ : Finset (ZMod q)).filter fun x => |lowBits q γ₂ x| < (γ₂ : ℤ) - 2 * β).card
      = mb * (2 * (γ₂ - 2 * β) - 1) := by
  have := r_pass_count hp 0 (by simp)
  simpa using this

/-- **The leak on average over the matrix**, from the inequality that the kernel checks. -/
theorem avg_leak_le {ζ : Fin n → ZMod q} (h : IsNTTMul ζ mulmat)
    {cz : ZMod q} (hwz : ∀ k, ζ k ^ n = cz) (hn : 0 < n)
    (hp : Params q γ₁ γ₂ β mb) (hp2 : Params q γ₁ γ₂ (2 * β) mb) {u : Fin (L * n) → ℤ}
    {v : Fin (K * n) → ℤ} (hu : Bounded β u) (hv : Bounded β v) (hγ : 2 * γ₁ ≤ q) (e dm j Dc : ℕ)
    (hDc : mb * (2 * (γ₂ - 2 * β) - 1) = Dc)
    (hnum : 2 ^ (2 * j) * numR e q n K (q - Dc) Dc (q + 1) ((2 * γ₁) ^ L) dm
      ≤ ((2 * γ₁) ^ L) ^ (dm + 1) * Dc ^ (2 * (K * n))) :
    avg (fun a : Fin K → Fin L → Fin n → ZMod q => leak γ₁ γ₂ β (modMat mulmat a) u v)
      ≤ (3 ^ L * (3 * (2 * n + 2)) ^ K : ℕ) / 2 ^ j := by
  have hγ1 : 0 < γ₁ := lt_of_le_of_lt (Nat.zero_le _) hp.β_lt_γ₁
  have hDcq : Dc ≤ q := hDc ▸ pass_le_q hp2
  have hDc0 : 0 < Dc := hDc ▸ Nat.mul_pos hp.mb_pos (by have := hp2.β_lt_γ₂; omega)
  have hDcQ : (0 : ℚ) < Dc := by exact_mod_cast hDc0
  set I : Finset (ZMod q) := univ.filter fun x => |lowBits q γ₂ x| < (γ₂ : ℤ) - 2 * β
  have hI : I.card = Dc := by rw [← hDc]; exact interior_card hp2
  set bt : ℚ := ((q - Dc : ℕ) : ℚ) / Dc
  -- every product set deviates little
  have hset : ∀ (B' : Finset (Fin (L * n) → ℤ)), B' ⊆ box γ₁ (L * n) →
      ∀ g : Fin (K * n) → Finset (ZMod q), (∀ r, I ⊆ g r) →
      avg (fun a : Fin K → Fin L → Fin n → ZMod q => Dev mulmat γ₁ B' (ind g) a) ≤ 1 / 2 ^ j := by
    intro B' hB' g hg
    have hc : ∀ r, (Dc : ℚ) ≤ (g r).card := fun r => by exact_mod_cast hI ▸ card_le_card (hg r)
    refine avg_le_of_sq (by positivity) (le_trans (dev_sq_le h hγ1 hγ B' hB' g bt (by positivity)
      (fun r => ?_) (fun r => ?_) dm (fun d => (ENr e q n K (q - Dc) Dc d : ℚ) / (Dc : ℚ) ^ (K * n))
      fun S _ _ => ?_) ?_)
    · rw [← card_pos]; exact_mod_cast hDcQ.trans_le (hc r)
    · calc (q : ℚ) - (g r).card ≤ q - Dc := by linarith [hc r]
        _ = bt * Dc := by simp only [bt]; rw [Nat.cast_sub hDcq]; field_simp
        _ ≤ bt * (g r).card := mul_le_mul_of_nonneg_left (hc r) (by positivity)
    · exact (wsum_le h.inj h.ne0 hwz S (by positivity)).trans
        (wcount_le_rows hn e q (q - Dc) Dc S.card (Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)) hDc0)
    · have := numR_bound e q n K Dc ((2 * γ₁) ^ L) dm j (q - Dc) hDc0 (by positivity) hnum
      push_cast at this ⊢
      exact this
  refine (avg_mono fun a => leak_le_dev hp hu hv a).trans ?_
  rw [avg_finset_sum]
  refine (Finset.sum_le_sum fun p _ => avg_dev_le_of_sg (hset _ (filter_subset _ _))
    (sts_sg (I := I) (fun r => rcl q γ₂ β v r) (fun r x => ?_) p.2)).trans (le_of_eq ?_)
  · rw [rcl_far (hv r)]; simp [I]
  · rw [Finset.sum_const, card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin, show Fintype.card St = 3 from rfl, nsmul_eq_mul]
    push_cast; rw [mul_pow]; ring

end Avg

end RejNear
end
