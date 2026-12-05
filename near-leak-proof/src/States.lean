import Deviation

/-! # The states of the polynomials of `z` and `r₀`

A polynomial passes its check (`ok`), fails it at its first near coefficient (`caught`) or fails it only elsewhere
(`missed`). The indicator of a state is a signed sum (`Sg`) of indicators of product sets, each of whose factors
contains the coefficients that are not near: so these sums are closed under products, and `Deviation` bounds them. -/

open Finset Matrix RejOrder

noncomputable section

set_option linter.unusedSectionVars false

namespace RejNear

variable {q : ℕ} [NeZero q] [Fact q.Prime] {n K L m : ℕ}

/-! ## Signed combinations of product sets -/

/-- `Sg I W f`: `f` is a signed sum of at most `W` indicators of product sets, each of whose
factors contains `I`. -/
inductive Sg (I : Finset (ZMod q)) : ℕ → ((Fin m → ZMod q) → ℚ) → Prop
  | zero (W : ℕ) : Sg I W fun _ => 0
  | ind (g : Fin m → Finset (ZMod q)) (h : ∀ r, I ⊆ g r) : Sg I 1 (ind g)
  | add {a b : ℕ} {f g : (Fin m → ZMod q) → ℚ} :
      Sg I a f → Sg I b g → Sg I (a + b) fun w => f w + g w
  | neg {a : ℕ} {f : (Fin m → ZMod q) → ℚ} : Sg I a f → Sg I a fun w => -f w

namespace Sg

variable {I : Finset (ZMod q)}

lemma congr {W : ℕ} {f g : (Fin m → ZMod q) → ℚ} (h : Sg I W f) (e : ∀ w, g w = f w) : Sg I W g :=
  (funext e : g = f) ▸ h

lemma mono {a b : ℕ} {f : (Fin m → ZMod q) → ℚ} (h : Sg I a f) (hab : a ≤ b) : Sg I b f := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hab
  exact (h.add (.zero c)).congr fun w => (add_zero _).symm

lemma sub {a b : ℕ} {f g : (Fin m → ZMod q) → ℚ} (hf : Sg I a f) (hg : Sg I b g) :
    Sg I (a + b) fun w => f w - g w :=
  (hf.add hg.neg).congr fun _ => sub_eq_add_neg _ _

lemma one : Sg (m := m) I 1 fun _ => 1 :=
  (Sg.ind (fun _ => univ) fun _ => subset_univ _).congr fun w => by simp [RejNear.ind]

lemma sum {ι : Type*} (s : Finset ι) {W : ι → ℕ} {f : ι → (Fin m → ZMod q) → ℚ}
    (h : ∀ i ∈ s, Sg I (W i) (f i)) : Sg I (∑ i ∈ s, W i) fun w => ∑ i ∈ s, f i w := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Sg.zero 0
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact ((h i (mem_insert_self i s)).add (ih fun j hj => h j (mem_insert_of_mem hj))).congr
      fun w => Finset.sum_insert hi

lemma mul {a b : ℕ} {f g : (Fin m → ZMod q) → ℚ} (hf : Sg I a f) (hg : Sg I b g) :
    Sg I (a * b) fun w => f w * g w := by
  induction hf with
  | zero W => exact (Sg.zero _).congr fun w => zero_mul _
  | neg _ ih => exact ih.neg.congr fun w => neg_mul _ _
  | add _ _ ih1 ih2 =>
    rw [add_mul]
    exact (ih1.add ih2).congr fun w => add_mul _ _ _
  | ind g1 h1 =>
    rw [one_mul]
    induction hg with
    | zero W => exact (Sg.zero _).congr fun w => mul_zero _
    | neg _ ih => exact ih.neg.congr fun w => mul_neg _ _
    | add _ _ ih1 ih2 => exact (ih1.add ih2).congr fun w => mul_add _ _ _
    | ind g2 h2 =>
      refine (Sg.ind (fun r => g1 r ∩ g2 r) fun r => subset_inter (h1 r) (h2 r)).congr fun w => ?_
      unfold RejNear.ind
      simp only [Fintype.mem_piFinset, mem_inter, forall_and]
      split_ifs <;> simp_all

lemma prod {ι : Type*} (s : Finset ι) {W : ι → ℕ} {f : ι → (Fin m → ZMod q) → ℚ}
    (h : ∀ i ∈ s, Sg I (W i) (f i)) : Sg I (∏ i ∈ s, W i) fun w => ∏ i ∈ s, f i w := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Sg.one
  | insert i s hi ih =>
    rw [Finset.prod_insert hi]
    exact ((h i (mem_insert_self i s)).mul (ih fun j hj => h j (mem_insert_of_mem hj))).congr
      fun w => Finset.prod_insert hi

end Sg

section Dev

variable {mulmat : (Fin n → ZMod q) → Matrix (Fin n) (Fin n) (ZMod q)} {γ₁ : ℕ}
  {B' : Finset (Fin (L * n) → ℤ)}

/-- A bound on the mean deviation of product sets is one on that of their signed sums. -/
lemma avg_dev_le_of_sg {I : Finset (ZMod q)} {η : ℚ}
    (hη : ∀ g : Fin (K * n) → Finset (ZMod q), (∀ r, I ⊆ g r) →
      avg (fun a : Fin K → Fin L → Fin n → ZMod q => Dev mulmat γ₁ B' (ind g) a) ≤ η)
    {W : ℕ} {f : (Fin (K * n) → ZMod q) → ℚ} (hf : Sg I W f) :
    avg (fun a : Fin K → Fin L → Fin n → ZMod q => Dev mulmat γ₁ B' f a) ≤ W * η := by
  have hη0 : 0 ≤ η := (avg_nonneg fun a => abs_nonneg _).trans (hη (fun _ => univ) fun _ => subset_univ _)
  induction hf with
  | zero W =>
    refine le_trans (le_of_eq ?_) (by positivity : (0 : ℚ) ≤ W * η)
    unfold Dev avg; simp
  | ind g h => simpa using hη g h
  | neg _ ih =>
    refine le_trans (le_of_eq ?_) ih
    congr 1; funext a
    have e : ∀ f : (Fin (K * n) → ZMod q) → ℚ, avg (fun w => -f w) = -avg f := fun f => by
      unfold avg; rw [Finset.sum_neg_distrib, neg_div]
    unfold Dev
    rw [← abs_neg, ← neg_div, ← Finset.sum_neg_distrib]
    congr 2
    exact Finset.sum_congr rfl fun y _ => by rw [e]; ring
  | add _ _ ih1 ih2 =>
    push_cast
    rw [add_mul]
    refine le_trans ?_ (add_le_add ih1 ih2)
    rw [← avg_add]
    refine avg_mono fun a => ?_
    unfold Dev
    refine le_trans (le_of_eq ?_) (abs_add_le _ _)
    rw [← add_div, ← Finset.sum_add_distrib, avg_add]
    congr 2
    exact Finset.sum_congr rfl fun y _ => by ring

end Dev

/-! ## Coefficients and polynomials -/

/-- What a coefficient of `z` or `r₀` is: not near its bound (so it cannot fail), near it and
passing, or failing. -/
inductive Cls | far | pass | fail
  deriving DecidableEq

instance : Fintype Cls := ⟨{.far, .pass, .fail}, fun x => by cases x <;> simp⟩

/-- What a polynomial of `z` or `r₀` is: passing its check, failing it at its first near
coefficient, or failing it only elsewhere. -/
inductive St | ok | caught | missed
  deriving DecidableEq

instance : Fintype St := ⟨{.ok, .caught, .missed}, fun x => by cases x <;> simp⟩

/-- The state of a polynomial, from the classes of its coefficients. -/
def pst (c : Fin n → Cls) : St :=
  if ∃ s, c s = .fail ∧ ∀ t < s, c t = .far then .caught
  else if ∃ s, c s = .fail then .missed else .ok

/-- The states of the polynomials of a vector. -/
def sts (c : Fin (K * n) → Cls) : Fin K → St := fun i => pst fun s => c (finProdFinEquiv (i, s))

lemma pst_eq_ok (c : Fin n → Cls) : pst c = .ok ↔ ∀ s, c s ≠ .fail := by
  unfold pst
  split_ifs with h1 h2
  · obtain ⟨s, hs, _⟩ := h1; simp only [false_iff, not_forall, not_not]; exact ⟨s, hs⟩
  · simp only [false_iff, not_forall, not_not]; exact h2
  · simp only [true_iff]; exact fun s hs => h2 ⟨s, hs⟩

lemma sts_eq_ok (c : Fin (K * n) → Cls) : (∀ i, sts c i = .ok) ↔ ∀ r, c r ≠ .fail := by
  simp only [sts, pst_eq_ok]
  exact ⟨fun h r => by
    have := h (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm r).2
    rwa [Prod.mk.eta, Equiv.apply_symm_apply] at this,
    fun h i s => h _⟩

/-- The indicator of a state of one polynomial of `w`, as a signed sum of product sets. -/
lemma row_sg {I : Finset (ZMod q)} (cl : Fin (K * n) → ZMod q → Cls)
    (hI : ∀ r x, x ∈ I ↔ cl r x = .far) (i : Fin K) (b : St) :
    Sg I (2 * n + 2) fun w : Fin (K * n) → ZMod q =>
      if sts (fun r => cl r (w r)) i = b then 1 else 0 := by
  -- the coefficients of the polynomial before `s` are far
  set gA : Fin n → Fin (K * n) → Finset (ZMod q) := fun s r =>
    if (finProdFinEquiv.symm r).1 = i ∧ (finProdFinEquiv.symm r).2 < s then I else univ with hgA
  -- and the one at `s` passes
  set gB : Fin n → Fin (K * n) → Finset (ZMod q) := fun s r =>
    if r = finProdFinEquiv (i, s) then univ.filter (fun x => cl r x ≠ .fail) else gA s r with hgB
  have hIp : ∀ r, I ⊆ univ.filter fun x => cl r x ≠ .fail := fun r x hx => by
    simp [(hI r x).mp hx]
  have hgAI : ∀ s r, I ⊆ gA s r := fun s r => by
    simp only [gA]; split_ifs <;> simp
  have hgBI : ∀ s r, I ⊆ gB s r := fun s r => by
    simp only [gB]; split_ifs
    · exact hIp r
    · exact hgAI s r
  have mA : ∀ s (w : Fin (K * n) → ZMod q), w ∈ Fintype.piFinset (gA s)
      ↔ ∀ t < s, cl (finProdFinEquiv (i, t)) (w (finProdFinEquiv (i, t))) = .far := by
    intro s w
    rw [Fintype.mem_piFinset]
    constructor
    · intro h t ht
      have := h (finProdFinEquiv (i, t))
      simp only [gA, Equiv.symm_apply_apply, ht, and_self, ite_true] at this
      exact (hI _ _).mp this
    · intro h r
      simp only [gA]
      split_ifs with hr
      · have := h _ hr.2
        rw [← hr.1, Prod.mk.eta, Equiv.apply_symm_apply] at this
        exact (hI _ _).mpr this
      · exact mem_univ _
  have mB : ∀ s (w : Fin (K * n) → ZMod q), w ∈ Fintype.piFinset (gB s)
      ↔ w ∈ Fintype.piFinset (gA s)
        ∧ cl (finProdFinEquiv (i, s)) (w (finProdFinEquiv (i, s))) ≠ .fail := by
    intro s w
    simp only [Fintype.mem_piFinset]
    constructor
    · intro h
      refine ⟨fun r => ?_, by simpa [gB] using h (finProdFinEquiv (i, s))⟩
      have := h r
      simp only [gB] at this
      split_ifs at this with hr
      · subst hr
        simp only [gA, Equiv.symm_apply_apply, lt_irrefl, and_false, ite_false, mem_univ]
      · exact this
    · rintro ⟨h1, h2⟩ r
      simp only [gB]
      split_ifs with hr
      · subst hr; simpa using h2
      · exact h1 r
  have hcaught : Sg I (2 * n) fun w : Fin (K * n) → ZMod q =>
      if sts (fun r => cl r (w r)) i = .caught then 1 else 0 := by
    have h := Sg.sum (I := I) (univ : Finset (Fin n)) (W := fun _ => 1 + 1)
      (f := fun s w => ind (gA s) w - ind (gB s) w)
      fun s _ => (Sg.ind _ (hgAI s)).sub (Sg.ind _ (hgBI s))
    rw [Finset.sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h
    refine (h.mono (by omega : n * (1 + 1) ≤ 2 * n)).congr fun w => ?_
    set c : Fin n → Cls := fun s => cl (finProdFinEquiv (i, s)) (w (finProdFinEquiv (i, s)))
    have ht : ∀ s, ind (gA s) w - ind (gB s) w
        = if c s = .fail ∧ ∀ t < s, c t = .far then 1 else 0 := by
      intro s
      unfold ind
      simp only [mB, mA]
      by_cases h1 : ∀ t < s, c t = .far <;> by_cases h2 : c s = .fail <;> simp [h1, h2, c]
    simp only [ht]
    by_cases hc : ∃ s, c s = .fail ∧ ∀ t < s, c t = .far
    · rw [ite_eq_left (by unfold sts pst; rw [ite_eq_left hc])]
      obtain ⟨s, hs, hlt⟩ := hc
      rw [Finset.sum_eq_single s, ite_eq_left ⟨hs, hlt⟩]
      · intro t _ hts
        refine ite_eq_right ?_
        rintro ⟨ht, hlt'⟩
        rcases lt_or_gt_of_ne hts with h | h
        · rw [hlt t h] at ht; cases ht
        · rw [hlt' s h] at hs; cases hs
      · simp
    · rw [ite_eq_right, Finset.sum_eq_zero]
      · exact fun s _ => ite_eq_right fun h => hc ⟨s, h⟩
      · unfold sts pst; rw [ite_eq_right hc]; split_ifs <;> simp
  have hok : Sg I 1 fun w : Fin (K * n) → ZMod q =>
      if sts (fun r => cl r (w r)) i = .ok then 1 else 0 := by
    refine (Sg.ind (fun r => if (finProdFinEquiv.symm r).1 = i then
      univ.filter (fun x => cl r x ≠ .fail) else univ) fun r => ?_).congr fun w => ?_
    · split_ifs
      · exact hIp r
      · simp
    · unfold ind
      simp only [sts, pst_eq_ok, Fintype.mem_piFinset]
      congr 1
      rw [eq_iff_iff]
      constructor
      · intro h r
        split_ifs with hr
        · have := h (finProdFinEquiv.symm r).2
          rw [← hr, Prod.mk.eta, Equiv.apply_symm_apply] at this
          simpa using this
        · simp
      · intro h s
        simpa using h (finProdFinEquiv (i, s))
  cases b with
  | caught => exact hcaught.mono (by omega)
  | ok => exact hok.mono (by omega)
  | missed =>
    refine ((Sg.one.sub hok).sub hcaught).mono (by omega) |>.congr fun w => ?_
    cases sts (fun r => cl r (w r)) i <;> simp

/-- The indicator of the states of all polynomials of `w`. -/
lemma sts_sg {I : Finset (ZMod q)} (cl : Fin (K * n) → ZMod q → Cls)
    (hI : ∀ r x, x ∈ I ↔ cl r x = .far) (b : Fin K → St) :
    Sg I ((2 * n + 2) ^ K) fun w : Fin (K * n) → ZMod q =>
      if sts (fun r => cl r (w r)) = b then 1 else 0 := by
  have h := Sg.prod (univ : Finset (Fin K)) fun i _ => row_sg cl hI i (b i)
  rw [Finset.prod_const, card_univ, Fintype.card_fin] at h
  refine h.congr fun w => ?_
  rw [Finset.prod_boole]
  simp [funext_iff]

/-! ## Counts that do not depend on the shifts -/

/-- The classes of independent coordinates have a distribution that depends only on how many
values of each coordinate are in each class. -/
lemma prob_cls {ι α : Type*} [Fintype ι] [DecidableEq ι] (S : ι → Finset α) (c c' : ι → α → Cls)
    (h : ∀ i k, ((S i).filter fun x => c i x = k).card = ((S i).filter fun x => c' i x = k).card)
    (E : (ι → Cls) → Prop) [DecidablePred E] :
    prob (Fintype.piFinset S) (fun y => E fun i => c i (y i))
      = prob (Fintype.piFinset S) fun y => E fun i => c' i (y i) := by
  refine (prob_fiber _ (fun (y : ι → α) i => c i (y i)) E univ fun _ _ => mem_univ _).trans
    (Eq.trans ?_ (prob_fiber _ (fun (y : ι → α) i => c' i (y i)) E univ fun _ _ => mem_univ _).symm)
  refine Finset.sum_congr rfl fun κ _ => ?_
  rw [prob_pi S (fun i x => c i x = κ i) _ fun y _ => funext_iff,
    prob_pi S (fun i x => c' i x = κ i) _ fun y _ => funext_iff]
  simp only [prob, h]

/-- It is enough to count the failing and the far values. -/
lemma cls_card {α : Type*} (S : Finset α) (c c' : α → Cls)
    (h1 : (S.filter fun x => c x = .fail).card = (S.filter fun x => c' x = .fail).card)
    (h2 : (S.filter fun x => c x = .far).card = (S.filter fun x => c' x = .far).card) (k : Cls) :
    (S.filter fun x => c x = k).card = (S.filter fun x => c' x = k).card := by
  have tot : ∀ c : α → Cls, S.card = (S.filter fun x => c x = .fail).card
      + (S.filter fun x => c x = .far).card + (S.filter fun x => c x = .pass).card := by
    intro c
    have := Finset.card_eq_sum_card_fiberwise (f := c) (s := S) (t := univ) fun _ _ => mem_univ _
    rw [this, show (univ : Finset Cls) = {.fail, .far, .pass} by ext x; cases x <;> simp]
    simp [add_assoc]
  have a := tot c
  have b := tot c'
  cases k <;> omega

end RejNear
end
