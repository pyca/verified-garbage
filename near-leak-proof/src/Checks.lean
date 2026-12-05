import VerifiedGarbage.Proof.MlDsa.Sparse
import Arith

/-! # The contract's checks are the model's

`z_fail`, `r_fail`, `z_near` and `r_near`: which polynomials the spec's norms and the contract's `firstNearFails` say
fail is what the states of the model say. -/

open Finset Matrix

noncomputable section

set_option maxRecDepth 100000

namespace RejNear

open VG.Spec.MlDsa (Zq Poly IPoly toRq nttInv multiplyNTT normZq normRq normR firstNearFails)
open RejOrder (Rq coeffs ofCoeffs negacyclic coeffs_mul coeffs_ofCoeffs ofCoeffs_coeffs ringMat wOf Bounded box)

variable {K L : ℕ} {γ₁ γ₂ β mb : ℕ}

/-! ## Norms -/

lemma φ_ofInt_inj {x : Zq} {m : ℤ} (h : φ x = (m : ZMod 8380417)) : x = VG.Spec.MlDsa.ofInt m :=
  φ_inj (h.trans (φ_ofInt m).symm)

lemma normZq_eq {x : Zq} {m : ℤ} (h : φ x = (m : ZMod 8380417)) (hm : |m| ≤ 4190208) :
    normZq x = m.natAbs := by
  have hx := x.isLt
  rw [abs_le] at hm
  have h1 : ((x.val : ℤ) : ZMod 8380417) = (m : ZMod 8380417) := by
    rw [Int.cast_natCast]; exact h
  have h2 := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp h1
  have hx' : x.val < 8380417 := hx
  unfold normZq VG.Spec.MlDsa.modPm
  simp only [VG.Spec.MlDsa.q]
  obtain ⟨e, he⟩ := h2
  push_cast at he
  split_ifs with hc <;> omega

lemma lowBits_eq (γ₂ : ℕ) (x : Zq) : VG.Spec.MlDsa.lowBits γ₂ x = RejOrder.lowBits 8380417 γ₂ (φ x) := by
  unfold VG.Spec.MlDsa.lowBits VG.Spec.MlDsa.decompose RejOrder.lowBits VG.Spec.MlDsa.modPm
  simp only [φ_val, VG.Spec.MlDsa.q]
  have e : 2 * γ₂ / 2 = γ₂ := by omega
  rw [e]
  push_cast
  split_ifs <;> first | rfl | omega

/-! ## The lists of the contract -/

lemma toList_map {α : Type*} {n : ℕ} {f : Vector α n} {δ : Type*} (g : α → δ) :
    f.toList.map g = List.ofFn fun t : Fin n => g (f[t.val]'t.2) := by
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp

lemma foldl_max_le (l : List ℕ) (a B : ℕ) : B ≤ l.foldl max a ↔ B ≤ a ∨ ∃ x ∈ l, B ≤ x := by
  induction l generalizing a with
  | nil => simp
  | cons x l ih => rw [List.foldl_cons, ih, le_max_iff]; simp [or_assoc]

lemma normRq_ge {N : ℕ} (f : Fin N → Poly) {B : ℕ} (hB : 0 < B) :
    normRq (List.ofFn f) ≥ B ↔ ∃ j, normRq [f j] ≥ B := by
  simp only [normRq, ge_iff_le, foldl_max_le, List.mem_flatMap, List.mem_ofFn, List.mem_singleton]
  constructor
  · rintro (h | ⟨x, ⟨g, ⟨j, rfl⟩, hx⟩, h⟩)
    · omega
    · exact ⟨j, .inr ⟨x, ⟨_, rfl, hx⟩, h⟩⟩
  · rintro ⟨j, h | ⟨x, ⟨g, rfl, hx⟩, h⟩⟩
    · omega
    · exact .inr ⟨x, ⟨_, ⟨j, rfl⟩, hx⟩, h⟩

lemma normR_ge {N : ℕ} (f : Fin N → IPoly) {B : ℕ} (hB : 0 < B) :
    normR (List.ofFn f) ≥ B ↔ ∃ j, normR [f j] ≥ B := by
  simp only [normR, ge_iff_le, foldl_max_le, List.mem_flatMap, List.mem_ofFn, List.mem_singleton]
  constructor
  · rintro (h | ⟨x, ⟨g, ⟨j, rfl⟩, hx⟩, h⟩)
    · omega
    · exact ⟨j, .inr ⟨x, ⟨_, rfl, hx⟩, h⟩⟩
  · rintro ⟨j, h | ⟨x, ⟨g, rfl, hx⟩, h⟩⟩
    · omega
    · exact .inr ⟨x, ⟨_, ⟨j, rfl⟩, hx⟩, h⟩

lemma normRq_one (f : Poly) {B : ℕ} (hB : 0 < B) :
    normRq [f] ≥ B ↔ ∃ t : Fin 256, B ≤ normZq (f[t.val]'t.2) := by
  simp only [normRq, ge_iff_le, foldl_max_le, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    toList_map, List.mem_ofFn]
  constructor
  · rintro (h | ⟨x, ⟨t, rfl⟩, h⟩)
    · omega
    · exact ⟨t, h⟩
  · rintro ⟨t, h⟩; exact .inr ⟨_, ⟨t, rfl⟩, h⟩

lemma normR_one (f : IPoly) {B : ℕ} (hB : 0 < B) :
    normR [f] ≥ B ↔ ∃ t : Fin 256, B ≤ (f[t.val]'t.2).natAbs := by
  simp only [normR, ge_iff_le, foldl_max_le, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    toList_map, List.mem_ofFn]
  constructor
  · rintro (h | ⟨x, ⟨t, rfl⟩, h⟩)
    · omega
    · exact ⟨t, h⟩
  · rintro ⟨t, h⟩; exact .inr ⟨_, ⟨t, rfl⟩, h⟩

/-- What the contract's `firstNearFails` says. -/
lemma firstNearFails_iff {n : ℕ} (near bound : ℕ) (a b : Fin n → ℕ) :
    firstNearFails near bound (List.ofFn a) (List.ofFn b) = true
      ↔ ∃ s, near ≤ a s ∧ bound ≤ b s ∧ ∀ t < s, a t < near := by
  have hz : (List.ofFn a).zip (List.ofFn b) = List.ofFn fun i => (a i, b i) := zipWith_ofFn _ _ _
  unfold firstNearFails
  rw [hz, Option.any_eq_true]
  constructor
  · rintro ⟨x, hx, hb⟩
    obtain ⟨hp, i, hi, rfl, hlt⟩ := List.find?_eq_some_iff_getElem.mp hx
    have hi' : i < n := by simpa using hi
    simp only [List.getElem_ofFn, decide_eq_true_eq] at hp hb
    refine ⟨⟨i, hi'⟩, hp, hb, fun t ht => ?_⟩
    have := hlt t.val ht
    simpa using this
  · rintro ⟨s, h1, h2, h3⟩
    refine ⟨(a s, b s), List.find?_eq_some_iff_getElem.mpr ⟨by simpa using h1, s.val, by simp, by simp, ?_⟩,
      by simpa using h2⟩
    intro j hj
    have := h3 ⟨j, hj.trans s.isLt⟩ hj
    simpa using this

lemma pst_caught {n : ℕ} (c : Fin n → Cls) :
    pst c = .caught ↔ ∃ s, c s = .fail ∧ ∀ t < s, c t = .far := by
  unfold pst; split_ifs <;> simp_all

lemma pst_ne_ok {n : ℕ} (c : Fin n → Cls) : pst c ≠ .ok ↔ ∃ s, c s = .fail := by
  rw [ne_eq, pst_eq_ok]; push Not; rfl

/-! ## One attempt of the contract -/

/-- `c · s`, as the spec computes it. -/
def csp (c : IPoly) {N : ℕ} (s : Fin N → IPoly) (j : Fin N) : Poly :=
  nttInv (multiplyNTT (VG.Spec.MlDsa.ntt (toRq c)) (VG.Spec.MlDsa.ntt (toRq (s j))))

/-- `w = A y`, as the spec computes it. -/
def wp (Ah : Fin K → Fin L → Poly) (y : Fin L → IPoly) (i : Fin K) : Poly :=
  nttInv ((List.ofFn fun j =>
    multiplyNTT (Ah i j) (VG.Spec.MlDsa.ntt (toRq (y j)))).foldl VG.Spec.MlDsa.add VG.Spec.MlDsa.zero)

lemma csp_coeff (c : IPoly) {N : ℕ} (s : Fin N → IPoly) (j : Fin N) (t : Fin 256) :
    pc (csp c s j) t = ((cmul (iv c) (fun j => iv (s j)) (finProdFinEquiv (j, t)) : ℤ) : ZMod 8380417) := by
  have h := ofCoeffs_cmul (iv c) (fun j => iv (s j)) j
  have h2 := pc_mul (toRq c) (toRq (s j))
  rw [pc_toRq, pc_toRq] at h2
  have h3 := congrArg (coeffs · t) (h2.trans h.symm)
  simp only [coeffs_ofCoeffs] at h3
  exact h3

/-- The spec's `z`. -/
def zp (c : IPoly) (y s₁ : Fin L → IPoly) (j : Fin L) : Poly := VG.Spec.MlDsa.add (toRq (y j)) (csp c s₁ j)

/-- The spec's `w - c s₂`. -/
def rp (Ah : Fin K → Fin L → Poly) (c : IPoly) (y : Fin L → IPoly) (s₂ : Fin K → IPoly) (i : Fin K) : Poly :=
  VG.Spec.MlDsa.sub (wp Ah y i) (csp c s₂ i)

/-- `c s₁` and `c s₂`, in the model. -/
abbrev cm (c : IPoly) {N : ℕ} (s : Fin N → IPoly) : Fin (N * 256) → ℤ := cmul (iv c) fun j => iv (s j)

lemma zp_coeff (c : IPoly) (y s₁ : Fin L → IPoly) (j : Fin L) (t : Fin 256) :
    pc (zp c y s₁ j) t = (((fl y + cm c s₁) (finProdFinEquiv (j, t)) : ℤ) : ZMod 8380417) := by
  rw [zp, pc_add, Pi.add_apply, csp_coeff, pc_toRq, Pi.add_apply, Int.cast_add]
  simp only [fl, Equiv.symm_apply_apply]

lemma rp_coeff (Ah : Fin K → Fin L → Poly) (c : IPoly) (y : Fin L → IPoly) (s₂ : Fin K → IPoly)
    (i : Fin K) (t : Fin 256) :
    pc (rp Ah c y s₂ i) t = wOf 8380417 (ringMat (matA Ah)) (fl y) (finProdFinEquiv (i, t))
      - ((cm c s₂ (finProdFinEquiv (i, t)) : ℤ) : ZMod 8380417) := by
  rw [rp, pc_sub, Pi.sub_apply, csp_coeff, wp, w_coeff]

/-! ## The checks of the contract are those of the model -/

section Checks

variable {c : IPoly} {y s₁ : Fin L → IPoly} {s₂ : Fin K → IPoly} {Ah : Fin K → Fin L → Poly}

lemma z_norm (hy : fl y ∈ box γ₁ (L * 256)) (hu : Bounded β (cm c s₁)) (hγ : γ₁ + β ≤ 4190208)
    (j : Fin L) (t : Fin 256) : normZq ((zp c y s₁ j)[t.val]'t.2)
      = ((fl y + cm c s₁) (finProdFinEquiv (j, t))).natAbs := by
  refine normZq_eq (zp_coeff c y s₁ j t) ?_
  have h1 := Finset.mem_Ioc.mp (Fintype.mem_piFinset.mp hy (finProdFinEquiv (j, t)))
  have h2 := abs_le.mp (hu (finProdFinEquiv (j, t)))
  rw [Pi.add_apply, abs_le]
  omega

lemma z_fail (hy : fl y ∈ box γ₁ (L * 256)) (hu : Bounded β (cm c s₁)) (hγ : γ₁ + β ≤ 4190208)
    (hβ : β < γ₁) (j : Fin L) :
    normRq [zp c y s₁ j] ≥ γ₁ - β ↔ zst γ₁ β (cm c s₁) (fl y) j ≠ .ok := by
  rw [normRq_one _ (by omega), zst, sts, pst_ne_ok]
  refine exists_congr fun t => ?_
  rw [z_norm hy hu hγ, zcl_fail, Pi.add_apply, Int.abs_eq_natAbs]
  omega

lemma z_near (hy : fl y ∈ box γ₁ (L * 256)) (hu : Bounded β (cm c s₁)) (hγ : γ₁ + β ≤ 4190208)
    (hβ : 2 * β < γ₁) (j : Fin L) :
    firstNearFails (γ₁ - 2 * β) (γ₁ - β) ((y j).toList.map Int.natAbs) ((zp c y s₁ j).toList.map normZq)
      = decide (zst γ₁ β (cm c s₁) (fl y) j = .caught) := by
  rw [Bool.eq_iff_iff, decide_eq_true_eq, toList_map, toList_map, firstNearFails_iff, zst, sts, pst_caught]
  refine exists_congr fun t => ?_
  have e : ∀ t : Fin 256, (y j)[t.val]'t.2 = fl y (finProdFinEquiv (j, t)) := fun t => by
    simp only [fl, iv, Equiv.symm_apply_apply]
  simp only [z_norm hy hu hγ, e, zcl_fail, zcl_far (hu _), Int.abs_eq_natAbs]
  have h2 := abs_le.mp (hu (finProdFinEquiv (j, t)))
  rw [Pi.add_apply]
  constructor
  · rintro ⟨_, h, h'⟩; exact ⟨by omega, fun s hs => by have := h' s hs; omega⟩
  · rintro ⟨h, h'⟩; exact ⟨by omega, by omega, fun s hs => by have := h' s hs; omega⟩

lemma r_low (i : Fin K) (t : Fin 256) : VG.Spec.MlDsa.lowBits γ₂ ((rp Ah c y s₂ i)[t.val]'t.2)
    = RejOrder.lowBits 8380417 γ₂ (wOf 8380417 (ringMat (matA Ah)) (fl y) (finProdFinEquiv (i, t))
      - ((cm c s₂ (finProdFinEquiv (i, t)) : ℤ) : ZMod 8380417)) := by
  rw [lowBits_eq, ← rp_coeff]; rfl

lemma r_fail' (hp : RejOrder.Params 8380417 γ₁ γ₂ β mb) (hv : Bounded β (cm c s₂)) (i : Fin K) (t : Fin 256) :
    γ₂ - β ≤ (VG.Spec.MlDsa.lowBits γ₂ ((rp Ah c y s₂ i)[t.val]'t.2)).natAbs
      ↔ rcl 8380417 γ₂ β (cm c s₂) (finProdFinEquiv (i, t))
        (wOf 8380417 (ringMat (matA Ah)) (fl y) (finProdFinEquiv (i, t))) = .fail := by
  have := RejOrder.lowBits_shift hp (wOf 8380417 (ringMat (matA Ah)) (fl y) (finProdFinEquiv (i, t))) _
    (hv (finProdFinEquiv (i, t)))
  have hβ := hp.β_lt_γ₂
  rw [rcl_fail, r_low, ← not_lt (a := |_ - _|), this, Int.abs_eq_natAbs]
  omega

lemma r_fail (hp : RejOrder.Params 8380417 γ₁ γ₂ β mb) (hv : Bounded β (cm c s₂)) (i : Fin K) :
    normR [(rp Ah c y s₂ i).map (VG.Spec.MlDsa.lowBits γ₂)] ≥ γ₂ - β
      ↔ rst γ₂ β (cm c s₂) (wOf 8380417 (ringMat (matA Ah)) (fl y)) i ≠ .ok := by
  have hβ := hp.β_lt_γ₂
  rw [normR_one _ (by omega), rst, sts, pst_ne_ok]
  refine exists_congr fun t => ?_
  rw [Vector.getElem_map, r_fail' hp hv]

lemma r_near (hp : RejOrder.Params 8380417 γ₁ γ₂ β mb) (hv : Bounded β (cm c s₂)) (hβ : 2 * β < γ₂) (i : Fin K) :
    firstNearFails (γ₂ - 2 * β) (γ₂ - β)
        ((wp Ah y i).toList.map fun a => (VG.Spec.MlDsa.lowBits γ₂ a).natAbs)
        ((rp Ah c y s₂ i).toList.map fun a => (VG.Spec.MlDsa.lowBits γ₂ a).natAbs)
      = decide (rst γ₂ β (cm c s₂) (wOf 8380417 (ringMat (matA Ah)) (fl y)) i = .caught) := by
  rw [Bool.eq_iff_iff, decide_eq_true_eq, toList_map, toList_map, firstNearFails_iff, rst, sts, pst_caught]
  refine exists_congr fun t => ?_
  have e : ∀ t : Fin 256, VG.Spec.MlDsa.lowBits γ₂ ((wp Ah y i)[t.val]'t.2)
      = RejOrder.lowBits 8380417 γ₂ (wOf 8380417 (ringMat (matA Ah)) (fl y) (finProdFinEquiv (i, t))) := fun t => by
    rw [lowBits_eq, ← w_coeff]; rfl
  simp only [r_fail' hp hv, e, rcl_far (hv _), Int.abs_eq_natAbs]
  have h2 := abs_le.mp (hv (finProdFinEquiv (i, t)))
  constructor
  · rintro ⟨_, h, h'⟩; exact ⟨h, fun s hs => by have := h' s hs; omega⟩
  · rintro ⟨h, h'⟩
    refine ⟨?_, h, fun s hs => by have := h' s hs; omega⟩
    have hn : ¬|RejOrder.lowBits 8380417 γ₂ (wOf 8380417 (ringMat (matA Ah)) (fl y) (finProdFinEquiv (i, t)))|
        < (γ₂ : ℤ) - 2 * β := fun hf => by
      have := h.symm.trans ((rcl_far (hv _)).mpr hf)
      cases this
    rw [Int.abs_eq_natAbs] at hn
    by_contra hc
    exact hn (by omega)

end Checks

end RejNear
end
