import Checks

/-! # The contract's leakage is a function of what the model reveals

`contract`: all that `signLeakLoop` says that signing may leak is `pubLoop` of public values, of each attempt's
`c̃`, and of the model's `obs` of the attempt. -/

open Finset Matrix

noncomputable section

set_option maxRecDepth 100000

namespace RejNear

open VG (Byte)
open VG.Spec.MlDsa (Zq Poly IPoly toRq nttInv multiplyNTT normZq normRq normR firstNearFails addVec subVec Bounds
  sampleInBall signCommit signIteration signRejectTag signRejectNear signLeakLoop expandMask leakBytes)
open RejOrder (Rq coeffs ofCoeffs ringMat wOf Bounded box)

variable {K L : ℕ} {γ₁ γ₂ β mb : ℕ}

/-! ## What the contract leaks of an attempt, from what the model reveals of it -/

/-- The tag of a rejection by the first two checks. -/
def tagOf (a : Fin L → St) (b : Fin K → St) : ℕ :=
  if ∃ j, a j ≠ .ok then 5 * (List.ofFn fun j => decide (a j ≠ .ok)).findIdx id
  else 2 + 5 * (List.ofFn fun i => decide (b i ≠ .ok)).findIdx id

/-- The first polynomial that fails at its first near coefficient. -/
def nearOf (a : Fin L → St) (b : Fin K → St) : ℕ :=
  ((List.ofFn fun j => decide (a j = .caught)) ++ List.ofFn fun i => decide (b i = .caught)).findIdx id

/-- An element of Mathlib's `ℤ_q` as one of the spec's. -/
def ψ (x : ZMod 8380417) : Zq := VG.Spec.MlDsa.ofInt x.val

lemma φ_ψ (x : ZMod 8380417) : φ (ψ x) = x := by
  rw [ψ, φ_ofInt, Int.cast_natCast, ZMod.natCast_zmod_val]

/-- `w - c s₂ = A z - c t`, from public values. -/
def rPub (A : Matrix (Fin K) (Fin L) Rq) (t : Fin K → Rq) (c : IPoly) (z : Fin (L * 256) → ℤ) (i : Fin K) : Poly :=
  Vector.ofFn fun a => ψ (wOf 8380417 (ringMat A) z (finProdFinEquiv (i, a)) - ctOf (iv c) t (finProdFinEquiv (i, a)))

/-- What an attempt leaks, followed by `rest` if it is rejected, as a function of public values
(the public key `A` and `t`, and `t₀`), of its challenge, and of what the model says that it reveals. -/
def pubStep (p : VG.Spec.MlDsa.Params) (A : Matrix (Fin K) (Fin L) Rq) (t : Fin K → Rq) (t₀Hat : List Poly)
    (c : IPoly) (o : Obs L K (L * 256)) (rest : List ℕ) : List ℕ :=
  match o with
  | .rej a b => tagOf a b :: nearOf a b :: rest
  | .pass z =>
    let ct₀ := t₀Hat.map fun t => nttInv (multiplyNTT (VG.Spec.MlDsa.ntt (toRq c)) t)
    let h := List.zipWith (fun u v => Vector.zipWith (VG.Spec.MlDsa.makeHint p.γ₂) u v)
      (ct₀.map VG.Spec.MlDsa.neg) (addVec (List.ofFn (rPub A t c z)) ct₀)
    let ones := (h.map fun hi => (hi.toList.filter id).length).sum
    if normRq ct₀ ≥ p.γ₂ then 3 :: (L + K) :: rest
    else if ones > p.ω then 4 :: (L + K) :: rest
    else 1 :: h.flatMap fun hi => hi.toList.map Bool.toNat

lemma rp_eq (Ah : Fin K → Fin L → Poly) (c : IPoly) (y s₁ : Fin L → IPoly) (s₂ : Fin K → IPoly) (i : Fin K) :
    rp Ah c y s₂ i = rPub (matA Ah) (tOf (matA Ah) (fun j => iv (s₁ j)) fun i => iv (s₂ i)) c (fl y + cm c s₁) i := by
  refine pc_inj (funext fun a => ?_)
  rw [rp_coeff]
  unfold rPub
  rw [← pub_eq]
  have e : wOf 8380417 (ringMat (matA Ah)) (fl y + cm c s₁)
      = wOf 8380417 (ringMat (matA Ah)) (fl y) + wOf 8380417 (ringMat (matA Ah)) (cm c s₁) := by
    simp only [wOf_eq, ← Matrix.mulVec_add]
    refine congrArg _ (funext fun k => ?_)
    simp only [Pi.add_apply, Int.cast_add]
  simp only [pc, Vector.getElem_ofFn, φ_ψ, pub, e, Pi.add_apply]
  ring

section Step

variable {p : VG.Spec.MlDsa.Params} {b : Bounds} {c : IPoly} {y s₁ : Fin L → IPoly} {s₂ : Fin K → IPoly}
  {Ah : Fin K → Fin L → Poly} {t₀Hat : List Poly} {μ ρ : List Byte} {κ : ℕ}

/-- The lists that the contract is given. -/
abbrev Al (Ah : Fin K → Fin L → Poly) : List (List Poly) := List.ofFn fun i => List.ofFn (Ah i)
abbrev sh {N : ℕ} (s : Fin N → IPoly) : List Poly := (List.ofFn s).map fun s => VG.Spec.MlDsa.ntt (toRq s)

lemma commit_eq (hy : expandMask p ρ κ = List.ofFn y) :
    (signCommit p (Al Ah) μ ρ κ).1 = List.ofFn y ∧ (signCommit p (Al Ah) μ ρ κ).2.1 = List.ofFn (wp Ah y) := by
  refine ⟨hy, ?_⟩
  simp only [signCommit, hy]
  exact w_eq Ah y

lemma z_list : addVec ((List.ofFn y).map toRq)
    ((sh s₁).map fun s => nttInv (multiplyNTT (VG.Spec.MlDsa.ntt (toRq c)) s)) = List.ofFn (zp c y s₁) := by
  simp only [addVec, sh, List.map_ofFn, zipWith_ofFn]; rfl

lemma r_list : subVec (List.ofFn (wp Ah y))
    ((sh s₂).map fun s => nttInv (multiplyNTT (VG.Spec.MlDsa.ntt (toRq c)) s)) = List.ofFn (rp Ah c y s₂) := by
  simp only [subVec, sh, List.map_ofFn, zipWith_ofFn]; rfl

lemma findIdx_ofFn {α : Type*} {n : ℕ} (f : Fin n → α) (q : α → Bool) :
    (List.ofFn f).findIdx q = (List.ofFn fun i => q (f i)).findIdx id := by
  rw [show (List.ofFn fun i => q (f i)) = (List.ofFn f).map q by rw [List.map_ofFn]; rfl, List.findIdx_map]
  rfl

/-- The contract's parameters are ones for which the model's results hold. -/
structure Ok (p : VG.Spec.MlDsa.Params) (mb : ℕ) : Prop where
  params : RejOrder.Params 8380417 p.γ₁ p.γ₂ p.β mb
  γ₁ : p.γ₁ + p.β ≤ 4190208
  near₁ : 2 * p.β < p.γ₁
  near₂ : 2 * p.β < p.γ₂

variable (hp : Ok p mb) (hy : expandMask p ρ κ = List.ofFn y) (hb : fl y ∈ box p.γ₁ (L * 256))
  (hc : sampleInBall p.τ b.ball (signCommit p (Al Ah) μ ρ κ).2.2 = some c)
  (hu : Bounded p.β (cm c s₁)) (hv : Bounded p.β (cm c s₂))

include hp hy hb hc hu hv

lemma near_eq : signRejectNear p b (Al Ah) (sh s₁) (sh s₂) μ ρ κ
    = nearOf (zst p.γ₁ p.β (cm c s₁) (fl y)) (rst p.γ₂ p.β (cm c s₂) (wOf 8380417 (ringMat (matA Ah)) (fl y))) := by
  obtain ⟨e1, e2⟩ := commit_eq (Ah := Ah) (μ := μ) hy
  unfold signRejectNear
  generalize hC : signCommit p (Al Ah) μ ρ κ = C at *
  obtain ⟨Y, W, ct⟩ := C
  simp only at e1 e2 hc
  subst e1 e2
  simp only [hc, z_list, r_list, zipWith_ofFn, nearOf]
  simp only [z_near hb hu hp.γ₁ hp.near₁, r_near hp.params hv hp.near₂]

lemma step_eq (iters : ℕ) :
    signLeakLoop p b (Al Ah) (sh s₁) (sh s₂) t₀Hat μ ρ (iters + 1) κ
      = leakBytes (signCommit p (Al Ah) μ ρ κ).2.2 ++
        pubStep p (matA Ah) (tOf (matA Ah) (fun j => iv (s₁ j)) fun i => iv (s₂ i)) t₀Hat c
          (obs p.γ₁ p.γ₂ p.β (ringMat (matA Ah)) (cm c s₁) (cm c s₂) (fl y))
          (signLeakLoop p b (Al Ah) (sh s₁) (sh s₂) t₀Hat μ ρ iters (κ + p.ℓ)) := by
  have hn := near_eq hp hy hb hc hu hv
  have hβ1 : 0 < p.γ₁ - p.β := by have := hp.near₁; omega
  have hβ2 : 0 < p.γ₂ - p.β := by have := hp.near₂; omega
  obtain ⟨e1, e2⟩ := commit_eq (Ah := Ah) (μ := μ) hy
  rw [signLeakLoop]
  refine congrArg _ ?_
  rw [hn]
  generalize signLeakLoop p b (Al Ah) (sh s₁) (sh s₂) t₀Hat μ ρ iters (κ + p.ℓ) = rest
  unfold signIteration signRejectTag
  generalize hC : signCommit p (Al Ah) μ ρ κ = C at *
  obtain ⟨Y, W, ct⟩ := C
  simp only at e1 e2 hc
  subst e1 e2
  have zf := fun j => z_fail (c := c) (s₁ := s₁) hb hu hp.γ₁ hp.params.β_lt_γ₁ j
  have rf := fun i => r_fail (Ah := Ah) (y := y) (c := c) (s₂ := s₂) hp.params hv i
  simp only [hc, z_list, r_list, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  have hz : normRq (List.ofFn (zp c y s₁)) ≥ p.γ₁ - p.β ↔ ∃ j, zst p.γ₁ p.β (cm c s₁) (fl y) j ≠ .ok :=
    (normRq_ge _ hβ1).trans (exists_congr zf)
  have hr : normR ((List.ofFn (rp Ah c y s₂)).map fun ri => ri.map (VG.Spec.MlDsa.lowBits p.γ₂)) ≥ p.γ₂ - p.β
      ↔ ∃ i, rst p.γ₂ p.β (cm c s₂) (wOf 8380417 (ringMat (matA Ah)) (fl y)) i ≠ .ok := by
    rw [List.map_ofFn]
    exact (normR_ge _ hβ2).trans (exists_congr rf)
  simp only [hz, hr]
  have hr' : List.ofFn (rp Ah c y s₂) = List.ofFn (rPub (matA Ah)
      (tOf (matA Ah) (fun j => iv (s₁ j)) fun i => iv (s₂ i)) c (fl y + cm c s₁)) :=
    congrArg _ (funext fun i => rp_eq Ah c y s₁ s₂ i)
  by_cases h1 : ∃ j, zst p.γ₁ p.β (cm c s₁) (fl y) j ≠ .ok
  · have ho : obs p.γ₁ p.γ₂ p.β (ringMat (matA Ah)) (cm c s₁) (cm c s₂) (fl y) = .rej _ _ :=
      ite_eq_right fun h => h1.choose_spec (h.1 _)
    rw [ho]
    simp only [h1, true_or, ite_true, pubStep, tagOf]
    rw [findIdx_ofFn]
    simp only [zf]
  · by_cases h2 : ∃ i, rst p.γ₂ p.β (cm c s₂) (wOf 8380417 (ringMat (matA Ah)) (fl y)) i ≠ .ok
    · have ho : obs p.γ₁ p.γ₂ p.β (ringMat (matA Ah)) (cm c s₁) (cm c s₂) (fl y) = .rej _ _ :=
        ite_eq_right fun h => h2.choose_spec (h.2 _)
      rw [ho]
      simp only [h1, h2, or_true, ite_true, ite_false, pubStep, tagOf]
      rw [List.map_ofFn, findIdx_ofFn]
      simp only [Function.comp_def, rf]
    · have h1' := fun j => not_not.mp (not_exists.mp h1 j)
      have h2' := fun i => not_not.mp (not_exists.mp h2 i)
      have ho : obs p.γ₁ p.γ₂ p.β (ringMat (matA Ah)) (cm c s₁) (cm c s₂) (fl y) = .pass (fl y + cm c s₁) :=
        ite_eq_left ⟨h1', h2'⟩
      have hnear : nearOf (zst p.γ₁ p.β (cm c s₁) (fl y))
          (rst p.γ₂ p.β (cm c s₂) (wOf 8380417 (ringMat (matA Ah)) (fl y))) = L + K := by
        unfold nearOf
        rw [List.findIdx_eq_length.mpr]
        · rw [List.length_append, List.length_ofFn, List.length_ofFn]
        · simp only [List.mem_append, List.mem_ofFn, h1', h2']
          rintro x (⟨_, rfl⟩ | ⟨_, rfl⟩) <;> rfl
      rw [ho, hnear]
      simp only [h1, h2, or_self, ite_false, pubStep, ← hr']
      split_ifs <;> first | rfl | (exfalso; tauto)

end Step

/-! ## The whole signing loop -/

/-- The mask of the attempt with counter `κ`. -/
def mask (p : VG.Spec.MlDsa.Params) (ρ : List Byte) (κ : ℕ) (r : Fin p.ℓ) : IPoly :=
  VG.Spec.MlDsa.bitUnpack (VG.Spec.MlDsa.H (ρ ++ VG.Spec.MlDsa.integerToBytes (κ + r) 2)
    (32 * (1 + VG.Spec.MlDsa.bitlen (p.γ₁ - 1)))) (p.γ₁ - 1) p.γ₁

lemma mask_eq (p : VG.Spec.MlDsa.Params) (ρ : List Byte) (κ : ℕ) : expandMask p ρ κ = List.ofFn (mask p ρ κ) := by
  unfold expandMask mask
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]

lemma bits_lt (l : List Bool) : VG.Spec.MlDsa.bitsToInteger l < 2 ^ l.length := by
  induction l with
  | nil => simp [VG.Spec.MlDsa.bitsToInteger]
  | cons x l ih =>
    have e : VG.Spec.MlDsa.bitsToInteger (x :: l) = 2 * VG.Spec.MlDsa.bitsToInteger l + x.toNat := rfl
    have := x.toNat_lt
    rw [e, List.length_cons, pow_succ]
    omega

/-- The masks are in the range of the model. -/
lemma mask_box (p : VG.Spec.MlDsa.Params) (hγ : 2 ^ VG.Spec.MlDsa.bitlen (p.γ₁ - 1 + p.γ₁) = 2 * p.γ₁)
    (ρ : List Byte) (κ : ℕ) : fl (mask p ρ κ) ∈ box p.γ₁ (p.ℓ * 256) := by
  refine Fintype.mem_piFinset.mpr fun r => ?_
  unfold fl iv mask VG.Spec.MlDsa.bitUnpack
  simp only [Vector.getElem_ofFn]
  have := bits_lt ((List.range (VG.Spec.MlDsa.bitlen (p.γ₁ - 1 + p.γ₁))).map fun j =>
    (VG.Spec.MlDsa.bytesToBits (VG.Spec.MlDsa.H (ρ ++ VG.Spec.MlDsa.integerToBytes
      (κ + (finProdFinEquiv.symm r).1) 2) (32 * (1 + VG.Spec.MlDsa.bitlen (p.γ₁ - 1))))).getD
      ((finProdFinEquiv.symm r).2.val * VG.Spec.MlDsa.bitlen (p.γ₁ - 1 + p.γ₁) + j) false)
  rw [List.length_map, List.length_range, hγ] at this
  rw [Finset.mem_Ioc]
  omega

lemma cnt_sum (f : ℕ → Bool) (n : ℕ) : VG.Proof.MlDsa.cnt f n = ∑ i : Fin n, (f i).toNat := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Fin.sum_univ_castSucc, VG.Proof.MlDsa.cnt, ih]; rfl

lemma abs_unit {x : ℤ} (h : x = 0 ∨ x = 1 ∨ x = -1) : |x| = ((x != 0).toNat : ℤ) := by
  rcases h with rfl | rfl | rfl <;> rfl

lemma mem_chal {τ : ℕ} {f : Fin 256 → ℤ} (h1 : ∀ i, f i = 0 ∨ f i = 1 ∨ f i = -1)
    (h2 : ∑ i, (f i != 0).toNat = τ) : f ∈ Chal τ := by
  unfold Chal
  rw [Finset.mem_filter, Fintype.mem_piFinset]
  refine ⟨fun i => ?_, ?_⟩
  · rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
    rcases h1 i with h | h | h
    · exact .inr (.inl h)
    · exact .inr (.inr h)
    · exact .inl h
  · rw [← h2, Nat.cast_sum]
    exact Finset.sum_congr rfl fun i _ => abs_unit (h1 i)

/-- The challenges are those of the model. -/
lemma chal_mem {τ b : ℕ} (hτ : τ ≤ 256) {ct : List Byte} {f : IPoly} (h : sampleInBall τ b ct = some f) :
    iv f ∈ Chal τ := by
  obtain ⟨h1, h2⟩ := VG.Proof.MlDsa.sampleInBall_chal hτ h
  have e : ∀ i : Fin 256, f[i.val]! = iv f i := fun i => getElem!_pos f i.val i.isLt
  have h1' : ∀ i : Fin 256, iv f i = 0 ∨ iv f i = 1 ∨ iv f i = -1 := fun i => by
    rw [← e]; exact h1 i i.isLt
  refine mem_chal h1' ?_
  rw [← h2, cnt_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [← e]

/-- What the model says that the attempt with counter `κ` reveals. -/
def obsAt (p : VG.Spec.MlDsa.Params) (Ah : Fin p.k → Fin p.ℓ → Poly) (s₁ : Fin p.ℓ → IPoly) (s₂ : Fin p.k → IPoly)
    (ρ : List Byte) (κ : ℕ) (c : IPoly) : Obs p.ℓ p.k (p.ℓ * 256) :=
  obs p.γ₁ p.γ₂ p.β (ringMat (matA Ah)) (cm c s₁) (cm c s₂) (fl (mask p ρ κ))

/-- What the signing loop leaks, as a function of public values (the public key `A` and `t`, and `t₀`),
of each attempt's `c̃`, and of what the model says that it reveals. -/
def pubLoop (p : VG.Spec.MlDsa.Params) (b : Bounds) (A : Matrix (Fin p.k) (Fin p.ℓ) Rq) (t : Fin p.k → Rq)
    (t₀Hat : List Poly) (ct : ℕ → List Byte) (o : ℕ → IPoly → Obs p.ℓ p.k (p.ℓ * 256)) : (iters κ : ℕ) → List ℕ
  | 0, _ => []
  | iters + 1, κ => leakBytes (ct κ) ++
      match sampleInBall p.τ b.ball (ct κ) with
      | none => []
      | some c => pubStep p A t t₀Hat c (o κ c) (pubLoop p b A t t₀Hat ct o iters (κ + p.ℓ))

/-- **The contract.** All that the contract's `signLeakLoop` says that signing may leak is a function of public
values, of the `c̃` of each attempt, and of what the model says that the attempt reveals. -/
theorem signLeakLoop_eq {p : VG.Spec.MlDsa.Params} {mb : ℕ} (hp : Ok p mb) (hτ : p.τ ≤ 256)
    (hγ : 2 ^ VG.Spec.MlDsa.bitlen (p.γ₁ - 1 + p.γ₁) = 2 * p.γ₁) (b : Bounds)
    (Ah : Fin p.k → Fin p.ℓ → Poly) {s₁ : Fin p.ℓ → IPoly} {s₂ : Fin p.k → IPoly}
    (h1 : ∀ j t, |iv (s₁ j) t| ≤ p.η) (h2 : ∀ i t, |iv (s₂ i) t| ≤ p.η) (t₀Hat : List Poly) (μ ρ : List Byte)
    (iters κ : ℕ) :
    signLeakLoop p b (Al Ah) (sh s₁) (sh s₂) t₀Hat μ ρ iters κ
      = pubLoop p b (matA Ah) (tOf (matA Ah) (fun j => iv (s₁ j)) fun i => iv (s₂ i)) t₀Hat
          (fun κ => (signCommit p (Al Ah) μ ρ κ).2.2) (obsAt p Ah s₁ s₂ ρ) iters κ := by
  induction iters generalizing κ with
  | zero => rfl
  | succ iters ih =>
    rw [pubLoop, ← ih]
    cases hc : sampleInBall p.τ b.ball (signCommit p (Al Ah) μ ρ κ).2.2 with
    | none =>
      rw [signLeakLoop]
      refine congrArg _ ?_
      simp only [signIteration, hc]; rfl
    | some c =>
      have hm := chal_mem hτ hc
      exact step_eq hp (mask_eq p ρ κ) (mask_box p hγ ρ κ) hc (cmul_bounded hm h1) (cmul_bounded hm h2) iters

lemma ok44 : Ok VG.Spec.MlDsa.mlDsa44 44 := ⟨RejOrder.params_mldsa44, by decide, by decide, by decide⟩
lemma ok65 : Ok VG.Spec.MlDsa.mlDsa65 16 := ⟨RejOrder.params_mldsa65, by decide, by decide, by decide⟩
lemma ok87 : Ok VG.Spec.MlDsa.mlDsa87 16 := ⟨RejOrder.params_mldsa87, by decide, by decide, by decide⟩

open VG.Spec.MlDsa (mlDsa44 mlDsa65 mlDsa87) in
lemma params_ok {p : VG.Spec.MlDsa.Params} (h : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) :
    (∃ mb, Ok p mb) ∧ p.τ ≤ 256 ∧ 2 ^ VG.Spec.MlDsa.bitlen (p.γ₁ - 1 + p.γ₁) = 2 * p.γ₁ := by
  rcases h with rfl | rfl | rfl
  · exact ⟨⟨_, ok44⟩, by decide, by decide⟩
  · exact ⟨⟨_, ok65⟩, by decide, by decide⟩
  · exact ⟨⟨_, ok87⟩, by decide, by decide⟩

open VG.Spec.MlDsa (mlDsa44 mlDsa65 mlDsa87) in
/-- **The contract**, for ML-DSA-44, -65 and -87. -/
theorem contract {p : VG.Spec.MlDsa.Params} (h : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) (b : Bounds)
    (Ah : Fin p.k → Fin p.ℓ → Poly) {s₁ : Fin p.ℓ → IPoly} {s₂ : Fin p.k → IPoly}
    (h1 : ∀ j t, |iv (s₁ j) t| ≤ p.η) (h2 : ∀ i t, |iv (s₂ i) t| ≤ p.η) (t₀Hat : List Poly) (μ ρ : List Byte)
    (iters κ : ℕ) :
    signLeakLoop p b (Al Ah) (sh s₁) (sh s₂) t₀Hat μ ρ iters κ
      = pubLoop p b (matA Ah) (tOf (matA Ah) (fun j => iv (s₁ j)) fun i => iv (s₂ i)) t₀Hat
          (fun κ => (signCommit p (Al Ah) μ ρ κ).2.2) (obsAt p Ah s₁ s₂ ρ) iters κ := by
  obtain ⟨⟨mb, hp⟩, hτ, hγ⟩ := params_ok h
  exact signLeakLoop_eq hp hτ hγ b Ah h1 h2 t₀Hat μ ρ iters κ

end RejNear
end

#print axioms RejNear.mldsa44
#print axioms RejNear.mldsa65
#print axioms RejNear.mldsa87
#print axioms RejNear.contract
