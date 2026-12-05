import VerifiedGarbage.Spec.MlDsa.Contract
import VerifiedGarbage.Proof.MlDsa.Arith.Negacyclic
import Attempts

/-! # The spec's arithmetic is the model's

The polynomials, `NTT` and products of `VG.Spec.MlDsa`, as those of `R_q`. -/

open Finset Matrix

noncomputable section

set_option maxRecDepth 100000

namespace RejNear

open VG.Spec.MlDsa (Zq Poly IPoly toRq nttInv multiplyNTT)
open VG.Proof.MlDsa.Arith (sumN mulR rot)
open RejOrder (Rq coeffs ofCoeffs negacyclic coeffs_mul coeffs_ofCoeffs ofCoeffs_coeffs ringMat wOf)

/-! ## The spec's arithmetic -/

/-- An element of the spec's `ℤ_q` (`Fin q`) as one of Mathlib's. -/
def φ (x : Zq) : ZMod 8380417 := (x.val : ZMod 8380417)

lemma φ_val (x : Zq) : (φ x).val = x.val := ZMod.val_cast_of_lt x.isLt

lemma φ_inj {x y : Zq} (h : φ x = φ y) : x = y := Fin.ext (by rw [← φ_val, h, φ_val])

lemma φ_add (x y : Zq) : φ (x + y) = φ x + φ y := by
  unfold φ; rw [Fin.val_add, ZMod.natCast_mod, Nat.cast_add]

lemma φ_mul (x y : Zq) : φ (x * y) = φ x * φ y := by
  unfold φ; rw [Fin.val_mul, ZMod.natCast_mod, Nat.cast_mul]

lemma φ_zero : φ 0 = 0 := by unfold φ; simp

lemma φ_neg (x : Zq) : φ (-x) = -φ x := by
  have h : φ (-x + x) = 0 := by
    rw [show -x + x = 0 by rw [neg_add_cancel]]; exact φ_zero
  rw [φ_add] at h
  exact eq_neg_of_add_eq_zero_left h

lemma φ_sub (x y : Zq) : φ (x - y) = φ x - φ y := by rw [sub_eq_add_neg, φ_add, φ_neg, sub_eq_add_neg]

lemma φ_ofInt (x : ℤ) : φ (VG.Spec.MlDsa.ofInt x) = (x : ZMod 8380417) := by
  have h0 : 0 ≤ x % (8380417 : ℤ) := Int.emod_nonneg _ (by norm_num)
  unfold φ VG.Spec.MlDsa.ofInt
  rw [Fin.val_ofNat, ZMod.natCast_mod]
  change (((x % (8380417 : ℤ)).toNat : ℕ) : ZMod 8380417) = _
  rw [← Int.cast_natCast, Int.toNat_of_nonneg h0]
  exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr (Int.dvd_self_sub_emod)

/-- The coefficients of a polynomial of the spec. -/
def pc (f : Poly) (t : Fin 256) : ZMod 8380417 := φ (f[t.val]'t.2)

def iv (f : IPoly) (t : Fin 256) : ℤ := f[t.val]'t.2

lemma pc_get (f : Poly) {t : ℕ} (ht : t < 256) : φ f[t]! = pc f ⟨t, ht⟩ := by
  rw [VG.Proof.MlDsa.Arith.getElem!_eq f ht]; rfl

lemma pc_inj {f g : Poly} (h : pc f = pc g) : f = g :=
  Vector.ext fun i hi => φ_inj (congrFun h ⟨i, hi⟩)

lemma pc_toRq (f : IPoly) : pc (toRq f) = fun t => (iv f t : ZMod 8380417) := by
  funext t; simp only [pc, toRq, Vector.getElem_map, φ_ofInt]; rfl

lemma pc_add (f g : Poly) : pc (VG.Spec.MlDsa.add f g) = pc f + pc g := by
  funext t; simp only [pc, VG.Spec.MlDsa.add, Vector.getElem_zipWith, φ_add, Pi.add_apply]

lemma pc_sub (f g : Poly) : pc (VG.Spec.MlDsa.sub f g) = pc f - pc g := by
  funext t; simp only [pc, VG.Spec.MlDsa.sub, Vector.getElem_zipWith, φ_sub, Pi.sub_apply]

lemma φ_sumN (g : ℕ → Zq) (m : ℕ) : φ (sumN g m) = ∑ i ∈ range m, φ (g i) := by
  induction m with
  | zero => exact φ_zero
  | succ m ih => rw [sum_range_succ, ← ih, ← φ_add]; rfl

lemma sub_val {i j : Fin 256} : (j - i).val = if i ≤ j then j.val - i.val else 256 + j.val - i.val := by
  have hi := i.isLt
  have hj := j.isLt
  split_ifs with h
  · exact Fin.sub_val_of_le h
  · have h : j.val < i.val := not_le.mp h
    rw [Fin.val_sub, Nat.mod_eq_of_lt (by omega)]; omega

lemma rot_eq (s : Poly) (i j : Fin 256) : φ (rot (fun x => s[x]!) i.val j.val) = negacyclic (pc s) j i := by
  have hi := i.isLt
  have hj := j.isLt
  have hs := sub_val (i := i) (j := j)
  unfold rot negacyclic
  by_cases h : i ≤ j
  · rw [ite_eq_left h] at hs
    rw [ite_eq_left h, ite_eq_left (show i.val ≤ j.val from h), ← hs, pc_get s (j - i).isLt]
  · rw [ite_eq_right h] at hs
    rw [ite_eq_right h, ite_eq_right (show ¬ i.val ≤ j.val from h), φ_neg, ← hs, pc_get s (j - i).isLt]

/-- The spec's product is that of `R_q`, a coefficient at a time. -/
lemma pc_mul' (f s : Poly) (j : Fin 256) :
    pc (nttInv (multiplyNTT (VG.Spec.MlDsa.ntt f) (VG.Spec.MlDsa.ntt s))) j
      = (negacyclic (pc s) *ᵥ pc f) j := by
  have h1 := congrArg φ (VG.Proof.MlDsa.Arith.inv_mul f s j.isLt)
  rw [pc_get _ j.isLt, mulR, φ_sumN, Finset.sum_range] at h1
  have h2 : ∀ i : Fin 256, φ (f[i.val]! * rot (fun x => s[x]!) i.val j.val)
      = negacyclic (pc s) j i * pc f i := fun i => by
    rw [φ_mul, mul_comm, rot_eq]
    exact congrArg _ (pc_get f i.isLt)
  simp only [Matrix.mulVec, dotProduct]
  rw [← Finset.sum_congr rfl fun i _ => h2 i]
  exact h1

/-- The spec's product is that of `R_q`. -/
lemma pc_mul (c s : Poly) :
    ofCoeffs (pc (nttInv (multiplyNTT (VG.Spec.MlDsa.ntt c) (VG.Spec.MlDsa.ntt s))))
      = ofCoeffs (pc c) * ofCoeffs (pc s) := by
  rw [funext (pc_mul' c s), ← coeffs_mul, ofCoeffs_coeffs, mul_comm]

instance : Finite Poly := Finite.of_injective (fun f : Poly => fun i : Fin 256 => f[i.val]'i.2)
  fun _ _ h => Vector.ext fun i hi => congrFun h ⟨i, hi⟩

lemma ntt_nttInv (f : Poly) : VG.Spec.MlDsa.ntt (nttInv f) = f := by
  have hi : Function.Injective VG.Spec.MlDsa.ntt :=
    Function.LeftInverse.injective VG.Proof.MlDsa.Arith.inv_ntt
  obtain ⟨g, rfl⟩ := (Finite.injective_iff_surjective.mp hi) f
  rw [VG.Proof.MlDsa.Arith.inv_ntt]

lemma ntt_add (f g : Poly) : VG.Spec.MlDsa.ntt (VG.Spec.MlDsa.add f g)
    = VG.Spec.MlDsa.add (VG.Spec.MlDsa.ntt f) (VG.Spec.MlDsa.ntt g) := by
  refine VG.Proof.MlDsa.Arith.ext_getElem! fun b hb => ?_
  rw [VG.Proof.MlDsa.Arith.add_get _ _ hb]
  simp only [VG.Proof.MlDsa.Arith.ntt_get _ hb, VG.Proof.MlDsa.Arith.ev]
  rw [← VG.Proof.MlDsa.Arith.sumN_add]
  refine VG.Proof.MlDsa.Arith.sumN_congr fun k hk => ?_
  rw [VG.Proof.MlDsa.Arith.add_get _ _ hk, add_mul]

/-- The element of `R_q` whose `NTT` is `f`. -/
def Rp (f : Poly) : Rq := ofCoeffs (pc (nttInv f))

lemma ofCoeffs_add (a b : Fin 256 → ZMod 8380417) : ofCoeffs (a + b) = ofCoeffs a + ofCoeffs b := by
  rw [← ofCoeffs_coeffs (ofCoeffs a + ofCoeffs b)]
  congr 1; funext s; rw [coeffs_add, coeffs_ofCoeffs, coeffs_ofCoeffs]; rfl

lemma Rp_ntt (f : Poly) : Rp (VG.Spec.MlDsa.ntt f) = ofCoeffs (pc f) := by
  rw [Rp, VG.Proof.MlDsa.Arith.inv_ntt]

lemma Rp_mul (f g : Poly) : Rp (multiplyNTT f g) = Rp f * Rp g := by
  conv_lhs => rw [← ntt_nttInv f, ← ntt_nttInv g]
  exact pc_mul _ _

lemma Rp_add (f g : Poly) : Rp (VG.Spec.MlDsa.add f g) = Rp f + Rp g := by
  conv_lhs => rw [← ntt_nttInv f, ← ntt_nttInv g, ← ntt_add, Rp_ntt, pc_add, ofCoeffs_add]
  rfl

lemma Rp_zero : Rp VG.Spec.MlDsa.zero = 0 := by
  have h : VG.Spec.MlDsa.add VG.Spec.MlDsa.zero VG.Spec.MlDsa.zero = VG.Spec.MlDsa.zero := by
    refine Vector.ext fun i hi => ?_
    simp [VG.Spec.MlDsa.add, VG.Spec.MlDsa.zero]
  have := Rp_add VG.Spec.MlDsa.zero VG.Spec.MlDsa.zero
  rw [h] at this
  exact (left_eq_add.mp this)

lemma Rp_foldl (l : List Poly) (z : Poly) : Rp (l.foldl VG.Spec.MlDsa.add z) = Rp z + (l.map Rp).sum := by
  induction l generalizing z with
  | nil => simp
  | cons f l ih => rw [List.foldl_cons, ih, Rp_add, List.map_cons, List.sum_cons, add_assoc]

lemma zipWith_ofFn {α β γ : Type*} {n : ℕ} (f : α → β → γ) (a : Fin n → α) (b : Fin n → β) :
    List.zipWith f (List.ofFn a) (List.ofFn b) = List.ofFn fun i => f (a i) (b i) := by
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp

variable {K L : ℕ}

/-- The matrix `A` of which `Â` is the `NTT`. -/
def matA (Ah : Fin K → Fin L → Poly) : Matrix (Fin K) (Fin L) Rq := Matrix.of fun i j => Rp (Ah i j)

/-- A vector of polynomials, coefficient by coefficient. -/
def fl (y : Fin L → IPoly) : Fin (L * 256) → ℤ := fun r =>
  iv (y (finProdFinEquiv.symm r).1) (finProdFinEquiv.symm r).2

/-- The spec's `w = A y` is the model's. -/
lemma w_eq (Ah : Fin K → Fin L → Poly) (y : Fin L → IPoly) :
    (VG.Spec.MlDsa.matrixVectorNTT (List.ofFn fun i => List.ofFn (Ah i))
        ((List.ofFn y).map fun yi => VG.Spec.MlDsa.ntt (toRq yi))).map nttInv
      = List.ofFn fun i => nttInv ((List.ofFn fun j =>
          multiplyNTT (Ah i j) (VG.Spec.MlDsa.ntt (toRq (y j)))).foldl VG.Spec.MlDsa.add VG.Spec.MlDsa.zero) := by
  simp only [VG.Spec.MlDsa.matrixVectorNTT, List.map_ofFn, Function.comp_def, zipWith_ofFn]

lemma w_coeff (Ah : Fin K → Fin L → Poly) (y : Fin L → IPoly) (i : Fin K) (t : Fin 256) :
    pc (nttInv ((List.ofFn fun j =>
          multiplyNTT (Ah i j) (VG.Spec.MlDsa.ntt (toRq (y j)))).foldl VG.Spec.MlDsa.add VG.Spec.MlDsa.zero)) t
      = wOf 8380417 (ringMat (matA Ah)) (fl y) (finProdFinEquiv (i, t)) := by
  have h : ofCoeffs (pc (nttInv ((List.ofFn fun j =>
          multiplyNTT (Ah i j) (VG.Spec.MlDsa.ntt (toRq (y j)))).foldl VG.Spec.MlDsa.add VG.Spec.MlDsa.zero)))
      = (matA Ah *ᵥ fun j => ofCoeffs (RejOrder.blk (RejOrder.zc (fl y)) j)) i := by
    change Rp _ = _
    rw [Rp_foldl, Rp_zero, zero_add, List.map_ofFn, List.sum_ofFn]
    simp only [Function.comp_def, Rp_mul, Rp_ntt, Matrix.mulVec, dotProduct, matA, Matrix.of_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 2
    rw [pc_toRq]
    funext t
    simp only [RejOrder.blk, RejOrder.zc, fl, Equiv.symm_apply_apply]
  refine Eq.trans ?_ (RejOrder.ringMat_mulVec (matA Ah) (RejOrder.zc (fl y)) i t).symm
  rw [← h, coeffs_ofCoeffs]

end RejNear
end
