module

public import VerifiedGarbage.Proof.MlDsa.Arith.Ntt
public import VerifiedGarbage.Proof.MlDsa.MontgomeryContract
public import VerifiedGarbage.Proof.MlDsa.FusedInverseContract
import VerifiedGarbage.Proof.MlDsa.Arith.Zq
import VerifiedGarbage.Proof.Framework.Omega

/-! ### `MlDsa.Arith.Montgomery`, which this module and modules that import it used -/

section

/-! # Representation identities for Montgomery-scaled ML-DSA callers -/

@[expose] public section

namespace VG.Proof.MlDsa.Arith.Montgomery

open VG.Spec.MlDsa

theorem add_mul (a b c : Zq) : (a + b) * c = a * c + b * c := by
  apply Fin.ext
  simp only [Fin.val_mul, Fin.val_add]
  rw [Nat.mod_mul_mod, Nat.add_mul, Nat.add_mod]

theorem neg_mul (a c : Zq) : (-a) * c = -(a * c) := by
  apply Fin.ext
  rw [val_mul, val_neg, val_neg, val_mul, Nat.mod_mul_mod, Nat.sub_mul]
  have h := Nat.mul_le_mul_right c.val (Nat.le_of_lt a.isLt)
  have hz : q * c.val % q = 0 := Nat.mul_mod_right _ _
  simp only [q] at h hz ⊢
  omega_using [h]

theorem sub_mul (a b c : Zq) : (a - b) * c = a * c - b * c := by
  rw [Fin.sub_eq_add_neg, add_mul, neg_mul, ← Fin.sub_eq_add_neg]

def scale (c : Zq) (f : Poly) : Poly := f.map (· * c)

theorem scale_get (c : Zq) (f : Poly) (i : Nat) : (scale c f)[i]! = f[i]! * c := by
  by_cases hi : i < n
  · exact map_mul_get f c hi
  · rw [_root_.getElem!_neg (scale c f) i hi, _root_.getElem!_neg f i hi]
    change (0 : Zq) = 0 * c
    rw [Fin.zero_mul]

theorem scale_set (c : Zq) (f : Poly) (i : Nat) (x : Zq) :
    scale c (f.set! i x) = (scale c f).set! i (x * c) := by
  simp only [scale, Vector.set!_eq_setIfInBounds, Vector.map_setIfInBounds]

theorem bflyInv_scale (c : Zq) (f : Poly) (j len : Nat) (z : Zq) :
    bflyInv (scale c f) j len z = scale c (bflyInv f j len z) := by
  simp only [bflyInv, scale_get, ← add_mul, ← sub_mul, ← Fin.mul_assoc, ← scale_set]

theorem fold_scale {α : Type} (op : Poly → α → Poly)
    (h : ∀ c f a, op (scale c f) a = scale c (op f a)) (xs : List α) (c : Zq) (f : Poly) :
    xs.foldl op (scale c f) = scale c (xs.foldl op f) := by
  induction xs generalizing f with
  | nil => rfl
  | cons a xs ih => rw [List.foldl_cons, List.foldl_cons, h, ih]

theorem invLayer_scale (c : Zq) (f : Poly) (len : Nat) :
    nttInvLayer (scale c f) len = scale c (nttInvLayer f len) := by
  unfold nttInvLayer layerN
  apply fold_scale
  intro c f k
  unfold blockN
  exact fold_scale _ (fun c f j => bflyInv_scale c f j len _) _ c f

theorem scale_scale (a b : Zq) (f : Poly) : scale b (scale a f) = scale (a * b) f := by
  apply ext_getElem!
  intro i hi
  simp only [scale_get, Fin.mul_assoc]

theorem scale_one (f : Poly) : scale 1 f = f := by
  apply ext_getElem!
  intro i hi
  rw [scale_get, Fin.mul_one]

theorem inv_scale (c : Zq) (f : Poly) : nttInv (scale c f) = scale c (nttInv f) := by
  rw [nttInv_eq_layers, nttInv_eq_layers, fold_scale _ invLayer_scale]
  change scale 8347681 (scale c _) = scale c (scale 8347681 _)
  rw [scale_scale, scale_scale, Fin.mul_comm c]

theorem inv_cancel (f : Poly) : montgomeryNttInv (scale montgomeryRInv f) = nttInv f := by
  change scale montgomeryR (nttInv (scale montgomeryRInv f)) = _
  rw [inv_scale, scale_scale]
  have h : montgomeryRInv * montgomeryR = 1 := by decide +kernel
  rw [h, scale_one]

theorem scale_sub (c : Zq) (f g : Poly) : scale c (sub f g) = sub (scale c f) (scale c g) := by
  apply ext_getElem!
  intro i hi
  rw [scale_get, sub_get _ _ hi, sub_get _ _ hi, scale_get, scale_get, sub_mul]

theorem bfly_scale (c : Zq) (f : Poly) (j len : Nat) (z : Zq) :
    bfly (scale c f) j len z = scale c (bfly f j len z) := by
  simp only [bfly, scale_get, ← add_mul, ← sub_mul, ← Fin.mul_assoc, ← scale_set]

theorem ntt_scale (c : Zq) (f : Poly) : ntt (scale c f) = scale c (ntt f) := by
  rw [ntt_eq_layers, ntt_eq_layers]
  refine fold_scale _ (fun c f len => ?_) _ c f
  unfold nttLayer layerN
  refine fold_scale _ (fun c f k => ?_) _ c f
  unfold blockN
  exact fold_scale _ (fun c f j => bfly_scale c f j len _) _ c f

theorem ntt_neg (f : Poly) : ntt (sub zero f) = sub zero (ntt f) := by
  have h (g : Poly) : sub zero g = scale (-1) g := by
    refine ext_getElem! fun i hi => ?_
    rw [sub_get _ _ hi, scale_get, getElem!_eq zero hi]
    simp only [zero, Vector.getElem_replicate]
    grind
  rw [h, h, ntt_scale]

end VG.Proof.MlDsa.Arith.Montgomery

end

end

/-! # The two internal coefficient representations of ML-DSA products

These proof-local contracts express the existing ordinary and Montgomery
contracts uniformly. The public key/signature contracts do not change.
-/

@[expose] public section

namespace VG.Proof.MlDsa.Arith.Representation

open VG VG.Spec.MlDsa

def encode (mont : Bool) (f : Poly) : Poly :=
  if mont then Montgomery.scale montgomeryRInv f else f

def product (mont : Bool) (f g : Poly) : Poly := encode mont (multiplyNTT f g)
def inverse (mont : Bool) (f : Poly) : Poly := if mont then montgomeryNttInv f else nttInv f

def productContract {M : ISA} (mont : Bool) (A : Abi M) (stack : Nat := 0) : Contract M :=
  mulSig.contract A
    (pre := fun _h f g m => Reduced m f ∧ Reduced m g)
    (post := fun h f g m m' _ => PolyIs m' h (product mont (polyAt m f) (polyAt m g)))
    (writeArgs := true) (stack := stack)

def dotSig (count : Nat) : Sig where
  params := [("out", .array true .u32 256), ("a", .array false .u32 (count * 256)),
    ("b", .array false .u32 (count * 256))]

/-- A row's sum of `count` products. -/
def dotContract {M : ISA} (count : Nat) (mont : Bool) (A : Abi M) (stack : Nat := 0) : Contract M :=
  (dotSig count).contract A
    (pre := fun _out a b m =>
      (∀ j < count, PositiveReduced m (a + BitVec.ofNat 64 (1024 * j))) ∧
      (∀ j < count, PositiveReduced m (b + BitVec.ofNat 64 (1024 * j))))
    (post := fun out a b m m' _ => PolyIs m' out
      (encode mont (dotNTT (fun j => polyAt m (a + BitVec.ofNat 64 (1024 * j)))
        (fun j => polyAt m (b + BitVec.ofNat 64 (1024 * j))) count)))
    (writeArgs := true) (stack := stack)

def inverseContract {M : ISA} (mont : Bool) (A : Abi M) (stack : Nat := 0) : Contract M :=
  inPlaceContract A (inverse mont) stack

theorem inverse_encode (mont : Bool) (f : Poly) : inverse mont (encode mont f) = nttInv f := by
  cases mont
  · rfl
  · exact Montgomery.inv_cancel f

theorem encode_sub (mont : Bool) (f g : Poly) : encode mont (sub f g) = sub (encode mont f) (encode mont g) := by
  cases mont
  · rfl
  · exact Montgomery.scale_sub _ f g

theorem inverse_product (mont : Bool) (f g : Poly) :
    inverse mont (product mont f g) = nttInv (multiplyNTT f g) := inverse_encode mont _

end VG.Proof.MlDsa.Arith.Representation
