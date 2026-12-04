module

public import VerifiedGarbage.Proof.MlDsa.RawInverseContract
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.Representation
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.TraversalBank
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.InverseTraversal
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.MemoryBank
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.InverseMemoryCorrect
public import VerifiedGarbage.Proof.MlDsa.Arith.Mem
import VerifiedGarbage.Proof.Framework.AArch64.Simd
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.Lit
public import VerifiedGarbage.Proof.MlDsa.Arith.Representation
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.InnerBank
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.ProductLoad
import VerifiedGarbage.Proof.MlDsa.AArch64.Arith.Neon.Mem
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.InverseStaticCore
public import VerifiedGarbage.TCB.AArch64.Isa
public import VerifiedGarbage.Impl.MlDsa.AArch64.Optimized.Inverse
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.SliceFrame
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.TacticTemplate
import VerifiedGarbage.Proof.Framework.Taint
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.InverseFinalSlice
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.InverseCore
import VerifiedGarbage.Proof.MlDsa.AArch64.Arith.Basic

/-! ### `MlDsa.AArch64.Optimized.ProductMemoryField`, which this module and modules that import it used -/

section

/-! ### `MlDsa.AArch64.Optimized.ProductMemoryBankField`, which this module and modules that import it used -/

section

/-! ### `MlDsa.AArch64.Optimized.ProductPassMemory`, which this module and modules that import it used -/

section

/-! ## From `ProductFive.lean` -/

@[expose] public section

/-! ## From `ProductPassMemory.lean` -/

section

namespace VG.Proof.MlDsa.AArch64.Optimized.Inverse
open VG VG.AArch64 VG.Spec.MlDsa VG.Proof.MlDsa.Arith

def productValues (m : Mem) (a b : Addr) (u : Nat) : Vector (BitVec 128) 8 :=
  Vector.ofFn fun j => ofVWords
    (centeredProduct (coeffAt m a (32*u+4*j.val)) (coeffAt m b (32*u+4*j.val)))
    (centeredProduct (coeffAt m a (32*u+4*j.val+1)) (coeffAt m b (32*u+4*j.val+1)))
    (centeredProduct (coeffAt m a (32*u+4*j.val+2)) (coeffAt m b (32*u+4*j.val+2)))
    (centeredProduct (coeffAt m a (32*u+4*j.val+3)) (coeffAt m b (32*u+4*j.val+3)))

theorem productValues_word (m : Mem) (a b : Addr) (u : Nat) (j : Fin 8) {e : Nat} (he : e<4) :
    vword (productValues m a b u)[j.val] e=
      centeredProduct (coeffAt m a (32*u+4*j.val+e)) (coeffAt m b (32*u+4*j.val+e)) := by
  simp only [productValues,Vector.getElem_ofFn]
  rw [VG.Proof.MlKem.AArch64.vword_ofVWords _ _ _ _ he]
  have h : e=0 ∨ e=1 ∨ e=2 ∨ e=3 := by omega_using [he]
  rcases h with rfl | rfl | rfl | rfl <;> rfl

end VG.Proof.MlDsa.AArch64.Optimized.Inverse

end

end

end

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Optimized.Inverse
open VG VG.AArch64 VG.Spec.MlDsa VG.Proof.MlDsa.Arith

theorem productValues_bound {m : Mem} {a b : Addr} {f g : Poly}
    (hf : PosPolyIs m a f) (hg : PosPolyIs m b g) {u : Nat} (hu : u<8) :
    BankBound (productValues m a b u) 8380417 := by
  intro j e he
  rw [productValues_word _ _ _ _ _ he]
  have hi : 32*u+4*j.val+e<n := by change 32*u+4*j.val+e<256; omega_using [hu, he]
  have h := centeredProduct_bounds _ _ (hf.bound _ hi) (hg.bound _ hi)
  change -8380417≤_ ∧ _≤8380417
  change -8380417≤_ ∧ _≤147168 at h
  omega_using [h]

theorem productValues_field {m : Mem} {a b : Addr} {f g : Poly}
    (hf : PosPolyIs m a f) (hg : PosPolyIs m b g) {u : Nat} (hu : u<8) :
    InnerBankField u (productValues m a b u) (Representation.product true f g) := by
  intro j e he
  rw [productValues_word _ _ _ _ _ he]
  have hi : 32*u+4*j.val+e<n := by change 32*u+4*j.val+e<256; omega_using [hu, he]
  have hs := centeredProduct_scaled _ _ (hf.bound _ hi) (hg.bound _ hi)
  rw [ofInt_nat_eq,ofInt_nat_eq,← polyAt_get _ _ hi,← polyAt_get _ _ hi,hf.value,hg.value] at hs
  have hc : ofInt 4294967296 * montgomeryRInv = 1 := by decide +kernel
  have hv := congrArg (fun x : Zq => x * montgomeryRInv) hs
  rw [Fin.mul_assoc,hc,Fin.mul_one] at hv
  change _ = (Montgomery.scale montgomeryRInv (multiplyNTT f g))[32*u+4*j.val+e]!
  rw [Montgomery.scale_get,mul_get _ _ hi]
  exact hv

end VG.Proof.MlDsa.AArch64.Optimized.Inverse

end

end

/-! ## From `ProductMemoryValues.lean` -/

@[expose] public section

/-! ## From `ProductMemoryField.lean` -/

section

namespace VG.Proof.MlDsa.AArch64.Optimized.Inverse
open VG VG.AArch64 VG.Spec.MlDsa VG.Proof.MlDsa.Arith

theorem local_coordinate (w : Poly) {k : Nat} (hk : k<n) :
    (InverseTraversal.run InverseTraversal.localSchedule w)[k]! =
      (InverseTraversal.run (InverseTraversal.localSlice (k/32)) w)[k]! := by
  exact InverseTraversal.prefix_selected InverseTraversal.localSlice (fun k => k/32) 8
    (fun u hu => InverseTraversal.local_supported ⟨u,hu⟩) w hk (by change k<256 at hk; omega_using [hk])

end VG.Proof.MlDsa.AArch64.Optimized.Inverse

end

end

end

/-! ## From `RawInverseField.lean` -/

@[expose] public section

/-! ## From `InverseRawBankField.lean` -/

section

namespace VG.Proof.MlDsa.AArch64.Optimized.Inverse
open VG VG.AArch64 VG.Spec.MlDsa VG.Proof.MlDsa.Arith

/-- Omitting the final correction retains the exact field result in the
strict signed Barrett interval. -/
theorem rawFinalValues_field (v : Vector (BitVec 128) 8) (w : Poly)
    {u : Nat} (hu : u<8) (hv : BankBound v 268173344) (hf : BankField u v w)
    (i : Fin 8) {e : Nat} (he : e<4) :
    -8380417<(vword (rawFinalValues v)[i.val] e).toInt ∧
      (vword (rawFinalValues v)[i.val] e).toInt<2*8380417 ∧
      ofInt (vword (rawFinalValues v)[i.val] e).toInt=
        (InverseTraversal.run (InverseTraversal.stridedSlice u) w)[4*u+32*i.val+e]! * 16382 := by
  have hp := runValues_final_six 0 6 (by decide) v w hu
    ((stageBound_zero v 268173344).mpr hv) hf
  have hl := foldedStage_field _ _ hu hp.1 hp.2 i he
  rw [rawFinalValues,runValues_split_last]
  refine ⟨hl.1,hl.2.1,?_⟩
  simpa only [← InverseTraversal.run_append,stridedOps_eq hu,
    InverseTraversal.stridedLoc,show 32*i.val+4*u+e=4*u+32*i.val+e by omega_using [],
    show ofInt (16382 : Int)=(16382 : Zq) by decide +kernel] using hl.2.2

end VG.Proof.MlDsa.AArch64.Optimized.Inverse

end

/-! ## From `ProductMemoryCorrect.lean` -/

section

namespace VG.Proof.MlDsa.AArch64.Optimized.Inverse
open VG VG.AArch64 VG.Spec.MlDsa VG.Proof.MlDsa.Arith

theorem positiveReduced_is {m : Mem} {p : Addr} (h : PositiveReduced m p) :
    PosPolyIs m p (polyAt m p) := ⟨h,rfl⟩

end VG.Proof.MlDsa.AArch64.Optimized.Inverse

end
