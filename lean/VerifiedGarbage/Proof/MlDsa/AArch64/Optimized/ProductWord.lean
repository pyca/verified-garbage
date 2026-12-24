module
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.DotField
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.Residue
import VerifiedGarbage.Proof.Framework.PlainSimp

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Optimized
open VG VG.Spec.MlDsa
open VG.Proof.MlDsa.Arith

/-- The signed representative consumed directly by the fused inverse. -/
def centeredProduct (x z : BitVec 32) : BitVec 32 := signedRedc (signedProduct x z)

theorem centeredProduct_dot (x z : BitVec 32) :
    centeredProduct x z=signedDot (fun _ => x) (fun _ => z) 1 := by
  rw [signedDot,dotWord_succ,dotWord_zero,centeredProduct]
  exact congrArg _ (BitVec.zero_add _).symm

theorem lazyWords {x z : BitVec 32} (hx : -(10*(q : Int))≤x.toInt ∧ x.toInt≤10*q)
    (hz : -(10*(q : Int))≤z.toInt ∧ z.toInt≤10*q) : RowWords (fun _ => x) (fun _ => z) 1 :=
  ⟨fun j hj => by rw [Nat.lt_one_iff.mp hj]; exact hx,fun _ _ => hz⟩

theorem centeredProduct_bounds (x z : BitVec 32) (hx : -(10*(q : Int))≤x.toInt ∧ x.toInt≤10*q)
    (hz : -(10*(q : Int))≤z.toInt ∧ z.toInt≤10*q) :
    -(q : Int) ≤ (centeredProduct x z).toInt ∧ (centeredProduct x z).toInt < q := by
  rw [centeredProduct_dot]
  exact signedDot_bound _ _ (by decide) (lazyWords hx hz)

/-- The inverse's final factor R cancels the product's Montgomery factor. -/
theorem centeredProduct_scaled (x z : BitVec 32) (hx : -(10*(q : Int))≤x.toInt ∧ x.toInt≤10*q)
    (hz : -(10*(q : Int))≤z.toInt ∧ z.toInt≤10*q) :
    ofInt (centeredProduct x z).toInt * ofInt 4294967296 = ofInt x.toInt * ofInt z.toInt := by
  rw [centeredProduct_dot,signedDot_scaled _ _ (by decide) (lazyWords hx hz)]
  simp only [dotInt,Int.zero_add,ofInt_mul]

end VG.Proof.MlDsa.AArch64.Optimized
