module

public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.Arithmetic
public import VerifiedGarbage.Proof.MlDsa.AArch64.Arith.Neon.Word
public import VerifiedGarbage.TCB.AArch64.Isa
import VerifiedGarbage.Proof.Framework.Omega

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Optimized
open VG.AArch64
open VG.Spec.MlDsa (q)
open VG.Proof.MlDsa.Arith
open VG.Proof.MlDsa.AArch64.Arith.Neon

theorem reciprocal_word_int {z : Int} (hz : 0 ≤ z) (hz' : z < 8380417) :
    (BitVec.ofInt 32 (reciprocal z)).toInt = reciprocal z := by
  have h := reciprocal_bounds hz hz'
  apply BitVec.toInt_ofInt_eq_self (by decide) <;> omega_using [h]

/-- SQDMULH cannot saturate for an exact nonnegative twiddle reciprocal. -/
theorem sqdmulh_reciprocal (x : BitVec 32) {z : Int} (hz : 0 ≤ z) (hz' : z < 8380417) :
    sqdmulhLane x (BitVec.ofInt 32 (reciprocal z)) =
      some (BitVec.ofInt 32 (x.toInt * reciprocal z / 2147483648)) := by
  have hr := reciprocal_bounds hz hz'
  have hi := reciprocal_word_int hz hz'
  have hn : BitVec.ofInt 32 (reciprocal z) ≠ 0x80000000#32 := by
    intro h
    have he := congrArg BitVec.toInt h
    rw [hi] at he
    change reciprocal z = -2147483648 at he
    omega_using [hr, he]
  simp only [sqdmulhLane, hn, and_false, ite_false]
  rw [hi, Int.shiftRight_eq_div_pow]
  congr 2
  change 2 * x.toInt * reciprocal z / 4294967296 = x.toInt * reciprocal z / 2147483648
  have he : 2 * x.toInt * reciprocal z = 2 * (x.toInt * reciprocal z) := Int.mul_assoc _ _ _
  rw [he]
  omega_using []

/-- Low-word MUL and MLS after SQDMULH; intermediate products may wrap. -/
def fastMulWord (x : BitVec 32) (z : Int) : BitVec 32 :=
  x * BitVec.ofInt 32 z -
    BitVec.ofInt 32 (x.toInt * reciprocal z / 2147483648) * BitVec.ofNat 32 q

theorem fastMulWord_eq (x : BitVec 32) (z : Int) :
    fastMulWord x z = BitVec.ofInt 32 (fastMul x.toInt z) := by
  unfold fastMulWord fastMul
  rw [Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg,
    BitVec.ofInt_mul, BitVec.ofInt_mul, BitVec.ofInt_toInt]
  change x * BitVec.ofInt 32 z -
      BitVec.ofInt 32 (x.toInt * reciprocal z / 2147483648) * 8380417#32 = _
  rw [BitVec.sub_eq_add_neg]
  rfl

theorem fastMulWord_int (x : BitVec 32) (z : Int) :
    (fastMulWord x z).toInt = fastMul x.toInt z := by
  rw [fastMulWord_eq]
  have h := fastMul_bounds (z := z) (BitVec.le_toInt x) (BitVec.toInt_lt (x := x))
  apply BitVec.toInt_ofInt_eq_self (by decide) <;> omega_using [h]

end VG.Proof.MlDsa.AArch64.Optimized
