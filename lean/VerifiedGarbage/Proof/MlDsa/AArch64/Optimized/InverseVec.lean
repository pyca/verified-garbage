module

public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.Word
public import VerifiedGarbage.Proof.MlKem.AArch64.Vec
import VerifiedGarbage.Proof.Framework.AArch64.Simd
import VerifiedGarbage.Proof.Framework.GetElem
import VerifiedGarbage.Proof.Framework.InstancePriority
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Framework.PlainSimp
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.Butterfly
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.ResidentUnpackWord
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.Residue


/-! ## MlDsa.AArch64.Optimized.InverseArithmetic -/

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Optimized.Inverse
open VG.Spec.MlDsa
open VG.Proof.MlDsa.Arith

/-- The inverse butterfly reduces only its difference branch. Its sum is
kept in signed form until the final compensated scaling. -/
def pair (a b z : Int) : Int × Int := (a+b, fastMul (a-b) z)

theorem pair_bounds {a b z bound : Int} (hq : 8380417 ≤ bound)
    (hsafe : 2*bound < 2147483648)
    (ha : -bound ≤ a ∧ a ≤ bound) (hb : -bound ≤ b ∧ b ≤ bound) :
    (-2*bound ≤ (pair a b z).1 ∧ (pair a b z).1 ≤ 2*bound) ∧
    (-2*bound ≤ (pair a b z).2 ∧ (pair a b z).2 ≤ 2*bound) := by
  have hm := fastMul_bounds (x := a-b) (z := z) (by omega_using [hsafe, ha, hb]) (by omega_using [hsafe, ha, hb])
  dsimp only [pair]
  omega_using [hq, ha, hb, hm]

theorem pair_word (a b : BitVec 32) (z : Int) {bound : Int}
    (hq : 8380417 ≤ bound) (hsafe : 2*bound < 2147483648)
    (ha : -bound ≤ a.toInt ∧ a.toInt ≤ bound)
    (hb : -bound ≤ b.toInt ∧ b.toInt ≤ bound) :
    (a+b).toInt = (pair a.toInt b.toInt z).1 ∧
    (fastMulWord (a-b) z).toInt = (pair a.toInt b.toInt z).2 := by
  dsimp only [pair]
  constructor
  · exact addWord_int a b (by omega) (by omega_using [hsafe, ha, hb])
  · rw [fastMulWord_int,subWord_int a b (by omega_using [hsafe, ha, hb]) (by omega_using [hsafe, ha, hb])]

/-- The selected final multiplier always leaves its result in (-q,2q),
so sign correction followed by one subtraction is sufficient. -/
def canonical (x : Int) : Int :=
  let a := if x<0 then x+8380417 else x
  if a<8380417 then a else a-8380417

theorem canonical_bounds {x : Int} (hl : -8380417<x) (hh : x<2*8380417) :
    0≤canonical x ∧ canonical x<8380417 := by
  unfold canonical
  split <;> dsimp only <;> split <;> omega_arith

theorem canonical_mod (x : Int) : canonical x % 8380417 = x % 8380417 := by
  unfold canonical
  split <;> dsimp only <;> split <;> omega_using []

theorem canonical_field (x : Int) : ofInt (canonical x) = ofInt x := by
  unfold ofInt
  change Fin.ofNat q (canonical x % 8380417).toNat = Fin.ofNat q (x % 8380417).toNat
  rw [canonical_mod]

end VG.Proof.MlDsa.AArch64.Optimized.Inverse

end

/-! ### `MlDsa.AArch64.Optimized.InverseWord`, which this module and modules that import it used -/

section

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Optimized.Inverse

/-- Exact lane expression of ADD/UMIN: a negative word is a large unsigned one. -/
def raised (x : BitVec 32) : BitVec 32 := BitVec.ofNat 32 (min x.toNat (x+8380417#32).toNat)

/-- Exact lane expression of ADD/UMIN/SUB/UMIN. -/
def canonicalWord (x : BitVec 32) : BitVec 32 :=
  BitVec.ofNat 32 (min (raised x).toNat (raised x-8380417#32).toNat)

def signCorrected (x : BitVec 32) : BitVec 32 :=
  x + (x.sshiftRight 31 &&& 8380417#32)

theorem signCorrected_int (x : BitVec 32) (hl : -8380417<x.toInt)
    (hh : x.toInt<2*8380417) :
    (signCorrected x).toInt = if x.toInt<0 then x.toInt+8380417 else x.toInt := by
  have ht := BitVec.toInt_eq_toNat_cond x
  simp only [signCorrected,ResidentMask.signMask32]
  by_cases hs : x.toNat<2^31
  · rw [ite_eq_left hs]
    simp only [show (0 : BitVec 32) &&& 8380417#32 = 0#32 by decide ]
    have hp : ¬x.toInt<0 := by omega
    rw [ite_eq_right hp]
    have h0 := addWord_int x (0#32) (by change -2147483648≤x.toInt+0; omega_using [hl])
      (by change x.toInt+0<2147483648; omega_using [hh])
    simpa only [show (0#32).toInt=0 by decide,Int.add_zero] using h0
  · rw [ite_eq_right hs]
    simp only [show (-1 : BitVec 32) &&& 8380417#32 = 8380417#32 by decide]
    have hp : x.toInt<0 := by omega
    rw [ite_eq_left hp]
    exact addWord_int _ _ (by change -2147483648≤x.toInt+8380417; omega_using [hl])
      (by change x.toInt+8380417<2147483648; omega_using [hh])

theorem raised_nat (x : BitVec 32) (hl : -8380417<x.toInt) (hh : x.toInt<2*8380417) :
    ((raised x).toNat : Int) = if x.toInt<0 then x.toInt+8380417 else x.toInt := by
  have ht := BitVec.toInt_eq_toNat_cond x
  have hx := x.isLt
  have hm : (raised x).toNat=min x.toNat (x+8380417#32).toNat := by
    unfold raised
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.min_le_left _ _) hx)
  have ha : (x+8380417#32).toNat=(x.toNat+8380417)%2^32 := by rw [BitVec.toNat_add]; rfl
  rw [hm,ha,Nat.min_def]
  split at ht <;> split <;> split <;> omega_arith

theorem min_sub_nat (a : BitVec 32) (ha : a.toNat<2*8380417) :
    (BitVec.ofNat 32 (min a.toNat (a-8380417#32).toNat)).toNat = a.toNat%8380417 := by
  rw [Nat.min_def]
  split <;> bv_omega

theorem canonicalWord_nat (x : BitVec 32) (hl : -8380417<x.toInt)
    (hh : x.toInt<2*8380417) : (canonicalWord x).toNat = (canonical x.toInt).toNat := by
  have he := raised_nat x hl hh
  have hnat : (raised x).toNat<2*8380417 := by split at he <;> omega_arith
  change (BitVec.ofNat 32 (min (raised x).toNat (raised x-8380417#32).toNat)).toNat = _
  rw [min_sub_nat _ hnat]
  have hc := canonical_bounds hl hh
  have hm := canonical_mod x.toInt
  split at he <;> omega_arith

theorem canonicalWord_bounds (x : BitVec 32) (hl : -8380417<x.toInt)
    (hh : x.toInt<2*8380417) : (canonicalWord x).toNat<8380417 := by
  rw [canonicalWord_nat x hl hh]
  have h := canonical_bounds hl hh
  omega_using [h]

theorem canonicalWord_int (x : BitVec 32) (hl : -8380417<x.toInt)
    (hh : x.toInt<2*8380417) : (canonicalWord x).toInt=canonical x.toInt := by
  have hn := canonicalWord_nat x hl hh
  have hb := canonical_bounds hl hh
  have ht := BitVec.toInt_eq_toNat_cond (canonicalWord x)
  omega_using [hn, hb, ht]

theorem canonicalWord_field (x : BitVec 32) (hl : -8380417<x.toInt)
    (hh : x.toInt<2*8380417) : VG.Spec.MlDsa.ofInt (canonicalWord x).toInt=VG.Spec.MlDsa.ofInt x.toInt := by
  rw [canonicalWord_int x hl hh,canonical_field]

end VG.Proof.MlDsa.AArch64.Optimized.Inverse

end

end

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Optimized.Inverse
open VG VG.AArch64
open VG.Proof.MlKem.AArch64 (VChg wp_vop)

theorem umin_word (a b : BitVec 32) :
    (if a.toNat≤b.toNat then a else b) = BitVec.ofNat 32 (min a.toNat b.toNat) := by
  split
  · rw [Nat.min_eq_left (by assumption),BitVec.ofNat_toNat,BitVec.setWidth_eq]
  · rw [Nat.min_eq_right (by omega_arith),BitVec.ofNat_toNat,BitVec.setWidth_eq]

theorem word_and (a b : BitVec 128) (e : Nat) :
    vword (a &&& b) e = vword a e &&& vword b e := by
  simp only [vword,BitVec.extractLsb'_and]

end VG.Proof.MlDsa.AArch64.Optimized.Inverse
