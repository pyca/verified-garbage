module

public import VerifiedGarbage.Proof.MlDsa.Arith.Representation
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.Residue
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.GetElem
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.Butterfly
import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Framework.PlainSimp

/-! ### `MlDsa.AArch64.Optimized.DotWord`, which this module and modules that import it used -/

section

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Optimized
open VG VG.Spec.MlDsa VG.Proof.MlDsa.Arith

/-- The widening signed product of two vector words. -/
def signedProduct (x z : BitVec 32) : BitVec 64 := x.signExtend 64*z.signExtend 64

def dotInt (a b : Nat → BitVec 32) : Nat → Int
  | 0 => 0
  | n+1 => dotInt a b n + (a n).toInt*(b n).toInt

def dotWord (a b : Nat → BitVec 32) (n : Nat) : BitVec 64 := BitVec.ofInt 64 (dotInt a b n)

theorem dotWord_zero (a b : Nat → BitVec 32) : dotWord a b 0=0 := rfl

theorem dotWord_succ (a b : Nat → BitVec 32) (n : Nat) :
    dotWord a b (n+1)=dotWord a b n+signedProduct (a n) (b n) := by
  rw [dotWord,dotInt,BitVec.ofInt_add,BitVec.ofInt_mul]
  rfl

theorem dotInt_congr (a b a' b' : Nat → BitVec 32) (n : Nat)
    (ha : ∀j<n,a j=a' j) (hb : ∀j<n,b j=b' j) : dotInt a b n=dotInt a' b' n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [dotInt,dotInt,ih (fun j hj => ha j (by omega_using [hj])) (fun j hj => hb j (by omega_using [hj])),
      ha n (by omega_using []),hb n (by omega_using [])]

/-- The factors `j` of a coefficient of a row's products are as `RowReduced` and `LazyReduced`
bound them. -/
structure RowWords (a b : Nat → BitVec 32) (n : Nat) : Prop where
  row : ∀j<n,-(rowBound j*q)≤(a j).toInt ∧ (a j).toInt≤rowBound j*q
  lazy : ∀j<n,-(10*(q : Int))≤(b j).toInt ∧ (b j).toInt≤10*q

theorem mul_bounds {x y A B : Int} (hx : -A≤x ∧ x≤A) (hy : -B≤y ∧ y≤B) :
    -(A*B)≤x*y ∧ x*y≤A*B := by
  have h := Nat.mul_le_mul (show x.natAbs≤A.natAbs by omega) (show y.natAbs≤B.natAbs by omega)
  rw [← Int.natAbs_mul,← Int.natAbs_mul] at h
  have hp := Int.mul_nonneg (show 0≤A by omega) (show 0≤B by omega)
  omega

/-- The first product is at most `100 * q ^ 2` in size and the others `10 * q ^ 2`. -/
theorem dotInt_le (a b : Nat → BitVec 32) (n : Nat) (h : RowWords a b (n+1)) :
    -((100+10*(n : Int))*70231389093889)≤dotInt a b (n+1) ∧
      dotInt a b (n+1)≤(100+10*(n : Int))*70231389093889 := by
  induction n with
  | zero =>
    have hp := mul_bounds (h.row 0 (by decide)) (h.lazy 0 (by decide))
    change -(10*8380417*(10*8380417))≤_ ∧ _≤(10*8380417*(10*8380417) : Int) at hp
    simp only [dotInt]
    omega_using [hp]
  | succ n ih =>
    have hi := ih ⟨fun j hj => h.row j (by omega_using [hj]),fun j hj => h.lazy j (by omega_using [hj])⟩
    have hp := mul_bounds (h.row (n+1) (by omega_using [])) (h.lazy (n+1) (by omega_using []))
    change -(1*8380417*(10*8380417))≤_ ∧ _≤(1*8380417*(10*8380417) : Int) at hp
    rw [dotInt]
    omega_using [hi, hp]

/-- What a row of eight products leaves for the reduction: at most `256 * q ^ 2`. -/
theorem dotInt_bound (a b : Nat → BitVec 32) {n : Nat} (hn : n≤8) (h : RowWords a b n) :
    -17979235608035584≤dotInt a b n ∧ dotInt a b n≤17979235608035584 := by
  cases n with
  | zero => simp only [dotInt]; decide
  | succ n =>
    have hh := dotInt_le a b n h
    omega_using [hh, hn]

theorem dotWord_int (a b : Nat → BitVec 32) {n : Nat} (hn : n≤8) (h : RowWords a b n) :
    (dotWord a b n).toInt=dotInt a b n := by
  have hb := dotInt_bound a b hn h
  apply BitVec.toInt_ofInt_eq_self (by decide) <;> omega_using [hb]

/-- `q⁻¹` modulo `2^32`. -/
def qInv : Nat := 58728449

/-- The Montgomery reduction that subtracts: the high half less that of `m q`, where `m`, the signed
low half times `q⁻¹`, gives `m q` the same low half. -/
def signedRedc (p : BitVec 64) : BitVec 32 :=
  p.extractLsb' 32 32 -
    (BitVec.ofInt 32 ((p.extractLsb' 0 32*BitVec.ofNat 32 qInv).toInt*8380417/2147483648)).sshiftRight 1

theorem signedRedc_int (p : BitVec 64) (hp : -17979235608035584≤p.toInt ∧ p.toInt≤17979235608035584) :
    (signedRedc p).toInt*4294967296=
      p.toInt-(p.extractLsb' 0 32*BitVec.ofNat 32 qInv).toInt*8380417 ∧
    -8380417≤(signedRedc p).toInt ∧ (signedRedc p).toInt<8380417 := by
  have hpn := BitVec.toInt_eq_toNat_cond p
  have hlo : (p.extractLsb' 0 32).toNat=p.toNat%2^32 := by
    rw [BitVec.extractLsb'_toNat,Nat.shiftRight_zero]
  have hhi : (p.extractLsb' 32 32).toNat=p.toNat/2^32 := by
    rw [BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow]
    exact Nat.mod_eq_of_lt (by have := p.isLt; omega_using [this])
  have hm : (p.extractLsb' 0 32*BitVec.ofNat 32 qInv).toNat=p.toNat%2^32*58728449%2^32 := by
    rw [BitVec.toNat_mul,hlo]
    rfl
  have hpl := p.isLt
  unfold signedRedc
  generalize hme : p.extractLsb' 0 32*BitVec.ofNat 32 qInv=m at hm ⊢
  have hmi := BitVec.toInt_eq_toNat_cond m
  have hml := BitVec.le_toInt m
  have hmu := BitVec.toInt_lt (x := m)
  have hd : (BitVec.ofInt 32 (m.toInt*8380417/2147483648)).toInt=m.toInt*8380417/2147483648 := by
    apply BitVec.toInt_ofInt_eq_self (by decide) <;> omega_using [hml, hmu]
  have hs : ((BitVec.ofInt 32 (m.toInt*8380417/2147483648)).sshiftRight 1).toInt=
      m.toInt*8380417/2147483648/2 := by
    rw [BitVec.toInt_sshiftRight,Int.shiftRight_eq_div_pow,hd]
    rfl
  have hhs := BitVec.toInt_eq_toNat_cond (p.extractLsb' 32 32)
  rw [hhi] at hhs
  have hh : (p.extractLsb' 32 32).toInt=p.toInt/4294967296 := by omega_using [hhs, hpn, hpl, hp]
  rw [subWord_int _ _ (by rw [hh,hs]; omega_using [hml, hmu, hp]) (by rw [hh,hs]; omega_using [hml, hmu, hp]),hh,hs]
  -- `m q` and `p` have the same low half.
  have hc : (m.toInt*8380417-p.toInt)%4294967296=0 := by omega_using [hmi, hm, hpn]
  omega_using [hc, hml, hmu, hp]

def signedDot (a b : Nat → BitVec 32) (n : Nat) : BitVec 32 := signedRedc (dotWord a b n)

theorem signedDot_congr (a b a' b' : Nat → BitVec 32) (n : Nat)
    (ha : ∀j<n,a j=a' j) (hb : ∀j<n,b j=b' j) : signedDot a b n=signedDot a' b' n := by
  unfold signedDot dotWord
  rw [dotInt_congr a b a' b' n ha hb]

theorem signedDot_bound (a b : Nat → BitVec 32) {n : Nat} (hn : n≤8) (h : RowWords a b n) :
    -(q : Int)≤(signedDot a b n).toInt ∧ (signedDot a b n).toInt<(q : Int) :=
  (signedRedc_int _ (by rw [dotWord_int a b hn h]; exact dotInt_bound a b hn h)).2

/-- The inverse's final factor R cancels the products' Montgomery factor. -/
theorem signedDot_scaled (a b : Nat → BitVec 32) {n : Nat} (hn : n≤8) (h : RowWords a b n) :
    ofInt (signedDot a b n).toInt*ofInt 4294967296=ofInt (dotInt a b n) := by
  have hw := dotWord_int a b hn h
  have h := (signedRedc_int (dotWord a b n) (by rw [hw]; exact dotInt_bound a b hn h)).1
  rw [hw] at h
  rw [← ofInt_mul]
  unfold signedDot ofInt
  rw [h]
  generalize ((dotWord a b n).extractLsb' 0 32*BitVec.ofNat 32 qInv).toInt=m
  rw [show (dotInt a b n-m*8380417)%(q : Int)=dotInt a b n%(q : Int) by
    change _%(8380417 : Int)=_%(8380417 : Int)
    omega_using []]

end VG.Proof.MlDsa.AArch64.Optimized

end

end

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Optimized
open VG VG.Spec.MlDsa VG.Proof.MlDsa.Arith

def dotPoly (f g : Nat → Poly) (count : Nat) : Poly :=
  ((List.range count).map fun j => multiplyNTT (f j) (g j)).foldl add zero

theorem dotPoly_succ (f g : Nat → Poly) (count : Nat) :
    dotPoly f g (count+1)=add (dotPoly f g count) (multiplyNTT (f count) (g count)) := by
  simp only [dotPoly,List.range_succ,List.map_append,List.map_cons,List.map_nil,
    List.foldl_append,List.foldl_cons,List.foldl_nil]

theorem dotInt_field (a b : Nat → BitVec 32) (f g : Nat → Poly) (count : Nat)
    {i : Nat} (hi : i<n)
    (ha : ∀j<count,ofInt (a j).toInt=(f j)[i]!)
    (hb : ∀j<count,ofInt (b j).toInt=(g j)[i]!) :
    ofInt (dotInt a b count)=(dotPoly f g count)[i]! := by
  induction count with
  | zero =>
    change ofInt 0=zero[i]!
    rw [getElem!_eq zero hi]
    simp only [zero,Vector.getElem_replicate]
    rfl
  | succ count ih =>
    rw [dotInt,ofInt_add,ofInt_mul,dotPoly_succ,add_get _ _ hi,mul_get _ _ hi]
    rw [ih (fun j hj => ha j (by omega_using [hj])) (fun j hj => hb j (by omega_using [hj])),
      ha count (by omega_using []),hb count (by omega_using [])]

theorem signedDot_field (a b : Nat → BitVec 32) (f g : Nat → Poly) {count : Nat}
    (hc : count≤8) (h : RowWords a b count) {i : Nat} (hi : i<n)
    (hf : ∀j<count,ofInt (a j).toInt=(f j)[i]!)
    (hg : ∀j<count,ofInt (b j).toInt=(g j)[i]!) :
    ofInt (signedDot a b count).toInt=(Representation.encode true (dotPoly f g count))[i]! := by
  have hs := signedDot_scaled a b hc h
  rw [dotInt_field a b f g count hi hf hg] at hs
  have heq := congrArg (fun x : Zq => x*montgomeryRInv) hs
  have hinv : ofInt 4294967296*montgomeryRInv=1 := by decide +kernel
  rw [Fin.mul_assoc,hinv,Fin.mul_one] at heq
  change _=(Montgomery.scale montgomeryRInv (dotPoly f g count))[i]!
  rw [Montgomery.scale_get]
  exact heq

end VG.Proof.MlDsa.AArch64.Optimized
