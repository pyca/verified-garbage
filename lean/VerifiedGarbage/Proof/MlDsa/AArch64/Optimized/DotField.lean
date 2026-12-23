module

public import VerifiedGarbage.Proof.MlDsa.Arith.Representation
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.Residue
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.GetElem
import VerifiedGarbage.Proof.Framework.Lit
public import VerifiedGarbage.Proof.MlDsa.AArch64.Arith.Neon.Word
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.ProductWord
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.Butterfly
import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.Arithmetic
import VerifiedGarbage.Proof.Framework.PlainSimp

/-! ### `MlDsa.AArch64.Optimized.DotWord`, which this module and modules that import it used -/

section

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Optimized
open VG VG.Spec.MlDsa VG.Proof.MlDsa.Arith
open VG.Proof.MlDsa.AArch64.Arith.Neon

def dotNat (a b : Nat → BitVec 32) : Nat → Nat
  | 0 => 0
  | n+1 => dotNat a b n + (a n).toNat*(b n).toNat

def dotWord (a b : Nat → BitVec 32) (n : Nat) : BitVec 64 := BitVec.ofNat 64 (dotNat a b n)
def centeredDot (a b : Nat → BitVec 32) (n : Nat) : BitVec 32 := redc (dotWord a b n)-BitVec.ofNat 32 q

theorem dotWord_zero (a b : Nat → BitVec 32) : dotWord a b 0=0 := rfl

theorem dotWord_succ (a b : Nat → BitVec 32) (n : Nat) :
    dotWord a b (n+1)=dotWord a b n+product (a n) (b n) := by
  have hp := congrArg (BitVec.ofNat 64) (product_nat (a n) (b n))
  rw [BitVec.ofNat_toNat] at hp
  rw [dotWord,dotNat,BitVec.ofNat_add,← hp]
  rfl

theorem dotNat_congr (a b a' b' : Nat → BitVec 32) (n : Nat)
    (ha : ∀j<n,a j=a' j) (hb : ∀j<n,b j=b' j) : dotNat a b n=dotNat a' b' n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [dotNat,dotNat,ih (fun j hj => ha j (by omega_using [hj])) (fun j hj => hb j (by omega_using [hj])),
      ha n (by omega_using []),hb n (by omega_using [])]

theorem centeredDot_congr (a b a' b' : Nat → BitVec 32) (n : Nat)
    (ha : ∀j<n,a j=a' j) (hb : ∀j<n,b j=b' j) : centeredDot a b n=centeredDot a' b' n := by
  unfold centeredDot dotWord
  rw [dotNat_congr a b a' b' n ha hb]

theorem dotNat_le (a b : Nat → BitVec 32) (n : Nat)
    (ha : ∀j<n,(a j).toNat<3*q) (hb : ∀j<n,(b j).toNat<3*q) :
    dotNat a b n≤n*(9*q^2-1) := by
  induction n with
  | zero => simp only [dotNat,Nat.zero_mul,Nat.le_refl]
  | succ n ih =>
    have hi := ih (fun j hj => ha j (by omega_using [hj])) (fun j hj => hb j (by omega_using [hj]))
    have hp := product_lt_nine_q2 (ha n (by omega_using [])) (hb n (by omega_using []))
    simp only [dotNat,Nat.succ_mul]
    exact Nat.add_le_add hi (by omega_using [hp])

theorem dotNat_lt_qR (a b : Nat → BitVec 32) {n : Nat} (hn : n≤8)
    (ha : ∀j<n,(a j).toNat<3*q) (hb : ∀j<n,(b j).toNat<3*q) :
    dotNat a b n<q*2^32 := by
  have h := dotNat_le a b n ha hb
  have hc : 8*(9*q^2-1)<q*2^32 := by decide
  exact Nat.lt_of_le_of_lt (Nat.le_trans h (Nat.mul_le_mul_right _ hn)) hc

theorem dotWord_nat (a b : Nat → BitVec 32) {n : Nat} (hn : n≤8)
    (ha : ∀j<n,(a j).toNat<3*q) (hb : ∀j<n,(b j).toNat<3*q) :
    (dotWord a b n).toNat=dotNat a b n := by
  have h := dotNat_lt_qR a b hn ha hb
  rw [dotWord,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (Nat.lt_trans h (by decide))]

theorem centeredDot_int (a b : Nat → BitVec 32) {n : Nat} (hn : n≤8)
    (ha : ∀j<n,(a j).toNat<3*q) (hb : ∀j<n,(b j).toNat<3*q) :
    (centeredDot a b n).toInt=(mont (dotNat a b n) : Int)-q := by
  have hw := dotWord_nat a b hn ha hb
  have hr := redc_nat (dotWord a b n) (by rw [hw]; exact dotNat_lt_qR a b hn ha hb)
  rw [hw] at hr
  have hbnd := mont_lt (dotNat_lt_qR a b hn ha hb)
  unfold centeredDot
  rw [centeredWord_int _ (by rw [hr]; exact hbnd),hr]
  rfl

/-- `q⁻¹` modulo `2^32`. -/
def qInv : Nat := 58728449

/-- The Montgomery reduction that subtracts: the high half less that of `m q`, where `m`, the signed
low half times `q⁻¹`, gives `m q` the same low half. -/
def signedRedc (p : BitVec 64) : BitVec 32 :=
  p.extractLsb' 32 32 -
    (BitVec.ofInt 32 ((p.extractLsb' 0 32*BitVec.ofNat 32 qInv).toInt*8380417/2147483648)).sshiftRight 1

theorem signedRedc_int (p : BitVec 64) (hp : p.toNat<q*2^30) :
    (signedRedc p).toInt*4294967296=
      p.toNat-(p.extractLsb' 0 32*BitVec.ofNat 32 qInv).toInt*8380417 ∧
    -8380417≤(signedRedc p).toInt ∧ (signedRedc p).toInt<8380417 := by
  have hlo : (p.extractLsb' 0 32).toNat=p.toNat%2^32 := by
    rw [BitVec.extractLsb'_toNat,Nat.shiftRight_zero]
  have hhi : (p.extractLsb' 32 32).toNat=p.toNat/2^32 := by
    rw [BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow]
    exact Nat.mod_eq_of_lt (by have := p.isLt; omega_using [this])
  have hm : (p.extractLsb' 0 32*BitVec.ofNat 32 qInv).toNat=p.toNat%2^32*58728449%2^32 := by
    rw [BitVec.toNat_mul,hlo]
    rfl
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
  have hq : p.toNat<8380417*1073741824 := hp
  have hhs := BitVec.toInt_eq_toNat_cond (p.extractLsb' 32 32)
  rw [hhi] at hhs
  have hh : (p.extractLsb' 32 32).toInt=((p.toNat/4294967296 : Nat) : Int) := by omega_using [hhs, hq]
  rw [subWord_int _ _ (by rw [hh,hs]; omega_using [hml, hmu, hq]) (by rw [hh,hs]; omega_using [hml, hmu, hq]),hh,hs]
  -- `m q` and `p` have the same low half.
  have hc : (m.toInt*8380417-p.toNat)%4294967296=0 := by omega_using [hmi, hm]
  omega_using [hc, hml, hmu, hq]

def signedDot (a b : Nat → BitVec 32) (n : Nat) : BitVec 32 := signedRedc (dotWord a b n)

theorem signedDot_congr (a b a' b' : Nat → BitVec 32) (n : Nat)
    (ha : ∀j<n,a j=a' j) (hb : ∀j<n,b j=b' j) : signedDot a b n=signedDot a' b' n := by
  unfold signedDot dotWord
  rw [dotNat_congr a b a' b' n ha hb]

theorem dotNat_lt_quarter (a b : Nat → BitVec 32) {n : Nat} (hn : n≤8)
    (ha : ∀j<n,(a j).toNat<3*q) (hb : ∀j<n,(b j).toNat<3*q) :
    dotNat a b n<q*2^30 := by
  have h := dotNat_le a b n ha hb
  have hc : 8*(9*q^2-1)<q*2^30 := by decide
  exact Nat.lt_of_le_of_lt (Nat.le_trans h (Nat.mul_le_mul_right _ hn)) hc

theorem signedDot_bound (a b : Nat → BitVec 32) {n : Nat} (hn : n≤8)
    (ha : ∀j<n,(a j).toNat<3*q) (hb : ∀j<n,(b j).toNat<3*q) :
    -(q : Int)≤(signedDot a b n).toInt ∧ (signedDot a b n).toInt<(q : Int) :=
  (signedRedc_int _ (by rw [dotWord_nat a b hn ha hb]; exact dotNat_lt_quarter a b hn ha hb)).2

theorem signedDot_scaled (a b : Nat → BitVec 32) {n : Nat} (hn : n≤8)
    (ha : ∀j<n,(a j).toNat<3*q) (hb : ∀j<n,(b j).toNat<3*q) :
    ofInt (signedDot a b n).toInt*ofInt 4294967296=ofInt (dotNat a b n : Int) := by
  have hw := dotWord_nat a b hn ha hb
  have h := (signedRedc_int (dotWord a b n) (by rw [hw]; exact dotNat_lt_quarter a b hn ha hb)).1
  rw [hw] at h
  rw [← ofInt_mul]
  unfold signedDot ofInt
  rw [h]
  generalize ((dotWord a b n).extractLsb' 0 32*BitVec.ofNat 32 qInv).toInt=m
  rw [show ((dotNat a b n : Int)-m*8380417)%(q : Int)=(dotNat a b n : Int)%(q : Int) by
    change _%(8380417 : Int)=_%(8380417 : Int)
    omega_using []]

theorem centeredDot_bound (a b : Nat → BitVec 32) {n : Nat} (hn : n≤8)
    (ha : ∀j<n,(a j).toNat<3*q) (hb : ∀j<n,(b j).toNat<3*q) :
    -(q : Int)≤(centeredDot a b n).toInt ∧ (centeredDot a b n).toInt<(q : Int) := by
  rw [centeredDot_int a b hn ha hb]
  have h := mont_lt (dotNat_lt_qR a b hn ha hb)
  omega_using [h]

theorem centeredDot_scaled (a b : Nat → BitVec 32) {n : Nat} (hn : n≤8)
    (ha : ∀j<n,(a j).toNat<3*q) (hb : ∀j<n,(b j).toNat<3*q) :
    ofInt (centeredDot a b n).toInt*ofInt 4294967296=ofInt (dotNat a b n : Int) := by
  rw [centeredDot_int a b hn ha hb,centeredMont_scaled]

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

theorem dotNat_field (a b : Nat → BitVec 32) (f g : Nat → Poly) (count : Nat)
    {i : Nat} (hi : i<n)
    (ha : ∀j<count,ofInt ((a j).toNat : Int)=(f j)[i]!)
    (hb : ∀j<count,ofInt ((b j).toNat : Int)=(g j)[i]!) :
    ofInt (dotNat a b count : Int)=(dotPoly f g count)[i]! := by
  induction count with
  | zero =>
    change ofInt 0=zero[i]!
    rw [getElem!_eq zero hi]
    simp only [zero,Vector.getElem_replicate]
    rfl
  | succ count ih =>
    rw [dotNat,Int.natCast_add,ofInt_add,Int.natCast_mul,ofInt_mul,
      dotPoly_succ,add_get _ _ hi,mul_get _ _ hi]
    rw [ih (fun j hj => ha j (by omega_using [hj])) (fun j hj => hb j (by omega_using [hj])),
      ha count (by omega_using []),hb count (by omega_using [])]

theorem centeredDot_field (a b : Nat → BitVec 32) (f g : Nat → Poly) {count : Nat}
    (hc : count≤8) (ha : ∀j<count,(a j).toNat<3*q) (hb : ∀j<count,(b j).toNat<3*q)
    {i : Nat} (hi : i<n)
    (hf : ∀j<count,ofInt ((a j).toNat : Int)=(f j)[i]!)
    (hg : ∀j<count,ofInt ((b j).toNat : Int)=(g j)[i]!) :
    ofInt (centeredDot a b count).toInt=(Representation.encode true (dotPoly f g count))[i]! := by
  have hs := centeredDot_scaled a b hc ha hb
  rw [dotNat_field a b f g count hi hf hg] at hs
  have heq := congrArg (fun x : Zq => x*montgomeryRInv) hs
  have hinv : ofInt 4294967296*montgomeryRInv=1 := by decide +kernel
  rw [Fin.mul_assoc,hinv,Fin.mul_one] at heq
  change _=(Montgomery.scale montgomeryRInv (dotPoly f g count))[i]!
  rw [Montgomery.scale_get]
  exact heq

theorem signedDot_field (a b : Nat → BitVec 32) (f g : Nat → Poly) {count : Nat}
    (hc : count≤8) (ha : ∀j<count,(a j).toNat<3*q) (hb : ∀j<count,(b j).toNat<3*q)
    {i : Nat} (hi : i<n)
    (hf : ∀j<count,ofInt ((a j).toNat : Int)=(f j)[i]!)
    (hg : ∀j<count,ofInt ((b j).toNat : Int)=(g j)[i]!) :
    ofInt (signedDot a b count).toInt=(Representation.encode true (dotPoly f g count))[i]! := by
  have hs := signedDot_scaled a b hc ha hb
  rw [dotNat_field a b f g count hi hf hg] at hs
  have heq := congrArg (fun x : Zq => x*montgomeryRInv) hs
  have hinv : ofInt 4294967296*montgomeryRInv=1 := by decide +kernel
  rw [Fin.mul_assoc,hinv,Fin.mul_one] at heq
  change _=(Montgomery.scale montgomeryRInv (dotPoly f g count))[i]!
  rw [Montgomery.scale_get]
  exact heq

end VG.Proof.MlDsa.AArch64.Optimized
