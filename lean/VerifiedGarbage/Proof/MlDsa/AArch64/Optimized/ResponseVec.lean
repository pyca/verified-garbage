module

public import VerifiedGarbage.Impl.MlDsa.AArch64.Optimized.Response
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.Arithmetic
public import VerifiedGarbage.Proof.MlKem.AArch64.Vec
import VerifiedGarbage.Proof.Framework.AArch64.Simd
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.PlainSimp
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.Butterfly


/-! ## MlDsa.AArch64.Optimized.ResponseWord -/

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Optimized.Response
open VG VG.AArch64 VG.Spec.MlDsa

def reduceWord (x : BitVec 32) : BitVec 32 :=
  x-(x+4194304#32).sshiftRight 23*8380417#32

theorem reduceWord_eq (x : BitVec 32) (hl : -2*8380417<x.toInt) (hh : x.toInt<3*8380417) :
    reduceWord x=BitVec.ofInt 32 (reduce32 x.toInt) := by
  have hadd : (x+4194304#32).toInt=x.toInt+4194304 := by
    exact addWord_int _ _ (by change -2147483648≤x.toInt+4194304; omega_using [hl])
      (by change x.toInt+4194304<2147483648; omega_using [hh])
  have hshift : BitVec.ofInt 32 ((x.toInt+4194304)/8388608)=(x+4194304#32).sshiftRight 23 := by
    have h := BitVec.toInt_sshiftRight (x := x+4194304#32) (n := 23)
    rw [Int.shiftRight_eq_div_pow,hadd] at h
    change ((x+4194304#32).sshiftRight 23).toInt=(x.toInt+4194304)/8388608 at h
    rw [← h,BitVec.ofInt_toInt]
  unfold reduceWord reduce32
  rw [Int.sub_eq_add_neg,BitVec.ofInt_add,BitVec.ofInt_neg,BitVec.ofInt_mul,BitVec.ofInt_toInt,hshift]
  rw [BitVec.sub_eq_add_neg]
  rfl

theorem reduceWord_int (x : BitVec 32) (hl : -2*8380417<x.toInt) (hh : x.toInt<3*8380417) :
    (reduceWord x).toInt=reduce32 x.toInt := by
  rw [reduceWord_eq x hl hh]
  have h := reduce32_bounds hl hh
  apply BitVec.toInt_ofInt_eq_self (by decide) <;> omega_using [h]

/-- Four-instruction norm check: the accepted interval is exactly (-B,B).
The generous signed bound includes every reduced z, r0 and ct0 lane. -/
theorem norm_interval (x : BitVec 32) (B : Nat)
    (hB : 1≤B) (hB' : B≤524288)
    (hl : -8380417<x.toInt) (hh : x.toInt<8380417) :
    (x+BitVec.ofNat 32 (B-1)).toNat<2*B-1 ↔ -(B:Int)<x.toInt ∧ x.toInt<(B:Int) := by
  have hx := BitVec.toInt_eq_toNat_cond x
  rw [BitVec.toNat_add,BitVec.toNat_ofNat]
  split at hx <;> omega_arith

end VG.Proof.MlDsa.AArch64.Optimized.Response

end

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Optimized.Response
open VG VG.AArch64
open VG.Proof.MlKem.AArch64 (VChg wp_vop vword_mapWords3)

theorem reduce_ok {d : VReg} (h6 : d≠.v6)
    {s : State} {rest : List Instr} {Q : State → Prop}
    (hq : ∀e<4,vword (s.v .v16) e=8380417#32)
    (hc : ∀e<4,vword (s.v .v25) e=4194304#32)
    (k : ∀t,VChg [.v6,d] s t → (∀e<4,vword (t.v d) e=reduceWord (vword (s.v d) e)) →
      WP isa (.block rest) t Q) :
    WP isa (.block (VG.Impl.MlDsa.AArch64.Optimized.Response.reduce d++rest)) s Q := by
  refine wp_vop (d := .v6) rfl fun a ha => wp_vop (d := .v6) rfl fun b hb =>
    wp_vop (d := d) rfl fun t ht => ?_
  refine k t (((ha.chg.trans hb.chg).trans ht.chg).mono ?_) ?_
  · intro r hr
    simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at *
    grind only
  · intro e he
    rw [ht.v,vword_mapWords3 _ _ _ _ he,hb.get d h6,ha.get d h6,
      hb.v,VG.AArch64.vword_map2 _ _ _ he,ha.v,VG.AArch64.vword_map2 _ _ _ he,
      hb.get .v16 (by decide),ha.get .v16 (by decide),hc e he,hq e he]
    rfl

def normMask (x lo width : BitVec 32) : BitVec 32 :=
  if width.toNat≤(x+lo).toNat then -1 else 0

theorem normMask_value {x : BitVec 32} {B : Nat} (hB : 1≤B) (hB' : B≤524288)
    (hl : -8380417<x.toInt) (hh : x.toInt<8380417) :
    normMask x (BitVec.ofNat 32 (B-1)) (BitVec.ofNat 32 (2*B-1))=
      if -(B:Int)<x.toInt ∧ x.toInt<(B:Int) then 0 else -1 := by
  have hn := norm_interval x B hB hB' hl hh
  have hw : (BitVec.ofNat 32 (2*B-1)).toNat=2*B-1 := by
    rw [BitVec.toNat_ofNat]; omega_using [hB']
  unfold normMask
  rw [hw]
  by_cases h : -(B:Int)<x.toInt ∧ x.toInt<(B:Int)
  · rw [ite_eq_left h,ite_eq_right (by have := hn.mpr h; omega_using [hn, h])]
  · rw [ite_eq_right h,ite_eq_left (by have := mt hn.mp h; omega_using [hn, h])]

theorem norm_ok {s : State} {rest : List Instr} {Q : State → Prop}
    (k : ∀t,VChg [.v2,.v31] s t → (∀e<4,vword (t.v .v31) e=
      vword (s.v .v31) e ||| normMask (vword (s.v .v0) e)
        (vword (s.v .v27) e) (vword (s.v .v24) e)) → WP isa (.block rest) t Q) :
    WP isa (.block (VG.Impl.MlDsa.AArch64.Optimized.Response.testNorm++rest)) s Q := by
  refine wp_vop (d := .v2) rfl fun a ha => wp_vop (d := .v2) rfl fun b hb =>
    wp_vop (d := .v31) rfl fun t ht => ?_
  refine k t ((ha.chg.trans hb.chg).trans ht.chg |>.mono ?_) ?_
  · intro r hr
    simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at *
    grind only
  · intro e he
    rw [ht.v]
    simp only [vword,BitVec.extractLsb'_or]
    change vword (b.v .v31) e ||| vword (b.v .v2) e=_
    rw [hb.get .v31 (by decide),ha.get .v31 (by decide),hb.v,VG.AArch64.vword_map2 _ _ _ he,
      ha.get .v24 (by decide),ha.v,VG.AArch64.vword_map2 _ _ _ he]
    simp only [VCmpOp.test,decide_eq_true_eq]
    rfl

end VG.Proof.MlDsa.AArch64.Optimized.Response
