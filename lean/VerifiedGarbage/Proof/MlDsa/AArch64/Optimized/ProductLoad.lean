module
public import VerifiedGarbage.TCB.AArch64.Isa
public import VerifiedGarbage.Impl.MlDsa.AArch64.Optimized.Arithmetic
import VerifiedGarbage.Proof.Framework.AArch64.Reduce
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.ProductWord
public import VerifiedGarbage.Proof.MlKem.AArch64.Vec
import VerifiedGarbage.Proof.MlDsa.AArch64.Arith.Neon.Vec
import VerifiedGarbage.Proof.Framework.AArch64.Simd64
import VerifiedGarbage.Proof.Framework.AArch64.Simd
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.PlainSimp

/-! ### `MlDsa.AArch64.Optimized.ProductVec`, which only this module used -/

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Optimized
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Proof.MlKem.AArch64 (VChg wp_vop)
open VG.Proof.MlDsa.Arith
open VG.Proof.MlDsa.AArch64.Arith.Neon
open VG.Impl.MlDsa.AArch64.Optimized

/-- The constants of the signed reduction: `q`, and its inverse modulo `2^32`. -/
structure ProductConstants (s : State) : Prop where
  qv : s.v .v31 = ofVWords (BitVec.ofNat 32 q) (BitVec.ofNat 32 q)
    (BitVec.ofNat 32 q) (BitVec.ofNat 32 q)
  qiv : s.v .v30 = ofVWords (BitVec.ofNat 32 qInv) (BitVec.ofNat 32 qInv)
    (BitVec.ofNat 32 qInv) (BitVec.ofNat 32 qInv)

theorem ProductConstants.chg {s t : State} (h : ProductConstants s)
    {rs : List VReg} (k : VChg rs s t) (h30 : VReg.v30 ∉ rs) (h31 : VReg.v31 ∉ rs) :
    ProductConstants t := ⟨by rw [k.get _ h31]; exact h.qv, by rw [k.get _ h30]; exact h.qiv⟩

/-- `SQDMULH` by `q`, which cannot saturate. -/
theorem sqdmulh_q (x : BitVec 32) :
    sqdmulhLane x (BitVec.ofNat 32 q)=some (BitVec.ofInt 32 (x.toInt*8380417/2147483648)) := by
  have hn : BitVec.ofNat 32 q≠0x80000000#32 := by decide
  simp only [sqdmulhLane,hn,and_false,ite_false]
  rw [show (BitVec.ofNat 32 q).toInt=8380417 by decide,Int.shiftRight_eq_div_pow]
  congr 2
  change 2*x.toInt*8380417/4294967296=_
  omega_using []

/-- The signed reduction of the four sums `p` in `lo` and `hi`. -/
theorem signedReduce_ok {lo hi r d : VReg} (hlr : lo≠r) (hhr : hi≠r) (hrd : r≠d)
    (r30 : VReg.v30≠r) (r31 : VReg.v31≠r) (d30 : VReg.v30≠d) (d31 : VReg.v31≠d)
    {s : State} {rest : List Instr} {Q : State → Prop}
    (p : Nat → BitVec 64)
    (a₁ : s.v lo=ofVDwords (p 0) (p 1)) (a₂ : s.v hi=ofVDwords (p 2) (p 3))
    (hc : ProductConstants s)
    (k : ∀ t,VChg [r,d] s t → (∀e<4,vword (t.v d) e=signedRedc (p e)) →
      WP isa (.block rest) t Q) :
    WP isa (.block (signedReduce lo hi r d .v30 .v31++rest)) s Q := by
  refine wp_vop (d := r) rfl fun s₁ h₁ => ?_
  have e₁ : s₁.v r=ofVWords ((p 0).extractLsb' 0 32) ((p 1).extractLsb' 0 32)
      ((p 2).extractLsb' 0 32) ((p 3).extractLsb' 0 32) := by
    rw [h₁.v,a₁,a₂]; exact unzip_wide false _ _ _ _
  refine wp_vop (d := d) rfl fun s₂ h₂ => ?_
  have e₂ : s₂.v d=ofVWords ((p 0).extractLsb' 32 32) ((p 1).extractLsb' 32 32)
      ((p 2).extractLsb' 32 32) ((p 3).extractLsb' 32 32) := by
    rw [h₂.v,h₁.get lo hlr,h₁.get hi hhr,a₁,a₂]; exact unzip_wide true _ _ _ _
  have hc₂ : ProductConstants s₂ := (hc.chg h₁.chg (by simpa using r30) (by simpa using r31)).chg h₂.chg
    (by simpa using d30) (by simpa using d31)
  refine wp_vop (d := r) rfl fun s₃ h₃ => ?_
  have hc₃ := hc₂.chg h₃.chg (by simpa using r30) (by simpa using r31)
  let m := fun e => (p e).extractLsb' 0 32*BitVec.ofNat 32 qInv
  have e₃ : s₃.v r=ofVWords (m 0) (m 1) (m 2) (m 3) := by
    rw [h₃.v,h₂.get r hrd,e₁,hc₂.qiv,map2_words]
  let h := fun e => BitVec.ofInt 32 ((m e).toInt*8380417/2147483648)
  have ev : (VOp.sqdmulh r r .v31).eval s₃=some (r,ofVWords (h 0) (h 1) (h 2) (h 3)) := by
    simp only [reduceVOpEval,e₃,hc₃.qv,VG.AArch64.vword_ofVWords _ _ _ _ (by decide : 0<4),
      VG.AArch64.vword_ofVWords _ _ _ _ (by decide : 1<4),VG.AArch64.vword_ofVWords _ _ _ _ (by decide : 2<4),
      VG.AArch64.vword_ofVWords _ _ _ _ (by decide : 3<4),List.getElem_cons_zero,List.getElem_cons_succ,sqdmulh_q]
    rfl
  refine wp_vop ev fun s₄ h₄ => wp_vop (d := r) rfl fun s₅ h₅ => wp_vop (d := d) rfl fun t h₆ => ?_
  refine k t ((((((h₁.chg.trans h₂.chg).trans h₃.chg).trans h₄.chg).trans h₅.chg).trans h₆.chg).mono ?_) ?_
  · intro x hx
    simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at *
    grind only
  · intro e he
    rw [h₆.v,VG.AArch64.vword_map2 _ _ _ he,h₅.get d (Ne.symm hrd),h₄.get d (Ne.symm hrd),h₃.get d (Ne.symm hrd),e₂,h₅.v,
      VG.AArch64.vword_map2 _ _ _ he,h₄.v,VG.AArch64.vword_ofVWords _ _ _ _ he,VG.AArch64.vword_ofVWords _ _ _ _ he]
    rcases (show e=0 ∨ e=1 ∨ e=2 ∨ e=3 by omega_using [he]) with rfl | rfl | rfl | rfl <;> rfl

end VG.Proof.MlDsa.AArch64.Optimized
