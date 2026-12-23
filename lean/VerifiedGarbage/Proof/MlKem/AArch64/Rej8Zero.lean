module
public import VerifiedGarbage.Proof.MlKem.AArch64.Rej8Prefix
import VerifiedGarbage.Proof.Rc4.AArch64.Vec

/-! # Clear the unwritten suffix after bounded rejection failure -/

@[expose] public section

namespace VG.Proof.MlKem.AArch64.Rej8
open VG VG.AArch64 VG.Proof.MlKem.AArch64 VG.Spec.MlKem VG.Proof.MlKem
open VG.Proof.MlKem.AArch64.Sample (cvW)

def zeroBody : List Instr := [.movz .x .x13 0 0,.str .w .x13 .x3 0,
  .addImm .x .x3 .x3 2,.subImm .x .x4 .x4 1]
def zeroSuffix : Prog isa := .ite (.zero .x .x4) (.block [])
  (.loop (.block zeroBody) (.nonzero .x .x4))

def PrefixZero (m : Mem) (aP : Addr) (L : List Zq) (j : Nat) : Prop :=
  ∀i<j,coeffAtW (cw true) m aP i=if i<L.length then cvW L i else 0

structure ZInv (aP : Addr) (L : List Zq) (s : State) (j : Nat) (u : State) : Prop where
  keep : Keep [.x3,.x4,.x13] s u
  frame : Frame [polyRegion aP] s.mem u.mem
  x3 : u.gpr .x3=cAddr true aP j
  x4 : (u.gpr .x4).toNat=256-j
  coeffs : PrefixZero u.mem aP L j

theorem zeroBody_ok {aP : Addr} {L : List Zq} {s u : State} {j : Nat}
    (hina : ∀i<256,InRegions s.wr (cAddr true aP i) 4)
    (hl : L.length≤j) (hj : j<256) (h : ZInv aP L s j u) :
    WP isa (.block zeroBody) u (ZInv aP L s (j+1)) := by
  refine wp_movz fun a ha ea => wp_strw (a := cAddr true aP j) (by decide)
    (by rw [ha.gpr .x3 (by decide),h.x3,ptr_zero])
    (by rw [ha.wr,h.keep.wr]; exact hina _ hj) fun b hb =>
    wp_addImm (by decide) fun c hc ec => wp_subImm (by decide) fun v hv ev => wp_nil ?_
  have hk := (((ha.keep.trans hb.keep).trans hc.keep).trans hv.keep).mono (rs' := [.x3,.x4,.x13]) (by decide)
  have hm : v.mem=u.mem.writeW (cAddr true aP j) (0 : BitVec 32) := by
    rw [hv.mem,hc.mem,hb.mem,ea,ha.mem]
    rfl
  refine ⟨(h.keep.trans hk).mono (by decide),?_,?_,?_,?_⟩
  · rw [hm]; exact h.frame.writeW (List.mem_singleton_self _) _ (cAddr_contains4 true _ hj)
  · rw [hv.gpr .x3 (by decide),ec,hb.gpr,ha.gpr .x3 (by decide),h.x3,← cAddr_add true aP j 1]
    rfl
  · rw [ev,toNat_sub_n (by rw [hc.gpr .x4 (by decide),hb.gpr,ha.gpr .x4 (by decide),h.x4]; change 1≤256-j; omega_using [hj]),
      hc.gpr .x4 (by decide),hb.gpr,ha.gpr .x4 (by decide),h.x4]
    change 256-j-1=256-(j+1)
    omega_using []
  · intro i hi
    rw [hm,coeffAtW_writeW32 _ _ (show i<256 by omega_using [hj, hi]) hj _ (by decide)]
    by_cases he : j=i
    · rw [ite_eq_left he,ite_eq_right (by omega_using [hl, he])]; rfl
    · rw [ite_eq_right he,ite_eq_right (by omega_using [hi]),h.coeffs i (by omega_using [hi, he])]

theorem zeroSuffix_prefix {aP : Addr} {L : List Zq} {s : State}
    (hina : ∀i<256,InRegions s.wr (cAddr true aP i) 4)
    (hl : L.length≤256) (hc : CoeffsW s.mem aP L)
    (h3 : s.gpr .x3=cAddr true aP L.length) (h4 : (s.gpr .x4).toNat=256-L.length) :
    WP isa zeroSuffix s fun u => Keep [.x3,.x4,.x13] s u ∧
      Frame [polyRegion aP] s.mem u.mem ∧
        CoeffsUpToW true u.mem aP L.length (cvW L) (fun _ => 0) := by
  have zi : ZInv aP L s L.length s :=
    ⟨Keep.refl _ _,Frame.refl _ _,h3,h4,fun i hi => by rw [ite_eq_left hi]; exact hc i hi⟩
  refine WP.ite (s.gpr .x4 == 0) (eval_zero _ _) (fun hz => ?_) (fun hz => ?_)
  · rw [eq_zero_iff,decide_eq_true_eq,h4] at hz
    have he : L.length=256 := by omega_using [hl, hz]
    exact wp_nil ⟨Keep.refl _ _,Frame.refl _ _,fun i hi => zi.coeffs i (by omega_using [hz, hi])⟩
  · rw [eq_zero_iff,decide_eq_false_iff_not,h4] at hz
    have hn : 0<256-L.length := by omega_using [hz]
    refine WP.mono (count_loop hn (fun k u => ZInv aP L s (L.length+k) u)
      (fun k hk u hu => WP.mono (zeroBody_ok hina (by omega_using []) (by omega_using [hk]) hu)
        fun v hv => ⟨hv,by rw [hv.x4]; omega_using [hk]⟩) zi) fun u hu => ?_
    exact ⟨hu.keep,hu.frame,fun i hi => hu.coeffs i (by omega_using [hi])⟩

end VG.Proof.MlKem.AArch64.Rej8
