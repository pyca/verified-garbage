module

public import VerifiedGarbage.Proof.Weierstrass.AArch64.PubNaf.JointFinish
public import VerifiedGarbage.Proof.Ecdsa.Verify.AArch64.P521.JointFixedSource
public import VerifiedGarbage.Proof.Weierstrass.AArch64.PubNaf.JointDigit
public import VerifiedGarbage.Proof.Weierstrass.FastNaf
public import VerifiedGarbage.Proof.Weierstrass.AArch64.WinJStep
import VerifiedGarbage.Proof.Ecdsa.Verify.AArch64.P521.JointFixedEntry
import VerifiedGarbage.Proof.Weierstrass.AArch64.JacTreeStore
import VerifiedGarbage.Proof.Weierstrass.AArch64.NafNeg
import VerifiedGarbage.Proof.Weierstrass.AArch64.JacWindowInvariant
import VerifiedGarbage.Proof.Framework.AArch64.Syms
import VerifiedGarbage.Proof.Weierstrass.AArch64.Unch

@[expose] public section
namespace VG.Proof.Ecdsa.Verify.AArch64.P521.Joint
open VG VG.AArch64 VG.Impl.Mont VG.Impl.Mont.AArch64 VG.Impl.Weierstrass VG.Impl.Weierstrass.AArch64
open VG.Impl.Ecdsa.AArch64 VG.Impl.Ecdsa.Verify.AArch64 VG.Proof.Mont VG.Proof.Mont.AArch64
open VG.Proof.Weierstrass VG.Proof.Weierstrass.AArch64 Spec.Weierstrass
open VG.Proof.Weierstrass.AArch64.PubNaf
open VG.Proof.Ed25519.AArch64 (read_x)
private theorem byteTest : ∀b : BitVec 8,(b.setWidth 64 != 0)=decide (nafMagnitude b≠0) := by decide +kernel

theorem fixedDigit_ok {s₀ s : State} {base T : Addr} {u v j : Nat} {C : Curve} {P G A : Point C}
 (hL : NafLay P521Joint.K 8192)
 (hm : UnitMod C.p (2^(64*P521Joint.K.M.n)))
 (hC : Law C) (hD : AddSpec P521Joint.K C base 8192 P521Joint.add)
 (hG : onCurve C G=true) (hA : onCurve C A=true)
 (hf : NafFixed P521Joint.K C base s₀ P v)
 (h : JointDigitPost P521Joint.K C base 8192 P s₀ s j A)
 (h1 : tmv C P521Joint.K.M.n base s (p521.sl ONEP)=1)
 (source : FixedGenerator C base 8192 G T s)
 (hj : j<577) (hbytes : s.mem (off base (P521Joint.KG.bits+j))=FastNaf.byte 7 u j) :
 WP isa P521Joint.fixedDigit s fun t =>
 JointDigitPost P521Joint.K C base 8192 P s₀ t j (add A (FastNaf.point C G 7 u j)) := by
 let K := P521Joint.K
 let V := winRo K ++ [K.R.x,K.R.y,K.R.z]
 have vs : ∀x∈V,x∈winSlots K := by decide
 have vl : ∀x∈V,wordsVal s.mem base x K.M.n<C.p := by
   intro x hx
   rcases List.mem_append.mp hx with hx | hx
   · exact (h.st.ro hL.win hf).1 x hx
   · exact h.rlt x hx
 have hi := h.st.inv vs vl
 rw [P521Joint.fixedDigit]
 apply WP.seq
 refine WP.mono_syms (nafRead_ok (K:=P521Joint.KG) h.st.scr (by decide)
   (by change 3304+j<8192; omega_using [hj]) h.x19 hbytes .x2) fun a ⟨a2,ka⟩ sa => ?_
 have ia := (hi.of_keeps ka (by decide)).to_tmv
 have kpa : ProgKeep K.M base [] s a := keeps_prog ka (by decide)
 have srca := source.keep kpa sa (by simp) hi.mod.tmp
 have na := h.st.regs hL.win ka (by decide) (by decide)
 have ca := CacheUpTo.ofMem ka.mem h.cache
 have a19 := (ka.gpr .x19 (by decide)).trans h.x19
 have ab : a.mem (off base (P521Joint.KG.bits+j))=FastNaf.byte 7 u j := by rw [ka.mem,hbytes]
 have a1 : tmv C K.M.n base a (p521.sl ONEP)=1 := by unfold tmv; rw [ka.mem]; exact h1
 have az : tmv C K.M.n base a K.zero=0 := by
   unfold tmv
   rw [(na.ro hL.win hf).2,toM_zero]
 refine WP.ite (decide (FastNaf.magnitude 7 u j≠0)) (by
   change some (a.read .x .x2 != 0)=_
   rw [read_x,a2,byteTest]
   have hbmag : nafMagnitude (FastNaf.byte 7 u j)=FastNaf.magnitude 7 u j := FastNaf.byte_magnitude 7 u j
   rw [hbmag]) (fun hn=>?_) (fun hz=>?_)
 · apply WP.seq
   refine WP.mono (fixedEntry_ok hL hm ia (by decide) az a1 srca hj a19 ab a2 (of_decide_eq_true hn))
     fun b ⟨E,kb,ib,jb,zb⟩=>?_
   have rEq : ∀x∈[K.R.x,K.R.y,K.R.z],E x=tmv C K.M.n base a x := by
     intro x hx
     rw [←ib.val x (by apply List.mem_append_right; exact List.mem_append_right _ hx)]
     unfold tmv
     rw [kb.slot hL.win.lay ia.scr (by decide) (vs x (List.mem_append_right _ hx)) (by
       revert x; decide)]
   have ja : InvJ C (E K.R.x) (E K.R.y) (E K.R.z) A := by
     rw [rEq _ (by simp),rEq _ (by simp),rEq _ (by simp)]
     simpa only [tmv,ka.mem] using h.r
   -- `D = R`, then the sum.
   have copyApart : RcbApart K.S K.R K.R K.D := by
     obtain ⟨_,_,_,_,a5,_,_,_⟩ := rcbApart_naf hL.win
     exact a5
   apply WP.seq
   change WP isa (.block (copyPt K.M.n K.D K.R)) b _
   refine WP.mono (copyPointJ_ok hL.win.lay hL.al.al copyApart (by decide) ib (by decide) ja)
     fun d ⟨Ed,kd,id,jd⟩=>?_
   have eE : ∀x∈[K.E.x,K.E.y,K.E.z],Ed x=E x := by
     intro x hx
     have hx' : x ∈ winSlots K := by revert x; decide
     rw [←id.val x (by revert x; decide),←ib.val x (by revert x; decide)]
     rw [kd.slot hL.win.lay ib.scr (by decide) hx' (by revert x; decide)]
   have jE : InvJ C (Ed K.E.x) (Ed K.E.y) (Ed K.E.z) (FastNaf.point C G 7 u j) := by
     rw [eE _ (by simp),eE _ (by simp),eE _ (by simp)]; exact jb
   -- The entry's `Z² = Z³ = 1`.
   have oneV : p521.sl ONEP∈[K.D.x,K.D.y,K.D.z]++(fixedCoords++V) := by decide
   have e1 : Ed (p521.sl ONEP)=1 := by
     rw [←id.val _ oneV]
     rw [kd.slot hL.win.lay ib.scr (by decide) (by decide) (by decide),kb.slot hL.win.lay ia.scr (by decide) (by decide) (by decide)]
     exact a1
   apply WP.seq
   refine WP.mono (copyField_ok hL.win.lay hL.al.al id (o:=K.R.y) (by decide) oneV) fun e ⟨ke,ie⟩=>?_
   apply WP.seq
   refine WP.mono (copyField_ok hL.win.lay hL.al.al ie (o:=K.R.z) (a:=p521.sl ONEP) (by decide)
     (List.mem_cons_of_mem _ oneV)) fun f ⟨kf,if'⟩=>?_
   have kaf : ProgKeep K.M base (winOther K) a f :=
     (kb.mono (by decide)).trans ((kd.mono (by decide)).trans ((progKeep_of_op ke (by decide)).trans (progKeep_of_op kf (by decide))))
   have uf : Unch base (loopW K) a.mem f.mem := kaf.unch
   have nf := na.next hL.win if'.scr ((⟨kaf.gpr,kaf.rd,kaf.wr,kaf.sp⟩ : KeepRegs (clob K.M.n) a f).mono clob_nafClob) uf
   let Ef := Fun.update (Fun.update Ed K.R.y (Ed (p521.sl ONEP))) K.R.z (Fun.update Ed K.R.y (Ed (p521.sl ONEP)) (p521.sl ONEP))
   have eF : ∀x,x≠K.R.y → x≠K.R.z → Ef x=Ed x := fun x hy hz => by
     simp only [Ef,Fun.update_apply,hy,hz,ite_false]
   have ey : Ef K.R.y=1 := by
     change (if K.R.y=K.R.z then _ else if K.R.y=K.R.y then Ed (p521.sl ONEP) else _)=1
     rw [ite_eq_right (by decide),ite_eq_left rfl,e1]
   have ez : Ef K.R.z=1 := by
     change (if K.R.z=K.R.z then (if p521.sl ONEP=K.R.y then _ else Ed (p521.sl ONEP)) else _)=1
     rw [ite_eq_left rfl,ite_eq_right (by decide),e1]
   have eEz : Ef K.E.z=1 := by rw [eF _ (by decide) (by decide),eE _ (by simp),zb]
   refine WP.mono (hD _ Ef f _ _ if' (by decide) (by rw [ey,eEz]; grind) (by rw [ez,eEz]; grind) hA
     (FastNaf.onCurve_point hC hG 7 u j) (by
       rw [eF _ (by decide) (by decide),eF _ (by decide) (by decide),eF _ (by decide) (by decide)]; exact jd) (by
       rw [eF _ (by decide) (by decide),eF _ (by decide) (by decide),eF _ (by decide) (by decide)]; exact jE)) fun t ht =>
     .of_add hL nf ((kaf.gpr _ (x19_not_clob _)).trans a19) (CacheOk.unch hL.win hL.cache ca uf na.scr.nowrap) ht
 · have hm0 : FastNaf.magnitude 7 u j=0 := by simpa only [ne_eq,Classical.not_not] using of_decide_eq_false hz
   have pt : FastNaf.point C G 7 u j=.infinity := by
     rw [FastNaf.point,hm0]
     have h0 : mul 0 G=.infinity := by rw [Spec.Weierstrass.mul]; rfl
     rw [h0]; split <;> rfl
   apply WP.block_nil
   rw [pt,add_infinity]
   exact ⟨na,a19,(by rw [ka.mem]; exact h.rlt),(by simpa only [tmv,ka.mem] using h.r),ca⟩

end VG.Proof.Ecdsa.Verify.AArch64.P521.Joint
