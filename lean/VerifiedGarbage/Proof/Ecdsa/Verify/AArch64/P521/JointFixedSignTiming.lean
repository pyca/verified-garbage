module
public import VerifiedGarbage.Proof.Ecdsa.Verify.AArch64.P521.JointFixedEntry
public import VerifiedGarbage.Proof.Weierstrass.AArch64.JacTiming
import VerifiedGarbage.Proof.Framework.RelCTAssoc
import VerifiedGarbage.Proof.Ecdsa.Verify.AArch64.P521.JointFixedChecks
import VerifiedGarbage.Proof.Weierstrass.AArch64.JointFixedTiming
@[expose] public section
namespace VG.Proof.Ecdsa.Verify.AArch64.P521.Joint
open VG VG.AArch64 VG.Impl.Mont VG.Impl.Mont.AArch64 VG.Impl.Weierstrass VG.Impl.Weierstrass.AArch64
open VG.Impl.Ecdsa.AArch64 VG.Impl.Ecdsa.Verify.AArch64 VG.Proof.Mont VG.Proof.Mont.AArch64
open VG.Proof.Weierstrass VG.Proof.Weierstrass.AArch64 Spec.Weierstrass
open VG.Proof.Weierstrass.AArch64.PubNaf
open VG.Proof.Ed25519.AArch64 (read_x)

theorem fixedSign_relCT {C : Curve} {base : Addr} {u j : Nat} {V : List Nat} {E : Nat → Fe C}
 (hL : NafLay P521Joint.K 8192) (_hm : UnitMod C.p (2^(64*P521Joint.K.M.n)))
 (hV : ∀x∈[P521Joint.K.zero,P521Joint.K.E.y],x∈V) (hj : j<577) :
 RelCT isa (fun s t=>FieldPair P521Joint.K.M base 8192 C.p (·∈winSlots P521Joint.K) V E s t ∧
 s.gpr .x19=BitVec.ofNat 64 j ∧ t.gpr .x19=BitVec.ofNat 64 j ∧
 s.mem (off base (P521Joint.KG.bits+j))=FastNaf.byte 7 u j ∧
 t.mem (off base (P521Joint.KG.bits+j))=FastNaf.byte 7 u j)
 (Impl.Weierstrass.AArch64.Joint.signEntry fixedCfg)
 (fun s t=>∃ E',(∀x,x≠P521Joint.K.E.y → E' x=E x) ∧ FieldPair P521Joint.K.M base 8192 C.p (·∈winSlots P521Joint.K) V E' s t) := by
 have sign : RelCT isa (fun s t=>FieldPair P521Joint.K.M base 8192 C.p (·∈winSlots P521Joint.K) V E s t ∧
   s.gpr .x19=BitVec.ofNat 64 j ∧ t.gpr .x19=BitVec.ofNat 64 j ∧
   s.mem (off base (P521Joint.KG.bits+j))=FastNaf.byte 7 u j ∧
   t.mem (off base (P521Joint.KG.bits+j))=FastNaf.byte 7 u j)
   (.block (Naf.signRead P521Joint.KG))
   (fun s t=>FieldPair P521Joint.K.M base 8192 C.p (·∈winSlots P521Joint.K) V E s t ∧
     s.gpr .x3=BitVec.ofNat 64 (nafNegative (FastNaf.byte 7 u j)).toNat ∧
     t.gpr .x3=BitVec.ofNat 64 (nafNegative (FastNaf.byte 7 u j)).toNat) := by
   intro s t ts tt s' t' ⟨hp,s19,t19,sb,tb⟩ es et
   obtain ⟨_,_,xs,vs,ks⟩ := nafSignRead_ok (K:=P521Joint.KG) hp.left.scr (by decide)
     (by change 3304+j<8192; omega_using [hj]) s19 sb
   obtain ⟨_,_,xt,vt,kt⟩ := nafSignRead_ok (K:=P521Joint.KG) hp.right.scr (by decide)
     (by change 3304+j<8192; omega_using [hj]) t19 tb
   obtain ⟨_,rfl⟩ := Exec.det es xs
   obtain ⟨_,rfl⟩ := Exec.det et xt
   have pub : AArch64.Taint.Agree (Taint.ofRegs [.x0,.x19]) s t := by
     refine ⟨hp.sp,fun r hr=>?_⟩
     simp only [Taint.mem_ofRegs,List.mem_cons,List.not_mem_nil,or_false] at hr
     rcases hr with rfl | rfl
     · exact hp.left.scr.x0.trans hp.right.scr.x0.symm
     · exact s19.trans t19.symm
   exact ⟨fixedSign_ct _ _ _ _ _ _ trivial trivial pub es et,
     ⟨hp.left.of_keeps ks (by decide),hp.right.of_keeps kt (by decide),ks.sp.trans (hp.sp.trans kt.sp.symm)⟩,vs,vt⟩
 change RelCT isa _ (.seq (.block (Naf.signRead P521Joint.KG)) _) _
 apply RelCT.seq sign
 apply RelCT.ite
 · intro s t ⟨_,s3,t3⟩
   change some (s.read .x .x3 != 0)=some (t.read .x .x3 != 0)
   rw [read_x,read_x,s3,t3]
 · have neg : RelCT isa (FieldPair P521Joint.K.M base 8192 C.p (·∈winSlots P521Joint.K) V E)
     (.block (Impl.Mont.AArch64.sub P521Joint.K.M P521Joint.K.E.y P521Joint.K.zero P521Joint.K.E.y))
     (FieldPair P521Joint.K.M base 8192 C.p (·∈winSlots P521Joint.K)
       (validAfter [FOp.sub P521Joint.K.E.y P521Joint.K.zero P521Joint.K.E.y] V)
       (runOps [FOp.sub P521Joint.K.E.y P521Joint.K.zero P521Joint.K.E.y] E)) := by
     apply fieldWP_relCT fixedNeg_ct
     intro s hs
     have w := subRaw_ok hL.win.lay hL.al.al hs
       (o:=P521Joint.K.E.y) (a:=P521Joint.K.zero) (b:=P521Joint.K.E.y)
       (by decide) (by simp [FOp.ins,hV P521Joint.K.zero (by simp),hV P521Joint.K.E.y (by simp)])
     exact WP.mono w fun t ⟨kt,it⟩=>⟨it,kt.sp⟩
   exact neg.mono (fun _ _ h=>h.1.1) (fun _ _ h=>⟨_,fun x hx=>by
     simp only [runOps,List.foldl_cons,List.foldl_nil,FOp.run,Fun.update_apply,hx,ite_false],h.sub (fun _ hx=>List.mem_cons_of_mem _ hx)⟩)
 · exact RelCT.block_nil (fun _ _ h=>⟨_,fun _ _=>rfl,h.1.1⟩)
end VG.Proof.Ecdsa.Verify.AArch64.P521.Joint
