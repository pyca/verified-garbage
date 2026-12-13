module

public import VerifiedGarbage.Impl.AesGcm.X86_64.Contiguous
public import VerifiedGarbage.Proof.AesGcm.X86_64.ContiguousBulk
public import VerifiedGarbage.Proof.AesGcm.X86_64.Short.Finish
import VerifiedGarbage.Proof.AesGcm.X86_64.Absorb
import VerifiedGarbage.Proof.AesGcm.X86_64.Arith
import VerifiedGarbage.Proof.AesGcm.X86_64.Callee
import VerifiedGarbage.Proof.AesGcm.X86_64.CryptOk
import VerifiedGarbage.Proof.AesGcm.X86_64.DirectGather.Whole
import VerifiedGarbage.Proof.AesGcm.X86_64.Env
import VerifiedGarbage.Proof.AesGcm.X86_64.Fast.TailCT
import VerifiedGarbage.Proof.AesGcm.X86_64.Fn
import VerifiedGarbage.Proof.AesGcm.X86_64.Ghash1
import VerifiedGarbage.Proof.AesGcm.X86_64.OneBlocks.Facts
import VerifiedGarbage.Proof.AesGcm.X86_64.Run
import VerifiedGarbage.Proof.AesGcm.X86_64.Short.SealFin
import VerifiedGarbage.Proof.AesGcm.X86_64.Split.Body
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.X86_64.Exec
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
import VerifiedGarbage.Proof.Gcm.StreamTo
meta import VerifiedGarbage.Impl.AesGcm.X86_64.Contiguous

/-! Counter and authentication calls for CPUs without a fused bulk loop. -/
@[expose] public section
namespace VG.Proof.AesGcm.X86_64.ContiguousSeal
open VG VG.X86_64 VG.X86_64.RegUpd VG.Impl.AesGcm.X86_64
open VG.Proof.Gcm.X86_64.Stitch (CtxMode)
open VG.Spec.Gcm (blocksAt blockAt ctr32 ctxH ctxCiph ghashFrom inc32)
open Split (SealRegions)

theorem inputData {M : CtxMode} {Ctx W SP S D : Addr} {R n : Nat} {s : State}
    (h : SealRegions M Ctx W SP D S R n n s) : DataOk (W+16#64) W SP s S n :=
  ⟨h.srcCov,h.data.ok.lt,h.sWrap,h.sW.sub_right (Lay.wSub (by decide)),h.sW,
   h.ks.sub_left (below_sub (by decide) (by decide))⟩

theorem ctrArgs_ok {M : CtxMode} {Ctx W SP S D : Addr} {R n q : Nat} {s : State}
    (h : SealRegions M Ctx W SP D S R n n s) (hq : 16*q≤n)
    (qreg : s.gpr .rax = BitVec.ofNat 64 q)
    (read : InRegions (s.rd++s.wr) (SP+8#64) 8) (src : s.mem.readW (SP+8#64) 64 = S)
    (dst : s.mem.readW (W+200#64) 64 = D) :
    WP isa (.block Contiguous.ctrArgs) s fun t =>
      (∀ z ∈ calleeSaved, t.gpr z = s.gpr z) ∧ t.rd=s.rd ∧ t.wr=s.wr ∧ t.mem=s.mem ∧
      CtrToCall t Ctx (cbA W) S D (W+448#64) R q := by
  have e := h.env
  have rr := h.rounds.1
  have rd := e.perm.wR (show 176+8 ≤ 2560 by decide)
  have dd := e.perm.wR (show 200+8 ≤ 2560 by decide)
  have x := inputData h
  have geo : S=D ∨ (⟨S,16*q⟩ : Region).Disjoint ⟨D,16*q⟩ :=
    h.sD.imp id (fun u => (u.sub_left (Region.sub_prefix hq)).sub_right (Region.sub_prefix hq))
  unfold Contiguous.ctrArgs
  apply WP.of_runBlock
  refine ⟨_, by xrun [Contiguous.src,e.rsp,e.r15,read,src,dst,rd,dd,rr], ?_⟩
  generalize hb : (State.setReg _ .r9 _) = t
  have keep (z : Reg) (hz : z ∈ calleeSaved) : t.gpr z = s.gpr z := by
    subst t
    simp only [calleeSaved,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [gpr_setReg]
  refine ⟨keep, by subst t; rfl, by subst t; rfl, by subst t; rfl, ?_⟩
  have et := e.of_saved keep (by subst t; rfl) (by subst t; rfl)
  apply DirectGather.ctrCallArgs (offset:=448) (by decide) h.lay et
    ((x.take hq).of_eq (by subst t; rfl) (by subst t; rfl))
    ((h.data.take hq).of_eq (by subst t; rfl) (by subst t; rfl)) geo h.rounds.2
  all_goals subst t; simp [gpr_setReg, e.r13, e.r14, bScrO, qreg]

theorem hashArgs_ok {Ctx W SP D : Addr} {n : Nat} {s : State}
    (L : Lay Ctx (W+16#64) W SP) (e : Env Ctx (W+16#64) W SP s)
    (d : DataW Ctx (W+16#64) W SP s D n)
    (dst : s.mem.readW (W+200#64) 64 = D) (len : s.mem.readW (W+208#64) 64 = BitVec.ofNat 64 n) :
    WP isa (.block Contiguous.hashArgs) s fun t =>
      (∀ z ∈ calleeSaved, t.gpr z = s.gpr z) ∧ t.rd=s.rd ∧ t.wr=s.wr ∧ t.mem=s.mem ∧
      GhCall t (Ctx+240#64) (yA W) D (W+448#64) (n/16) := by
  have rr := e.perm.wR (show 208+8 ≤ 2560 by decide)
  have dd := e.perm.wR (show 200+8 ≤ 2560 by decide)
  have shift := shr4 n d.ok.lt
  have q : 16*(n/16)≤n := Nat.mul_div_le _ _
  have buf := d.take q
  unfold Contiguous.hashArgs
  apply WP.of_runBlock
  refine ⟨_, by xrun [e.r15,rr,dd,dst,len,shift], ?_⟩
  generalize hb : (State.setReg _ .r8 _) = t
  have keep (z : Reg) (hz : z ∈ calleeSaved) : t.gpr z = s.gpr z := by
    subst t
    simp only [calleeSaved,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [gpr_setReg, gpr_setFlags]
  have sp := (keep _ (by decide)).trans e.rsp
  refine ⟨keep, by subst t; rfl, by subst t; rfl, by subst t; rfl, ?_⟩
  refine ⟨?_,?_,?_,?_,?_,buf.ok.lt,L.ctx_st (by decide) (by decide),L.ctx_w (by decide) (by decide),
    (buf.ok.st.sub_right (Lay.stSub (by decide))).symm,L.st_w (by decide) (.inr ⟨by decide,by decide⟩),
    buf.ok.w.sub_right (Lay.wSub (by decide)),?_,?_,?_,?_,?_,?_⟩
  · subst t; simp [gpr_setReg, gpr_setFlags, e.r13]
  · subst t; simp [gpr_setReg, gpr_setFlags, e.r14]
  · subst t; simp [gpr_setReg, gpr_setFlags]
  · subst t; simp [gpr_setReg]
  · subst t; simp [gpr_setReg, bScrO]
  · rw [sp]; exact L.stk_ctx (by decide)
  · rw [sp]; exact L.stk_st (by decide)
  · rw [sp]; exact buf.ok.stk
  · rw [sp]; exact L.stk_w (by decide)
  · subst t; exact covers_cons (e.perm.ctxC (by decide)) (covers_cons buf.ok.rd
      (covers_cons (covers_left (e.perm.stC (by decide))) (covers_left (e.perm.wC (by decide)))))
  · subst t; exact covers_cons (e.perm.stC (by decide)) (e.perm.wC (by decide))

theorem deferredCtr_ok {M : CtxMode} (ctr : Proof.Aes.X86_64.Ctr32ToImpl)
    {Ctx W SP D S : Addr} {R n : Nat} {s : State}
    (h : SealRegions M Ctx W SP D S R n n s) (qreg : s.gpr .rax = BitVec.ofNat 64 (n/16))
    (read : InRegions (s.rd++s.wr) (SP+8#64) 8) (src : s.mem.readW (SP+8#64) 64 = S)
    (dst : s.mem.readW (W+200#64) 64 = D) :
    WP isa (.seq (.block Contiguous.ctrArgs) (Contiguous.call ⟨ctr.callee.name,ctr.callee.code⟩)) s fun t =>
      (∀ z ∈ calleeSaved, t.gpr z = s.gpr z) ∧ t.rd=s.rd ∧ t.wr=s.wr ∧
      Frame (obFrame (W+16#64) W SP D (n/16)) s.mem t.mem ∧ BlocksResult Ctx W R S D (n/16) s t false := by
  let q := n/16
  have hq : 16*q ≤ n := Nat.mul_div_le _ _
  have Dq := h.data.take hq
  have kS : Region.Sub (below SP 8) (below SP 24) := below_sub (by decide) (by decide)
  have L := h.lay
  unfold Contiguous.call
  refine WP.seq ((ctrArgs_ok h hq qreg read src dst).mono fun u ⟨gu,ru,wu,mu,c⟩ => ?_)
  refine (ctrTo_call ctr c).mono fun v hc => ?_
  have eu := h.env.of_saved gu ru wu
  have ctrframe := hc.frame
  rw [eu.rsp,mu] at ctrframe
  have cf : Frame (obFrame (W+16#64) W SP D q) s.mem v.mem := by
    refine ctrframe.sub fun r hr => ?_
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl
    · exact ⟨_,List.mem_cons_self ..,fun _ hx => hx⟩
    · exact ⟨⟨D,q*16⟩,by simp [obFrame],Region.sub_prefix (by omega_arith)⟩
    · exact ⟨⟨W+448#64,2112⟩,by simp [obFrame],Region.sub_prefix (by decide)⟩
    · exact ⟨below SP 24,by simp [obFrame],kS⟩
  have cy : (⟨yA W,16⟩ : Region).Disjoint ⟨cbA W,16⟩ := Offset.disjoint (W+16#64) (.inl (by decide)) (by decide) (by decide)
  have y : blockAt v.mem (yA W) = blockAt s.mem (yA W) := by
    apply blockAt_frame ctrframe
    intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl
    · exact cy
    · exact (Dq.ok.st.sub_right (Lay.stSub (by decide))).symm
    · exact L.st_w (by decide) (.inr ⟨by decide,by decide⟩)
    · exact (L.stk_st (by decide)).symm
  exact ⟨fun r hr => (hc.saved r hr).trans (gu r hr),hc.rd.trans ru,hc.wr.trans wu,cf,by simpa only [mu,q,ctxCiph] using hc.out,
    by simpa only [mu] using hc.ctr,y⟩

theorem separate_ok {M : CtxMode} (ctr : Proof.Aes.X86_64.Ctr32ToImpl) (gh : GhashImpl)
    {Ctx W SP D S : Addr} {R n : Nat} {s : State}
    (h : SealRegions M Ctx W SP D S R n n s) (qreg : s.gpr .rax = BitVec.ofNat 64 (n/16))
    (read : InRegions (s.rd++s.wr) (SP+8#64) 8) (src : s.mem.readW (SP+8#64) 64 = S)
    (dst : s.mem.readW (W+200#64) 64 = D) (len : s.mem.readW (W+208#64) 64 = BitVec.ofNat 64 n) :
    WP isa (Contiguous.separate ⟨ctr.callee.name,ctr.callee.code⟩ gh.fn) s fun t =>
      (∀ z ∈ calleeSaved, t.gpr z = s.gpr z) ∧ t.rd=s.rd ∧ t.wr=s.wr ∧
      Frame (obFrame (W+16#64) W SP D (n/16)) s.mem t.mem ∧ BlocksResult Ctx W R S D (n/16) s t := by
  let q := n/16
  have hq : 16*q ≤ n := Nat.mul_div_le _ _
  have Dq := h.data.take hq
  have dW := Dq.ok.w
  have kS : Region.Sub (below SP 8) (below SP 24) := below_sub (by decide) (by decide)
  have kW := h.kw
  have L := h.lay
  unfold Contiguous.separate
  refine WP.seq ((WP.seq_iff.mp (deferredCtr_ok ctr h qreg read src dst)).mono fun u hu => WP.seq (hu.mono ?_))
  rintro v ⟨gv,rv,wv,cf,out,count,y⟩
  change blockAt v.mem (yA W)=blockAt s.mem (yA W) at y
  have ev := h.env.of_saved gv rv wv
  have full := h.data.of_eq rv wv
  have slot {j : Nat} (lo : 176≤j) (hi : j+8≤240) :=
    cf.readW (w:=64) (r:=⟨W+BitVec.ofNat 64 j,8⟩) (Region.contains_self _ _) (ob_slots L h.data.ok.w (by omega_arith : q*16≤n) kW lo hi) (by decide)
  have dj := (slot (by decide : 176≤200) (by decide)).trans dst
  have nj := (slot (by decide : 176≤208) (by decide)).trans len
  have hHash := hashArgs_ok L ev full dj nj
  refine WP.seq (hHash.mono fun x ⟨gx,rx,wx,mx,a⟩ => ?_)
  refine (gh_call gh a).mono fun t hh => ?_
  have ex := ev.of_saved gx rx wx
  have hashframe := hh.frame
  rw [ex.rsp,mx] at hashframe
  have hf : Frame (obFrame (W+16#64) W SP D q) v.mem t.mem := by
    refine hashframe.sub fun r hr => ?_
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl
    · exact ⟨⟨yA W,16⟩, by simp [obFrame,yA],fun _ hx => hx⟩
    · exact ⟨⟨W+448#64,2112⟩,by simp [obFrame],Region.sub_prefix (by decide)⟩
    · exact ⟨below SP 24,by simp [obFrame],kS⟩
  have hk : blockAt v.mem (Ctx+240#64) = blockAt s.mem (Ctx+240#64) := by
    apply blockAt_frame cf
    intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl
    · exact L.ctx_st (by decide) (by decide)
    · exact L.ctx_st (by decide) (by decide)
    · exact (h.data.ctx.sub_left (Lay.ctxSub (by decide))).sub_right (Region.sub_prefix (by omega_arith))
    · exact L.ctx_w (by decide) (by decide)
    · exact (h.kM.sub_right (Offset.sub_base _ (show 240+16≤M.len from M.ge))).symm
  have cy : (⟨yA W,16⟩ : Region).Disjoint ⟨cbA W,16⟩ := Offset.disjoint (W+16#64) (.inl (by decide)) (by decide) (by decide)
  have db : blocksAt t.mem D q = blocksAt v.mem D q := by
    apply blocksAt_frame hashframe _ (by have := Dq.ok.lt; omega_arith)
    intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl
    · exact Dq.ok.st.sub_right (Lay.stSub (by decide))
    · exact dW.sub_right (Lay.wSub (by decide))
    · exact Dq.ok.stk.symm
  have cb : blockAt t.mem (cbA W) = blockAt v.mem (cbA W) := by
    apply blockAt_frame hashframe
    intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl
    · exact cy.symm
    · exact L.st_w (by decide) (.inr ⟨by decide,by decide⟩)
    · exact (L.stk_st (by decide)).symm
  refine ⟨fun z hz => (hh.saved z hz).trans ((gx z hz).trans (gv z hz)),
    hh.rd.trans (rx.trans rv),hh.wr.trans (wx.trans wv),cf.trans hf,db.trans out,cb.trans count,?_⟩
  · rw [show blocksAt t.mem D (n/16) = blocksAt v.mem D (n/16) from db]
    change _ = ghashFrom (blockAt s.mem (Ctx+240#64)) _ _
    simpa only [mx,hk,y,↓reduceIte] using hh.out

theorem separate_bulk_ok {M : CtxMode} (ctr : Proof.Aes.X86_64.Ctr32ToImpl) (gh : GhashImpl) {Ctx W SP S D : Addr} {R n : Nat} {s : State}
    (h : SealRegions M Ctx W SP D S R n n s) (ob : ObPre M Ctx W SP R D n s)
    (src : s.mem.readW (SP+8#64) 64 = S) (slot : InRegions (s.rd++s.wr) (SP+8#64) 8)
    (apart : (⟨SP+8#64,8⟩ : Region).Disjoint ⟨W,2560⟩) :
    WP isa (Contiguous.bulk (Contiguous.separate ⟨ctr.callee.name,ctr.callee.code⟩ gh.fn)) s fun t =>
      ObPost Ctx W SP D n s t ∧ BlocksResult Ctx W R S D (n/16) s t := by
  exact bulk_ok (hash:=true) _ (separate_ok ctr gh) h ob src slot apart

end VG.Proof.AesGcm.X86_64.ContiguousSeal

end

/-! Finish a contiguous payload from the original source buffer. -/
@[expose] public section
namespace VG.Proof.AesGcm.X86_64.ContiguousSeal
open VG VG.X86_64 VG.X86_64.RegUpd VG.Impl.AesGcm.X86_64
open VG.Spec.Aes (bytesAt)
open VG.Spec.Gcm (Block blockAt)
open VG.WriteBytes

theorem tailPtr_ok {Ctx W SP S : Addr} {n r : Nat} {s : State}
    (env : Env Ctx (W+16#64) W SP s) (slot : InRegions (s.rd++s.wr) (SP+8#64) 8)
    (src : s.mem.readW (SP+8#64) 64=S)
    (total : s.mem.readW (W+192#64) 64=BitVec.ofNat 64 n) (len : s.mem.readW (W+208#64) 64=BitVec.ofNat 64 r)
    (le : r≤n) :
    ∃ t, runBlock isa (Contiguous.regs .rbx) s = some t ∧ t.gpr .rbx=S+BitVec.ofNat 64 (n-r) ∧
      (∀ z, z≠.rbx → t.gpr z=s.gpr z) ∧ t.mem=s.mem ∧ t.rd=s.rd ∧ t.wr=s.wr ∧ t.xmm=s.xmm := by
  have rt := env.perm.wR (show 192+8≤2560 by decide)
  have rr := env.perm.wR (show 208+8≤2560 by decide)
  have ptr : S+BitVec.ofNat 64 n-BitVec.ofNat 64 r = S+BitVec.ofNat 64 (n-r) := by
    rw [← Offset.ofNat_sub_ofNat le, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  unfold Contiguous.regs
  refine ⟨_,by xrun [Contiguous.src,env.rsp,env.r15,slot,src,total,len,rt,rr],?_,?_,?_,?_,?_,?_⟩
  · simpa only [gpr_setReg_self] using ptr
  · intro z nz; simp [gpr_setReg,nz]
  all_goals rfl

theorem vecArgs_ok {Ctx W SP S D : Addr} {n r : Nat} {s : State}
    (env : Env Ctx (W+16#64) W SP s) (dat : s.mem.readW (W+200#64) 64=D)
    (tlen : s.mem.readW (W+192#64) 64=BitVec.ofNat 64 n) (len : s.mem.readW (W+208#64) 64=BitVec.ofNat 64 r)
    (le : r≤n) (slot : InRegions (s.rd++s.wr) (SP+8#64) 8) (src : s.mem.readW (SP+8#64) 64=S)
    (slots : (⟨SP+8#64,8⟩ : Region).Disjoint ⟨W,2560⟩) :
    ∃ t, runBlock isa (Impl.AesGcm.X86_64.Short.finTextArgs ++ Contiguous.regs .rbx) s=some t ∧
      t.mem = writeBytes s.mem (W+512#64) (List.replicate 16 0) ∧
      t.gpr .rdi=W+512#64 ∧ t.gpr .rsi=D ∧ t.gpr .rdx=W+1040#64 ∧ t.gpr .rcx=BitVec.ofNat 64 r ∧
      t.gpr .rbx=S+BitVec.ofNat 64 (n-r) ∧ (∀ z ∈ [Reg.rsp,.r13,.r14,.r15], t.gpr z=s.gpr z) ∧
      t.rd=s.rd ∧ t.wr=s.wr ∧ ∀ x, x≠.xmm7 → t.xmm x=s.xmm x := by
  obtain ⟨u,run,mu,di,si,dx,cx,gu,ru,wu,xu⟩ := Short.finTextArgs_ok s env dat len
  have keep (z) (hz : z ∈ [Reg.r13,.r14,.r15,.rsp]) : u.gpr z=s.gpr z := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl <;> exact gu _ (by decide) (by decide) (by decide) (by decide)
  have frame : Frame [⟨W+512#64,16⟩] s.mem u.mem := by
    rw [mu]; exact writeBytes_frame' _ (List.length_replicate ..)
  have memslot : u.mem.readW (SP+8#64) 64=S := by
    rw [frame.readW (Region.contains_self _ _) (fun b hb => by
      obtain rfl := List.mem_singleton.mp hb; exact slots.sub_right (Lay.wSub (by decide))) (by decide), src]
  have memw (i : Nat) (hi : i+8≤512) :
      u.mem.readW (W+BitVec.ofNat 64 i) 64=s.mem.readW (W+BitVec.ofNat 64 i) 64 := by
    apply frame.readW (Region.contains_self _ _) _ (by decide)
    intro b hb; obtain rfl := List.mem_singleton.mp hb
    exact Offset.disjoint W (.inl hi) (by omega_using [hi]) (by decide)
  obtain ⟨v,run',reg,gv,mv,rv,wv,xv⟩ := tailPtr_ok (env.keep keep ru wu)
    (by rw [ru,wu]; exact slot) memslot ((memw 192 (by decide)).trans tlen) ((memw 208 (by decide)).trans len) le
  refine ⟨v,by rw [runBlock_append,run]; exact run',mv.trans mu,(gv _ (by decide)).trans di,
    (gv _ (by decide)).trans si,(gv _ (by decide)).trans dx,(gv _ (by decide)).trans cx,reg,?_,
    rv.trans ru,wv.trans wu,fun q neq => by rw [xv,xu q neq]⟩
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl <;> exact (gv _ (by decide)).trans (keep _ (by decide))

theorem vecTail_ok {Ctx W SP S D : Addr} {H : Block} {al n r : Nat} {s : State}
    (P : Short.FinPre Ctx W SP H al n r D s) (le : r≤n)
    (slot : InRegions (s.rd++s.wr) (SP+8#64) 8) (src : s.mem.readW (SP+8#64) 64=S)
    (slots : (⟨SP+8#64,8⟩ : Region).Disjoint ⟨W,2560⟩)
    (read : Covers [⟨S+BitVec.ofNat 64 (n-r),r⟩] (s.rd++s.wr))
    (alias : S+BitVec.ofNat 64 (n-r)=D ∨ (⟨S+BitVec.ofNat 64 (n-r),r⟩ : Region).Disjoint ⟨D,r⟩)
    (apart : (⟨S+BitVec.ofNat 64 (n-r),r⟩ : Region).Disjoint ⟨W,2560⟩) :
    WP isa (.seq (.block (Impl.AesGcm.X86_64.Short.finTextArgs ++ Contiguous.regs .rbx))
      (.seq (Impl.AesGcm.X86_64.Short.xorText true .rbx)
      (.block (Impl.AesGcm.X86_64.Short.finLens ++ Impl.AesGcm.X86_64.Short.finGh2 ++ Impl.AesGcm.X86_64.Short.tagK 0)))) s fun t =>
      Env Ctx (W+16#64) W SP t ∧ t.rd=s.rd ∧ t.wr=s.wr ∧ Frame [⟨W,16⟩,⟨W+512#64,32⟩,⟨D,r⟩] s.mem t.mem ∧
      bytesAt t.mem D r = Short.xb s.mem (S+BitVec.ofNat 64 (n-r)) (W+1040#64) r ∧
      blockAt t.mem W = Spec.Gcm.ghashFrom H (blockAt s.mem (yA W))
        [Spec.Gcm.ofBytes (Short.xb s.mem (S+BitVec.ofNat 64 (n-r)) (W+1040#64) r ++ Spec.Gcm.zeros (16-r)),
         Spec.Gcm.ofBytes (Proof.Gcm.lensBlock al n)] ^^^ blockAt s.mem (W+1024#64) := by
  exact Short.finTailFrom_ok _ .rbx P (by decide) (vecArgs_ok P.env P.dat P.tlen P.len le slot src slots) read alias apart

end VG.Proof.AesGcm.X86_64.ContiguousSeal

end

/-! Vector finalization after the shared contiguous bulk loop. -/
@[expose] public section
namespace VG.Proof.AesGcm.X86_64.ContiguousSeal
open VG VG.X86_64 VG.Impl.AesGcm.X86_64
open VG.Proof.Gcm.X86_64.Stitch (CtxMode)
open VG.Proof.Gcm.X86_64 (revMask)
open VG.Impl.Gcm.X86_64.Pclmul (poly)
open VG.Spec.Gcm (Block blockAt padLen zeros ghashFrom toBytes ofBytes inc32)
open VG.Spec.Aes (bytesAt)
open VG.Proof.Gcm (Absorbed xorKs lensBlock padded)
open Split (SealRegions)

def VecPowerPost (Ctx W SP : Addr) (H : Block) (s t : State) : Prop :=
  t.xmm .xmm0=revMask ∧ t.xmm .xmm1=poly ∧ Short.IsH1 H (t.xmm .xmm3) ∧
  Short.IsH2 H (t.xmm .xmm3) (t.xmm .xmm6) ∧ Env Ctx (W+16#64) W SP t ∧ t.mem=s.mem ∧ t.rd=s.rd ∧ t.wr=s.wr

def BodyPost (Ctx W SP S D : Addr) (R n al : Nat) (H icb : Block) (a : List Byte) (s t : State) : Prop :=
  Env Ctx (W+16#64) W SP t ∧ t.rd=s.rd ∧ t.wr=s.wr ∧ Frame (oneFrameB W D SP n) s.mem t.mem ∧
  bytesAt t.mem D n = xorKs (ciphOf s.mem Ctx R) icb 0 (bytesAt s.mem S n) ∧
  bytesAt t.mem W 16 = toBytes (ghashFrom H (Spec.Gcm.ghash H (Spec.Gcm.blocks (padded a (bytesAt t.mem D n))))
    [ofBytes (lensBlock al n)] ^^^ ciphOf s.mem Ctx R (blockAt s.mem (W+16#64)))

theorem finishVec_ok (prepared wide : Bool) {M : CtxMode} {Ctx W SP S D : Addr} {R n al : Nat}
    {s u : State} {H icb : Block} {a : List Byte}
    (reg : SealRegions M Ctx W SP D S R n n s) (ob : ObPre M Ctx W SP R D n s)
    (post : ObPost Ctx W SP D n s u) (bulk : BlocksResult Ctx W R S D (n/16) s u)
    (hH : blockAt s.mem (Ctx+240#64)=H) (hcb : blockAt s.mem (cbA W)=icb)
    (hal : s.mem.readW (W+184#64) 64=BitVec.ofNat 64 al)
    (habs : Absorbed s.mem (yA W) (W+16#64+32#64) H (a++zeros (padLen a.length)))
    (slot : InRegions (s.rd++s.wr) (SP+8#64) 8) (src : u.mem.readW (SP+8#64) 64=S)
    (slots : (⟨SP+8#64,8⟩ : Region).Disjoint ⟨W,2560⟩)
    (power : WP isa (.block (if prepared then Impl.AesGcm.X86_64.Short.finPowP else Impl.AesGcm.X86_64.Short.finPow))
      u (VecPowerPost Ctx W SP H u)) :
    WP isa (Contiguous.finishVec prepared wide) u (BodyPost Ctx W SP S D R n al H icb a s) := by
  have ha : (a++zeros (padLen a.length)).length%16=0 := by
    simp only [List.length_append,Proof.Gcm.length_zeros]; exact Proof.Gcm.length_pad_mod _
  obtain ⟨ct,cb,y⟩ := bulk
  obtain ⟨fr,rnds,_,kc,j,pfx,ctr,abs,remain⟩ := ob_factsFrom reg.lay ob reg.sW
    reg.ks reg.sD post.frame hH hcb habs ha ct cb
    (Z:=bytesAt u.mem D (16*(n/16))) (by rw [length_bytesAt]; omega_arith)
    (by change _ = _; rw [y]; change ghashFrom (blockAt s.mem (Ctx+240#64)) _ _ = _; rw [hH,Proof.Gcm.blocksAt_eq]; rfl)
  have count : blockAt u.mem (cbA W) = Nat.repeat inc32 (n/16) icb := by rw [cb,hcb]
  have la : u.mem.readW (W+184#64) 64=BitVec.ofNat 64 al := by
    rw [fr.readW (r:=⟨W+184#64,8⟩) (Region.contains_self _ _)
      (kept_oneFrameB reg.lay ob.data.ok.w ob.t_w (.inl ⟨by decide,by decide⟩)) (by decide),hal]
  have eq : n-16*(n/16) = n%16 := by omega_arith
  rw [eq] at remain
  have ks : Short.KsOk (if wide then Impl.AesGcm.X86_64.Short.finKs else Impl.AesGcm.X86_64.Short.finKsA) := by
    cases wide <;> first | exact Short.finKsA_ksOk | exact Short.finKs_ksOk
  unfold Contiguous.finishVec
  refine WP.seq (power.mono fun z ⟨x0,x1,h1,h2,env,mem,rd,wr⟩ => ?_)
  apply Short.finRestFrom_ok _ ks ob (by omega_arith) (by omega_arith) fr rnds kc j reg.sW pfx count abs remain
    post.tlen post.dat post.len la env mem (rd.trans post.rd) (wr.trans post.wr) x0 x1 h1 h2
  intro t fp tr tw frame
  have i : n-n%16=16*(n/16) := by omega_arith
  have subS := (inputData reg).drop (k:=16*(n/16)) (by omega_arith)
  rw [eq] at subS
  have alias : S+BitVec.ofNat 64 (16*(n/16))=D+BitVec.ofNat 64 (16*(n/16)) ∨
      (⟨S+BitVec.ofNat 64 (16*(n/16)),n%16⟩ : Region).Disjoint ⟨D+BitVec.ofNat 64 (16*(n/16)),n%16⟩ := by
    rcases reg.sD with same|apart
    · exact .inl (by rw [same])
    · exact .inr ((apart.sub_left (Offset.sub_base _ (by omega_arith))).sub_right (Offset.sub_base _ (by omega_arith)))
  have src' : t.mem.readW (SP+8#64) 64=S := by
    rw [frame.readW (Region.contains_self _ _) (fun b hb => by
      obtain rfl := List.mem_singleton.mp hb; exact slots.sub_right (Lay.wSub (by decide))) (by decide), src]
  simpa only [i] using vecTail_ok fp (Nat.mod_le _ _) (by rw [tr,tw]; exact slot) src' slots
    (by rw [i,tr,tw]; exact subS.rd) (by rw [i]; exact alias) (by rw [i]; exact subS.w)

end VG.Proof.AesGcm.X86_64.ContiguousSeal

/-! CTR tail and tag for scalar contiguous AES-GCM seal. -/
@[expose] public section
namespace VG.Proof.AesGcm.X86_64.ContiguousSeal
open VG VG.X86_64 VG.X86_64.RegUpd VG.Impl.AesGcm.X86_64
open VG.Proof.Gcm.X86_64.Stitch (CtxMode)
open VG.Spec.Gcm (Block blockAt padLen zeros)
open VG.Spec.Aes (bytesAt)
open VG.Proof.Gcm (Absorbed)
open Split (SealRegions)

theorem scalarArgs_ok {Ctx W SP S D : Addr} {n r : Nat} {u : State}
    (env0 : Env Ctx (W+16#64) W SP u) (slot : InRegions (u.rd++u.wr) (SP+8#64) 8)
    (src : u.mem.readW (SP+8#64) 64=S) (total : u.mem.readW (W+192#64) 64=BitVec.ofNat 64 n)
    (len : u.mem.readW (W+208#64) 64=BitVec.ofNat 64 r) (dat : u.mem.readW (W+200#64) 64=D) (le : r≤n) :
    WP isa (.block (Contiguous.regs .rbx ++ ([.mov .r12 (.mem (at_ .r15 dataO)),.mov .rbp (.mem (at_ .r15 lenO))] : List Instr))) u
      fun x => x.gpr .rbx=S+BitVec.ofNat 64 (n-r) ∧ x.gpr .r12=D ∧ x.gpr .rbp=BitVec.ofNat 64 r ∧
        Env Ctx (W+16#64) W SP x ∧ x.mem=u.mem ∧ x.rd=u.rd ∧ x.wr=u.wr := by
  obtain ⟨t,run,ptr,g,mem,rd,wr,_⟩ := tailPtr_ok env0 slot src total len le
  have env := env0.keep (fun z hz => g _ (by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl <;> decide)) rd wr
  have r200 := env.perm.wR (show 200+8≤2560 by decide)
  have r208 := env.perm.wR (show 208+8≤2560 by decide)
  obtain ⟨x,run₁,bp,x12,regs,mem₁,rd₁,wr₁⟩ :
      ∃ x, runBlock isa [.mov .r12 (.mem (at_ .r15 dataO)), .mov .rbp (.mem (at_ .r15 lenO))] t = some x ∧
      x.gpr .rbp=BitVec.ofNat 64 r ∧ x.gpr .r12=D ∧
      (∀ z, z≠.r12 → z≠.rbp → x.gpr z=t.gpr z) ∧ x.mem=t.mem ∧ x.rd=t.rd ∧ x.wr=t.wr := by
    refine ⟨_,by xrun [env.r15,r200,r208],?_,?_,?_,?_,?_,?_⟩
    · simpa only [gpr_setReg_self,mem] using len
    · simpa [gpr_setReg,mem] using dat
    · intro z a b; simp [gpr_setReg,a,b]
    all_goals rfl
  have env' := env.keep (fun z hz => by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl <;> exact regs _ (by decide) (by decide)) rd₁ wr₁
  have xm := mem₁.trans mem
  have xr := rd₁.trans rd
  have xw := wr₁.trans wr
  exact WP.of_runBlock ⟨x,by rw [runBlock_append,run]; exact run₁,
    (regs _ (by decide) (by decide)).trans ptr,x12,bp,env',xm,xr,xw⟩

theorem scalarCipher_ok (v : GcmImpl) {M : CtxMode} {Ctx W SP S D : Addr} {R n : Nat}
    {s u : State} {icb : Block} (reg : SealRegions M Ctx W SP D S R n n s) (post : ObPost Ctx W SP D n s u)
    (slot : InRegions (s.rd++s.wr) (SP+8#64) 8) (src : u.mem.readW (SP+8#64) 64=S)
    (rounds : RoundsAt u.mem W R) (len : u.mem.readW (W+208#64) 64=BitVec.ofNat 64 (n-16*(n/16)))
    (hd : DataW Ctx (W+16#64) W SP u (D+BitVec.ofNat 64 (16*(n/16))) (n-16*(n/16))) :
    WP isa (.seq (.block (Contiguous.regs .rbx ++ ([.mov .r12 (.mem (at_ .r15 dataO)),.mov .rbp (.mem (at_ .r15 lenO))] : List Instr)))
      (cryptTailG v.callees true)) u fun t => CrOutQ Ctx (W+16#64) W SP R icb (16*(n/16))
        (D+BitVec.ofNat 64 (16*(n/16))) (n-16*(n/16)) u.mem (S+BitVec.ofNat 64 (16*(n/16))) 0 t ∧ t.rd=u.rd ∧ t.wr=u.wr := by
  let off := 16*(n/16)
  let r := n-off
  have le : off≤n := Nat.mul_div_le _ _
  have eq : n-r=off := by dsimp only [r]; omega
  apply WP.seq
  refine (scalarArgs_ok post.env (by rw [post.rd,post.wr]; exact slot) src post.tlen len post.dat (Nat.sub_le ..)).mono ?_
  intro x hx
  obtain ⟨ptr,x12,bp,env',xm,xr,xw⟩ := hx
  have ptr' : x.gpr .rbx=S+BitVec.ofNat 64 off := by simpa only [eq] using (show x.gpr .rbx=S+BitVec.ofNat 64 (n-r) from ptr)
  have mid : CrMid Ctx (W+16#64) W SP R icb off (D+BitVec.ofNat 64 off) r u.mem 0 x := by
    refine ⟨env',Nat.zero_le _,by simpa using x12,by simpa using bp,hd.of_eq xr xw,by rw [xm]; exact rounds,
      fun hh => by simpa [xm] using hh,fun _ => by simp [bytesAt]; rfl,by rw [xm],.inr (by dsimp [off]; omega),
      by rw [xm]; exact Frame.refl _ _⟩
  have data := ((inputData reg).drop le).of_eq (xr.trans post.rd) (xw.trans post.wr)
  have lay : S+BitVec.ofNat 64 off=D+BitVec.ofNat 64 off ∨
      (⟨S+BitVec.ofNat 64 off,r⟩ : Region).Disjoint ⟨D+BitVec.ofNat 64 off,r⟩ := by
    rcases reg.sD with same|apart
    · exact .inl (by rw [same])
    · exact .inr ((apart.sub_left (Offset.sub_base _ (by dsimp [r]; omega))).sub_right (Offset.sub_base _ (by dsimp [r]; omega)))
  have origin : TailSrc true (W+16#64) W SP x u.mem (D+BitVec.ofNat 64 off) 0 r (S+BitVec.ofNat 64 off) := by
    simp only [TailSrc,↓reduceIte,Nat.sub_zero]
    exact ⟨ptr',data,by simpa using lay,by rw [xm]⟩
  refine (WP.with_rdwr (cryptTailG_ok v reg.lay true mid (by dsimp [off,r]; omega) (by rw [xm]) origin)).mono
    fun t ⟨ho,dr,dw⟩ => ⟨ho,dr.trans xr,dw.trans xw⟩

theorem finishScalar_ok (v : GcmImpl) {M : CtxMode} {Ctx W SP S D : Addr} {R n al : Nat}
    {s u : State} {H icb : Block} {a : List Byte}
    (reg : SealRegions M Ctx W SP D S R n n s) (ob : ObPre M Ctx W SP R D n s)
    (post : ObPost Ctx W SP D n s u) (bulk : BlocksResult Ctx W R S D (n/16) s u)
    (hH : blockAt s.mem (Ctx+240#64)=H) (hcb : blockAt s.mem (cbA W)=icb)
    (hal : s.mem.readW (W+184#64) 64=BitVec.ofNat 64 al)
    (habs : Absorbed s.mem (yA W) (W+16#64+32#64) H (a++zeros (padLen a.length)))
    (slot : InRegions (s.rd++s.wr) (SP+8#64) 8) (src : u.mem.readW (SP+8#64) 64=S) :
    WP isa (Contiguous.finishScalar v.callees) u (BodyPost Ctx W SP S D R n al H icb a s) := by
  unfold Contiguous.finishScalar
  apply WP.seq_assoc
  apply Split.finCallsFrom_ok v reg.lay ob post.rd post.wr reg.sW reg.ks
    reg.sD post.frame post.tlen reg.data.ok.lt post.dat post.len bulk.1 bulk.2.1 bulk.2.2 hH hcb hal habs
  exact scalarCipher_ok v reg post slot src

end VG.Proof.AesGcm.X86_64.ContiguousSeal
