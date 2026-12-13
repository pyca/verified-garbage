module

public import VerifiedGarbage.Proof.AesGcm.AArch64.Contiguous.Calls
public import VerifiedGarbage.Proof.AesGcm.AArch64.Contiguous.General
public import VerifiedGarbage.Proof.AesGcm.AArch64.Contiguous.Medium
public import VerifiedGarbage.Proof.AesGcm.AArch64.Contiguous.PreparedSeal
public import VerifiedGarbage.Proof.AesGcm.AArch64.Contiguous.PreparedVectors
public import VerifiedGarbage.Proof.AesGcm.AArch64.Contiguous.ShortCT
public import VerifiedGarbage.Proof.AesGcm.AArch64.Contiguous.StandaloneFrame
public import VerifiedGarbage.Proof.AesGcm.AArch64.DirectGather.GeneralFrame
public import VerifiedGarbage.Proof.AesGcm.AArch64.Stitch.CT
import VerifiedGarbage.Proof.AesGcm.AArch64.Contract
import VerifiedGarbage.Proof.AesGcm.AArch64.DirectGather.GenericAlignedCT
import VerifiedGarbage.Proof.AesGcm.AArch64.DirectGather.LeafCT
import VerifiedGarbage.Proof.AesGcm.AArch64.Fn
import VerifiedGarbage.Proof.AesGcm.AArch64.Rel
import VerifiedGarbage.Proof.AesGcm.AArch64.RelBase
import VerifiedGarbage.Proof.AesGcm.AArch64.Stitch.SealPw
import VerifiedGarbage.Proof.AesGcm.AArch64.Stitch.Tables
import VerifiedGarbage.Proof.AesGcm.ScratchPowers8
import VerifiedGarbage.Proof.Framework.AArch64.Exec
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
import VerifiedGarbage.Proof.Framework.AArch64.RelCT
import VerifiedGarbage.Proof.Framework.AArch64.ScrubProved
import VerifiedGarbage.Proof.Framework.AArch64.StackArgScratch
import VerifiedGarbage.Proof.Framework.AArch64.VecPreserved
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.KernelRfl
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.RelCTAssoc
import VerifiedGarbage.Proof.Gcm.AArch64.Stitch.DirectBody
meta import VerifiedGarbage.Impl.AesGcm.AArch64.Contiguous.Prepared
meta import VerifiedGarbage.Proof.AesGcm.AArch64.Contiguous.Finish
meta import VerifiedGarbage.Proof.AesGcm.AArch64.RelBase
meta import VerifiedGarbage.Proof.AesGcm.AArch64.Stitch.CT
meta import VerifiedGarbage.Proof.AesGcm.AArch64.Stitch.SealPw
meta import VerifiedGarbage.Proof.Framework.AArch64.Exec
meta import VerifiedGarbage.Proof.Framework.Lit

/-! Stitched exact-alias and disjoint records follow the same branch and
access trace whenever their two public input and output addresses agree. -/

@[expose] public section
namespace VG.Proof.AesGcm.AArch64.Contiguous.Prepared

open VG VG.AArch64 VG.AArch64.RegUpd VG.Impl.AesGcm.AArch64 VG.Impl.AesGcm.AArch64.Contiguous
open VG.Proof.AesGcm.AArch64 (Eq2 TT rel_seq rel_taint)
open VG.Proof.AesGcm.AArch64.Fast (stRegs)

private theorem table_rel {a b : State} {P : Addr} (sp : a.sp = b.sp)
    (reg : ∀ r ∈ stRegs, a.gpr r = b.gpr r)
    (sa : a.mem.readW (word a.sp 16) 64 = P) (sb : b.mem.readW (word b.sp 16) 64 = P)
    (ra : InRegions (a.rd++a.wr) (word a.sp 16) 8) (rb : InRegions (b.rd++b.wr) (word b.sp 16) 8) :
    RelCT isa (Eq2 a b) (.block (Impl.AesGcm.AArch64.Stitch.pwTbl 16)) TT := by
  have cert : ∃ h, (taint.check (Taint.ofRegs (.x5 :: stRegs)) (.seq (.block Fast.pwRest) (.block [])) h).isSome = true :=
    ⟨_,by taint_decide⟩
  have rel := Fast.pwTbl_rel (l := .block []) (k := 16) (by decide) (fun hsp hreg =>
    rel_taint (.x5 :: stRegs) hsp hreg cert) sp reg sa ra sb rb
  intro s t ts tt u v hp ex ey
  simpa only [List.append_nil] using rel s t _ _ u v hp (.seq ex (.block rfl)) (.seq ey (.block rfl))

private theorem batchPtrs {s : State} {W O : Addr} (h19 : s.gpr .x19 = W)
    (read : InRegions (s.rd++s.wr) (word W dstO) 8) (slot : s.mem.readW (word W dstO) 64 = O) :
    WP isa (.block [mov .x15 .x23,.ldr .x .x23 .x19 dstO]) s fun a => a.gpr .x15 = s.gpr .x23 ∧ a.gpr .x23 = O ∧
      Regs [.x15,.x23] s a := by
  change InRegions _ (W+320#64) 8 at read
  change s.mem.read (W+320#64) 8 = O at slot
  exact WP.of_runBlock ⟨(s.write .x .x15 (s.gpr .x23)).write .x .x23 O,by arun [h19,dstO,read,slot,BitVec.add_zero],by simp [gpr_write],by simp [gpr_write],⟨by others_tac,rfl,rfl,rfl,rfl⟩⟩

theorem batches_rel {wn n : Nat} {Ctx St W SP O P : Addr} {a b : State}
    (forward : Bool) (ea : Env wn Ctx St W SP a) (eb : Env wn Ctx St W SP b)
    (reg : ∀ r ∈ stRegs, r ≠ .x9 → a.gpr r = b.gpr r) (an : a.gpr .x26 = BitVec.ofNat 64 n) (hn : n < 2^64)
    (pa : GhWCall a Ctx (word St 16) (word W 512) P) (pb : GhWCall b Ctx (word St 16) (word W 512) P)
    (sa : a.mem.readW (word a.sp 16) 64 = P) (sb : b.mem.readW (word b.sp 16) 64 = P)
    (ra : InRegions (a.rd++a.wr) (word a.sp 16) 8) (rb : InRegions (b.rd++b.wr) (word b.sp 16) 8)
    (da : a.mem.readW (word W dstO) 64 = O) (db : b.mem.readW (word W dstO) 64 = O) :
    RelCT isa (Eq2 a b) (batches forward) TT := by
  refine Fast.stitched_rel (ea.sp.trans eb.sp.symm) reg an hn ?_
  intro u z sp rg gu mu ru wu su gz mz rz wz sz
  have keep {u a : State} (en : Env wn Ctx St W SP a)
      (g : ∀ r, r ≠ .x9 → u.gpr r = a.gpr r) (r : u.rd = a.rd) (w : u.wr = a.wr) (sp : u.sp = a.sp) :
      Env wn Ctx St W SP u := en.keep (fun i hi => g _ (by simp only [List.mem_cons,List.not_mem_nil,or_false] at hi; rcases hi with rfl|rfl|rfl <;> decide)) sp r w
  have eu := keep ea gu ru wu su
  have ez := keep eb gz rz wz sz
  have pu : u.mem.readW (word u.sp 16) 64 = P := by rw [mu,su]; exact sa
  have pz : z.mem.readW (word z.sp 16) 64 = P := by rw [mz,sz]; exact sb
  have ur : InRegions (u.rd++u.wr) (word u.sp 16) 8 := by rw [ru,wu,su]; exact ra
  have zr : InRegions (z.rd++z.wr) (word z.sp 16) 8 := by rw [rz,wz,sz]; exact rb
  refine rel_seq (table_rel sp rg pu pz ur zr)
    (Stitch.pwTbl_ok (k := 16) (by decide) eu pu ur (by rw [ru,wu]; exact pa.reads) (mu ▸ pa.repr))
    (Stitch.pwTbl_ok (k := 16) (by decide) ez pz zr (by rw [rz,wz]; exact pb.reads) (mz ▸ pb.repr)) ?_
  intro x y ⟨_,fx,gx,sx,rx,wx⟩ ⟨_,fy,gy,sy,ry,wy⟩
  have hx := (gx .x19 (by decide)).trans eu.x19
  have hy := (gy .x19 (by decide)).trans ez.x19
  have eq (i : Reg) (hi : i ∈ stRegs) : x.gpr i = y.gpr i :=
    (gx _ (by intro h; subst i; contradiction)).trans ((rg _ hi).trans (gy _ (by intro h; subst i; contradiction)).symm)
  have mem {x u : State} (f : Frame [Stitch.tblR W] u.mem x.mem) :
      x.mem.readW (word W dstO) 64 = u.mem.readW (word W dstO) 64 :=
    f.readW (r := slotR W dstO) (Region.contains_self _ _) (by intro r hr; obtain rfl := List.mem_singleton.mp hr
                                                               exact Offset.disjoint W (.inl (by decide)) (by decide) (by decide)) (by decide)
  refine rel_seq (rel_taint [.x19] (sx.trans (sp.trans sy.symm)) (by agree_tac [hx,hy]) ⟨_,by taint_decide⟩)
    (batchPtrs hx (by rw [rx,wx]; exact eu.perm.wR (by decide)) ((mem fx).trans (mu ▸ da)))
    (batchPtrs hy (by rw [ry,wy]; exact ez.perm.wR (by decide)) ((mem fy).trans (mz ▸ db))) ?_
  intro i j ⟨i15,i23,ri⟩ ⟨j15,j23,rj⟩
  have lr (q : Reg) (inS : q ∈ stRegs) (ne : q ∉ [Reg.x15,.x23]) := (ri.others q ne).trans ((eq q inS).trans (rj.others q ne).symm)
  exact rel_taint [.x9,.x15,.x19,.x20,.x21,.x22,.x23,.x26] (ri.sp.trans (sx.trans (sp.trans (sy.symm.trans rj.sp.symm))))
    (by agree_tac [i15,j15,i23,j23,eq .x23 (by decide),lr .x9 (by decide) (by decide),
      lr .x19 (by decide) (by decide),lr .x20 (by decide) (by decide),lr .x21 (by decide) (by decide),
      lr .x22 (by decide) (by decide),lr .x26 (by decide) (by decide)]) (by cases forward <;> exact ⟨_,by taint_decide⟩)

end VG.Proof.AesGcm.AArch64.Contiguous.Prepared

end

/-! The lengths, key size and addresses determine the trace of the prepared
seal. The two runs may have different keys, plaintexts and ciphertexts. -/

@[expose] public section
namespace VG.Proof.AesGcm.AArch64.Contiguous.Prepared

open VG VG.AArch64 VG.Impl.AesGcm.AArch64 VG.Impl.AesGcm.AArch64.Contiguous
open VG.Proof.AesGcm.AArch64 (Eq2 TT rel_seq rel_taint)
open VG.Proof.Gcm.AArch64.Pmull (MulKey)
open VG.Spec.Gcm (Block)

theorem auth_rel {wn n : Nat} {Ctx St W SP O P : Addr} {a b : State}
    (v : GcmImpl) (g : GhashWithImpl) (fused : Bool) (L : Lay wn Ctx St W)
    (ea : Env wn Ctx St W SP a) (eb : Env wn Ctx St W SP b)
    (da : DataOk wn St W a O n) (db : DataOk wn St W b O n)
    (oa : a.gpr .x27 = word O (done fused n)) (ob : b.gpr .x27 = word O (done fused n))
    (na : a.mem.readW (word W lenO) 64 = BitVec.ofNat 64 n) (nb : b.mem.readW (word W lenO) 64 = BitVec.ofNat 64 n)
    (pa : GhWCall a Ctx (word St 16) (word W 512) P) (pb : GhWCall b Ctx (word St 16) (word W 512) P)
    (sa : a.mem.readW (word a.sp 16) 64 = P) (sb : b.mem.readW (word b.sp 16) 64 = P)
    (ra : InRegions (a.rd++a.wr) (word a.sp 16) 8) (rb : InRegions (b.rd++b.wr) (word b.sp 16) 8) :
    RelCT isa (Eq2 a b) (.seq (.block (authRemainder fused)) (authBlocks v.callees g.fn)) TT := by
  refine rel_seq (rel_taint [.x19,.x20,.x21,.x27] (ea.sp.trans eb.sp.symm)
    (by agree_tac [ea.x19,eb.x19,ea.x20,eb.x20,ea.x21,eb.x21,oa,ob]) (by cases fused <;> exact ⟨_,by taint_decide⟩))
    (WP.with_rdwr (authCallArgs (x := []) fused L ea da oa na rfl (by decide)))
    (WP.with_rdwr (authCallArgs (x := []) fused L eb db ob nb rfl (by decide))) ?_
  intro u z ⟨⟨_,_,_,hu,mu⟩,rd,wr⟩ ⟨⟨_,_,_,hz,mz⟩,rd',wr'⟩
  have su := hu.env.sp.trans ea.sp.symm
  have sz := hz.env.sp.trans eb.sp.symm
  have small : (n - done fused n - 0) / 16 < 2^64 := by have := hu.call.n_lt; omega
  refine rel_ite (eval_zero hu.call.x3 small) (eval_zero hz.call.x3 small) (fun _ => ?_) (fun _ => ?_)
  · exact rel_taint [] (hu.env.sp.trans hz.env.sp.symm) (by agree_tac []) ⟨.block [] 256,by decide⟩
  exact pwSel_rel v g (k := 16) (by decide)
    (by rw [su,mu]; exact sa) (by rw [su,rd,wr]; exact ra)
    (by rw [sz,mz]; exact sb) (by rw [sz,rd',wr']; exact rb)
    hu.call ⟨by rw [rd,wr]; exact pa.reads,pa.yp,pa.sp,mu ▸ pa.repr⟩
    hz.call ⟨by rw [rd',wr']; exact pb.reads,pb.yp,pb.sp,mz ▸ pb.repr⟩ (hu.env.sp.trans hz.env.sp.symm)

private theorem prefix_rel {wn R n : Nat} {Ctx W D O P : Addr} {a b : State} {aa ai ba bi : List Byte}
    (v : GcmImpl) (fused : Bool)
    (x : Ready wn R n Ctx W D O P aa ai a) (y : Ready wn R n Ctx W D O P ba bi b)
    (sp : a.sp = b.sp) :
    RelCT isa (Eq2 a b) (if fused then batches (!v.stitch) else .block []) TT := by
  cases fused
  · change RelCT isa (Eq2 a b) (.block []) TT
    exact rel_taint [] sp (by agree_tac []) ⟨.block [] 256,by decide⟩
  · refine batches_rel (!v.stitch) x.env (sp ▸ y.env) ?_ x.x26 x.src.lt x.powers y.powers x.pw y.pw x.pRead y.pRead x.dstSlot y.dstSlot
    intro r hr ne
    simp only [Fast.stRegs,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact (ne rfl).elim
    · exact x.env.x19.trans y.env.x19.symm
    · exact x.env.x20.trans y.env.x20.symm
    · exact x.env.x21.trans y.env.x21.symm
    · exact x.x22.trans y.x22.symm
    · exact x.x23.trans y.x23.symm
    · exact x.x26.trans y.x26.symm

private theorem text_rel {wn R n : Nat} {Ctx W D O P : Addr} {a b : State} {aa ai ba bi : List Byte}
    (v : GcmImpl) (fused : Bool) (L : Lay wn Ctx (word W 16) W)
    (x : Ready wn R n Ctx W D O P aa ai a) (y : Ready wn R n Ctx W D O P ba bi b)
    {u z : State} (f : recordPrefix x fused u) (h : recordPrefix y fused z) (sp : a.sp = b.sp) (hv : v.ctr.scratch ≤ wn-512) :
    RelCT isa (Eq2 u z) (.seq (.block (remainder fused)) (Impl.AesGcm.AArch64.Contiguous.Tail.finalAligned v.callees)) TT := by
  have slot {s u : State} {m iv : List Byte} (q : Ready wn R n Ctx W D O P m iv s)
      (f : Prefix wn R n (done fused n) Ctx (word W 16) W s.sp D O (paddedAad m) (Spec.Gcm.inc32 (Spec.Gcm.j0 (Spec.Gcm.ctxH s.mem Ctx) iv)) s u) :
      u.mem.readW (word W dstO) 64 = O :=
    ((prefix_writes (done_le fused n) L.hWn.1 f.frame).readW (r := slotR W dstO) (Region.contains_self _ _)
      (writes_slot L (by decide) (by decide) q.dst.ok) (by decide)).trans q.dstSlot
  have setup {s u : State} {m iv : List Byte} (q : Ready wn R n Ctx W D O P m iv s)
      (f : Prefix wn R n (done fused n) Ctx (word W 16) W s.sp D O (paddedAad m) (Spec.Gcm.inc32 (Spec.Gcm.j0 (Spec.Gcm.ctxH s.mem Ctx) iv)) s u) :=
    remainder_ok fused f.x23 f.x26 q.src.lt f.env.x19 (f.env.perm.wR (by decide)) (slot q f)
  refine rel_seq (rel_taint [.x19] (f.env.sp.trans (sp.trans h.env.sp.symm)) (by agree_tac [f.env.x19,h.env.x19])
    (by cases fused <;> exact ⟨_,by taint_decide⟩)) (setup x f) (setup y h) ?_
  intro s t fs ht
  have build {s u t : State} {m iv : List Byte} (q : Ready wn R n Ctx W D O P m iv s)
      (f : Prefix wn R n (done fused n) Ctx (word W 16) W s.sp D O (paddedAad m) (Spec.Gcm.inc32 (Spec.Gcm.j0 (Spec.Gcm.ctxH s.mem Ctx) iv)) s u)
      (r : TailArgs fused n D O u t) : CrInG wn true Ctx (word W 16) W s.sp t.gpr R (done fused n)
         (word D (done fused n)) (word O (done fused n)) (n-done fused n) t := by
    have n22 := f.x22.trans q.x22
    refine r.crIn f.env ?_ ?_ (q.src.of_eq f.rd f.wr) (q.dst.of_eq f.rd f.wr) q.mode
    · rw [n22]; rcases q.rates with e|e|e <;> rw [e] <;> decide
    · rw [n22,toNat_ofNat_of_lt (by rcases q.rates with e|e|e <;> rw [e] <;> decide)]
  exact Tail.finalAligned_rel L v (build x f fs) (sp ▸ build y h ht) (done_mod ..) hv

private theorem normal_rel {wn R n : Nat} {Ctx W D O P : Addr} {a b : State} {aa ai ba bi : List Byte}
    (v : GcmImpl) (g : GhashWithImpl) (fused : Bool)
    (L : Lay wn Ctx (word W 16) W)
    (x : Ready wn R n Ctx W D O P aa ai a) (y : Ready wn R n Ctx W D O P ba bi b)
    (ext : External wn n W O P a) (ext' : External wn n W O P b)
    (sp : a.sp = b.sp) (tag : a.gpr .x28 = b.gpr .x28)
    {u z : State} (f : recordPrefix x fused u) (h : recordPrefix y fused z) (hv : v.ctr.scratch ≤ wn-512) :
    RelCT isa (Eq2 u z) (.seq (remaining v.callees g.fn fused) tagReturn) TT := by
  apply Fast.RelCT.assoc'
  apply Fast.RelCT.assoc'
  refine rel_seq (text_rel v fused L x y f h sp hv) (remainingText_ok v fused L x f hv) (remainingText_ok v fused L y h hv) ?_
  intro u w f h
  obtain ⟨nu,_,_,pu,su,ru⟩ := f.authInput fused L x ext
  obtain ⟨nw,_,_,pw,sw,rw'⟩ := h.authInput fused L y ext'
  refine rel_seq (auth_rel v g fused L f.env (sp ▸ h.env) (x.dst.ok.of_eq f.rd f.wr) (y.dst.ok.of_eq h.rd h.wr)
    f.x27 h.x27 nu nw pu pw su sw ru rw') (authenticate_ok v g fused L x ext f) (authenticate_ok v g fused L y ext' h) ?_
  intro i j m k
  have eq22 := (m.x22.trans x.x22).trans (k.x22.trans y.x22).symm
  have eq28 := m.x28.trans (tag.trans k.x28.symm)
  unfold tagReturn
  exact rel_taint [.x19,.x20,.x21,.x22,.x23,.x24,.x26,.x28]
    (m.env.sp.trans (sp.trans k.env.sp.symm))
    (by agree_tac [m.env.x19,k.env.x19,m.env.x20,k.env.x20,m.env.x21,k.env.x21,eq22,m.x23,k.x23,
      m.x24,k.x24,m.x26,k.x26,eq28]) ⟨_,by taint_decide⟩

/-- For a shared continuation after a public branch, each alternative may
establish the trace of the continuation using its own postcondition. -/
private theorem branchReturn {a b : State} {cond : Cond} {value : Bool} {yes no ret : Prog isa}
    (ca : isa.eval cond a = some value) (cb : isa.eval cond b = some value)
    (y : value = true → RelCT isa (Eq2 a b) (.seq yes ret) TT)
    (n : value = false → RelCT isa (Eq2 a b) (.seq no ret) TT) :
    RelCT isa (Eq2 a b) (.seq (.ite cond yes no) ret) TT := by
  intro _ _ _ _ _ _ ⟨rfl, rfl⟩ ea eb
  cases ea with
  | seq ba ra =>
    cases eb with
    | seq bb rb =>
      cases ba with
      | iteT xa ya =>
        rw [ca] at xa; obtain rfl := Option.some.inj xa
        cases bb with
        | iteT _ yb =>
          have h := (y rfl _ _ _ _ _ _ ⟨rfl,rfl⟩ (.seq ya ra) (.seq yb rb)).1
          exact ⟨by simpa using h, trivial⟩
        | iteF xb _ => rw [cb] at xb; cases xb
      | iteF xa na =>
        rw [ca] at xa; obtain rfl := Option.some.inj xa
        cases bb with
        | iteT xb _ => rw [cb] at xb; cases xb
        | iteF _ nb =>
          have h := (n rfl _ _ _ _ _ _ ⟨rfl,rfl⟩ (.seq na ra) (.seq nb rb)).1
          exact ⟨by simpa using h, trivial⟩

theorem record_rel {wn R n : Nat} {Ctx W D O P : Addr} {a b : State} {aa ai ba bi : List Byte}
    (v : GcmImpl) (g : GhashWithImpl) (fused : Bool) (gh : Proof.Gcm.AArch64.Stitch.Gh8Ok)
    (L : Lay wn Ctx (word W 16) W)
    (x : Ready wn R n Ctx W D O P aa ai a) (y : Ready wn R n Ctx W D O P ba bi b)
    (ext : External wn n W O P a) (ext' : External wn n W O P b)
    (sp : a.sp = b.sp) (tag : a.gpr .x28 = b.gpr .x28)
    (hn : fused = true → 128 ≤ n) (hv : v.ctr.scratch ≤ wn-512) :
    RelCT isa (Eq2 a b) (afterFront v.callees g.fn fused (!v.stitch)) TT := by
  refine rel_seq (prefix_rel v fused x y sp) (recordPrefix_ok v fused gh L x hn) (recordPrefix_ok v fused gh L y hn) ?_
  intro u z f h
  cases fused
  · exact normal_rel v g false L x y ext ext' sp tag f h hv
  · apply Fast.RelCT.assoc'
    refine rel_seq (rel_taint [.x26] (f.env.sp.trans (sp.trans h.env.sp.symm))
      (by agree_tac [f.x26,h.x26]) ⟨_,by taint_decide⟩) (groupTest_ok f) (groupTest_ok h) ?_
    intro i j ⟨fi, ci⟩ ⟨hj, cj⟩
    apply branchReturn ci cj
    · intro _
      have eq22 := (fi.x22.trans x.x22).trans (hj.x22.trans y.x22).symm
      have eq28 := fi.x28.trans (tag.trans hj.x28.symm)
      unfold tagReturn
      exact rel_taint [.x19,.x20,.x21,.x22,.x26,.x28]
        (fi.env.sp.trans (sp.trans hj.env.sp.symm))
        (by agree_tac [fi.env.x19,hj.env.x19,fi.env.x20,hj.env.x20,fi.env.x21,hj.env.x21,eq22,fi.x26,hj.x26,eq28])
        ⟨_,by taint_decide⟩
    · intro _; exact normal_rel v g true L x y ext ext' sp tag fi hj hv

end VG.Proof.AesGcm.AArch64.Contiguous.Prepared

end

/-! The whole prepared machine body. Input, destination, tag and the cached
powers have the same positions for exact alias and disjoint execution. -/

@[expose] public section
namespace VG.Proof.AesGcm.AArch64.Contiguous.Prepared
open VG VG.AArch64 VG.Impl.AesGcm.AArch64
open VG.Impl.AesGcm.AArch64.Contiguous
open VG.Spec.Gcm (ctxH blockAt)
open VG.Spec.Aes (bytesAt)
open VG.Proof.Gcm.AArch64.Pmull (MulKey)
open VG.Proof.Gcm.AArch64.Stitch (Gh8Ok)

abbrev nBytes (o : State) := (stackArg o 0).toNat

structure Inner (wn : Nat) (W : Addr) (o : State) : Prop where
  lay : Lay wn (o.gpr .x0) (word W 16) W
  perm : Perm wn (o.gpr .x0) (word W 16) W o
  hw : stackArg o 3 = W
  args : ∀ i < 4, InRegions (o.rd++o.wr) (stackArgAddr o i) 8
  argsWork : ∀ i < 2, (slotR o.sp (8*i)).Disjoint (workR wn W)
  powers : GhWCall o (o.gpr .x0) (word (word W 16) 16) (word W 512) (stackArg o 2)
  ext : External wn (nBytes o) W (o.gpr .x7) (stackArg o 2) o
  nr : rounds (o.gpr .x1)
  iv : DataOk wn (word W 16) W o (o.gpr .x2) 12
  aad : DataOk wn (word W 16) W o (o.gpr .x4) (o.gpr .x5).toNat
  src : DataOk wn (word W 16) W o (o.gpr .x6) (nBytes o)
  dst : DataW wn (o.gpr .x0) (word W 16) W o (o.gpr .x7) (nBytes o)
  mode : BufferLayout (o.gpr .x6) (o.gpr .x7) (nBytes o)
  tag : Covers [tagR o] o.wr
  tagWork : (tagR o).Disjoint (workR wn W)
  dstTag : (dstR o).Disjoint (tagR o)

abbrev Aad (o : State) := bytesAt o.mem (o.gpr .x4) (o.gpr .x5).toNat
abbrev Iv (o : State) := bytesAt o.mem (o.gpr .x2) 12
abbrev PreparedFront (wn : Nat) (W : Addr) (o a t : State) :=
  Fast.FFront wn (o.gpr .x0) (word W 16) W o.sp (ctxH o.mem (o.gpr .x0))
    (Iv o) (Aad o) (o.gpr .x6) (nBytes o) a t

theorem frontWork {wn : Nat} {W : Addr} (lim : 768 ≤ wn) :
    ∀ r ∈ Fast.frontFrame' (word W 16) W, r.Sub (workR wn W) := by
  intro r hr
  simp only [Fast.frontFrame',j0Frame,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with (rfl|rfl|rfl)|rfl
  · exact Lay.wSub (by omega)
  · exact Lay.wSub (by omega)
  · exact Lay.wSub (by omega)
  · exact Lay.wSub (by change 288+32≤wn; omega)

private theorem frontReady {wn : Nat} {W : Addr} {o a : State} (c : Inner wn W o) (e : Entry wn o a W)
    (mul : MulKey) (key : FirstPower) (aad : (o.gpr .x5).toNat ≤ 16) :
    WP isa cachedFront a (PreparedFront wn W o a) :=
  front_ok c.lay mul key e aad c.iv c.aad (c.args 2 (by decide)) c.ext.slotWork c.powers c.ext.powersWork
    (fun r h => frontWork c.lay.hWn.1 r (List.mem_append_left _ h))

theorem frontSlots {wn : Nat} {Ctx W : Addr} (L : Lay wn Ctx (word W 16) W) {d : Nat} (lo : 216 ≤ d)
    (hi : d+8 ≤ 288 ∨ 320 ≤ d ∧ d+8 ≤ 512) :
    ∀ r ∈ Fast.frontFrame' (word W 16) W, (slotR W d).Disjoint r := by
  have lim := L.hWn
  intro r hr
  simp only [Fast.frontFrame',j0Frame,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with (rfl|rfl|rfl)|rfl
  · exact Offset.disjoint W (.inr (by omega)) (by omega) (by decide)
  · exact Offset.disjoint W (.inr (by omega)) (by omega) (by decide)
  · exact Offset.disjoint W (.inl (by omega)) (by omega) (by decide)
  · exact Offset.disjoint W (by change d+8≤288 ∨ 320≤d; omega) (by omega) (by decide)

theorem fromFront {wn : Nat} {W : Addr} {o a t : State} (c : Inner wn W o) (e : Entry wn o a W)
    (f : PreparedFront wn W o a t) :
    Ready wn (o.gpr .x1).toNat (nBytes o) (o.gpr .x0) W (o.gpr .x6) (o.gpr .x7) (stackArg o 2) (Aad o) (Iv o) t ∧
      External wn (nBytes o) W (o.gpr .x7) (stackArg o 2) t ∧ SavedAt t.mem W o ∧
      Frame [workR wn W] o.mem t.mem := by
  have lim := c.lay.hWn
  have fr := e.frame.trans (f.frame.sub fun r hr => ⟨_,List.mem_singleton_self _,frontWork lim.1 r hr⟩)
  have keep {r : Region} (h : r.Disjoint (workR wn W)) : ∀ w ∈ [workR wn W], r.Disjoint w := by simpa
  have hH : ctxH t.mem (o.gpr .x0) = ctxH o.mem (o.gpr .x0) := f.hH
  have rd := f.rd.trans e.rd
  have wr := f.wr.trans e.wr
  have sp := f.env.sp
  have get (d : Nat) (lo : 216 ≤ d) (hi : d+8 ≤ 288 ∨ 320 ≤ d ∧ d+8 ≤ 512) :=
    f.frame.readW (r := slotR W d) (Region.contains_self _ _) (frontSlots c.lay lo hi) (by decide : 64/8<2^64)
  have call : GhWCall t (o.gpr .x0) (word (word W 16) 16) (word W 512) (stackArg o 2) := by
    refine ⟨by rw [rd,wr]; exact c.powers.reads,c.powers.yp,c.powers.sp,?_⟩
    rw [f.hH]; exact Proof.AesGcm.powers8Repr_congr (fun i hi => fr.bytes (R := ⟨stackArg o 2,128⟩)
      (keep c.ext.powersWork) (show 128≤2^64 by decide) hi) c.powers.repr
  refine ⟨?_,?_,?_,fr⟩
  · refine ⟨sp ▸ f.env,by simpa using f.x22.trans e.x22,f.x23,f.x26,c.nr,
      c.src.of_eq rd wr,c.dst.of_eq rd wr,c.mode,call,?_,?_,(get 232 (by decide) (by decide)).trans e.src,
      (get 320 (by decide) (by decide)).trans e.dst,?_,?_,?_,?_,?_,?_⟩
    · rw [sp]; exact fr.readW (r := slotR o.sp 16) (Region.contains_self _ _) (keep c.ext.slotWork) (by decide)
    · rw [rd,wr,sp]; exact c.args 2 (by decide)
    · simpa only [lenO,nBytes,BitVec.ofNat_toNat,BitVec.setWidth_eq] using (get 240 (by decide) (by decide)).trans e.len
    · simp only [Aad,length_bytesAt,BitVec.ofNat_toNat]; exact (get 224 (by decide) (by decide)).trans e.alen
    · rw [hH]; exact f.j0
    · rw [hH]; exact f.cb
    · rw [hH]; exact f.y
    · rw [hH]; exact f.key
  · exact ⟨c.ext.powersWork,c.ext.powersOut,sp ▸ c.ext.slotWork,sp ▸ c.ext.slotOut⟩
  · apply e.saved.frame f.frame
    intro r hr
    rcases List.mem_append.mp hr with h|h
    · exact saved_j0Frame c.lay r h
    · simp only [List.mem_singleton] at h; subst r
      exact Offset.disjoint W (.inl (by decide)) (by decide) (by decide)

theorem body_ok {wn : Nat} {W : Addr} {o : State} (v : GcmImpl) (g : GhashWithImpl) (fused : Bool)
    (gh : Gh8Ok) (mk : MulKey) (preparedKey : FirstPower) (c : Inner wn W o) (hv : v.ctr.scratch ≤ wn-512)
    (hn : (o.gpr .x3).toNat = 12) (ha : (o.gpr .x5).toNat ≤ 16) (hb : fused = true → 128 ≤ nBytes o) :
    WP isa (preparedBody v.callees g.fn fused (!v.calls.stitch)) o fun z => GprAbi o z ∧ result o z := by
  refine WP.seq ((entry_ok c.hw c.args c.argsWork c.perm).mono ?_)
  intro a e
  refine WP.seq ((frontReady c e mk preparedKey ha).mono ?_)
  intro t f
  obtain ⟨q,ext,saved,fr⟩ := fromFront c e f
  have rd := f.rd.trans e.rd
  have wr := f.wr.trans e.wr
  have sp := f.env.sp
  have aLen : (Aad o).length < 2^64 := by rw [Aad,length_bytesAt]; exact (o.gpr .x5).isLt
  have verified := (afterFront_ok v g fused gh mk c.lay q ext hb aLen hv saved sp (by rw [wr]; exact c.tag)
    (f.x28.trans e.x28) c.tagWork c.dstTag).mono (Q' := fun z => GprAbi o z ∧ result o z) (by
      intro z ⟨abi,_,enc⟩
      have key := ciph_frame fr (fun r hr => by simp only [List.mem_singleton] at hr; subst r; exact c.lay.cw') c.nr
      have text := bytesAt_frame fr (by simpa only [List.mem_singleton,forall_eq] using c.src.w) (Nat.le_of_lt c.src.lt)
      have hh : ctxH t.mem (o.gpr .x0) = ctxH o.mem (o.gpr .x0) := f.hH
      rw [key,hh,text] at enc
      exact ⟨abi,by unfold result; rw [hn]; exact enc⟩)
  rw [show v.calls.stitch = v.stitch from rfl]
  simpa only [afterFront,encPart,finalPart,finishProgram,WP.seq_iff (M := isa)] using verified

end VG.Proof.AesGcm.AArch64.Contiguous.Prepared

/-! ## The prepared seal uses one native call frame, for either buffer layout. -/

namespace VG.Proof.AesGcm.AArch64.Contiguous.Prepared
open VG VG.AArch64 VG.Impl.AesGcm.AArch64
open VG.Impl.AesGcm.AArch64.Contiguous
open VG.Impl.StackScratch.AArch64
open VG.Proof.AesGcm.AArch64.DirectGather (genBase genStack genWork genState RecordEntry)
open VG.Proof.Gcm.AArch64.Pmull (MulKey)
open VG.Proof.Gcm.AArch64.Stitch (Gh8Ok)
open VG.Spec.Aes (bytesAt)

theorem pushed {o : State} {wn : Nat} (c : Caller o) (hi : wn ≤ 2560) (align : wn%16=0) :
    let a := allocated (wn+32) o
    execBlock isa (setArgs (wn+32) 3) a = some (setArgsState (wn+32) 3 a,setArgsTrace (wn+32) a.sp 3) ∧
    RecordEntry o (setArgsState (wn+32) 3 a) wn := by
  apply DirectGather.recordEntry_run o hi _ align
  intro i h
  obtain ⟨r,hr,loc⟩ := c.read _ _ ⟨callerArgs o,by simp,DirectGather.stackArg_contains o i h⟩
  exact ⟨r,by rcases List.mem_append.mp hr with l|w; exact List.mem_append_left _ l; exact List.mem_append_right _ (List.mem_cons_of_mem _ w),loc⟩

theorem inner {o s : State} {wn : Nat} (c : Caller o) (p : Powers o) (e : RecordEntry o s wn)
    (lo : 768 ≤ wn) (iv : (o.gpr .x3).toNat = 12) : Inner wn (genWork o wn) s := by
  have lim := e.bound
  have sub : (genStack o wn).Sub (below o.sp 2640) := Offset.sub_below _ (by omega) (by omega)
  have wk : (workR wn (genWork o wn)).Sub (genStack o wn) := Offset.sub_base (genBase o wn) (by change 32+wn≤wn+32; omega)
  have st := DirectGather.genState_sub o lo
  have apart (r : Region) (hr : r ∈ externalRegions o) : r.Disjoint (workR wn (genWork o wn)) :=
    ((c.stack _ hr).symm.sub_right sub).sub_right wk
  have ctx := apart (Gather.kR .plain o) (by simp [externalRegions])
  have lay := DirectGather.recordLay lim lo ctx (c.nowrap (Gather.kR .plain o) (by simp [externalRegions]))
    (by have := c.room; omega)
  have widen : Covers (o.rd++o.wr) (s.rd++s.wr) := Covers.of_mem fun r hr => by
    rw [e.rd,e.wr]; rcases List.mem_append.mp hr with l|w
    · exact List.mem_append_left _ l
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ w)
  have widenW : Covers o.wr s.wr := Covers.of_mem fun r hr => by rw [e.wr]; exact List.mem_cons_of_mem _ hr
  have read (r : Region) (hr : r ∈ [Gather.kR .plain o,Gather.nR o,Gather.aR o,srcR o,callerArgs o]) : Covers [r] (s.rd++s.wr) :=
    (Covers.of_mem (by simpa only [List.mem_singleton,forall_eq] using hr)).trans (c.read.trans widen)
  have write (r : Region) (hr : r ∈ [dstR o,tagR o]) : Covers [r] s.wr :=
    (Covers.of_mem (by simpa only [List.mem_singleton,forall_eq] using hr)).trans (c.write.trans widenW)
  have cover : Covers [workR wn (genWork o wn)] s.wr := by
    rw [e.wr]; exact Covers.of_sub fun r hr => List.mem_singleton.mp hr ▸ ⟨_,List.mem_cons_self ..,32,rfl,by change 32+wn≤wn+32; omega⟩
  have perm : Perm wn (o.gpr .x0) (genState o wn) (genWork o wn) s :=
    ⟨read _ (by simp),covers_off cover (by omega) (by omega),cover,lo,lim⟩
  have arg (i : Nat) (hi : i < 4) : InRegions (s.rd++s.wr) (stackArgAddr s i) 8 := by
    rw [e.wr,stackArgAddr,e.sp]; exact ⟨_,List.mem_append_right _ (List.mem_cons_self ..),Offset.contains_base _
      (by change 8*i+8≤wn+32; omega) (by omega)⟩
  have argSep {i : Nat} (hi : i+8 ≤ 32) : (slotR s.sp i).Disjoint (workR wn (genWork o wn)) := by
    rw [e.sp]; exact Offset.disjoint (genBase o wn) (e := 32) (.inl hi) (by omega) (by omega)
  have localSub := Region.sub_prefix (base := genBase o wn) (show 32 ≤ wn+32 by omega)
  have frame : Frame [genStack o wn] o.mem s.mem := e.frame.sub fun r hr => ⟨_,List.mem_singleton_self _,
    List.mem_singleton.mp hr ▸ localSub⟩
  have powers := p.stack.sub_right sub
  have power : GhWCall s (o.gpr .x0) (word (genState o wn) 16) (word (genWork o wn) 512) (stackArg o 2) := by
    have w := powers.sub_right wk
    refine ⟨p.read.trans widen,(w.sub_right (fun x h => st x ((Lay.stSub (by decide : 16+16≤80)) x h))).symm,
      (w.sub_right (Lay.wSub (by omega))).symm,?_⟩
    rw [blockAt_frame frame (fun r hr => List.mem_singleton.mp hr ▸
      (((c.stack _ (by simp [externalRegions] : Gather.kR .plain o ∈ externalRegions o)).symm.sub_right sub).sub_left (Lay.ctxSub (by decide))))]
    exact Proof.AesGcm.powers8Repr_congr (fun i hi => frame.bytes (R := powerR o)
      (by simpa only [List.mem_singleton,forall_eq] using powers) (show 128≤2^64 by decide) hi) p.repr
  have data (r : Region) (hr : r ∈ externalRegions o) (lt : r.len < 2^64) (rd : Covers [r] (s.rd++s.wr)) :
      DataOk wn (genState o wn) (genWork o wn) s r.base r.len :=
    ⟨rd,lt,c.nowrap _ hr,(apart r hr).sub_right st,apart r hr⟩
  have nonce := data (Gather.nR o) (by simp [externalRegions]) (o.gpr .x3).isLt (read _ (by simp))
  have aad := data (Gather.aR o) (by simp [externalRegions]) (o.gpr .x5).isLt (read _ (by simp))
  have source := data (srcR o) (by simp [externalRegions]) (stackArg o 0).isLt (read _ (by simp))
  have dst := data (dstR o) (by simp [externalRegions]) (stackArg o 0).isLt (covers_left (write _ (by simp)))
  have regs : ∀ r ∈ [Reg.x0,.x1,.x2,.x3,.x4,.x5,.x6,.x7], s.gpr r = o.gpr r :=
    fun r hr => e.regs _ (by intro h; subst r; contradiction) (by intro h; subst r; contradiction)
  have args (i : Nat) (h : i<3) : stackArg s i = stackArg o i := e.args i h
  have ex : External wn (nBytes o) (genWork o wn) (o.gpr .x7) (stackArg o 2) s := by
    refine ⟨powers.sub_right wk,p.dst,argSep (by decide),?_⟩
    rw [e.sp]; exact (((c.stack (dstR o) (by simp [externalRegions])).sub_left sub).sub_left (Offset.sub_base _ (by change 16+8≤wn+32; omega)))
  have mode : BufferLayout (o.gpr .x6) (o.gpr .x7) (nBytes o) :=
    c.sd.elim Or.inr (fun h => Or.inl h.symm)
  constructor <;> try simp only [regs .x0 (by decide),regs .x1 (by decide),regs .x2 (by decide),regs .x4 (by decide),
    regs .x5 (by decide),regs .x6 (by decide),regs .x7 (by decide),tagR,dstR,nBytes,
    args 0 (by decide),args 1 (by decide),args 2 (by decide)]
  · exact lay
  · exact perm
  · exact e.work
  · exact arg
  · intro i hi; exact argSep (by omega)
  · exact power
  · exact ex
  · exact c.rounds
  · simpa only [Gather.nR,Gather.NL,Gather.Nn,iv] using nonce
  · exact aad
  · exact source
  · exact ⟨dst,write (dstR o) (by simp),c.kd⟩
  · exact mode
  · exact write (tagR o) (by simp)
  · exact apart (tagR o) (by simp [externalRegions])
  · exact c.dt

theorem entryResult {o s z : State} {wn : Nat} (e : RecordEntry o s wn) (c : Caller o) (post : result s z) :
    result o z := by
  have hi := e.bound
  have sub : (genStack o wn).Sub (below o.sp 2640) := Offset.sub_below _ (by omega) (by omega)
  have localSub : (⟨genBase o wn,32⟩ : Region).Sub (genStack o wn) := Region.sub_prefix (by omega)
  have apart {r : Region} (hr : r ∈ externalRegions o) : ∀ w ∈ [⟨genBase o wn,32⟩], r.Disjoint w :=
    by simpa only [List.mem_singleton,forall_eq] using (((c.stack _ hr).symm.sub_right sub).sub_right localSub)
  have key : Spec.Gcm.ctxCiph s.mem (o.gpr .x0) (o.gpr .x1).toNat = Spec.Gcm.ctxCiph o.mem (o.gpr .x0) (o.gpr .x1).toNat :=
    ciph_frame e.frame (apart (r := Gather.kR .plain o) (by simp [externalRegions])) c.rounds
  have hash := blockAt_frame e.frame (fun r hr => (apart (r := Gather.kR .plain o) (by simp [externalRegions]) r hr).sub_left
    (Lay.ctxSub (d := 240) (n := 16) (by decide)))
  change Spec.Gcm.ctxH s.mem (o.gpr .x0) = Spec.Gcm.ctxH o.mem (o.gpr .x0) at hash
  have bytes (r : Region) (hr : r ∈ externalRegions o) (lt : r.len ≤ 2^64) := bytesAt_frame e.frame (apart hr) lt
  have keep : ∀ r ∈ [Reg.x0,.x1,.x2,.x3,.x4,.x5,.x6,.x7], s.gpr r = o.gpr r :=
    fun r hr => e.regs _ (by intro h; subst r; contradiction) (by intro h; subst r; contradiction)
  have args (i : Nat) (h : i<3) : stackArg s i = stackArg o i := e.args i h
  unfold result at post ⊢
  rw [keep _ (by decide),keep .x1 (by decide),keep .x2 (by decide),keep .x3 (by decide),keep .x4 (by decide),
    keep .x5 (by decide),keep .x6 (by decide),keep .x7 (by decide),args 0 (by decide),args 1 (by decide),key,hash] at post
  rw [bytes (Gather.nR o) (by simp [externalRegions]) (Nat.le_of_lt (o.gpr .x3).isLt),
    bytes (Gather.aR o) (by simp [externalRegions]) (Nat.le_of_lt (o.gpr .x5).isLt),
    bytes (srcR o) (by simp [externalRegions]) (Nat.le_of_lt (stackArg o 0).isLt)] at post
  exact post

theorem frame_ok {o : State} (v : GcmImpl) (g : GhashWithImpl) (fused : Bool) (gh : Gh8Ok) (mk : MulKey) (preparedKey : FirstPower)
    (c : Caller o) (p : Powers o) (iv : (o.gpr .x3).toNat = 12) (ha : (o.gpr .x5).toNat ≤ 16)
    (hn : fused = true → 128 ≤ nBytes o) (lo : 768 ≤ v.calls.pwWn) (hi : v.calls.pwWn ≤ 2560)
    (align : v.calls.pwWn % 16 = 0) (hv : v.ctr.scratch ≤ v.calls.pwWn-512)
    (keep : (Impl.StackScratch.AArch64.withStackArgScratch (v.calls.pwWn+32) 3
      (preparedBody v.callees g.fn fused false)).allInstrs keepsV = true) :
    WP isa (preparedFrame v.calls g.fn fused) o fun t => abiPreserved o t ∧ result o t := by
  suffices raw : WP isa (preparedFrame v.calls g.fn fused) o (fun t => GprAbi o t ∧ result o t) by
    obtain ⟨tr,t,ex,⟨hg,hs⟩,post⟩ := raw
    exact ⟨tr,t,ex,⟨hg,hs,preparedVectors v.calls g.fn fused keep ex⟩,post⟩
  obtain ⟨run,e⟩ := pushed c hi align
  have en := inner c p e lo iv
  apply WP.alloc ⟨by omega,by omega,by omega⟩ (by have := c.room; omega)
  refine WP.seq ⟨_,_,Exec.block run,?_⟩
  have nr := e.regs .x3 (by decide) (by decide)
  have al := e.regs .x5 (by decide) (by decide)
  have len := e.args 0 (by decide)
  refine (body_ok v g fused gh mk preparedKey en hv (by rw [nr]; exact iv) (by rw [al]; exact ha)
    (by intro h; change 128 ≤ (stackArg _ 0).toNat; rw [show stackArg _ 0 = stackArg o 0 from len]; exact hn h)).mono ?_
  intro z ⟨abi,post⟩ m u fr
  have hold : ∀ r ∈ preserved, r ≠ .x16 ∧ r ≠ .x17 := by decide
  exact ⟨⟨fun r hr => (abi.1 r hr).trans (e.regs r (hold r hr).1 (hold r hr).2),
    by change z.sp+BitVec.ofNat 64 (v.calls.pwWn+32) = o.sp
       rw [abi.2,e.sp,genBase,BitVec.sub_add_cancel]⟩,
    result_frame c (by omega) (entryResult e c post) fr⟩

end VG.Proof.AesGcm.AArch64.Contiguous.Prepared

/-! ## Public round counts, lengths and addresses fix the entire trace of
both prepared records, from stack setup through the final return. -/

namespace VG.Proof.AesGcm.AArch64.Contiguous.Prepared
open VG VG.AArch64 VG.AArch64.RegUpd VG.Impl.AesGcm.AArch64 VG.Impl.AesGcm.AArch64.Contiguous
open VG.Proof.Gcm.AArch64.Pmull (MulKey)
open VG.Proof.Gcm.AArch64.Stitch (Gh8Ok)

theorem entry_rel {wn : Nat} {W : Addr} {a b : State} (ca : Inner wn W a) (cb : Inner wn W b) (sp : a.sp = b.sp) :
    RelCT isa (Eq2 a b) (.block preparedArgs) TT := by
  let head : List Instr := [.ldrSp .x9 24]
  have run {o : State} (c : Inner wn W o) : WP isa (.block head) o fun s => s.gpr .x9 = W ∧ s.sp = o.sp := by
    have wr := c.args 3 (by decide)
    change InRegions _ (o.sp+24#64) 8 at wr
    have w : o.mem.read (o.sp+24#64) 8 = W := c.hw
    refine WP.of_runBlock ⟨o.write .x .x9 W,by arun [head,wr,w],?_,rfl⟩
    simp [gpr_write]
  change RelCT isa _ (.block (head ++ preparedArgs.tail)) _
  apply VG.RelCT.block_append
  refine rel_seq (rel_taint [] sp (by agree_tac []) ⟨.block [] 256,by decide⟩) (run ca) (run cb) ?_
  intro x y ⟨x9,sx⟩ ⟨y9,sy⟩
  exact rel_taint [.x9] (sx.trans (sp.trans sy.symm)) (by agree_tac [x9,y9]) ⟨_,by taint_decide⟩

theorem body_rel {wn : Nat} {W : Addr} {a b : State} (v : GcmImpl) (g : GhashWithImpl) (fused : Bool)
    (gh : Gh8Ok) (mk : MulKey) (preparedKey : FirstPower) (ca : Inner wn W a) (cb : Inner wn W b) (hv : v.ctr.scratch ≤ wn-512)
    (aa : (a.gpr .x5).toNat ≤ 16) (ba : (b.gpr .x5).toNat ≤ 16)
    (hn : fused = true → 128 ≤ nBytes a) (pub : onePub 3 a b) :
    RelCT isa (Eq2 a b) (preparedBody v.callees g.fn fused (!v.calls.stitch)) TT := by
  obtain ⟨q0,q1,q2,_,q4,q5,q6,q7,sp,stk⟩ := pub
  have size := congrArg BitVec.toNat (stk 0 (by decide))
  refine rel_seq (entry_rel ca cb sp) (entry_ok ca.hw ca.args ca.argsWork ca.perm)
    (entry_ok cb.hw cb.args cb.argsWork cb.perm) ?_
  intro u z e f
  have sEq := e.env.sp.trans (sp.trans f.env.sp.symm)
  have cc : RelCT isa (Eq2 u z) cachedFront TT := by
    refine rel_seq (rel_taint [] sEq (by agree_tac []) ⟨_,by taint_decide⟩)
      (powerPtr_ok e (ca.args 2 (by decide)) ca.ext.slotWork)
      (powerPtr_ok f (cb.args 2 (by decide)) cb.ext.slotWork) ?_
    rintro _ _ rfl rfl
    refine rel_taint [.x4,.x5,.x6,.x7,.x8,.x19,.x20,.x21,.x23] sEq ?_ ⟨_,by taint_decide⟩
    agree_tac [withPower,gpr_write,e.x4,f.x4,e.x5,f.x5,e.x6,f.x6,e.x7,f.x7,e.env.x19,f.env.x19,
      e.env.x20,f.env.x20,e.env.x21,f.env.x21,e.x23,f.x23,q0,q2,q4,q5,q6,stk 0 (by decide),stk 2 (by decide)] <;> simp
  refine rel_seq cc (frontReady ca e mk preparedKey aa) (frontReady cb f mk preparedKey ba) ?_
  intro t w ft fw
  obtain ⟨x,ex,_,_⟩ := fromFront ca e ft
  obtain ⟨y,ey,_,_⟩ := fromFront cb f fw
  have nr := congrArg BitVec.toNat q1
  have n : nBytes a = nBytes b := size
  have pp := stk 2 (by decide)
  rw [← nr,← n,← q0,← q6,← q7,← pp] at y
  rw [← n,← q7,← pp] at ey
  have x28 := (ft.x28.trans (e.x28.trans (stk 1 (by decide)))).trans (fw.x28.trans f.x28).symm
  exact record_rel v g fused gh ca.lay x y ex ey (ft.env.sp.trans (sp.trans fw.env.sp.symm)) x28 hn hv

theorem frame_rel {a b : State} (v : GcmImpl) (g : GhashWithImpl) (fused : Bool)
    (gh : Gh8Ok) (mk : MulKey) (preparedKey : FirstPower) (ca : Caller a) (cb : Caller b) (pa : Powers a) (pb : Powers b)
    (ai : (a.gpr .x3).toNat = 12) (bi : (b.gpr .x3).toNat = 12)
    (aa : (a.gpr .x5).toNat ≤ 16) (ba : (b.gpr .x5).toNat ≤ 16)
    (hn : fused = true → 128 ≤ nBytes a) (lo : 768 ≤ v.calls.pwWn) (hi : v.calls.pwWn ≤ 2560)
    (align : v.calls.pwWn % 16 = 0) (hv : v.ctr.scratch ≤ v.calls.pwWn-512) (pub : onePub 3 a b) :
    RelCT isa (Eq2 a b) (preparedFrame v.calls g.fn fused) TT := by
  let wn := v.calls.pwWn
  let u := setArgsState (wn+32) 3 (allocated (wn+32) a)
  let z := setArgsState (wn+32) 3 (allocated (wn+32) b)
  obtain ⟨ra,e⟩ := pushed ca hi align
  obtain ⟨rb,f⟩ := pushed cb hi align
  obtain ⟨q0,q1,q2,q3,q4,q5,q6,q7,sp,stk⟩ := pub
  have base : DirectGather.genWork a wn = DirectGather.genWork b wn := by simp only [DirectGather.genWork,DirectGather.genBase,sp]
  have sp' : u.sp = z.sp := by rw [e.sp,f.sp,DirectGather.genBase,DirectGather.genBase,sp]
  have eq (r : Reg) (h16 : r ≠ .x16) (h17 : r ≠ .x17) (h : a.gpr r = b.gpr r) : u.gpr r = z.gpr r :=
    (e.regs _ h16 h17).trans (h.trans (f.regs _ h16 h17).symm)
  have pub' : onePub 3 u z :=
    ⟨eq _ (by decide) (by decide) q0,eq _ (by decide) (by decide) q1,eq _ (by decide) (by decide) q2,
      eq _ (by decide) (by decide) q3,eq _ (by decide) (by decide) q4,eq _ (by decide) (by decide) q5,
      eq _ (by decide) (by decide) q6,eq _ (by decide) (by decide) q7,sp',
      fun i hi => (e.args i hi).trans ((stk i hi).trans (f.args i hi).symm)⟩
  apply RelCT.alloc (P := Eq2 a b) (R := TT)
  apply RelCT.seq (R := Eq2 u z)
  · rintro x y tx ty x' y' ⟨_,_,⟨rfl,rfl⟩,rfl,rfl⟩ ex ey
    obtain ⟨rfl,rfl⟩ := Exec.det ex (.block ra)
    obtain ⟨rfl,rfl⟩ := Exec.det ey (.block rb)
    exact ⟨by simp only [allocated,sp],rfl,rfl⟩
  · have p := inner ca pa e lo ai
    have p' := inner cb pb f lo bi
    exact body_rel v g fused gh mk preparedKey p (base ▸ p') hv (by rw [e.regs .x5 (by decide) (by decide)]; exact aa)
      (by rw [f.regs .x5 (by decide) (by decide)]; exact ba) (fun h => by
        change 128 ≤ (stackArg u 0).toNat; rw [show stackArg u 0 = stackArg a 0 from e.args 0 (by decide)]; exact hn h) pub'

end VG.Proof.AesGcm.AArch64.Contiguous.Prepared

end

/-! Register preservation and stack high-water bounds of the contiguous record
frames, including the called CPU-specific counter and hash functions. -/

@[expose] public section
namespace VG.Proof.AesGcm.AArch64.Contiguous

open VG VG.AArch64 VG.AArch64.Scrub VG.Impl.Scrub.AArch64
open VG.Impl.AesGcm.AArch64 (Calls)
open VG.Impl.AesGcm.AArch64.Fn (own)
open VG.Impl.AesGcm.AArch64.Contiguous
open VG.Impl.StackScratch.AArch64 (withStackArgScratch)

theorem shortSide : scrubSide shortFrame 368 0 own [] = true := by lit_decide

/-- The selected cipher and hashing implementation supplies these facts once at
registration. All memory and timing proofs below work for every selection. -/
structure BackendFacts (v : GcmImpl) (g : GhashWithImpl) : Prop where
  sizes : 768 ≤ v.calls.pwWn ∧ v.calls.pwWn ≤ 2560 ∧ v.calls.pwWn % 16 = 0
  scratch : v.ctr.scratch ≤ v.calls.pwWn-512
  fallbackOk : Standalone.BodyOk v
  fallbackRel : Standalone.BodyRel v
  fallbackSide : scrubSide (Standalone.frame v.calls) (v.calls.pwWn+32) 0
    (Impl.AesGcm.AArch64.Contiguous.Standalone.clear v.calls) [] = true
  fallbackVectors : (withStackArgScratch (v.calls.pwWn+32) 2
    (Impl.AesGcm.AArch64.Contiguous.Standalone.bodyWith v.calls false)).allInstrs keepsV = true
  prepared (f : Bool) : scrubSide (preparedFrame v.calls g.fn f) (v.calls.pwWn+32) 0 (preparedClear f (!v.calls.stitch)) [] = true
  vectors (f : Bool) : (withStackArgScratch (v.calls.pwWn+32) 3 (preparedBody v.callees g.fn f false)).allInstrs keepsV = true
  hash16 : DirectGather.Hash16WithOk
  hash : DirectGather.HashEightWithOk
  stitch : VG.Proof.Gcm.AArch64.Stitch.Gh8Ok
  mul : VG.Proof.Gcm.AArch64.Pmull.MulKey
  preparedKey : ∀ H, VG.Proof.Gcm.AArch64.Pmull.keyV H = VG.Proof.Gcm.AArch64.Pmull.pp H 1

end VG.Proof.AesGcm.AArch64.Contiguous

/-! ## Correctness, trace equality and erasure of each public-length specialization.
All leaves read the plaintext from the source in the caller's initial state. -/

namespace VG.Proof.AesGcm.AArch64.Contiguous
open VG VG.AArch64 VG.AArch64.Scrub VG.Impl.Scrub.AArch64
open VG.Impl.AesGcm.AArch64.Contiguous
open VG.Impl.AesGcm.AArch64.Fn (own)

def standard (s : State) : Prop := (s.gpr .x3).toNat=12 ∧ (s.gpr .x5).toNat≤16
def prepared (fused : Bool) (s : State) : Prop := standard s ∧ (fused=true → 128 ≤ (stackArg s 0).toNat)
def bounded (s : State) : Prop := standard s ∧ (stackArg s 0).toNat ≤ 224
def short (s : State) : Prop := standard s ∧ (stackArg s 0).toNat ≤ 96

theorem generalLeaf {v : GcmImpl} {g : GhashWithImpl} (facts : BackendFacts v g) (sat : ∃ s, (leafContract (fun _ => True)).pre s) :
    VerifiedScrubbed target (Impl.AesGcm.AArch64.Contiguous.Standalone.prog v.calls) (leafContract (fun _ => True)) 0 :=
  Standalone.standaloneLeaf v facts.fallbackOk facts.fallbackRel facts.sizes facts.fallbackVectors facts.fallbackSide sat

theorem shortLeaf (hash : DirectGather.HashEightWithOk) (sat : ∃ s, (leafContract short).pre s) :
    VerifiedScrubbed target (scrubAll 368 0 own shortFrame) (leafContract short) 0 := by
  apply scrubLeaf (by decide) shortSide
  refine ⟨fun _ h => Short.frame_ok hash h.1 h.2.1 h.2.2.1.1 h.2.2.1.2 h.2.2.2
    (DirectGather.keepsV_of_gatherSide shortSide),ct_of ?_,sat⟩
  intro a b pa pb pub
  exact Short.frame_rel hash pa.1 pb.1 pa.2.1 pb.2.1 pa.2.2.1.1 pb.2.2.1.1 pa.2.2.1.2 pb.2.2.1.2
    pa.2.2.2 pb.2.2.2 pub.1

theorem preparedLeaf {v : GcmImpl} {g : GhashWithImpl} (facts : BackendFacts v g) (f : Bool) (sat : ∃ s, (leafContract (prepared f)).pre s) :
    VerifiedScrubbed target (scrubAll (v.calls.pwWn+32) 0 (preparedClear f (!v.calls.stitch)) (preparedFrame v.calls g.fn f))
      (leafContract (prepared f)) 0 := by
  have sz := facts.sizes
  have hv := facts.scratch
  have side := facts.prepared f
  apply scrubLeaf (by omega) side
  refine ⟨fun _ h => Prepared.frame_ok v g f facts.stitch facts.mul facts.preparedKey h.1 h.2.1 h.2.2.1.1 h.2.2.1.2 h.2.2.2
    sz.1 sz.2.1 sz.2.2 hv (facts.vectors f),ct_of ?_,sat⟩
  intro a b pa pb pub
  exact Prepared.frame_rel v g f facts.stitch facts.mul facts.preparedKey pa.1 pb.1 pa.2.1 pb.2.1 pa.2.2.1.1 pb.2.2.1.1
    pa.2.2.1.2 pb.2.2.1.2 pa.2.2.2 sz.1 sz.2.1 sz.2.2 hv pub.1

end VG.Proof.AesGcm.AArch64.Contiguous

namespace VG.Proof.AesGcm.AArch64.Contiguous
open VG VG.AArch64 VG.AArch64.Scrub VG.Impl.Scrub.AArch64 VG.Impl.AesGcm.AArch64.Contiguous
open VG.Impl.AesGcm.AArch64.Fn (own)
theorem boundedLeaf (hash : DirectGather.Hash16WithOk)
    (sat : ∃ s, (leafContract bounded).pre s) :
    VerifiedScrubbed target (scrubAll 752 0 own Impl.AesGcm.AArch64.Contiguous.MediumDirect.frame) (leafContract bounded) 0 := by
  have side : scrubSide Impl.AesGcm.AArch64.Contiguous.MediumDirect.frame 752 0 own [] = true := by kernel_rfl
  apply scrubLeaf (by decide) side
  refine ⟨fun _ h => MediumDirect.frame_ok hash h.1 h.2.1 h.2.2.1.1 h.2.2.1.2 h.2.2.2
    (DirectGather.keepsV_of_gatherSide side),ct_of ?_,sat⟩
  intro a b pa pb pub
  exact MediumDirect.frame_rel hash pa.1 pb.1 pa.2.1 pb.2.1 pa.2.2.1.1 pb.2.2.1.1
    pa.2.2.1.2 pb.2.2.1.2 pa.2.2.2 pb.2.2.2 pub.1

end VG.Proof.AesGcm.AArch64.Contiguous
