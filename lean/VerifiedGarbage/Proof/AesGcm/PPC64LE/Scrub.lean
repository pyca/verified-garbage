module

public import VerifiedGarbage.Impl.AesGcm.PPC64LE.DirectGather
public import VerifiedGarbage.Impl.AesGcm.PPC64LE.Fn
public import VerifiedGarbage.Proof.AesGcm.PPC64LE.Blocks
public import VerifiedGarbage.Proof.AesGcm.PPC64LE.CTFin
public import VerifiedGarbage.Proof.AesGcm.PPC64LE.DirectGather.Bind
public import VerifiedGarbage.Proof.AesGcm.PPC64LE.DirectGather.Bulk
public import VerifiedGarbage.Proof.AesGcm.PPC64LE.DirectGather.Finish
public import VerifiedGarbage.Proof.AesGcm.PPC64LE.DirectGather.Loop
public import VerifiedGarbage.Proof.AesGcm.PPC64LE.DirectGather.Return
public import VerifiedGarbage.Proof.AesGcm.PPC64LE.Frame
public import VerifiedGarbage.Proof.AesGcm.PPC64LE.OpenTo.Verified
public import VerifiedGarbage.Proof.AesGcm.PPC64LE.SealEntry
public import VerifiedGarbage.Proof.AesGcm.PPC64LE.SplitBlocks.Verified
public import VerifiedGarbage.Proof.AesGcm.RoundsTo
public import VerifiedGarbage.Proof.Framework.PPC64LE.ScrubProved
public import VerifiedGarbage.Proof.Framework.PPC64LE.Vector
public import VerifiedGarbage.Proof.Framework.Registration
public import VerifiedGarbage.Proof.Gather.PPC64LE.LoopCT
public import VerifiedGarbage.Spec.Gcm.Contract
public import VerifiedGarbage.Spec.Gcm.OutOfPlace
import VerifiedGarbage.Proof.Aes.PPC64LE.CodeLit
import VerifiedGarbage.Proof.AesGcm.PPC64LE.Absorb
import VerifiedGarbage.Proof.AesGcm.PPC64LE.Blocks.Lit
import VerifiedGarbage.Proof.AesGcm.PPC64LE.CTAbsorb
import VerifiedGarbage.Proof.AesGcm.PPC64LE.CTOne
import VerifiedGarbage.Proof.AesGcm.PPC64LE.GatherSplit.Contract
import VerifiedGarbage.Proof.AesGcm.PPC64LE.SplitBlocks.CT
import VerifiedGarbage.Proof.AesGcm.PPC64LE.SplitBlocks.Lit
import VerifiedGarbage.Proof.AesGcm.PPC64LE.TextAbsorb
import VerifiedGarbage.Proof.AesGcm.Scratch
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.PPC64LE.Alloc
import VerifiedGarbage.Proof.Framework.PPC64LE.Inline
import VerifiedGarbage.Proof.Framework.PPC64LE.RelCT
import VerifiedGarbage.Proof.Framework.PPC64LE.Run
import VerifiedGarbage.Proof.Framework.RelCTAssoc
import VerifiedGarbage.Proof.Framework.Sig
import VerifiedGarbage.Proof.Framework.SigEval
import VerifiedGarbage.Proof.Gcm.PPC64LE.Vpmsum.Lit
meta import VerifiedGarbage.Impl.AesGcm.PPC64LE
meta import VerifiedGarbage.Impl.AesGcm.PPC64LE.DirectGather
meta import VerifiedGarbage.Proof.AesGcm.PPC64LE.DirectGather.Bind
meta import VerifiedGarbage.Proof.AesGcm.PPC64LE.DirectGather.Finish
meta import VerifiedGarbage.Proof.Framework.PPC64LE.Taint
meta import VerifiedGarbage.Proof.Framework.PPC64LE.Vector

/-! # Public addresses and loop bounds for direct POWER8 fragment encryption -/

@[expose] public section
namespace VG.Proof.AesGcm.PPC64LE.DirectGather
open VG VG.PPC64LE VG.Impl.AesGcm.PPC64LE.DirectGather
open VG.Proof.Gather.PPC64LE (Eq2 TT rel_taint)

def piecePublic : List Reg := [.r21,.r24,.r25,.r27,.r28,.r29,.r30,.r31]

theorem piece_certificate : ∃ h, (vectorTaint.check (Taint.ofRegs piecePublic) piece h).isSome=true :=
  ⟨_,by taint_decide⟩

theorem piece_rel {s t : State} (sp : s.sp=t.sp) (agree : ∀ r ∈ piecePublic, s.gpr r=t.gpr r) :
    RelCT isa (Eq2 s t) piece TT := by
  obtain ⟨_,hc⟩ := piece_certificate
  exact RelCT.taint (A := vectorTaint) (Taint.ofRegs piecePublic) (fun a b ⟨rfl,rfl⟩ =>
    ⟨sp,fun r hr => agree r (Taint.mem_ofRegs.mp hr)⟩) hc

end VG.Proof.AesGcm.PPC64LE.DirectGather

/-! # Trace of the fused POWER8 helper and its caller's memory accesses -/

@[expose] public section
namespace VG.Proof.AesGcm.PPC64LE.DirectGather
open VG VG.PPC64LE VG.Impl.AesGcm.PPC64LE.DirectGather
open VG.Proof.Gather.PPC64LE (Eq2 TT rel_seq rel_taint rel_ite)
open VG.Proof.AesGcm.PPC64LE.SealSplit.Call (reads writes)

structure SharedRegs (V₁ V₂ : Reg → Addr) : Prop where
  data : V₁ .r27=V₂ .r27
  rounds : V₁ .r28=V₂ .r28
  key : V₁ .r29=V₂ .r29
  state : V₁ .r30=V₂ .r30
  work : V₁ .r31=V₂ .r31

theorem addresses_agree {V₁ V₂ : Reg → Addr} {E sp : Addr} {s t : State} (h : SharedRegs V₁ V₂)
    (e : Env (cursors V₁ E) sp s) (f : Env (cursors V₂ E) sp t)
    (ptr : s.gpr .r24=t.gpr .r24) (len : s.gpr .r25=t.gpr .r25) :
    ∀ r ∈ piecePublic, s.gpr r=t.gpr r := by
  intro r hr
  simp only [piecePublic,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (e.fr _ (by decide)).trans (f.fr .r21 (by decide)).symm
  · exact ptr
  · exact len
  · exact (e.fr _ (by decide)).trans (h.data.trans (f.fr .r27 (by decide)).symm)
  · exact e.r28.trans (h.rounds.trans f.r28.symm)
  · exact e.r29.trans (h.key.trans f.r29.symm)
  · exact e.r30.trans (h.state.trans f.r30.symm)
  · exact e.r31.trans (h.work.trans f.r31.symm)

theorem bulkRun_certificate : ∃ cert, (VG.Taint.check vectorTaint (Taint.ofRegs piecePublic) bulkRun cert).isSome=true :=
  ⟨_,by taint_decide⟩

theorem bulkRun_rel [VG.Proof.Gcm.PPC64LE.GhashLaw] [VG.Proof.Gcm.PPC64LE.Vpmsum.FoldLaw]
    {V₁ V₂ : Reg → Addr} {sp S E : Addr} {R n : Nat} {s t : State} (pub : SharedRegs V₁ V₂)
    (env : Env (cursors V₁ E) sp s) (env' : Env (cursors V₂ E) sp t)
    (_w : V₁ .r31=sp+128) (_st : V₁ .r30=sp+144)
    (p : s.gpr .r24=S) (p' : t.gpr .r24=S) (l : s.gpr .r25=BitVec.ofNat 64 n) (l' : t.gpr .r25=BitVec.ofNat 64 n)
    (_hn : n<2^64) (_hR : (V₁ .r28).toNat=R) (_rounds : R=10 ∨ R=12 ∨ R=14)
    (_space : BulkSpace sp (V₁ .r29) S E n s) (_space' : BulkSpace sp (V₂ .r29) S E n t) :
    RelCT isa (Eq2 s t) bulkRun TT := by
  obtain ⟨_,cert⟩ := bulkRun_certificate
  refine RelCT.taint (A := vectorTaint) (Taint.ofRegs piecePublic) (fun _ _ ⟨rfl,rfl⟩ => ?_) cert
  exact ⟨env.sp.trans env'.sp.symm,fun r hr => addresses_agree pub env env' (p.trans p'.symm) (l.trans l'.symm)
    r (Taint.mem_ofRegs.mp hr)⟩

theorem bulkTest (s : State) {n : Nat} (h : s.gpr .r25=BitVec.ofNat 64 n) (fit : n<2^64) :
    WP isa (.block [.lsr .d .r12 .r25 9]) s (· = s.write .r12 (BitVec.ofNat 64 (n/512))) := by
  have sh : s.gpr .r25 >>> 9=BitVec.ofNat 64 (n/512) := by rw [h]; exact shrNat 9 fit
  crun [sh]

theorem bulk_rel [VG.Proof.Gcm.PPC64LE.GhashLaw] [VG.Proof.Gcm.PPC64LE.Vpmsum.FoldLaw]
    {V₁ V₂ : Reg → Addr} {sp S E : Addr} {R n : Nat} {s t : State} (pub : SharedRegs V₁ V₂)
    (env : Env (cursors V₁ E) sp s) (env' : Env (cursors V₂ E) sp t)
    (w : V₁ .r31=sp+128) (st : V₁ .r30=sp+144)
    (p : s.gpr .r24=S) (p' : t.gpr .r24=S) (l : s.gpr .r25=BitVec.ofNat 64 n) (l' : t.gpr .r25=BitVec.ofNat 64 n)
    (hn : n<2^64) (hR : (V₁ .r28).toNat=R) (rounds : R=10 ∨ R=12 ∨ R=14)
    (space : BulkSpace sp (V₁ .r29) S E n s) (space' : BulkSpace sp (V₂ .r29) S E n t) :
    RelCT isa (Eq2 s t) bulk TT := by
  have th : ∃ hint, (taint.check (Taint.ofRegs [.r25]) (.block [.lsr .d .r12 .r25 9]) hint).isSome=true :=
    ⟨_,by taint_decide⟩
  obtain ⟨_,cert⟩ := th
  refine rel_seq (rel_taint [.r25] (env.sp.trans env'.sp.symm) (by simpa using l.trans l'.symm) cert)
    (bulkTest s l hn) (bulkTest t l' hn) (fun u v hu hv => ?_)
  subst u; subst v
  have e {V : Reg → Addr} {st' : State} (e0 : Env (cursors V E) sp st') :
      Env (cursors V E) sp (st'.write .r12 (BitVec.ofNat 64 (n/512))) :=
    e0.keep (fun r hr => by
      have h12 : r≠.r12 := by revert r; decide
      simp [State.write,h12]) rfl rfl rfl
  have z (u : State) : isa.eval (.zero .d .r12) (u.write .r12 (BitVec.ofNat 64 (n/512))) = some (decide (n/512=0)) :=
    eval_zero (by simp [State.write]) (by omega_using [hn])
  refine rel_ite (z s) (z t) (fun _ => ?_) (fun _ => ?_)
  · exact rel_taint [] (env.sp.trans env'.sp.symm) (by simp) (by taint_decide)
  · exact bulkRun_rel pub (e env) (e env') w st p p' l l' hn hR rounds (space.sub (Nat.le_refl _) rfl rfl)
      (space'.sub (Nat.le_refl _) rfl rfl)

end VG.Proof.AesGcm.PPC64LE.DirectGather

/-! # Public control flow and addresses across the gather descriptor loop -/

@[expose] public section
namespace VG.Proof.AesGcm.PPC64LE.DirectGather
open VG VG.PPC64LE VG.Impl.AesGcm.PPC64LE.DirectGather
open VG.Proof.Gather.PPC64LE (Eq2 TT rel_seq rel_ite rel_taint gl_mono gl_agree sb_agree sl_agree)

structure LoopPublic (a d : LoopArgs) (e f : State) : Prop where
  sp : a.sp=d.sp
  desc : a.desc=d.desc
  count : a.count=d.count
  regs : SharedRegs a.V d.V
  mem : ∀ j<a.count*16, e.mem (a.desc+BitVec.ofNat 64 j)=f.mem (a.desc+BitVec.ofNat 64 j)

variable {a d : LoopArgs} {e f s t u v : State} {i b c : Nat}

theorem LoopPublic.pos (p : LoopPublic a d e f) (hi : i≤a.count) : a.pos e i=d.pos f i := by
  simpa only [LoopArgs.pos,←p.desc] using gl_agree p.mem hi

theorem LoopPublic.base (p : LoopPublic a d e f) (hi : i<a.count) : a.base e i=d.base f i := by
  simpa only [LoopArgs.base,←p.desc] using sb_agree p.mem hi

theorem LoopPublic.len (p : LoopPublic a d e f) (hi : i<a.count) : a.len e i=d.len f i := by
  simpa only [LoopArgs.len,←p.desc] using sl_agree p.mem hi

theorem LoopPublic.hashed (p : LoopPublic a d e f) (hi : i≤a.count) : a.hashed e i=d.hashed f i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have lt : i<a.count := hi
    simp only [LoopArgs.hashed,p.pos (Nat.le_of_lt lt),p.len lt,ih (Nat.le_of_lt lt)]

theorem LoopPublic.atRegs (p : LoopPublic a d e f) (j : Nat) : SharedRegs (a.regs j) (d.regs j) :=
  ⟨p.regs.data,p.regs.rounds,p.regs.key,p.regs.state,p.regs.work⟩

def LoopArgs.skip (a : LoopArgs) (e : State) (i : Nat) :=
  if a.pos e i=0 then prefixLen (a.len e i) else 0

structure PieceStart (a : LoopArgs) (e : State) (i : Nat) (s : State) : Prop where
  env : Env (cursors (a.regs (i+1)) ((a.O+BitVec.ofNat 64 (a.pos e i))+BitVec.ofNat 64 (a.skip e i))) a.sp s
  ptr : s.gpr .r24=a.base e i+BitVec.ofNat 64 (a.skip e i)
  left : s.gpr .r25=BitVec.ofNat 64 (a.len e i-a.skip e i)

variable [VG.Proof.Gcm.PPC64LE.GhashLaw] [VG.Proof.Gcm.PPC64LE.Vpmsum.FoldLaw]

theorem prefix_wp (h : LoopInput a e) (prev : LoopAt a e i b s) (r : Read a e s i u) (hi : i<a.count) :
    WP isa (.ite (.zero .d .r11) bulk (.block [])) u (PieceStart a e i) := by
  have fit := Nat.lt_of_le_of_lt (gl_mono e.mem a.desc prev.idx) h.totalFit
  refine WP.ite (decide (a.pos e i=0)) (eval_zero r.offset fit) (fun yes => ?_) (fun no => ?_)
  · have z : a.pos e i=0 := by simpa using yes
    have env := r.env
    rw [z,add_ofNat_zero] at env
    have b0 : b=0 := by have bound := prev.hashLe; rw [z] at bound; omega_using [bound]
    have slot : u.mem.readW (a.sp+240) 64=0 := by rw [r.keeps.mem,prev.hashed,b0]; rfl
    exact WP.mono (bulk_wp env h.work h.state r.ptr r.left (e.mem.readW _ 64).isLt h.roundReg h.rounds
      ((prev.space h hi z).sub (Nat.le_refl _) r.keeps.rd r.keeps.wr) slot) fun _ q => by
        constructor
        · simpa only [LoopArgs.skip,z,ite_true,add_ofNat_zero] using q.env
        · simpa only [LoopArgs.skip,z,ite_true] using q.ptr
        · simpa only [LoopArgs.skip,z,ite_true] using q.left
  · have nz : a.pos e i≠0 := by simpa using no
    refine WP.block_nil ⟨?_,?_,?_⟩
    all_goals simp only [LoopArgs.skip,ite_eq_right nz,add_ofNat_zero,Nat.sub_zero]
    exact r.env
    exact r.ptr
    exact r.left

theorem iteration_rel (p : LoopPublic a d e f) (h : LoopInput a e) (g : LoopInput d f)
    (x : LoopAt a e i b s) (y : LoopAt d f i c t) (hi : i<a.count) :
    RelCT isa (Eq2 s t) (.seq (.block (next ++ ([.sub .r11 .r21 .r27] : List Instr))) (.seq (.ite (.zero .d .r11) bulk (.block [])) piece)) TT := by
  have hd : i<d.count := p.count ▸ hi
  have hsp := p.sp
  have dst := p.regs.data
  change a.O=d.O at dst
  have pos := p.pos x.idx
  have src := p.base hi
  have len := p.len hi
  have leftSp := x.env.sp.trans (p.sp.trans y.env.sp.symm)
  have reg : s.gpr .r19=t.gpr .r19 := by
    have a19 : s.gpr .r19=a.dp i := x.env.fr _ (by decide)
    have d19 : t.gpr .r19=d.dp i := y.env.fr _ (by decide)
    rw [a19,d19,LoopArgs.dp,LoopArgs.dp,p.desc]
  refine rel_seq (rel_taint [.r19] leftSp (by simpa using reg) (by taint_decide))
    (read_at h x hi) (read_at g y hd) (fun u v r q => ?_)
  have fit := Nat.lt_of_le_of_lt (gl_mono e.mem a.desc x.idx) h.totalFit
  have eqeval := eval_zero q.offset (Nat.lt_of_le_of_lt (gl_mono f.mem d.desc y.idx) g.totalFit)
  rw [←pos] at eqeval
  refine rel_seq (rel_ite (eval_zero r.offset fit) eqeval (fun yes => ?_) (fun _ => ?_))
    (prefix_wp h x r hi) (prefix_wp g y q hd) (fun u v l m => ?_)
  · have z : a.pos e i=0 := by simpa using yes
    have z' := pos.symm.trans z
    have en := r.env
    have en' := q.env
    rw [z,add_ofNat_zero] at en
    rw [z',add_ofNat_zero,←dst,←hsp] at en'
    have space := (y.space g hd z').sub (Nat.le_refl _) q.keeps.rd q.keeps.wr
    rw [←hsp,←dst,←len,←src] at space
    exact bulk_rel (p.atRegs (i+1)) en en' h.work h.state r.ptr (q.ptr.trans src.symm) r.left
      (by rw [q.left,len]) (e.mem.readW _ 64).isLt h.roundReg h.rounds
      ((x.space h hi z).sub (Nat.le_refl _) r.keeps.rd r.keeps.wr) space
  · exact rel_taint [] (r.env.sp.trans (hsp.trans q.env.sp.symm)) (by simp) (by taint_decide)
  · have skip : a.skip e i=d.skip f i := by simp only [LoopArgs.skip,pos,len]
    have en := m.env
    rw [←hsp,←dst,←pos,←skip] at en
    exact piece_rel (l.env.sp.trans en.sp.symm) (addresses_agree (p.atRegs _) l.env en
      (by rw [l.ptr,m.ptr,src,skip]) (by rw [l.left,m.left,len,skip]))

theorem pieces_rel (p : LoopPublic a d e f) (h : LoopInput a e) (g : LoopInput d f)
    (x : LoopAt a e 0 0 s) (y : LoopAt d f 0 0 t) : RelCT isa (Eq2 s t) pieces TT := by
  have fit := h.countFit
  have r18 : s.gpr .r18=BitVec.ofNat 64 a.count := x.env.fr _ (by decide)
  have l18 : t.gpr .r18=BitVec.ofNat 64 d.count := y.env.fr _ (by decide)
  rw [←p.count] at l18
  refine rel_ite (eval_zero r18 (by omega_using [fit])) (eval_zero l18 (by omega_using [fit]))
    (fun _ => by exact rel_taint [] (x.env.sp.trans (p.sp.trans y.env.sp.symm)) (by simp) (by taint_decide)) (fun nonempty => ?_)
  have nz : a.count≠0 := by simpa using nonempty
  refine (RelCT.loop (Q := TT) (fun m u v => ∃ i, m=a.count-i ∧ i<a.count ∧
      LoopAt a e i (a.hashed e i) u ∧ LoopAt d f i (d.hashed f i) v) (fun m => ?_) a.count).mono
    (fun u v ⟨hu,hv⟩ => by subst u v; exact ⟨0,rfl,Nat.pos_of_ne_zero nz,x,y⟩) fun _ _ h => h
  refine RelCT.exists_ fun i => ?_
  by_cases bounds : m=a.count-i ∧ i<a.count
  · obtain ⟨rfl,hi⟩ := bounds
    have step : RelCT isa (fun u v => LoopAt a e i (a.hashed e i) u ∧ LoopAt d f i (d.hashed f i) v)
        (.seq (.block (next ++ ([.sub .r11 .r21 .r27] : List Instr))) (.seq (.ite (.zero .d .r11) bulk (.block [])) piece)) TT :=
      fun u v _ _ _ _ q => iteration_rel p h g q.1 q.2 hi u v _ _ _ _ ⟨rfl,rfl⟩
    refine (step.wp fun _ _ q => ⟨iteration_wp h q.1 hi,iteration_wp g q.2 (p.count ▸ hi)⟩).mono
      (fun _ _ q => q.2.2) ?_
    rintro u v ⟨_,l,r⟩
    have l18 : u.gpr .r18=BitVec.ofNat 64 (a.count-(i+1)) := l.env.fr _ (by decide)
    have r18 : v.gpr .r18=BitVec.ofNat 64 (d.count-(i+1)) := r.env.fr _ (by decide)
    rw [←p.count] at r18
    have left := VG.Proof.Gather.PPC64LE.eval_nonzero l18 (by omega_using [fit])
    have right := VG.Proof.Gather.PPC64LE.eval_nonzero r18 (by omega_using [fit])
    refine ⟨by rw [left,right],fun _ => trivial,fun again => ?_⟩
    rw [left] at again
    have lt : i+1<a.count := by simp at again; omega_using [again]
    exact ⟨a.count-(i+1),by omega_using [hi],i+1,rfl,lt,l,r⟩
  · exact RelCT.of_false fun _ _ q => bounds ⟨q.1,q.2.1⟩

end VG.Proof.AesGcm.PPC64LE.DirectGather

end

/-! # Public suffix length, GHASH padding and tag computation -/
@[expose] public section
namespace VG.Proof.AesGcm.PPC64LE.DirectGather
open VG VG.PPC64LE VG.Impl.AesGcm.PPC64LE
open VG.Proof.Gather.PPC64LE (Eq2 TT rel_seq rel_taint)
open VG.Spec.Gcm (blockAt)

theorem ct_at {s t : State} {I : State → Prop} {c : Prog isa} (ct : CT I c) (x : I s) (y : I t) :
    RelCT isa (Eq2 s t) c TT :=
  RelCT.mono ct (fun _ _ ⟨rfl,rfl⟩ => ⟨x,y⟩) fun _ _ h => h

theorem padTag_ct [Proof.Gcm.PPC64LE.GhashLaw] {C S W sp : Addr} {R : Nat} {A T : Addr}
    (L : Lay C S W) (rounds : R=10 ∨ R=12 ∨ R=14) : CT (FTI C S W sp R A T) padTag := by
  let J : State → Prop := fun s => FTI C S W sp R A T s ∧ s.gpr .r26=BitVec.ofNat 64 (T.toNat%16)
  refine CT.seq (J:=J) ?_ (fun s ⟨V,hC,hS,hW,hR,hA,hT,env⟩ =>
    WP.mono (padPrep_wp env) fun _ ⟨r26,e,_⟩ => ⟨⟨V,hC,hS,hW,hR,hA,hT,e⟩,hT ▸ r26⟩) ?_
  · obtain ⟨_,cert⟩ : ∃ hint, (taint.check (Taint.ofRegs []) (.block padPrep) hint).isSome=true := ⟨_,by taint_decide⟩
    exact CT.taint _ (fun _ _ ⟨_,_,_,_,_,_,_,x⟩ ⟨_,_,_,_,_,_,_,y⟩ =>
      ⟨x.sp.trans y.sp.symm,fun _ hr => by simp at hr⟩) cert
  refine CT.seq (J:=FTI C S W sp R A T)
    ((flush_ct L (yo:=16) (.inr rfl) (Nat.mod_lt T.toNat (by decide : 0<16))).mono
      fun _ ⟨⟨V,hC,hS,hW,_,_,_,env⟩,r26⟩ => ⟨⟨V,hC,hS,hW,env⟩,r26⟩)
    (fun s ⟨⟨V,hC,hS,hW,hR,hA,hT,env⟩,r26⟩ =>
      WP.mono (flush_ok (L.v hC hS hW) (yo:=16) (.inr rfl) (x:=List.replicate (T.toNat%16) 0)
        ⟨env,rfl⟩ (by simpa using r26)) fun _ fl => ⟨V,hC,hS,hW,hR,hA,hT,fl.env⟩) ?_
  refine CT.seq (J:=EnvR C S W sp R) ?_
    (fun _ ⟨V,hC,hS,hW,hR,_,_,env⟩ => WP.mono (tagLengths_wp env) fun _ ⟨_,_,e,_⟩ => ⟨V,hC,hS,hW,hR,e⟩)
    (tag_ct L (.inl rfl) rounds)
  obtain ⟨_,cert⟩ : ∃ hint, (taint.check (Taint.ofRegs []) (.block tagLengths) hint).isSome=true := ⟨_,by taint_decide⟩
  exact CT.taint _ (fun _ _ ⟨_,_,_,_,_,_,_,x⟩ ⟨_,_,_,_,_,_,_,y⟩ =>
    ⟨x.sp.trans y.sp.symm,fun _ hr => by simp at hr⟩) cert

theorem finish_rel [Proof.Gcm.PPC64LE.GhashLaw] {a d : LoopArgs} {e f s t : State} {b : Nat}
    (pub : LoopPublic a d e f) (h : LoopInput a e) (g : LoopInput d f)
    (x : LoopAt a e a.count b s) (y : LoopAt d f d.count b t) (aad : a.V .r22=d.V .r22)
    (tx : (a.V .r23).toNat=a.pos e a.count) (ty : (d.V .r23).toNat=d.pos f d.count) :
    RelCT isa (Eq2 s t) Impl.AesGcm.PPC64LE.DirectGather.finish TT := by
  have sp := pub.sp
  have key := pub.regs.key
  have st := pub.regs.state
  have work := pub.regs.work
  have dst := pub.regs.data
  change a.O=d.O at dst
  have n : a.pos e a.count=d.pos f d.count := (pub.pos (Nat.le_refl _)).trans (by rw [pub.count])
  have text : a.V .r23=d.V .r23 := BitVec.eq_of_toNat_eq (tx.trans (n.trans ty.symm))
  have r28 : a.V .r28=BitVec.ofNat 64 a.rounds := by rw [←h.roundReg,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  have w31 : s.gpr .r31=t.gpr .r31 := x.env.r31.trans (work.trans y.env.r31.symm)
  refine rel_seq (rel_taint [.r31] (x.env.sp.trans (sp.trans y.env.sp.symm)) (by simpa using w31) (by taint_decide))
    (finishPrep_wp h x tx) (finishPrep_wp g y ty) (fun u v ⟨s24,s25,s26,es,ks⟩ ⟨t24,t25,t26,et,kt⟩ => ?_)
  have ai : AbsIn (a.finalV e) a.sp 16 (Spec.Gcm.ctxH e.mem a.C) [] (a.O+BitVec.ofNat 64 (16*b)) (a.pos e a.count-16*b) u :=
    ⟨es,s24,s25,s26,((finishData h x).drop x.hashLe).of_eq ks.rd ks.wr,ks.mem ▸ x.keyH h⟩
  have bi : AbsIn (d.finalV f) d.sp 16 (Spec.Gcm.ctxH f.mem d.C) [] (d.O+BitVec.ofNat 64 (16*b)) (d.pos f d.count-16*b) v :=
    ⟨et,t24,t25,t26,((finishData g y).drop y.hashLe).of_eq kt.rd kt.wr,kt.mem ▸ y.keyH g⟩
  have first : AbsI a.C (a.V .r30) (a.V .r31) a.sp 16 (a.O+BitVec.ofNat 64 (16*b)) (a.pos e a.count-16*b) 0 u :=
    ⟨a.finalV e,_,[],rfl,rfl,rfl,rfl,ai⟩
  have second : AbsI a.C (a.V .r30) (a.V .r31) a.sp 16 (a.O+BitVec.ofNat 64 (16*b)) (a.pos e a.count-16*b) 0 v := by
    change a.C=d.C at key
    rw [key,st,work,sp,dst,n]; exact ⟨d.finalV f,_,[],rfl,rfl,rfl,rfl,bi⟩
  refine rel_seq (ct_at (absorb_ct h.layout (.inr rfl) (by decide : 0<16)) first second)
    (absorb_ok (V:=a.finalV e) h.layout (.inr rfl) ai) (absorb_ok (V:=d.finalV f) g.layout (.inr rfl) bi) (fun u v au bv => ?_)
  exact ct_at (padTag_ct h.layout h.rounds)
    (show FTI a.C (a.V .r30) (a.V .r31) a.sp a.rounds (a.V .r22) (a.V .r23) u from
      ⟨a.finalV e,rfl,rfl,rfl,r28,rfl,rfl,au.env⟩)
    (by
      change a.C=d.C at key
      rw [key,st,work,sp,aad,text]
      exact ⟨d.finalV f,rfl,rfl,rfl,pub.regs.rounds.symm.trans r28,rfl,rfl,bv.env⟩)

end VG.Proof.AesGcm.PPC64LE.DirectGather

end

/-! # Public accesses of the gather prologue and AAD computation -/

@[expose] public section
namespace VG.Proof.AesGcm.PPC64LE.DirectGather
open VG VG.PPC64LE VG.Proof.AesGcm.PPC64LE.Gather
open VG.Impl.AesGcm.PPC64LE (oneEntry oneAad)
open VG.Proof.Gather.PPC64LE (Eq2 TT rel_taint rel_seq)

variable {s d e f t u : State}

theorem entry_rel (pub : gatherPub s d) (p : Args s e) (q : Args d f) :
    RelCT isa (Eq2 e f) (.block (oneEntry 120)) TT := by
  obtain ⟨_,_,_,_,_,_,_,_,sp,_⟩ := pub
  have baseEq : base s=base d := congrArg (· - 1280) sp
  have workEq : work s=work d := congrArg (· + 128) baseEq
  have hsp := p.sp.trans (baseEq.trans q.sp.symm)
  have head {s e : State} (r : Args s e) :
      WP isa (.block [.addSp .r12 0,.load .d .r12 .r12 120]) e fun v =>
        v.gpr .r12=work s ∧ (∀ k,k≠.r12 → v.gpr k=e.gpr k) ∧ Keeps e v := by
    apply oneA_at (by decide) (by decide)
    · rw [r.sp,r.wr]; exact (Covers.right (Covers.refl _)) _ _ (slot_write (j:=3) (by decide))
    · rw [r.sp]; exact r.buf
  rw [oneEntry,List.append_assoc]
  refine RelCT.block_append (rel_seq (rel_taint [] hsp (by simp) (by taint_decide)) (head p) (head q) ?_)
  rintro u v ⟨r,_,ku⟩ ⟨l,_,kv⟩
  exact rel_taint [.r12] (ku.sp.trans (hsp.trans kv.sp.symm)) (by simpa using r.trans (workEq.trans l.symm)) (by taint_decide)

theorem loadArgs_rel (sp : t.sp=u.sp) (work : t.gpr .r31=u.gpr .r31) :
    RelCT isa (Eq2 t u) (.block loadArgs) TT :=
  rel_taint [.r31] sp (by simpa using work) (by taint_decide)

private abbrev AadPublic (s t : State) :=
  OneIP (fun _ st w state D n => DataOk st w state D n) (C s) (work s) (base s) (Rn s)
    (Nn s) (NL s) (Ad s) (s.gpr .r8) (Src s) (s.gpr .r10) t ∧
  t.gpr .r24=Nn s ∧ t.gpr .r25=BitVec.ofNat 64 (NL s)

private theorem aadPublic (h : GatherSplit.Layout s) (p : Args s e) (q : SO1 (work s) (Dst s) e t) :
    AadPublic s t := by
  have hp := bounds h
  have key := p.regs .r3 (by decide) (by decide)
  have round := p.regs .r4 (by decide) (by decide)
  have nonce := p.regs .r5 (by decide) (by decide)
  have nlen := p.regs .r6 (by decide) (by decide)
  have ap := p.regs .r7 (by decide) (by decide)
  have al := p.regs .r8 (by decide) (by decide)
  have dp := p.regs .r9 (by decide) (by decide)
  have dl := p.regs .r10 (by decide) (by decide)
  have en := one_env q (by rw [key]; exact p.read h (r:=cR s) (by simp)) p.workWrite
  rw [p.sp] at en
  have D {r : Region} (mem : r∈[cR s,nR s,aR s,dsR s]++lsR s++[argR s])
      (sep : (stack s).Disjoint r) (fit : r.base.toNat+r.len≤2^64) (lt : r.len<2^64) :
      DataOk (work s+16) (work s) t r.base r.len := by
    have apart := sep.symm.sub_right (work_sub s)
    exact ⟨by rw [q.en.keeps.rd,q.en.keeps.wr]; exact p.read h mem,lt,fit,
      apart.sub_right (Offset.sub_base _ (by decide)),apart.sub_right (Region.sub_prefix (by decide))⟩
  have d := D (r:=dsR s) (by simp) (stack_disjoint h (by simp)) h.base.ods (count_lt h)
  have short : DataOk (work s+16) (work s) t (Src s) (Cnt s) := by
    have le : Cnt s≤Cnt s*16 := by omega
    refine ⟨?_,(s.gpr .r10).isLt,by have fit:=h.base.ods; omega_using [fit,le],
      d.st.sub_left (Region.sub_prefix le),d.w.sub_left (Region.sub_prefix le)⟩
    intro a n ⟨r,hr,cap⟩
    rcases List.mem_singleton.mp hr with rfl
    exact d.rd a n ⟨_,List.mem_singleton_self _,Nat.le_trans cap le⟩
  have b25 : t.gpr .r25=BitVec.ofNat 64 (NL s) := by rw [q.r25,nlen]; simp [NL]
  exact ⟨⟨t.gpr,q.r29.trans key,q.r30,q.r31,by rw [q.r28,round]; simp [Rn],
    by rw [q.r18,nlen]; simp [NL],q.r21.trans ap,q.r22.trans al,q.r27.trans dp,q.r23.trans dl,en,
    D (r:=nR s) (by simp) (stack_disjoint h (by simp)) hp.nonce (s.gpr .r6).isLt,
    D (r:=aR s) (by simp) (stack_disjoint h (by simp)) hp.aad (s.gpr .r8).isLt,short⟩,q.r24.trans nonce,b25⟩

theorem aad_rel [Proof.Gcm.PPC64LE.GhashLaw] (pub : gatherPub s d) (h : GatherSplit.Layout s)
    (g : GatherSplit.Layout d) (p : Args s e) (r : Args d f) (x : SO1 (work s) (Dst s) e t)
    (y : SO1 (work d) (Dst d) f u) : RelCT isa (Eq2 t u) oneAad TT := by
  have left := aadPublic h p x
  have right := aadPublic g r y
  obtain ⟨key,rounds,np,nl,ad,al,dp,dl,sp,_⟩ := pub
  have L := oneLay (bounds h).key (work_fit h) ((stack_disjoint h (r:=cR s) (by simp)).symm.sub_right (work_sub s))
  refine RelCT.mono (oneAad_ctP (sp:=base s) (R:=Rn s) (Np:=Nn s) (n:=NL s) (Ad:=Ad s)
    (A:=s.gpr .r8) (D:=Src s) (Ln:=s.gpr .r10) L dataOk_ok) ?_ (fun _ _ _ => trivial)
  rintro a b ⟨rfl,rfl⟩
  refine ⟨left,?_⟩
  simpa only [AadPublic,C,work,base,Rn,Nn,NL,Ad,Src,sp,key,rounds,np,nl,ad,al,dp,dl] using right

end VG.Proof.AesGcm.PPC64LE.DirectGather

end

/-! # The direct gather entry meets its ciphertext, tag and ABI obligations -/

@[expose] public section
namespace VG.Proof.AesGcm.PPC64LE.DirectGather
open VG VG.PPC64LE VG.Proof.AesGcm.PPC64LE.Gather
open VG.Impl.AesGcm.PPC64LE.DirectGather
open VG.Impl.StackScratch.PPC64LE

theorem release {s e y : State} (h : GatherSplit.Layout s) (p : Args s e) (abi : abiPreserved e y)
    (post : gatherPost s y) (m : Mem) (us : Nat → BitVec 64) (fl : Frame [stack s] y.mem m) :
    abiPreserved s { freed 1280 y with mem:=m,unknowns:=us } ∧ gatherPost s { freed 1280 y with mem:=m,unknowns:=us } := by
  have keep : ∀ r∈preserved,r≠Reg.r0 ∧ r≠Reg.r12 := by decide
  constructor
  · apply abiPreserved_lost
    simp only [abiPreserved,freed_gpr_eq,freed_sp_eq,freed_lr_eq]
    obtain ⟨gpr,sp,lr⟩ := abi
    refine ⟨fun r hr => (gpr r hr).trans (p.regs r (keep r hr).1 (keep r hr).2),?_,lr.trans p.lr⟩
    rw [sp,p.sp]; exact base_old s
  · have same {r : Region} (dis : r.Disjoint (stack s)) :
        VG.Spec.Aes.bytesAt m r.base r.len=VG.Spec.Aes.bytesAt y.mem r.base r.len :=
      List.map_congr_left fun i hi => lost_byte fl dis (List.mem_range.mp hi)
    have d := same (stack_disjoint h (r:=dR s) (by simp)).symm
    have t := same (stack_disjoint h (r:=tgR s) (by simp)).symm
    show _=(VG.Spec.Aes.bytesAt m (Dst s) (L s),VG.Spec.Aes.bytesAt m (Tg s) 16)
    change VG.Spec.Aes.bytesAt m (Dst s) (L s)=_ at d
    change VG.Spec.Aes.bytesAt m (Tg s) 16=_ at t
    rw [d,t]; exact post

theorem code_wp [Proof.Gcm.PPC64LE.GhashLaw] [Proof.Gcm.PPC64LE.Vpmsum.FoldLaw] {s : State}
    (h : GatherSplit.Layout s) : WP isa code s (fun y => abiPreserved s y ∧ gatherPost s y) := by
  obtain ⟨run,pp⟩ := args_run h
  unfold code withStackScratchArgs
  refine WP.alloc ⟨by decide,by decide,by decide⟩ (by omega_using [h.space]) ?_
  refine WP.seq (WP.mono (show WP isa (.block (setArgs 1280 3)) (allocated 1280 s) (Args s) from
    ⟨_,_,.block run,pp⟩) fun e p => ?_)
  unfold body
  refine WP.seq (WP.mono p.one fun t q => ?_)
  refine WP.seq (WP.mono (WP.with_rdwr (aad_wp h p q)) fun v ⟨oa,rd,wr,_⟩ => ?_)
  refine WP.seq (WP.mono (loadArgs_wp p q oa wr) fun u b => ?_)
  obtain init := start h p q oa rd wr b
  refine WP.seq (WP.mono (pieces_exact init.input init.atZero) fun z loop => ?_)
  refine WP.seq (WP.mono (init.finish h loop) fun x done => ?_)
  refine WP.mono (prepared h p init loop done) fun _ ⟨abi,post⟩ => release h p abi post

end VG.Proof.AesGcm.PPC64LE.DirectGather

/-! # The timing contract of the direct gather implementation -/
@[expose] public section
namespace VG.Proof.AesGcm.PPC64LE.DirectGather
open VG VG.PPC64LE VG.Proof.AesGcm.PPC64LE.Gather
open VG.Impl.AesGcm.PPC64LE.DirectGather
open VG.Impl.StackScratch.PPC64LE
open VG.Proof.Gather.PPC64LE (Eq2 TT rel_seq ct_of)

variable {s d e f u v z t : State}

theorem startPublic (hp : gatherPub s d) (p : Start s e u) (q : Start d f v) :
    LoopPublic (argsFor s u) (argsFor d v) u v := by
  obtain ⟨key,rnds,_,_,_,_,desc,n,sp,dst,_,_,mem⟩ := hp
  have bases : base s=base d := congrArg (· - 1280) sp
  refine ⟨bases,desc,congrArg BitVec.toNat n,⟨p.dst.trans (dst.trans q.dst.symm),
    p.r28.trans (rnds.trans q.r28.symm),p.r29.trans (key.trans q.r29.symm),
    p.r30.trans ((congrArg (· + 144) bases).trans q.r30.symm),
    p.r31.trans ((congrArg (· + 128) bases).trans q.r31.symm)⟩,?_⟩
  intro j hj
  change j<Cnt s*16 at hj
  change u.mem (Src s+BitVec.ofNat 64 j)=v.mem (Src s+BitVec.ofNat 64 j)
  have inside {s e u : State} (r : Start s e u) (hj : j<Cnt s*16) :
      s.mem (Src s+BitVec.ofNat 64 j)=u.mem (Src s+BitVec.ofNat 64 j) := by
    apply r.agree _ (List.mem_cons_self ..)
    exact Offset.contains_base _ (by omega_using [hj]) (by have f:=r.input.countFit; change Cnt s*16<2^64 at f; omega_using [f,hj])
  have hj' : j<Cnt d*16 := by simpa only [Cnt,n] using hj
  have ddesc : Src s=Src d := desc
  exact (inside p hj).symm.trans ((mem j hj).trans (by rw [ddesc]; exact inside q hj'))

theorem Start.returnI {b : Nat} (h : GatherSplit.Layout s) (p : Start s e u)
    (q : LoopAt (argsFor s u) u (Cnt s) b z) (f : Finished (argsFor s u) u z (iv s) (aad s) t) :
    SealEntry.ReturnI (work s) (Tg s) (base s) t := by
  refine ⟨(argsFor s u).finalV u,p.r31,p.tag,f.env,?_⟩
  rw [f.wr,q.wr,p.wr,h.base.pre.2.1]; exact Covers.of_mem (by simp)

variable [Proof.Gcm.PPC64LE.GhashLaw] [Proof.Gcm.PPC64LE.Vpmsum.FoldLaw]

theorem fromStart_rel (hp : gatherPub s d) (h : GatherSplit.Layout s) (g : GatherSplit.Layout d)
    (p : Start s e u) (q : Start d f v) :
    RelCT isa (Eq2 u v) (.seq pieces (.seq finish (.seq (.block Impl.AesGcm.PPC64LE.tagOut)
      (.block Impl.AesGcm.PPC64LE.restore)))) TT := by
  have pub := startPublic hp p q
  obtain ⟨_,_,_,_,_,aad,_,_,sp,_,_,tag,_⟩ := hp
  have count := pub.count
  have hash := (pub.hashed (Nat.le_refl _)).trans (congrArg ((argsFor d v).hashed v) count)
  refine rel_seq (pieces_rel pub p.input q.input p.atZero q.atZero) (pieces_exact p.input p.atZero)
    (pieces_exact q.input q.atZero) (fun z t x y => ?_)
  have y' := y
  rw [←hash] at y'
  have len {s e u : State} (h : GatherSplit.Layout s) (p : Start s e u) :
      ((argsFor s u).V .r23).toNat=(argsFor s u).pos u (Cnt s) := by
    change (u.gpr .r23).toNat=_; rw [p.len,p.total h]
  refine rel_seq (finish_rel pub p.input q.input x y' (p.r22.trans (aad.trans q.r22.symm)) (len h p) (len g q))
    (p.finish h x) (q.finish g y) (fun a b x' y' => ?_)
  have apart := (stack_disjoint h (r:=tgR s) (by simp)).symm
  have ret := q.returnI g y y'
  exact ct_at (SealEntry.return_ct (W:=work s) (T:=Tg s) (sp:=base s) (apart.sub_right (Offset.sub_base _ (by decide : 128+16≤1280))))
    (p.returnI h x x') (by simpa only [work,base,Tg,sp,tag] using ret)

theorem body_rel (hp : gatherPub s d) (h : GatherSplit.Layout s) (g : GatherSplit.Layout d) (p : Args s e) (q : Args d f) :
    RelCT isa (Eq2 e f) body TT := by
  have sp := hp.2.2.2.2.2.2.2.2.1
  have bs : base s=base d := congrArg (· - 1280) sp
  refine rel_seq (entry_rel hp p q) p.one q.one (fun t u x y => ?_)
  refine rel_seq (aad_rel hp h g p q x y) (WP.with_rdwr (aad_wp h p x)) (WP.with_rdwr (aad_wp g q y))
    (fun b c ⟨a,ar,aw,_⟩ ⟨j,jr,jw,_⟩ => ?_)
  have workEq : work s=work d := congrArg (· + 128) bs
  refine rel_seq (loadArgs_rel (a.env.sp.trans (p.sp.trans (bs.trans (q.sp.symm.trans j.env.sp.symm))))
    (a.env.r31.trans (x.r31.trans (workEq.trans (y.r31.symm.trans j.env.r31.symm)))))
    (loadArgs_wp p x a aw) (loadArgs_wp q y j jw) (fun v w b c => ?_)
  exact fromStart_rel hp h g (start h p x a ar aw b) (start g q y j jr jw c)

theorem timing : ConstantTime isa GatherSplit.contract.pre GatherSplit.contract.pub code := by
  refine VG.Proof.Gather.PPC64LE.ct_of fun s d hs hd hp => ?_
  have h := GatherSplit.layout_pre hs
  have g := GatherSplit.layout_pre hd
  have pub := Gather.gatherPub_of hp
  have sp := pub.2.2.2.2.2.2.2.2.1
  have bs : base s=base d := congrArg (· - 1280) sp
  refine (RelCT.alloc (bytes:=1280) (body:=.seq (.block (setArgs 1280 3)) body) (P:=Eq2 s d) (R:=TT) (fun a b ⟨rfl,rfl⟩ => sp)
    ((?_ : RelCT isa (Eq2 (allocated 1280 s) (allocated 1280 d)) _ TT).mono
      (fun a b ⟨s',d',⟨hs,hd⟩,ha,hb⟩ => by subst s' d'; exact ⟨ha,hb⟩) fun _ _ h => h)).mono
    (fun _ _ h => h) fun _ _ _ => trivial
  obtain ⟨one,ea⟩ := args_run h
  obtain ⟨two,eb⟩ := args_run g
  refine rel_seq ?_ (WP.block ⟨_,one,ea⟩) (WP.block ⟨_,two,eb⟩)
    (fun _ _ p q => body_rel pub h g p q)
  rintro _ _ ta tb sa sb ⟨rfl,rfl⟩ ra rb
  rw [Exec.block_iff,one] at ra
  rw [Exec.block_iff,two] at rb
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ra)
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj rb)
  exact ⟨congrArg (fun ptr => setArgsTrace 1280 ptr 3) bs,trivial⟩

end VG.Proof.AesGcm.PPC64LE.DirectGather

/-! # Direct POWER8 AES-GCM gather seal -/

@[expose] public section
namespace VG.Proof.AesGcm.PPC64LE.DirectGather
open VG VG.PPC64LE

theorem verified [Proof.Gcm.PPC64LE.GhashLaw] [Proof.Gcm.PPC64LE.Vpmsum.FoldLaw] :
    Verified PPC64LE.target Impl.AesGcm.PPC64LE.DirectGather.code GatherSplit.contract := by
  refine ⟨?_,timing,GatherSplit.sat_pre⟩
  intro s hs
  obtain ⟨t,z,ex,abi,post⟩ := code_wp (GatherSplit.layout_pre hs)
  exact ⟨t,z,ex,abi,Gather.gatherPost_of post⟩

end VG.Proof.AesGcm.PPC64LE.DirectGather

/-!
# AES-GCM on PPC64LE, without secret residue

`vg_aes_gcm_init`, `vg_aes_gcm_seal`, `vg_aes_gcm_seal_gather`,
`vg_aes_gcm_open`, `vg_aes_gcm_open_to` and the streaming functions
`vg_aes_gcm_stream_init`, `_aad`, `_encrypt`, `_decrypt`, `_finish` and
`_verify`, each followed by `Impl.Scrub.PPC64LE.scrubTail`
(`PPC64LE.Scrub.verifiedScrubbedAll`), which clears the volatile registers and the
stack its frames used: each keeps its working space (the padded blocks,
the saved registers and the tags compared) in a frame it does not wipe
itself (`withStackScratch`, `withStackScratchArgs`, and the frames of
`vg_aes_gcm_seal_split` and `vg_aes_gcm_open_split`), which the tail wipes
whole. The functions they call need no working space, so `init` and the
streaming functions keep only 288 bytes, in a frame of 320; `seal`, `open`,
`seal_gather` and `open_to` keep their bulk helper's working space as well,
704 bytes at `W + 448` (its 640-byte kernel uses 624 of them), in frames of
1264 to 1552 bytes. Every one
may write every volatile register but CA (and `vg_aes_gcm_init` none of
`v12`–`v18`), so the tail clears them all. The functions they call
(`vg_aes_ctr32`, `vg_ghash`, `vg_aes_expand_key_scratch` and the split
blocks) are internal, and keep their code.

Their postconditions read the memory on return only within their buffers
(`PPC64LE.Scrub.PostOut`): the key context, the streaming state, the data,
the output and the tag, as the postconditions in terms of the key context
do (`Proof/AesGcm/Scratch.lean`), for every key whose context it is.
-/

@[expose] public section

namespace VG.Proof.AesGcm.PPC64LE.Scrub

open VG.PPC64LE VG.PPC64LE.Scrub VG.Proof.AesGcm.PPC64LE
open VG.Proof.AesGcm (agree_of bytesAt_congr streamRepr_congr)

/-! ## Reading memory only within the buffers -/

/-- `postOut_of_local`, for a postcondition that reads the memory on return
only within the buffers when the precondition holds (as RSA's,
`Rsa.PPC64LE.Scrub.postOut_of_local_pre`). -/
theorem postOut_of_local_pre {A : Abi isa} (hA : ScrubAbi A) {sig : Sig}
    {pre : Curry (sig.words A.ptrBits) (Mem → Prop)}
    {post : sig.Post A.ptrBits} {wa : Bool} {stack : Nat}
    {leak : Option (Curry (sig.words A.ptrBits) (Mem → List Nat))}
    (hl : ∀ vs m m₁ m₂ r, vs.length = (sig.words A.ptrBits).length →
      Curry.apply (sig.words A.ptrBits) pre vs m →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words A.ptrBits) post vs m m₁ r →
        Curry.apply (sig.words A.ptrBits) post vs m m₂ r) :
    PostOut (sig.contract A pre post wa stack leak) (sig.retBits A.ptrBits) := by
  intro s u u' hs hp hm hr
  simp only [Sig.contract] at hs hp ⊢
  revert hs hp
  cases hargs : A.args ((sig.words A.ptrBits).map (·.bits A.ptrBits)) with
  | none => intro hs; exact hs.elim
  | some vals =>
    intro hs hp
    simp only at hs hp ⊢
    obtain ⟨-, hrd, hwr, -, -, -, hpre⟩ := hs
    have hpre' : Curry.apply (sig.words A.ptrBits) pre (vals s) (A.mem s) := by
      cases hal : A.alignsBufs
      · rw [hal] at hpre; exact hpre
      · rw [hal] at hpre; exact hpre.1
    rw [hA.ret, hA.mem, hA.mem] at hp ⊢
    rw [hA.mem] at hpre'
    rw [hr]
    refine hl (vals s) _ _ _ _ (by rw [hA.argsLen _ _ hargs s, List.length_map]) hpre' (fun b hb a ha => ?_) hp
    have hin : b.1 ∈ s.rd ++ s.wr := by
      cases hw : b.2
      · apply List.mem_append_left; apply hA.rdSub; rw [hrd]
        exact List.mem_map.mpr ⟨b, List.mem_filter.mpr ⟨List.mem_append_left _ (List.mem_append_left _ hb),
          by simp [hw]⟩, rfl⟩
      · apply List.mem_append_right; rw [← hA.wr, hwr]
        exact List.mem_map.mpr ⟨b, List.mem_filter.mpr ⟨List.mem_append_left _ (List.mem_append_left _ hb),
          hw⟩, rfl⟩
    exact (hm a ⟨b.1, hin, ha⟩).symm

/-- The `n` bytes at `p`, of a buffer of at least `n` bytes there on which
the memories agree. -/
theorem bytesAt_of {m₁ m₂ : Mem} {p : Addr} {L n : Nat} (h : ∀ a, Region.Contains ⟨p, L⟩ a 1 → m₁ a = m₂ a)
    (hn : n ≤ L) : Spec.Aes.bytesAt m₂ p n = Spec.Aes.bytesAt m₁ p n :=
  bytesAt_congr fun i hi => agree_of h i (by omega_using [hn, hi])

theorem len_le (x : BitVec 64) : ((ArgWord.int abi.ptrBits).ofRaw x).toNat ≤ x.toNat := Nat.le_refl _

/-! ## Postconditions -/

theorem initOut (stack : Nat) :
    PostOut (Spec.Gcm.initContract PPC64LE.abi stack) (Spec.Gcm.initSig.retBits 64) :=
  postOut_of_local_pre ScrubAbi.plain (Proof.AesGcm.initPostOut_local _)

theorem streamInitOut (stack : Nat) :
    PostOut (Spec.Gcm.streamInitContract PPC64LE.abi stack) (Spec.Gcm.streamInitSig.retBits 64) :=
  postOut_of_local (leak := none) ScrubAbi.plain (Proof.AesGcm.streamInitPostOut_local _)

theorem streamAadOut (stack : Nat) :
    PostOut (Spec.Gcm.streamAadContract PPC64LE.abi stack) (Spec.Gcm.streamAadSig.retBits 64) :=
  postOut_of_local (leak := none) ScrubAbi.plain (Proof.AesGcm.streamAadPostOut_local _)

theorem streamEncryptOut (stack : Nat) :
    PostOut (Spec.Gcm.streamEncryptContract PPC64LE.abi stack) (Spec.Gcm.streamCryptSig.retBits 64) :=
  postOut_of_local (leak := none) ScrubAbi.plain fun vs m m₁ m₂ r hlen hb h => by
    match vs, hlen with
    | [ctx, rounds, st, al, tl, data, len], _ =>
      simp only [Spec.Gcm.streamCryptSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Elem.size, Nat.mul_one] at hb
      intro key hk _ _ iv a p hr hA hT _
      obtain ⟨g₁, g₂⟩ := h key hk iv a p hr hA hT
      exact ⟨streamRepr_congr (fun i hi => agree_of hb.2.1 i (by omega_using [hi])) g₁,
        (bytesAt_of hb.2.2 (len_le len)).trans g₂⟩

theorem streamDecryptOut (stack : Nat) :
    PostOut (Spec.Gcm.streamDecryptContract PPC64LE.abi stack) (Spec.Gcm.streamCryptSig.retBits 64) :=
  postOut_of_local (leak := none) ScrubAbi.plain fun vs m m₁ m₂ r hlen hb h => by
    match vs, hlen with
    | [ctx, rounds, st, al, tl, data, len], _ =>
      simp only [Spec.Gcm.streamCryptSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Elem.size, Nat.mul_one] at hb
      intro key hk _ _ iv a c hr hA hT _
      obtain ⟨g₁, g₂⟩ := h key hk iv a c hr hA hT
      exact ⟨streamRepr_congr (fun i hi => agree_of hb.2.1 i (by omega_using [hi])) g₁,
        (bytesAt_of hb.2.2 (len_le len)).trans g₂⟩

theorem streamFinishOut (stack : Nat) :
    PostOut (Spec.Gcm.streamFinishContract PPC64LE.abi stack) (Spec.Gcm.streamFinishSig.retBits 64) :=
  postOut_of_local (leak := none) ScrubAbi.plain fun vs m m₁ m₂ r hlen hb h => by
    match vs, hlen with
    | [ctx, rounds, st, al, tl, tag], _ =>
      simp only [Spec.Gcm.streamFinishSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Elem.size, Nat.mul_one] at hb
      intro key hk _ _ iv a c hr hA hT
      exact (bytesAt_of hb.2.2 (Nat.le_refl _)).trans (h key hk iv a c hr hA hT)

theorem streamVerifyOut (stack : Nat) :
    PostOut (Spec.Gcm.streamVerifyContract PPC64LE.abi stack) (Spec.Gcm.streamVerifySig.retBits 64) :=
  postOut_of_local (leak := none) ScrubAbi.plain fun vs m m₁ m₂ r hlen _ h => by
    match vs, hlen with
    | [ctx, rounds, st, al, tl, tag, tagLen], _ => exact h

theorem openOut (stack : Nat) :
    PostOut (Spec.Gcm.openContract PPC64LE.abi stack) (Spec.Gcm.openSig.retBits 64) :=
  postOut_of_local ScrubAbi.plain fun vs m m₁ m₂ r hlen hb h => by
    match vs, hlen with
    | [ctx, rounds, nonce, nl, aad, al, data, len, tag, tagLen], _ =>
      simp only [Spec.Gcm.openSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Elem.size, Nat.mul_one] at hb
      intro key hk
      have h' := h key hk
      rw [show Spec.Aes.bytesAt m₂ (ArgWord.addr.ofRaw data) ((ArgWord.int abi.ptrBits).ofRaw len).toNat =
          Spec.Aes.bytesAt m₁ (ArgWord.addr.ofRaw data) ((ArgWord.int abi.ptrBits).ofRaw len).toNat from
        bytesAt_of hb.2.2.2.1 (len_le len)]
      exact h'

theorem sealGatherOut (stack : Nat) :
    PostOut (Spec.Gcm.sealGatherContract PPC64LE.abi stack) (Spec.Gcm.sealGatherSig.retBits 64) :=
  postOut_of_local (leak := none) ScrubAbi.plain fun vs m m₁ m₂ r hlen hb h => by
    match vs, hlen with
    | [ctx, rounds, nonce, nl, aad, al, src, sc, dst, len, tag], _ =>
      simp only [Spec.Gcm.sealGatherSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Elem.size, Nat.mul_one] at hb
      intro key hk hl
      exact (h key hk hl).trans (Prod.ext (bytesAt_of hb.2.2.2.1 (len_le len)).symm
        (bytesAt_of hb.2.2.2.2 (Nat.le_refl _)).symm)

theorem openToOut (stack : Nat) :
    PostOut (Spec.Gcm.openToContract PPC64LE.abi stack) (Spec.Gcm.openToSig.retBits 64) :=
  postOut_of_local_pre ScrubAbi.plain fun vs m m₁ m₂ r hlen hpre hb h => by
    match vs, hlen with
    | [ctx, rounds, nonce, nl, aad, al, src, len, dst, dl, tag, tagLen], _ =>
      simp only [Spec.Gcm.openToSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Elem.size, Nat.mul_one] at hb
      obtain ⟨-, hd⟩ := hpre
      have hd' : ((ArgWord.int abi.ptrBits).ofRaw len).toNat ≤ dl.toNat := by
        rw [← hd]; exact len_le dl
      intro key hk
      have h' := h key hk
      rw [show Spec.Aes.bytesAt m₂ (ArgWord.addr.ofRaw dst) ((ArgWord.int abi.ptrBits).ofRaw len).toNat =
          Spec.Aes.bytesAt m₁ (ArgWord.addr.ofRaw dst) ((ArgWord.int abi.ptrBits).ofRaw len).toNat from
        bytesAt_of hb.2.2.2.2.1 hd']
      exact h'

/-! ## The registrations

Over the laws of `vg_ghash` (`Gcm.PPC64LE.GhashLaw`, `Gcm.PPC64LE.Vpmsum.FoldLaw`), which the registration
file gives, so that this module does not import their algebra. -/

variable [VG.Proof.Gcm.PPC64LE.GhashLaw] [VG.Proof.Gcm.PPC64LE.Vpmsum.FoldLaw]

/-- The volatile registers all but CA: what every function here may write. -/
def clearAll : Impl.Scrub.PPC64LE.Clear :=
  ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false,
    [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16, .v17,
      .v18, .v19], []⟩

omit [VG.Proof.Gcm.PPC64LE.GhashLaw] [VG.Proof.Gcm.PPC64LE.Vpmsum.FoldLaw] in
/-- `vg_aes_gcm_init` as emitted (`Impl.AesGcm.PPC64LE.Fn.init`) meets its
contract in constant time and returns without secret residue. -/
theorem init_scrubbed :
    VerifiedScrubbed PPC64LE.target Impl.AesGcm.PPC64LE.Fn.init
      (Spec.Gcm.initContract PPC64LE.abi 320) 0 :=
  verifiedScrubbedAll (api := Spec.Gcm.initApi) {
      code := Impl.StackScratch.PPC64LE.withStackScratch 320 .r6 Impl.AesGcm.PPC64LE.init
      verified := init_framed }
    320 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false,
      [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v19], []⟩
    (initOut _)
    (by dsimp only; lit_decide)

omit [VG.Proof.Gcm.PPC64LE.GhashLaw] [VG.Proof.Gcm.PPC64LE.Vpmsum.FoldLaw] in
/-- `vg_aes_gcm_stream_init` as emitted (`Impl.AesGcm.PPC64LE.Fn.streamInit`)
meets its contract in constant time and returns without secret residue. -/
theorem streamInit_scrubbed [Proof.Gcm.PPC64LE.GhashLaw] :
    VerifiedScrubbed PPC64LE.target Impl.AesGcm.PPC64LE.Fn.streamInit
      (Spec.Gcm.streamInitContract PPC64LE.abi 320) 0 :=
  verifiedScrubbedAll (api := Spec.Gcm.streamInitApi) {
      code := Impl.StackScratch.PPC64LE.withStackScratch 320 .r7 Impl.AesGcm.PPC64LE.streamInit
      verified := streamInit_framed }
    320 clearAll
    (streamInitOut _)
    (by dsimp only; lit_decide)

omit [VG.Proof.Gcm.PPC64LE.GhashLaw] [VG.Proof.Gcm.PPC64LE.Vpmsum.FoldLaw] in
/-- `vg_aes_gcm_stream_aad` as emitted (`Impl.AesGcm.PPC64LE.Fn.streamAad`) meets
its contract in constant time and returns without secret residue. -/
theorem streamAad_scrubbed [Proof.Gcm.PPC64LE.GhashLaw] :
    VerifiedScrubbed PPC64LE.target Impl.AesGcm.PPC64LE.Fn.streamAad
      (Spec.Gcm.streamAadContract PPC64LE.abi 320) 0 :=
  verifiedScrubbedAll (api := Spec.Gcm.streamAadApi) {
      code := Impl.StackScratch.PPC64LE.withStackScratch 320 .r8 Impl.AesGcm.PPC64LE.streamAad
      verified := streamAad_framed }
    320 clearAll
    (streamAadOut _)
    (by dsimp only; lit_decide)

omit [VG.Proof.Gcm.PPC64LE.GhashLaw] [VG.Proof.Gcm.PPC64LE.Vpmsum.FoldLaw] in
/-- `vg_aes_gcm_stream_encrypt` as emitted
(`Impl.AesGcm.PPC64LE.Fn.streamEncrypt`) meets its contract in constant time
and returns without secret residue. -/
theorem streamEncrypt_scrubbed [Proof.Gcm.PPC64LE.GhashLaw] :
    VerifiedScrubbed PPC64LE.target Impl.AesGcm.PPC64LE.Fn.streamEncrypt
      (Spec.Gcm.streamEncryptContract PPC64LE.abi 320) 0 :=
  verifiedScrubbedAll (api := Spec.Gcm.streamEncryptApi) {
      code := Impl.StackScratch.PPC64LE.withStackScratch 320 .r10 Impl.AesGcm.PPC64LE.streamEncrypt
      verified := Proof.AesGcm.streamEncrypt_keyed streamEncrypt_framed }
    320 clearAll
    (streamEncryptOut _)
    (by dsimp only; lit_decide)

omit [VG.Proof.Gcm.PPC64LE.GhashLaw] [VG.Proof.Gcm.PPC64LE.Vpmsum.FoldLaw] in
/-- `vg_aes_gcm_stream_decrypt` as emitted
(`Impl.AesGcm.PPC64LE.Fn.streamDecrypt`) meets its contract in constant time
and returns without secret residue. -/
theorem streamDecrypt_scrubbed [Proof.Gcm.PPC64LE.GhashLaw] :
    VerifiedScrubbed PPC64LE.target Impl.AesGcm.PPC64LE.Fn.streamDecrypt
      (Spec.Gcm.streamDecryptContract PPC64LE.abi 320) 0 :=
  verifiedScrubbedAll (api := Spec.Gcm.streamDecryptApi) {
      code := Impl.StackScratch.PPC64LE.withStackScratch 320 .r10 Impl.AesGcm.PPC64LE.streamDecrypt
      verified := Proof.AesGcm.streamDecrypt_keyed streamDecrypt_framed }
    320 clearAll
    (streamDecryptOut _)
    (by dsimp only; lit_decide)

omit [VG.Proof.Gcm.PPC64LE.GhashLaw] [VG.Proof.Gcm.PPC64LE.Vpmsum.FoldLaw] in
/-- `vg_aes_gcm_stream_finish` as emitted (`Impl.AesGcm.PPC64LE.Fn.streamFinish`)
meets its contract in constant time and returns without secret residue. -/
theorem streamFinish_scrubbed [Proof.Gcm.PPC64LE.GhashLaw] :
    VerifiedScrubbed PPC64LE.target Impl.AesGcm.PPC64LE.Fn.streamFinish
      (Spec.Gcm.streamFinishContract PPC64LE.abi 320) 0 :=
  verifiedScrubbedAll (api := Spec.Gcm.streamFinishApi) {
      code := Impl.StackScratch.PPC64LE.withStackScratch 320 .r9 Impl.AesGcm.PPC64LE.streamFinish
      verified := Proof.AesGcm.streamFinish_keyed streamFinish_framed }
    320 clearAll
    (streamFinishOut _)
    (by dsimp only; lit_decide)

omit [VG.Proof.Gcm.PPC64LE.GhashLaw] [VG.Proof.Gcm.PPC64LE.Vpmsum.FoldLaw] in
/-- `vg_aes_gcm_stream_verify` as emitted (`Impl.AesGcm.PPC64LE.Fn.streamVerify`)
meets its contract in constant time and returns without secret residue. -/
theorem streamVerify_scrubbed [Proof.Gcm.PPC64LE.GhashLaw] :
    VerifiedScrubbed PPC64LE.target Impl.AesGcm.PPC64LE.Fn.streamVerify
      (Spec.Gcm.streamVerifyContract PPC64LE.abi 320) 32 :=
  verifiedScrubbedAll (api := Spec.Gcm.streamVerifyApi) {
      code := Impl.StackScratch.PPC64LE.withStackScratch 320 .r10 Impl.AesGcm.PPC64LE.streamVerify
      verified := Proof.AesGcm.streamVerify_keyed streamVerify_framed }
    320 clearAll
    (streamVerifyOut _)
    (by dsimp only; lit_decide)

omit [VG.Proof.Gcm.PPC64LE.GhashLaw] [VG.Proof.Gcm.PPC64LE.Vpmsum.FoldLaw] in
/-- `vg_aes_gcm_open` as emitted (`Impl.AesGcm.PPC64LE.Fn.open`) meets its
contract in constant time and returns without secret residue. -/
theorem open_scrubbed [Proof.Gcm.PPC64LE.GhashLaw] :
    VerifiedScrubbed PPC64LE.target Impl.AesGcm.PPC64LE.Fn.open
      (Spec.Gcm.openContract PPC64LE.abi 1280) 32 :=
  verifiedScrubbedAll (api := Spec.Gcm.openApi) {
      code := Impl.StackScratch.PPC64LE.withStackScratchArgs 1280 2 Impl.AesGcm.PPC64LE.open
      verified := Proof.AesGcm.open_keyed open_framed }
    1280 clearAll
    (openOut _)
    (by dsimp only; lit_decide)

omit [VG.Proof.Gcm.PPC64LE.GhashLaw] [VG.Proof.Gcm.PPC64LE.Vpmsum.FoldLaw] in
/-- `vg_aes_gcm_seal_gather` as emitted (`Impl.AesGcm.PPC64LE.Fn.sealGather`)
meets its contract in constant time and returns without secret residue. -/
theorem sealGather_scrubbed [Proof.Gcm.PPC64LE.GhashLaw] [Proof.Gcm.PPC64LE.Vpmsum.FoldLaw] :
    VerifiedScrubbed PPC64LE.target Impl.AesGcm.PPC64LE.Fn.sealGather
      (Spec.Gcm.sealGatherContract PPC64LE.abi 1552) 0 :=
  verifiedScrubbedAll (api := Spec.Gcm.sealGatherApi) {
      code := Impl.AesGcm.PPC64LE.DirectGather.code
      verified := Proof.AesGcm.sealGather_keyed DirectGather.verified }
    1280 clearAll
    (sealGatherOut _)
    (by dsimp only; lit_decide)

omit [VG.Proof.Gcm.PPC64LE.GhashLaw] [VG.Proof.Gcm.PPC64LE.Vpmsum.FoldLaw] in
/-- `vg_aes_gcm_open_to` as emitted (`Impl.AesGcm.PPC64LE.Fn.openTo`) meets its
contract in constant time and returns without secret residue. -/
theorem openTo_scrubbed [Proof.Gcm.PPC64LE.GhashLaw] [Proof.Gcm.PPC64LE.Vpmsum.FoldLaw] :
    VerifiedScrubbed PPC64LE.target Impl.AesGcm.PPC64LE.Fn.openTo
      (Spec.Gcm.openToContract PPC64LE.abi 1312) 32 :=
  verifiedScrubbedAll (api := Spec.Gcm.openToApi) {
      code := Impl.AesGcm.PPC64LE.OpenTo.openTo
      verified := Proof.AesGcm.openTo_keyed OpenTo.openTo_verified }
    1312 clearAll
    (openToOut _)
    (by dsimp only; lit_decide)

end VG.Proof.AesGcm.PPC64LE.Scrub
