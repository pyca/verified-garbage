module

public import VerifiedGarbage.Proof.AesGcm.X86_64.DirectGather.Descriptor
public import VerifiedGarbage.Proof.AesGcm.X86_64.DirectGather.PieceCT
import VerifiedGarbage.Proof.AesGcm.X86_64.Absorb
import VerifiedGarbage.Proof.AesGcm.X86_64.Arith
import VerifiedGarbage.Proof.AesGcm.X86_64.CTBase
import VerifiedGarbage.Proof.AesGcm.X86_64.Crypt
import VerifiedGarbage.Proof.AesGcm.X86_64.Fn
import VerifiedGarbage.Proof.Cmac.Spec
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Framework.X86_64.Exec
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
meta import VerifiedGarbage.Impl.AesGcm.X86_64.DirectGather
meta import VerifiedGarbage.Proof.AesGcm.X86_64.DirectGather.Descriptor
meta import VerifiedGarbage.Proof.Framework.X86_64.Taint

/-! Source and destination boundaries for a single descriptor. -/
@[expose] public section
namespace VG.Proof.AesGcm.X86_64.DirectGather
open VG VG.X86_64 Gather
open VG.Proof.Gcm.X86_64.Stitch (CtxMode)
open VG.Spec.Aes (bytesAt)
variable {s t : State} {M : CtxMode} {i pre : Nat}
abbrev dp (s : State) (i : Nat) := Src s+BitVec.ofNat 64 (16*i)
abbrev qPtr (s : State) (pre i : Nat) := sb s i+BitVec.ofNat 64 (skip pre i)
abbrev dPtr (s : State) (pre i : Nat) := Dst s+BitVec.ofNat 64 (consumed s pre i)
abbrev sz (s : State) (pre i : Nat) := sl s i-skip pre i
structure Geometry (s : State) (pre i : Nat) : Prop where
  skipBound : skip pre i≤sl s i
  pref : pre≤consumed s pre i
  total : consumed s pre i+sz s pre i≤L s
  next : consumed s pre (i+1)=consumed s pre i+sz s pre i
  plainLen : (plainPrefix s pre i).length=consumed s pre i
  plainNext : plainPrefix s pre (i+1)=plainPrefix s pre i ++ bytesAt s.mem (qPtr s pre i) (sz s pre i)

theorem geometry (h : Layout M s) (a : LoopAt M s pre i t) (hi : i<Cnt s) : Geometry s pre i := by
  have bound : gl s i + sl s i ≤ L s := h.glen ▸ (gl_succ s i ▸ gl_mono s (Nat.succ_le_of_lt hi))
  have first : pre≤sl s 0 := a.inFirst (by omega)
  cases i with
  | zero =>
    have eq : bytesAt s.mem (sb s 0) (sl s 0) = bytesAt s.mem (sb s 0) pre ++
        bytesAt s.mem (sb s 0+BitVec.ofNat 64 pre) (sl s 0-pre) := by
      rw [← bytesAt_add,Nat.add_sub_of_le first]
    have pt0 : pt s 0=[] := List.eq_nil_of_length_eq_zero (by rw [length_pt,gl_zero])
    rw [gl_zero,Nat.zero_add] at bound
    refine ⟨first,?_,?_,?_,?_,?_⟩
    · simp [consumed,skip,gl_zero]
    · simp [consumed,skip,gl_zero,sz]; omega
    · simp [consumed,skip,gl_succ,gl_zero,sz]; omega
    · simp [plainPrefix,consumed,skip,gl_zero,length_bytesAt]
    · simpa [plainPrefix,pt_succ,pt0,sz,qPtr,skip] using eq
  | succ j =>
    have atleast : pre≤gl s (j+1) := by
      apply Nat.le_trans first
      have g := gl_mono s (show 1≤j+1 by omega)
      have e : gl s 1=sl s 0 := by rw [show 1=0+1 from rfl,gl_succ,gl_zero,Nat.zero_add]
      exact e ▸ g
    refine ⟨by simp [skip],by simpa [consumed,skip] using atleast,by simpa [consumed,skip,sz] using bound,
      ?_,?_,?_⟩
    · simp [consumed,skip,sz,gl_succ]
    · simp [plainPrefix,consumed,skip,length_pt]
    · simp [plainPrefix,pt_succ,sz,qPtr,skip]

private theorem dsApart (h : Layout M s) : ∀ r∈changed s,(dsR s).Disjoint r := by
  intro r hr; simp only [changed,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl
  · exact h.ds_w
  · exact h.ds_d
  · exact (h.b_ds.sub_left (below_sub (by decide) (by decide))).symm

theorem descriptor_input (h : Layout M s) (a : LoopAt M s pre i t) (hi : i<Cnt s) :
    DescriptorInput (W s) (dp s i) (sb s i) (Dst s+BitVec.ofNat 64 pre)
      (sl s i) (skip pre i) (consumed s pre i-pre) t := by
  have sub (off : Nat) (ho : off+8≤16) :
      (dsR s).Contains (dp s i+BitVec.ofNat 64 off) 8 := by
    rw [dp,BitVec.add_assoc,← BitVec.ofNat_add]
    exact Offset.contains_base _ (by omega) (by have := h.w_ds; omega)
  have f0 : (dsR s).Contains (dp s i) 8 := by simpa using sub 0 (by decide)
  have f8 := sub 8 (by decide)
  have covers : Covers [dsR s] (t.rd++t.wr) := by
    rw [a.rd,a.wr,h.rd]; exact covers_of_mem (by simp)
  refine ⟨a.env.r15,a.env.perm.w,a.desc,a.frame.readW f0 (dsApart h) (by decide),?_,a.skipAt,
    a.span,a.data,covers _ _ ⟨_,List.mem_singleton_self _,f0⟩,covers _ _ ⟨_,List.mem_singleton_self _,f8⟩⟩
  rw [a.frame.readW f8 (dsApart h) (by decide)]; simp [sl,dp]

theorem geometry_data (h : Layout M s) (a : LoopAt M s pre i t) (hi : i<Cnt s) :
    DataOk (W s+16#64) (W s) (SP s) t (qPtr s pre i) (sz s pre i) ∧
    DataW (K s) (W s+16#64) (W s) (SP s) t (dPtr s pre i) (sz s pre i) ∧
    (⟨qPtr s pre i,sz s pre i⟩ : Region).Disjoint ⟨dPtr s pre i,sz s pre i⟩ := by
  have g := geometry h a hi
  have m := slice_mem s hi
  obtain ⟨qd,_,qw⟩ := h.ls _ m
  have d := ((h.oneCtx M.ge).data.of_eq a.rd a.wr).drop (Nat.le_trans (Nat.le_add_right ..) g.total)
  have src : DataOk (W s+16#64) (W s) (SP s) t (sb s i) (sl s i) := by
    refine ⟨?_,BitVec.isLt _,h.w_ls _ m,qw.sub_right (Lay.wSub (by decide)),qw,
      (h.b_ls _ m).sub_left (below_sub (by decide) (by decide))⟩
    rw [a.rd,a.wr,h.rd]; exact covers_of_mem (by simp [m])
  exact ⟨src.drop g.skipBound,d.take (by have := g.total; omega),
    (qd.sub_left (Offset.sub_base _ (by have := g.skipBound; dsimp [sz]; omega))).sub_right
      (Offset.sub_base _ g.total)⟩

end VG.Proof.AesGcm.X86_64.DirectGather

end

/-! ## AesGcm.X86_64.DirectGather.Iteration -/

@[expose] public section

/-! The frame of one descriptor iteration preserves the authenticated prefix and the caller's saved state. -/
namespace VG.Proof.AesGcm.X86_64.DirectGather
open VG VG.X86_64 Gather
open VG.Proof.Gcm.X86_64.Stitch (CtxMode)
open VG.Spec.Aes (bytesAt)
open VG.Spec.Gcm (blockAt)
variable {M : CtxMode} {s t u : State} {pre i : Nat}

abbrev iterFrame (s : State) (pre i : Nat) : List Region :=
  ⟨W s+224#64,48⟩ :: crFrame (W s+16#64) (W s) (SP s) (dPtr s pre i) (sz s pre i)

theorem iter_sub (g : Geometry s pre i) : ∀ r∈iterFrame s pre i,∃ r'∈changed s,Region.Sub r r' := by
  intro r hr; simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl
  · exact ⟨_,List.mem_cons_self ..,Lay.wSub (by decide)⟩
  · exact ⟨_,List.mem_cons_of_mem _ (List.mem_cons_self ..),Offset.sub_base _ g.total⟩
  · exact ⟨_,List.mem_cons_self ..,fun a ha => Lay.wSub (d:=16) (n:=80) (by decide) a (Lay.stSub (by decide) a ha)⟩
  · exact ⟨_,List.mem_cons_self ..,Lay.wSub (by decide)⟩
  · exact ⟨below (SP s) 56,by simp [changed],below_sub (by decide) (by decide)⟩

theorem iter_work (h : Layout M s) (g : Geometry s pre i) {d n : Nat}
    (hi : d+n≤224) (cipher : d+n≤64 ∨ 96≤d) :
    ∀ r∈iterFrame s pre i,(⟨W s+BitVec.ofNat 64 d,n⟩ : Region).Disjoint r := by
  intro r hr; simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl
  · exact Offset.disjoint _ (.inl hi) (by omega) (by decide)
  · exact (h.d_w.symm.sub_left (Lay.wSub (by omega))).sub_right (Offset.sub_base _ g.total)
  · rw [show W s+16#64+48#64=W s+BitVec.ofNat 64 64 from BitVec.add_assoc ..]
    exact Offset.disjoint _ cipher (by omega) (by decide)
  · exact Offset.disjoint _ (.inl (by omega)) (by omega) (by decide)
  · exact ((h.b_w.sub_left (below_sub (by decide) (by decide))).sub_right (Lay.wSub (by omega))).symm

theorem iter_prefix (h : Layout M s) (g : Geometry s pre i) {k : Nat} (hk : k≤consumed s pre i) :
    ∀ r∈iterFrame s pre i,(⟨Dst s,k⟩ : Region).Disjoint r := by
  have len := g.total
  have q := h.d_w.sub_left (Region.sub_prefix (show k≤L s by omega))
  intro r hr; simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl
  · exact q.sub_right (Lay.wSub (by decide))
  · have e := Offset.disjoint (Dst s) (d:=0) (n:=k) (e:=consumed s pre i) (k:=sz s pre i) (.inl (by omega))
      (by have : L s < 2^64 := BitVec.isLt _; omega) (by have : L s < 2^64 := BitVec.isLt _; omega)
    simpa using e
  · exact (q.sub_right (Lay.wSub (by decide))).sub_right (Lay.stSub (by decide))
  · exact q.sub_right (Lay.wSub (by decide))
  · exact ((h.b_d.sub_left (below_sub (by decide) (by decide))).sub_right (Region.sub_prefix (by omega))).symm

theorem iter_key (h : Layout M s) : ∀ r∈changed s, (⟨K s,256⟩ : Region).Disjoint r := by
  intro r hr; simp only [changed,List.mem_cons,List.not_mem_nil,or_false] at hr
  have k : (⟨K s,256⟩ : Region).Sub (kR M s) := Region.sub_prefix M.ge
  rcases hr with rfl|rfl|rfl
  · exact h.k_w.sub_left k
  · exact h.k_d.sub_left k
  · exact ((h.b_k.sub_left (below_sub (by decide) (by decide))).sub_right k).symm

theorem source_unchanged (h : Layout M s) (f : Frame (changed s) s.mem t.mem) (hi : i<Cnt s)
    (g : Geometry s pre i) : bytesAt t.mem (qPtr s pre i) (sz s pre i) = bytesAt s.mem (qPtr s pre i) (sz s pre i) := by
  have region := slice_mem s hi
  obtain ⟨d,_,w⟩ := h.ls _ region
  have sub : (⟨qPtr s pre i,sz s pre i⟩ : Region).Sub ⟨sb s i,sl s i⟩ :=
    Offset.sub_base _ (by dsimp [sz]; have := g.skipBound; omega)
  apply bytesAt_frame f _ (by have := g.total; have : L s < 2^64 := BitVec.isLt _; omega)
  intro r hr; simp only [changed,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl
  · exact w.sub_left sub
  · exact d.sub_left sub
  · exact (((h.b_ls _ region).sub_left (below_sub (by decide) (by decide))).sub_right sub).symm

end VG.Proof.AesGcm.X86_64.DirectGather

/-! Convert descriptor registers and memory into the direct counter-mode call interface. -/
namespace VG.Proof.AesGcm.X86_64.DirectGather
open VG VG.X86_64 Gather
open VG.Proof.Gcm.X86_64.Stitch (CtxMode)
open VG.Proof.Gcm (Ctr)
variable {M : CtxMode} {s t u : State} {pre i : Nat}

abbrev LoadedAt (s : State) (pre i : Nat) (t u : State) :=
  Loaded (W s) (dp s i) (sb s i) (Dst s+BitVec.ofNat 64 pre) (sl s i) (skip pre i) (consumed s pre i-pre) t u

theorem loaded_inputs (h : Layout M s) (a : LoopAt M s pre i t) (hi : i<Cnt s) (z : LoadedAt s pre i t u) :
    PieceInput (K s) (W s+16#64) (W s) (SP s) (R s) (qPtr s pre i) (dPtr s pre i) (sz s pre i) u ∧
    u.gpr .rsi=BitVec.ofNat 64 (consumed s pre i%16) ∧
    Ctr u.mem (W s+16#64+48#64) (W s+16#64+64#64) (ciphOf u.mem (K s) (R s)) (icb s) (consumed s pre i) := by
  have g := geometry h a hi
  obtain ⟨src,dst,sep⟩ := geometry_data h a hi
  have f : Frame [⟨W s+224#64,48⟩] t.mem u.mem := by rw [z.mem]; exact loadedMem_frame _ _ _ _
  have small : Frame (iterFrame s pre i) t.mem u.mem := f.sub fun r hr => ⟨r,List.mem_cons.mpr (.inl (List.mem_singleton.mp hr)),fun _ x => x⟩
  have base := small.sub (iter_sub g)
  have key := (ciph_frame base (iter_key h) a.rounds.2).trans a.key
  have prele := g.pref
  have aligned := a.aligned
  have dstreg := z.dst
  rw [add_ofNat_assoc,Nat.add_sub_of_le prele] at dstreg
  have read (d : Nat) (n : Nat) (hi : d+n≤224) : ∀ r∈[(⟨W s+224#64,48⟩ : Region)],(⟨W s+BitVec.ofNat 64 d,n⟩ : Region).Disjoint r := by
    intro r hr; simp only [List.mem_singleton] at hr; subst hr
    exact Offset.disjoint _ (.inl hi) (by omega) (by decide)
  refine ⟨⟨a.env.keep z.kept z.rd z.wr,rounds_frame f (read 176 8 (by decide)) a.rounds,src.of_eq z.rd z.wr,
    dst.of_eq z.rd z.wr,sep,z.src,dstreg,z.left⟩,?_,?_⟩
  · rw [z.off]; congr 1; omega
  · rw [key]
    apply a.ctr.congr
    · rw [show W s+16#64+48#64=W s+64#64 from BitVec.add_assoc ..]
      exact blockAt_frame f (read 64 16 (by decide))
    · rw [show W s+16#64+64#64=W s+80#64 from BitVec.add_assoc ..]
      exact blockAt_frame f (read 80 16 (by decide))

end VG.Proof.AesGcm.X86_64.DirectGather

/-! Derive the next gather-loop invariant from the changes made by one fragment. -/
namespace VG.Proof.AesGcm.X86_64.DirectGather
open VG VG.X86_64 Gather
open VG.Proof.Gcm.X86_64.Stitch (CtxMode)
open VG.Spec.Aes (bytesAt)
open VG.Proof.Gcm (Ctr xorKs)
open VG.Spec.Gcm (blockAt)
variable {M : CtxMode} {s t u : State} {i pre : Nat}

structure StepResult (s t : State) (pre i : Nat) (u : State) : Prop where
  env : Env (K s) (W s+16#64) (W s) (SP s) u
  rd : u.rd=t.rd
  wr : u.wr=t.wr
  frame : Frame (iterFrame s pre i) t.mem u.mem
  desc : u.mem.readW (W s+256#64) 64=dp s (i+1)
  num : u.mem.readW (W s+224#64) 64=BitVec.ofNat 64 (Cnt s-(i+1))
  span : u.mem.readW (W s+240#64) 64=BitVec.ofNat 64 (consumed s pre i+sz s pre i-pre)
  skipAt : u.mem.readW (W s+264#64) 64=0
  ctr : Ctr u.mem (W s+16#64+48#64) (W s+16#64+64#64) (ciph s) (icb s) (consumed s pre i+sz s pre i)
  out : bytesAt u.mem (dPtr s pre i) (sz s pre i)=xorKs (ciph s) (icb s) (consumed s pre i)
    (bytesAt s.mem (qPtr s pre i) (sz s pre i))

theorem StepResult.next (h : Layout M s) (a : LoopAt M s pre i t) (g : Geometry s pre i)
    (z : StepResult s t pre i u) : LoopAt M s pre (i+1) u := by
  have f := z.frame
  have big := f.sub (iter_sub g)
  have wk (d : Nat) (lo : 96≤d) (hi : d+8≤224) :
      u.mem.readW (W s+BitVec.ofNat 64 d) 64=t.mem.readW (W s+BitVec.ofNat 64 d) 64 :=
    f.readW (Region.contains_self _ _) (iter_work h g hi (.inr lo)) (by decide)
  have k := iter_key h
  have hk := ciph_frame big k a.rounds.2
  have prelen := a.preLen
  have lt : L s<2^64 := BitVec.isLt _
  have cipher0 := bytesAt_frame f (iter_prefix h g g.pref) (by omega)
  have lng := g.total
  have prior := bytesAt_frame f (iter_prefix h g (Nat.le_refl _)) (by omega)
  refine ⟨z.env,z.rd.trans a.rd,z.wr.trans a.wr,a.saved.frame f (iter_work h g (by decide) (.inr (by decide))),
    a.frame.trans big,a.preLen,a.inFirst,a.noFirst,a.aligned,z.desc,z.num,by rw [g.next]; exact z.span,
    by simpa [skip] using z.skipAt,(wk 200 (by decide) (by decide)).trans a.data,
    (wk 208 (by decide) (by decide)).trans a.len,(wk 192 (by decide) (by decide)).trans a.total,
    (wk 184 (by decide) (by decide)).trans a.aad,⟨(wk 176 (by decide) (by decide)).trans a.rounds.1,a.rounds.2⟩,
    hk.trans a.key,?_,?_,?_,by rw [g.next]; exact z.ctr,?_⟩
  · exact (blockAt_frame big fun r hr => (k r hr).sub_left (Lay.ctxSub (by decide))).trans a.hkey
  · exact (blockAt_frame f (iter_work h g (by decide) (.inl (by decide)))).trans a.j0
  · rw [cipher0]
    apply a.auth.congr
    · rw [show W s+16#64+16#64=W s+32#64 from BitVec.add_assoc ..]
      exact blockAt_frame f (iter_work h g (by decide) (.inl (by decide)))
    · rw [show W s+16#64+32#64=W s+48#64 from BitVec.add_assoc ..]
      apply bytesAt_frame f
      · exact iter_work h g (by omega) (.inl (by omega))
      · omega
  · rw [g.next,bytesAt_add,prior,a.out,g.plainNext]
    rw [Gcm.gctr_eq,Gcm.gctr_eq,Gcm.xorKs_append,g.plainLen,Nat.zero_add,z.out]

end VG.Proof.AesGcm.X86_64.DirectGather

/-! Execute one descriptor, including the empty-fragment branch and the public loop count. -/
namespace VG.Proof.AesGcm.X86_64.DirectGather
open VG VG.X86_64 Gather VG.Impl.AesGcm.X86_64 VG.Impl.AesGcm.X86_64.DirectGather
open VG.Proof.Gcm.X86_64.Stitch (CtxMode)
open VG.Proof.Gcm (Ctr xorKs)
open VG.Spec.Aes (bytesAt)
variable {M : CtxMode} {s t u z : State} {pre i : Nat}
abbrev runFragment (v : GcmImpl) (c : Proof.Aes.X86_64.Ctr32ToImpl) : Prog isa :=
  .ite .e (.block []) (.seq suffix (.seq (whole ⟨c.callee.name,c.callee.code⟩) (cryptTailG v.callees true pieceSrcO)))
abbrev iteration (v : GcmImpl) (c : Proof.Aes.X86_64.Ctr32ToImpl) : Prog isa :=
  .seq (.block loadPiece) (.seq (runFragment v c) (.block advance))
abbrev CipherOut (s : State) (pre i : Nat) (u z : State) :=
  PieceOutput (K s) (W s+16#64) (W s) (SP s) (R s) (icb s) (consumed s pre i)
    (qPtr s pre i) (dPtr s pre i) (sz s pre i) u z

theorem runFragment_ok (v : GcmImpl) (c : Proof.Aes.X86_64.Ctr32ToImpl) (h : Layout M s)
    (a : LoopAt M s pre i t) (hi : i<Cnt s) (d : LoadedAt s pre i t u) :
    WP isa (runFragment v c) u (CipherOut s pre i u) := by
  obtain ⟨p,off,ctr⟩ := loaded_inputs h a hi d
  refine WP.ite (decide (sz s pre i=0)) (eval_e d.zero) (fun hz => ?_) (fun hz => ?_)
  · have e : sz s pre i=0 := by simpa using hz
    exact WP.block_nil ⟨p.env,p.rounds,by simpa [e] using ctr,by simp [e,bytesAt,xorKs],Frame.refl _ _⟩
  · have ne : sz s pre i≠0 := by simpa using hz
    exact piece_ok v c (h.oneCtx M.ge).lay p off (by omega) ctr

private theorem ctrSlot (h : Layout M s) (g : Geometry s pre i) (a : CipherOut s pre i u z)
    (d : Nat) (lo : 224≤d) (hi : d+8≤272) (ne : d+8≤232 ∨ 240≤d) :
    z.mem.readW (W s+BitVec.ofNat 64 d) 64=u.mem.readW (W s+BitVec.ofNat 64 d) 64 := by
  apply a.frame.readW (Region.contains_self _ _) _ (by decide)
  intro r hr; simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl
  · exact Offset.disjoint _ ne (by omega) (by decide)
  · exact (h.d_w.symm.sub_left (Lay.wSub (by omega))).sub_right (Offset.sub_base _ g.total)
  · rw [show W s+16#64+48#64=W s+64#64 from BitVec.add_assoc ..]
    exact Offset.disjoint _ (.inr (by omega)) (by omega) (by decide)
  · exact Offset.disjoint _ (.inl (by omega)) (by omega) (by decide)
  · exact ((h.b_w.sub_left (below_sub (by decide) (by decide))).sub_right (Lay.wSub (by omega))).symm

private theorem decFrame (m : Mem) (W : Addr) (v : Addr) :
    Frame [⟨W+224#64,48⟩] m (slot m W 224 v) :=
  (Frame.refl _ _).writeW (List.mem_singleton_self _) v (by
    simp only [Region.Contains,BitVec.sub_self,BitVec.toNat_zero,Nat.zero_add]; decide)

theorem iteration_ok (v : GcmImpl) (c : Proof.Aes.X86_64.Ctr32ToImpl) (h : Layout M s)
    (a : LoopAt M s pre i t) (hi : i<Cnt s) :
    WP isa (iteration v c) t fun r => LoopAt M s pre (i+1) r ∧ r.zf=some (decide (Cnt s-(i+1)=0)) := by
  have g := geometry h a hi
  have total := g.total
  have lt : L s<2^64 := BitVec.isLt _
  have countLt : Cnt s<2^64 := BitVec.isLt _
  have it := loadPiece_ok (descriptor_input h a hi) (BitVec.isLt _) g.skipBound
    (show consumed s pre i-pre<2^64 by omega)
  refine WP.seq (it.mono fun u d => ?_)
  refine WP.seq ((WP.with_rdwr (runFragment_ok v c h a hi d)).mono fun z ⟨out,rd,wr⟩ => ?_)
  have f₁ : Frame [⟨W s+224#64,48⟩] t.mem u.mem := by rw [d.mem]; exact loadedMem_frame _ _ _ _
  have lift (m m' : Mem) (f : Frame [⟨W s+224#64,48⟩] m m') :
      Frame (iterFrame s pre i) m m' := f.sub fun r hr => ⟨r,List.mem_cons.mpr (.inl (List.mem_singleton.mp hr)),fun _ hx => hx⟩
  have frameU := a.frame.trans ((lift _ _ f₁).sub (iter_sub g))
  have frameZ := (lift _ _ f₁).trans (out.frame.sub (fun r hr => by
    rcases List.mem_cons.mp hr with rfl|hr
    · exact ⟨_,List.mem_cons_self ..,Offset.sub _ (by decide) (by decide)⟩
    · exact ⟨r,List.mem_cons_of_mem _ hr,fun _ hx => hx⟩))
  have slots := loadedMem_slots t.mem (W s) (dp s i) ((consumed s pre i-pre)+sz s pre i)
  rw [←d.mem] at slots
  obtain ⟨desc,skipAt,span,num⟩ := slots
  have load (d : Nat) (lo : 224≤d) (hi : d+8≤272) (ne : d+8≤232 ∨ 240≤d) := ctrSlot h g out d lo hi ne
  have numZ := (load 224 (by decide) (by decide) (by decide)).trans (num.trans a.num)
  have hw := out.env.perm.wW (show 224+8≤2560 by decide)
  refine (advance_ok out.env.r15 hw numZ (by omega) (by omega)).mono fun r b => ?_
  have same (d : Nat) (lo : 232≤d) (hi : d+8≤272) :
      r.mem.readW (W s+BitVec.ofNat 64 d) 64=z.mem.readW (W s+BitVec.ofNat 64 d) 64 := by
    rw [b.mem]; exact slot_other _ _ _ d 224 (.inr lo) (by omega) (by decide)
  have f₃ : Frame [⟨W s+224#64,48⟩] z.mem r.mem := by rw [b.mem]; exact decFrame _ _ _
  have f := frameZ.trans (lift _ _ f₃)
  have key := ciph_frame frameU (iter_key h) h.rounds
  have cip : ciphOf u.mem (K s) (R s)=ciph s := key
  have extent := g.pref
  have step : StepResult s t pre i r := by
    refine ⟨out.env.keep b.kept b.rd b.wr,b.rd.trans (rd.trans d.rd),b.wr.trans (wr.trans d.wr),f,
      ?_,?_,?_,?_,?_,?_⟩
    · rw [same 256 (by decide) (by decide),load 256 (by decide) (by decide) (by decide),desc,dp,dp,add_ofNat_assoc]
      congr 2
    · rw [b.mem]; change (z.mem.writeW _ _).readW _ 64=_
      rw [Mem.readW_writeW_self64]; congr 1
    · rw [same 240 (by decide) (by decide),load 240 (by decide) (by decide) (by decide),span]; congr 1; omega
    · rw [same 264 (by decide) (by decide),load 264 (by decide) (by decide) (by decide),skipAt]
    · have ctr := out.ctr
      rw [cip] at ctr
      apply ctr.congr
      all_goals
        apply blockAt_frame f₃
        intro q hq; simp only [List.mem_singleton] at hq; subst hq
        rw [BitVec.add_assoc]
        exact Offset.disjoint _ (.inl (by decide)) (by decide) (by decide)
    · have cipher := out.out
      rw [cip,source_unchanged h frameU hi g] at cipher
      refine (bytesAt_frame f₃ (fun q hq => ?_) (by omega)).trans cipher
      simp only [List.mem_singleton] at hq; subst hq
      exact (h.d_w.sub_left (Offset.sub_base _ g.total)).sub_right (Lay.wSub (by decide))
  exact ⟨step.next h a g,by simpa only [Nat.sub_sub] using b.zero⟩

end VG.Proof.AesGcm.X86_64.DirectGather

end

/-! The gather loop follows the public descriptor addresses and lengths for every fragment. -/
@[expose] public section
namespace VG.Proof.AesGcm.X86_64.DirectGather
open VG VG.X86_64 VG.X86_64.RegUpd Gather
open VG.Impl.AesGcm.X86_64
open VG.Impl.AesGcm.X86_64.DirectGather
open VG.Proof.ChaCha20Poly1305.X86_64.Gather (Eq2 TT rel_seq rel_ite rel_skip rel_regs)
open VG.Proof.Gcm.X86_64.Stitch (CtxMode)

private theorem load_rel {W P Q D : Addr} {n k pos : Nat} {s t : State}
    (p : DescriptorInput W P Q D n k pos s) (q : DescriptorInput W P Q D n k pos t) :
    RelCT isa (Eq2 s t) (.block loadPiece) TT := by
  have wp {u : State} (h : DescriptorInput W P Q D n k pos u) :
      WP isa (.block [load .r10 rO]) u (LdF .r10 .r15 256 u) := by
    have rd : InRegions (u.rd ++ u.wr) (W + 256#64) 8 := in_left (in_off h.wp (by decide) (by decide))
    rw [← h.work] at rd
    refine WP.of_runBlock ⟨_, by unfold load rO; xrun [rd], ?_⟩
    exact ⟨rfl, fun r e => gpr_setReg_of_ne _ _ e, rfl, rfl, rfl⟩
  apply Gather.rel_ld (l := loadPiece.tail) (LdF .r10 .r15 256)
  · rintro _ _ ⟨rfl,rfl⟩
    exact ⟨wp p,wp q⟩
  · refine rel_taint [.r15] ?_ ⟨_,by taint_decide⟩
    rintro _ _ ⟨rfl,rfl⟩ r hr
    rw [List.mem_singleton.mp hr,p.work,q.work]
  · refine rel_taint [.r10,.r15] (ld_agree (rs:=[.r15]) ?_ ?_) ⟨_,by taint_decide⟩
    · rintro _ _ ⟨rfl,rfl⟩ r hr
      rw [List.mem_singleton.mp hr,p.work,q.work]
    · rintro _ _ ⟨rfl,rfl⟩
      rw [p.work,q.work,p.ptr,q.ptr]

variable {M : CtxMode} {s t x y : State} {pre i : Nat}

private theorem load_wp (h : Layout M s) (a : LoopAt M s pre i x) (hi : i<Cnt s) :
    WP isa (.block loadPiece) x (LoadedAt s pre i x) := by
  have g := geometry h a hi
  have bound := g.total
  have cap : L s < 2^64 := BitVec.isLt _
  exact loadPiece_ok (descriptor_input h a hi) (BitVec.isLt _) g.skipBound (by omega)

private theorem span_work (v : GcmImpl) (c : Proof.Aes.X86_64.Ctr32ToImpl)
    (h : Layout M s) (a : LoopAt M s pre i x) (hi : i<Cnt s) {u : State} (z : LoadedAt s pre i x u) :
    WP isa (runFragment v c) u fun r => r.gpr .r15 = W s :=
  (runFragment_ok v c h a hi z).mono fun _ r => r.env.r15

theorem step_rel (v : GcmImpl) (c : Proof.Aes.X86_64.Ctr32ToImpl)
    (h : Layout M s) (k : Layout M t) (pb : Pub s t) (a : LoopAt M s pre i x) (b : LoopAt M t pre i y) (hi : i<Cnt s) :
    RelCT isa (Eq2 x y) (iteration v c) TT := by
  have hj : i < Cnt t := pb.cnt ▸ hi
  have w := pb.w
  have source := pb.src
  have sl := pb.sl hi
  have sb := pb.sb hi
  have dst := pb.dst
  have pos : consumed t pre i = consumed s pre i := by rw [consumed,consumed,pb.gl (Nat.le_of_lt hi)]
  have inp := descriptor_input k b hj
  simp only [w, dp, source, sb, sl, dst, pos] at inp
  apply rel_seq (load_rel (descriptor_input h a hi) inp) (load_wp h a hi) (load_wp k b hj)
  intro u u' z z'
  refine rel_seq ?_ (span_work v c h a hi z) (span_work v c k b hj z') ?_
  · obtain ⟨p, os, cs⟩ := loaded_inputs h a hi z
    obtain ⟨q, ot, ct⟩ := loaded_inputs k b hj z'
    have zx := z'.zero
    rw [sl] at zx
    have key : K t = K s := pb.rdi
    have sp : SP t = SP s := pb.rsp
    have rounds : R t = R s := congrArg BitVec.toNat pb.rsi
    simp only [qPtr, sz, dPtr, sb, sl, dst, pos, w, key, rounds, sp] at q ot ct
    refine rel_ite (b := decide (sz s pre i = 0)) z.zero zx (fun _ => rel_skip) fun ne => ?_
    exact piece_rel v c (h.oneCtx M.ge).lay p q os ot (Nat.pos_of_ne_zero (by simpa using ne)) cs ct
  · intro r r' hr hr'
    exact Proof.ChaCha20Poly1305.X86_64.Gather.rel_regs [.r15] (fun _ e => List.mem_singleton.mp e ▸ hr.trans (hr'.trans w).symm) ⟨_,by taint_decide⟩

/-- When the descriptor count is positive, each pass decreases it identically in both runs. -/
theorem loop_rel (v : GcmImpl) (c : Proof.Aes.X86_64.Ctr32ToImpl)
    (h : Layout M s) (k : Layout M t) (pb : Pub s t)
    (hi : i < Cnt s) (a : LoopAt M s pre i x) (b : LoopAt M t pre i y) :
    RelCT isa (Eq2 x y) (.loop (iteration v c) .ne) TT := by
  let I := fun n u z => ∃ j, j < Cnt s ∧ n = Cnt s-j ∧ LoopAt M s pre j u ∧ LoopAt M t pre j z
  refine (RelCT.loop (Q := TT) I (fun n => ?_) (Cnt s-i)).mono ?_ (fun _ _ z => z)
  · intro u z tr₁ tr₂ u' z' inv eu ez
    obtain ⟨j, hj, rfl, iu, iz⟩ := inv
    have hj' : j < Cnt t := pb.cnt ▸ hj
    have eq := step_rel v c h k pb iu iz hj
    have rel := eq.wp (F₁ := fun (r : State) => LoopAt M s pre (j+1) r ∧ r.zf=some (decide (Cnt s-(j+1)=0)))
      (F₂ := fun (r : State) => LoopAt M t pre (j+1) r ∧ r.zf=some (decide (Cnt t-(j+1)=0))) (by
        rintro r r' ⟨rfl,rfl⟩
        exact ⟨iteration_ok v c h iu hj,iteration_ok v c k iz hj'⟩)
    obtain ⟨tr,_,⟨iu',zu⟩,⟨iz',zz⟩⟩ := rel _ _ _ _ _ _ ⟨rfl,rfl⟩ eu ez
    rw [pb.cnt] at zz
    refine ⟨tr, by simp only [eval,zu,zz], fun _ => trivial, fun more => ?_⟩
    have positive : Cnt s-(j+1) ≠ 0 := by simp only [eval,zu] at more; simpa using more
    exact ⟨Cnt s-(j+1), by omega, j+1, by omega, rfl, iu', iz'⟩
  · rintro _ _ ⟨rfl,rfl⟩
    exact ⟨i,hi,rfl,a,b⟩

end VG.Proof.AesGcm.X86_64.DirectGather
