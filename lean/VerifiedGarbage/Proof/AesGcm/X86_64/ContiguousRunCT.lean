module

public import VerifiedGarbage.Proof.AesGcm.X86_64.ContiguousBulk
public import VerifiedGarbage.Proof.AesGcm.X86_64.ContiguousCtr
public import VerifiedGarbage.Proof.AesGcm.X86_64.ContiguousRecord
public import VerifiedGarbage.Proof.AesGcm.X86_64.ContiguousScalar
public import VerifiedGarbage.Proof.AesGcm.X86_64.ContiguousTail
public import VerifiedGarbage.Proof.AesGcm.X86_64.OneBlocks.CT
public import VerifiedGarbage.Proof.AesGcm.X86_64.Short.CT
import VerifiedGarbage.Proof.AesGcm.X86_64.Absorb
import VerifiedGarbage.Proof.AesGcm.X86_64.Arith
import VerifiedGarbage.Proof.AesGcm.X86_64.CTBase
import VerifiedGarbage.Proof.AesGcm.X86_64.Callee
import VerifiedGarbage.Proof.AesGcm.X86_64.Crypt
import VerifiedGarbage.Proof.AesGcm.X86_64.CryptOk
import VerifiedGarbage.Proof.AesGcm.X86_64.DirectGather.Call
import VerifiedGarbage.Proof.AesGcm.X86_64.Fast.CT
import VerifiedGarbage.Proof.AesGcm.X86_64.Fast.TailCT
import VerifiedGarbage.Proof.AesGcm.X86_64.FinTagCT
import VerifiedGarbage.Proof.AesGcm.X86_64.OneBlocks.Facts
import VerifiedGarbage.Proof.AesGcm.X86_64.Run
import VerifiedGarbage.Proof.AesGcm.X86_64.Seal
import VerifiedGarbage.Proof.AesGcm.X86_64.SealCT
import VerifiedGarbage.Proof.AesGcm.X86_64.Short.SealFin
import VerifiedGarbage.Proof.AesGcm.X86_64.Split.CT
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.X86_64.RelCT
meta import VerifiedGarbage.Impl.AesGcm.X86_64.Contiguous
meta import VerifiedGarbage.Proof.Framework.X86_64.RelCT

/-! Leakage for the final partial block with a public source and destination. -/
@[expose] public section
namespace VG.Proof.AesGcm.X86_64.ContiguousSeal
open VG VG.X86_64 VG.Impl.AesGcm.X86_64
open Short (FinI rel_env_regs rel_next rel_piece keepsEnv)

structure TailI (Ctx W SP S D : Addr) (R n r : Nat) (s : State) extends FinI Ctx W SP D R r s where
  slot : InRegions (s.rd++s.wr) (SP+8#64) 8
  src : s.mem.readW (SP+8#64) 64=S
  total : s.mem.readW (W+192#64) 64=BitVec.ofNat 64 n
  apart : (⟨SP+8#64,8⟩ : Region).Disjoint ⟨W,2560⟩

theorem TailI.keep {Ctx W SP S D : Addr} {R n r : Nat} {s t : State}
    (h : TailI Ctx W SP S D R n r s)
    (g : ∀ k ∈ [Reg.r13,.r14,.r15,.rsp], t.gpr k=s.gpr k)
    (rd : t.rd=s.rd) (wr : t.wr=s.wr) (f : Frame [⟨W+1024#64,64⟩] s.mem t.mem) :
    TailI Ctx W SP S D R n r t := by
  refine ⟨h.toFinI.keep g rd wr f,by rw [rd,wr]; exact h.slot,?_,?_,h.apart⟩
  · rw [f.readW (r:=⟨SP+8#64,8⟩) (Region.contains_self _ _) (fun q hq => by
      obtain rfl := List.mem_singleton.mp hq; exact h.apart.sub_right (Lay.wSub (by decide))) (by decide),h.src]
  · rw [f.readW (r:=⟨W+192#64,8⟩) (Region.contains_self _ _) (fun q hq => by
      obtain rfl := List.mem_singleton.mp hq; exact Offset.disjoint W (.inl (by decide : 192+8≤1024)) (by decide) (by decide)) (by decide),h.total]

theorem finRestFrom_rel {ks : Prog isa} (hks : Short.KsOk ks) (hkr : Short.KsRel ks) {Ctx W SP S D : Addr}
    {R n r : Nat} (le : r≤n) (hR : R = 10 ∨ R = 12 ∨ R = 14) (hr : r < 2 ^ 64) :
    RelCT isa (fun s₁ s₂ => TailI Ctx W SP S D R n r s₁ ∧ TailI Ctx W SP S D R n r s₂)
      (.seq ks (.seq (.block [.mov .rax (.mem (at_ .r15 lenO)), .alu .test .rax (.reg .rax)])
        (.ite .e (.block (VG.Impl.AesGcm.X86_64.Short.finLens ++ VG.Impl.AesGcm.X86_64.Short.finGh1 ++ VG.Impl.AesGcm.X86_64.Short.tagK 0))
          (.seq (.block (VG.Impl.AesGcm.X86_64.Short.finTextArgs ++ Contiguous.regs .rbx)) (.seq (VG.Impl.AesGcm.X86_64.Short.xorText true .rbx) (.block (VG.Impl.AesGcm.X86_64.Short.finLens ++ VG.Impl.AesGcm.X86_64.Short.finGh2 ++ VG.Impl.AesGcm.X86_64.Short.tagK 0)))))))
      fun _ _ => True := by
  have wKs : ∀ s, TailI Ctx W SP S D R n r s → WP isa ks s (TailI Ctx W SP S D R n r) := fun s h =>
    WP.mono (hks s h.env h.rounds hR) fun _ ⟨_, _, f, g, rd, wr, _⟩ => h.keep (fun g' hg => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl | rfl | rfl <;> exact g _ (by decide) (by decide) (by decide)) rd wr f
  have wTest : ∀ s, TailI Ctx W SP S D R n r s → WP isa (.block [.mov .rax (.mem (at_ .r15 lenO)),
      .alu .test .rax (.reg .rax)]) s fun t => t.zf = some (decide (r = 0)) ∧ TailI Ctx W SP S D R n r t := fun s h =>
    WP.mono (Short.finTest_ok hr s h.env h.len) fun _ ⟨z, g, m, rd, wr, _⟩ => ⟨z, h.keep (fun g' hg => g _ (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl | rfl | rfl <;> decide)) rd wr (by rw [m]; exact Frame.refl _ _)⟩
  have wArgs : ∀ s, TailI Ctx W SP S D R n r s → WP isa (.block (VG.Impl.AesGcm.X86_64.Short.finTextArgs ++ Contiguous.regs .rbx)) s fun t =>
      t.gpr .rdi = W + BitVec.ofNat 64 512 ∧ t.gpr .rsi = D ∧ t.gpr .rdx = W + BitVec.ofNat 64 1040 ∧
        t.gpr .rcx = BitVec.ofNat 64 r ∧ t.gpr .rbx=S+BitVec.ofNat 64 (n-r) := fun s h => by
    obtain ⟨t,run,_,di,si,dx,cx,bx,_⟩ := vecArgs_ok h.env h.dat h.total h.len le h.slot h.src h.apart
    exact WP.of_runBlock ⟨t,run,di,si,dx,cx,bx⟩
  have k := rel_next ((hkr hR).mono (fun _ _ h => ⟨h.1.toFinI,h.2.toFinI⟩) (fun _ _ h => h)) wKs wKs
  have t := rel_next (rel_env_regs [] (fun _ h => h.env) (fun _ h => h.env) (fun _ _ _ _ _ hr => by cases hr)
    (c := .block [.mov .rax (.mem (at_ .r15 lenO)), .alu .test .rax (.reg .rax)]) ⟨_, by taint_decide⟩) wTest wTest
  have b₀ := rel_env_regs [] (F₁ := TailI Ctx W SP S D R n r) (F₂ := TailI Ctx W SP S D R n r) (fun _ h => h.env) (fun _ h => h.env)
    (fun _ _ _ _ _ hr => by cases hr) (c := .block (VG.Impl.AesGcm.X86_64.Short.finLens ++ VG.Impl.AesGcm.X86_64.Short.finGh1 ++ VG.Impl.AesGcm.X86_64.Short.tagK 0)) ⟨_, by taint_decide⟩
  have b₁ := rel_piece [.rdi, .rsi, .rdx, .rcx, .rbx] (F₁ := TailI Ctx W SP S D R n r) (F₂ := TailI Ctx W SP S D R n r)
    (fun _ h => h.env) (fun _ h => h.env) (keepsEnv (by decide +kernel)) ⟨_, by taint_decide⟩ wArgs wArgs
    (fun _ _ h₁ h₂ r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl
      · rw [h₁.1, h₂.1]
      · rw [h₁.2.1, h₂.2.1]
      · rw [h₁.2.2.1, h₂.2.2.1]
      · rw [h₁.2.2.2.1, h₂.2.2.2.1]
      · rw [h₁.2.2.2.2, h₂.2.2.2.2])
    (c := .seq (VG.Impl.AesGcm.X86_64.Short.xorText true .rbx) (.block (VG.Impl.AesGcm.X86_64.Short.finLens ++ VG.Impl.AesGcm.X86_64.Short.finGh2 ++ VG.Impl.AesGcm.X86_64.Short.tagK 0))) ⟨_, by taint_decide⟩
  refine RelCT.seq k (RelCT.seq t (rel_ite_e (fun _ _ h => by rw [h.1.1, h.2.1])
    (b₀.mono (fun _ _ h => ⟨h.1.1.2, h.1.2.2⟩) fun _ _ h => h)
    (b₁.mono (fun _ _ h => ⟨h.1.1.2, h.1.2.2⟩) fun _ _ h => h)))

theorem finishVec_ct (prepared wide : Bool) {Ctx W SP S D : Addr} {R n r : Nat} (le : r≤n)
    (hR : R=10 ∨ R=12 ∨ R=14) (hr : r<2^64) {F : State → Prop}
    (start : ∀ s, F s → TailI Ctx W SP S D R n r s)
    (power : ∀ s, F s → WP isa (.block (if prepared then VG.Impl.AesGcm.X86_64.Short.finPowP else
      VG.Impl.AesGcm.X86_64.Short.finPow)) s fun t => Env Ctx (W+16#64) W SP t ∧ t.mem=s.mem ∧ t.rd=s.rd ∧ t.wr=s.wr) :
    RelCT isa (fun x y => F x ∧ F y) (Contiguous.finishVec prepared wide) (fun _ _ => True) := by
  let k := if wide then VG.Impl.AesGcm.X86_64.Short.finKs else VG.Impl.AesGcm.X86_64.Short.finKsA
  have wk : Short.KsOk k := by cases wide <;> first | exact Short.finKsA_ksOk | exact Short.finKs_ksOk
  have rk : Short.KsRel k := by cases wide <;> first | exact Short.finKsA_rel | exact Short.finKs_rel
  have w (s) (hs : F s) := (power s hs).mono fun t ⟨env,m,rd,wr⟩ =>
    let h := start s hs
    show TailI Ctx W SP S D R n r t from ⟨⟨env,m ▸ h.rounds,m ▸ h.dat,m ▸ h.len⟩,by rw [rd,wr]; exact h.slot,
      m ▸ h.src,m ▸ h.total,h.apart⟩
  apply RelCT.seq (rel_next (rel_env_regs [] (fun s hs => (start s hs).env) (fun s hs => (start s hs).env)
    (fun _ _ _ _ _ h => by cases h) (by cases prepared <;> exact ⟨_,by taint_decide⟩)) w w)
  exact finRestFrom_rel wk rk le hR hr

structure ScalarI (Ctx W SP S D : Addr) (R al n r : Nat) (s : State) : Prop where
  tag : OneT Ctx W SP R al D r n s
  slot : InRegions (s.rd++s.wr) (SP+8#64) 8
  src : s.mem.readW (SP+8#64) 64=S
  input : DataOk (W+16#64) W SP s (S+BitVec.ofNat 64 (n-r)) r
  output : DataW Ctx (W+16#64) W SP s D r
  alias : S+BitVec.ofNat 64 (n-r)=D ∨ (⟨S+BitVec.ofNat 64 (n-r),r⟩ : Region).Disjoint ⟨D,r⟩

theorem scalarCipher_ct (v : GcmImpl) {Ctx W SP S D : Addr} (L : Lay Ctx (W+16#64) W SP)
    {R al n r : Nat} (le : r≤n) (short : r<16) (dw : (⟨D,r⟩ : Region).Disjoint ⟨W,2560⟩) :
    RelCT isa (fun x y => ScalarI Ctx W SP S D R al n r x ∧ ScalarI Ctx W SP S D R al n r y)
      (.seq (.block (Contiguous.regs .rbx ++ ([.mov .r12 (.mem (at_ .r15 dataO)),.mov .rbp (.mem (at_ .r15 lenO))] : List Instr))) (cryptTailG v.callees true))
      (fun x y => OneT Ctx W SP R al D r n x ∧ OneT Ctx W SP R al D r n y) := by
  let Q := S+BitVec.ofNat 64 (n-r)
  let T := OneT Ctx W SP R al D r n
  let F (s : State) := T s ∧ CrMid Ctx (W+16#64) W SP R 0 0 D r s.mem 0 s ∧
    TailSrc true (W+16#64) W SP s s.mem D 0 r Q ∧ s.gpr .rbx=Q
  have setup (s) (h : ScalarI Ctx W SP S D R al n r s) :
      WP isa (.block (Contiguous.regs .rbx ++ ([.mov .r12 (.mem (at_ .r15 dataO)),.mov .rbp (.mem (at_ .r15 lenO))] : List Instr))) s F := by
    refine (scalarArgs_ok h.tag.env h.slot h.src h.tag.tlen h.tag.len h.tag.dat le).mono fun t ⟨ptr,dest,len,env,m,rd,wr⟩ => ?_
    have tag : T t := ⟨env,by rw [m]; exact h.tag.rounds,by rw [m]; exact h.tag.alen,
      by rw [m]; exact h.tag.dat,by rw [m]; exact h.tag.len,h.tag.dD.of_eq rd wr,by rw [m]; exact h.tag.tlen⟩
    refine ⟨tag,⟨env,Nat.zero_le _,by simpa using dest,by simpa using len,h.output.of_eq rd wr,tag.rounds,
      fun hc => by simpa using hc,fun _ => by simp [Spec.Aes.bytesAt,Proof.Gcm.xorKs],rfl,.inr (by decide),Frame.refl _ _⟩,?_,ptr⟩
    simp only [TailSrc,↓reduceIte,Nat.sub_zero]
    exact ⟨ptr,h.input.of_eq rd wr,by simpa using h.alias,trivial⟩
  have ctk : RelCT isa (fun x y => F x ∧ F y) (cryptTailG v.callees true) (fun _ _ => True) := by
    apply Split.rel_each
    intro x y ⟨a,b⟩
    exact (cryptTailG_rel v L true (Q:=Q) (icb₁:=0) (icb₂:=0) (m₁:=x.mem) (m₂:=y.mem) (P₁:=0) (P₂:=0)
      (R:=R) (D:=D) (n:=r) (j:=0)).mono (fun _ _ ⟨hx,hy⟩ => by
        subst hx; subst hy; exact ⟨⟨a.2.1,fun _ => a.2.2.2⟩,b.2.1,fun _ => b.2.2.2⟩) fun _ _ h => h
  have wk (s) (h : F s) : WP isa (cryptTailG v.callees true) s T := by
    refine (WP.with_rdwr (cryptTailG_ok v L true h.2.1 (by simpa using short) rfl h.2.2.1)).mono fun t ⟨out,rd,wr⟩ => ?_
    exact h.1.frame L out.env rd wr dw (crFrame_one out.frame)
  exact RelCT.seq (rel_next (rel_env_regs [] (fun _ h => h.tag.env) (fun _ h => h.tag.env)
    (fun _ _ _ _ _ h => by cases h) ⟨_,by taint_decide⟩) setup setup) (rel_next ctk wk wk)

theorem finishScalar_ct (v : GcmImpl) {Ctx W SP S D : Addr} (L : Lay Ctx (W+16#64) W SP)
    {R al n r : Nat} (le : r≤n) (short : r<16) (dw : (⟨D,r⟩ : Region).Disjoint ⟨W,2560⟩) :
    RelCT isa (fun x y => ScalarI Ctx W SP S D R al n r x ∧ ScalarI Ctx W SP S D R al n r y)
      (Contiguous.finishScalar v.callees) (fun _ _ => True) := by
  exact rel_reassoc2 (RelCT.seq (scalarCipher_ct v L le short dw) (oneTag_relT v L (.inl rfl) dw))

end VG.Proof.AesGcm.X86_64.ContiguousSeal

end

/-! Equal leakage from different keys and plaintexts with the same public
pointers, lengths, and round count. -/
@[expose] public section
namespace VG.Proof.AesGcm.X86_64.ContiguousSeal
open VG VG.X86_64 VG.Impl.AesGcm.X86_64
open VG.Proof.Gcm.X86_64.Stitch (CtxMode)
open Split (SealRegions)
open Short (rel_next)
open Split.Compact (compactContract compactInput callable)

structure KernelIn (M : CtxMode) (Ctx W SP S D : Addr) (R n : Nat) (s : State) : Prop where
  reg : SealRegions M Ctx W SP D S R n n s
  count : s.gpr .rax=BitVec.ofNat 64 (n/16)
  read : InRegions (s.rd++s.wr) (SP+8#64) 8
  src : s.mem.readW (SP+8#64) 64=S
  dst : s.mem.readW (W+200#64) 64=D
  len : s.mem.readW (W+208#64) 64=BitVec.ofNat 64 n

def KernelCT (M : CtxMode) (kernel : Prog isa) : Prop :=
  ∀ {Ctx W SP S D : Addr} {R n : Nat}, RelCT isa
    (fun a b => KernelIn M Ctx W SP S D R n a ∧ KernelIn M Ctx W SP S D R n b) kernel (fun _ _ => True)

private structure CallArgs (Ctx W SP S D : Addr) (R n : Nat) (s t : State) : Prop where
  k : t.gpr .rdi=Ctx
  nr : t.gpr .rsi=BitVec.ofNat 64 R
  cb : t.gpr .rdx=W+16#64+48#64
  y : t.gpr .rcx=W+16#64+16#64
  src : t.gpr .r8=S
  count : t.gpr .r9=BitVec.ofNat 64 (n/16)
  dst : t.gpr .r10=D
  work : t.gpr .rax=W+448#64
  sp : t.gpr .rsp=SP
  mem : t.mem=s.mem
  rd : t.rd=s.rd
  wr : t.wr=s.wr

theorem fused_ct {M : CtxMode} (T : BlocksTo.SealFn M) : KernelCT M (Contiguous.fused T.fn) := by
  intro Ctx W SP S D R n
  apply Split.rel_each
  intro a b ⟨ha,hb⟩
  have pre {s : State} (h : KernelIn M Ctx W SP S D R n s) :
      WP isa (.block Contiguous.fusedArgs) s (CallArgs Ctx W SP S D R n s) :=
    (fusedArgs_ok h.reg.env h.reg.rounds h.read h.src h.dst).mono fun _ ⟨k,r,c,y,i,q,d,w,g,m,rd,wr⟩ =>
      ⟨k,r,c,y,i,q.trans h.count,d,w,(g _ (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)).trans h.reg.env.rsp,m,rd,wr⟩
  unfold Contiguous.fused Contiguous.call
  refine RelCT.seq (rel_next (F₁:=fun s => s=a) (F₂:=fun s => s=b)
    (G₁:=CallArgs Ctx W SP S D R n a) (G₂:=CallArgs Ctx W SP S D R n b)
    (rel_taint [.r13,.r14,.r15,.rsp] (fun x y h => by
      obtain ⟨rfl,rfl⟩ := h; exact env_agree ha.reg.env hb.reg.env) ⟨_,by taint_decide⟩)
    (fun _ eq => by subst eq; exact pre ha) (fun _ eq => by subst eq; exact pre hb)) ?_
  refine RelCT.frame (fun _ _ hp => hp.1.sp.trans hp.2.sp.symm)
    (RelCT.callEx (k:=compactContract M) (callable T) T.ct fun _ _ hp => ?_)
  obtain ⟨x,y,⟨hx,hy⟩,rfl,rfl⟩ := hp
  have leaf {s t : State} (h : KernelIn M Ctx W SP S D R n s) (args : CallArgs Ctx W SP S D R n s t) :=
    compactInput h.reg (Nat.mul_div_le n 16) args.sp args.rd args.wr args.mem args.k args.nr args.cb args.y args.src
      args.count args.dst args.work
  obtain ⟨p₁,r₁,w₁,g₁,sp₁,sc₁⟩ := leaf ha hx
  obtain ⟨p₂,r₂,w₂,g₂,sp₂,sc₂⟩ := leaf hb hy
  refine ⟨_,_,_,_,p₁,p₂,?_,r₁,w₁,r₂,w₂,by simp [pushed_rsp,hx.sp,hy.sp]⟩
  constructor
  all_goals first
    | exact sp₂.trans sp₁.symm
    | exact sc₂.trans sc₁.symm
    | (try simp only [BlocksTo.K,BlocksTo.C,BlocksTo.Y,BlocksTo.Src,BlocksTo.Dst,↓reduceIte])
      rw [g₂ _ (by decide),g₁ _ (by decide)]
      first | exact hy.k.trans hx.k.symm | exact hy.nr.trans hx.nr.symm | exact hy.cb.trans hx.cb.symm
            | exact hy.y.trans hx.y.symm | exact hy.src.trans hx.src.symm | exact hy.count.trans hx.count.symm
            | exact hy.dst.trans hx.dst.symm

private structure HashReady (Ctx W SP D : Addr) (n : Nat) (s : State) : Prop where
  lay : Lay Ctx (W+16#64) W SP
  env : Env Ctx (W+16#64) W SP s
  data : DataW Ctx (W+16#64) W SP s D n
  dst : s.mem.readW (W+200#64) 64=D
  len : s.mem.readW (W+208#64) 64=BitVec.ofNat 64 n

theorem separate_ct {M : CtxMode} (ctr : Proof.Aes.X86_64.Ctr32ToImpl) (gh : GhashImpl) :
    KernelCT M (Contiguous.separate ⟨ctr.callee.name,ctr.callee.code⟩ gh.fn) := by
  intro Ctx W SP S D R n
  let q := n/16
  let C : State → Prop := fun t => HashReady Ctx W SP D n t ∧ CtrToCall t Ctx (cbA W) S D (W+448#64) R q
  have prep {s : State} (h : KernelIn M Ctx W SP S D R n s) : WP isa (.block Contiguous.ctrArgs) s C := by
    refine (ctrArgs_ok h.reg (Nat.mul_div_le n 16) h.count h.read h.src h.dst).mono fun t ⟨saved,rd,wr,mem,call⟩ => ?_
    exact ⟨⟨h.reg.lay,h.reg.env.of_saved saved rd wr,h.reg.data.of_eq rd wr,mem ▸ h.dst,mem ▸ h.len⟩,call⟩
  have finishCtr {s : State} (h : C s) : WP isa (.call ctr.callee.name ctr.callee.code) s (HashReady Ctx W SP D n) := by
    refine (ctrTo_call ctr h.2).mono fun t o => ?_
    have ft := o.frame
    rw [h.1.env.rsp] at ft
    have atW (i : Nat) (lo : 176≤i) (hi : i+8≤240) : t.mem.readW (W+BitVec.ofNat 64 i) 64=s.mem.readW (W+BitVec.ofNat 64 i) 64 := by
      refine ft.readW (r:=⟨W+BitVec.ofNat 64 i,8⟩) (Region.contains_self _ _) (fun b hb => ?_) (by decide)
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
      rcases hb with rfl|rfl|rfl|rfl
      · rw [cbA,add_ofNat_assoc]; exact Offset.disjoint W (e:=64) (.inr (by omega_using [lo])) (by omega_using [hi]) (by decide)
      · exact ((h.1.data.ok.w.sub_left (Region.sub_prefix (Nat.mul_div_le n 16))).sub_right (Lay.wSub (by omega_using [hi]))).symm
      · exact Offset.disjoint W (.inl (by omega_using [hi])) (by omega_using [hi]) (by decide)
      · exact (h.1.lay.stk_w (by omega_using [hi])).symm
    exact ⟨h.1.lay,h.1.env.of_saved o.saved o.rd o.wr,h.1.data.of_eq o.rd o.wr,(atW 200 (by decide) (by decide)).trans h.1.dst,
      (atW 208 (by decide) (by decide)).trans h.1.len⟩
  unfold Contiguous.separate Contiguous.call
  refine RelCT.seq (rel_next (rel_taint [.r13,.r14,.r15,.rsp] (fun _ _ h => env_agree h.1.reg.env h.2.reg.env)
    ⟨_,by taint_decide⟩) (fun _ => prep) (fun _ => prep)) ?_
  refine RelCT.seq (rel_next (ctrTo_rel ctr (fun _ _ h => ⟨_,_,_,_,_,_,_,h.1.2,h.2.2,h.1.1.env.rsp.trans h.2.1.env.rsp.symm⟩))
    (fun _ => finishCtr) (fun _ => finishCtr)) ?_
  apply Split.rel_each
  intro u z ⟨hu,hz⟩
  let H : State → Prop := fun t => GhCall t (Ctx+240#64) (yA W) D (W+448#64) q ∧ t.gpr .rsp=SP
  have prepH {s : State} (h : HashReady Ctx W SP D n s) : WP isa (.block Contiguous.hashArgs) s H := by
    refine (hashArgs_ok h.lay h.env h.data h.dst h.len).mono fun t ⟨saved,_,_,_,call⟩ => ⟨call,(saved _ (by decide)).trans h.env.rsp⟩
  refine RelCT.seq (rel_next (F₁:=fun s => s=u) (F₂:=fun s => s=z) (G₁:=H) (G₂:=H)
    (rel_taint [.r13,.r14,.r15,.rsp] (fun _ _ ⟨hu',hz'⟩ => by subst hu'; subst hz'; exact env_agree hu.env hz.env)
      ⟨_,by taint_decide⟩) (fun _ h => by subst h; exact prepH hu) (fun _ h => by subst h; exact prepH hz))
    (gh_rel gh (fun _ _ h => ⟨_,_,_,_,_,h.1.1,h.2.1,h.1.2.trans h.2.2.symm⟩))

def KernelKeeps (M : CtxMode) (kernel : Prog isa) : Prop :=
  ∀ {Ctx W SP S D : Addr} {R n : Nat} {s : State}, KernelIn M Ctx W SP S D R n s →
    WP isa kernel s fun t => Env Ctx (W+16#64) W SP t

theorem fused_keeps {M : CtxMode} (T : BlocksTo.SealFn M) : KernelKeeps M (Contiguous.fused T.fn) := by
  intro Ctx W SP S D R n s h
  exact (fused_ok T h.reg (Nat.mul_div_le n 16) h.count h.read h.src h.dst).mono
    fun _ ⟨saved,rd,wr,_⟩ => h.reg.env.of_saved saved rd wr

theorem separate_keeps {M : CtxMode} (ctr : Proof.Aes.X86_64.Ctr32ToImpl) (gh : GhashImpl) :
    KernelKeeps M (Contiguous.separate ⟨ctr.callee.name,ctr.callee.code⟩ gh.fn) := by
  intro Ctx W SP S D R n s h
  exact (separate_ok ctr gh h.reg h.count h.read h.src h.dst h.len).mono
    fun _ ⟨saved,rd,wr,_⟩ => h.reg.env.of_saved saved rd wr

theorem bulk_ct {M : CtxMode} {k : Prog isa} (ct : KernelCT M k) (kw : KernelKeeps M k)
    {Ctx W SP S D : Addr} {R n : Nat} :
    RelCT isa (fun a b => BulkIn M Ctx W SP S D R n a ∧ BulkIn M Ctx W SP S D R n b) (Contiguous.bulk k)
      (fun _ _ => True) := by
  let F (s : State) := s.zf=some (decide (n/16=0)) ∧ KernelIn M Ctx W SP S D R n s
  have pre {s : State} (b : BulkIn M Ctx W SP S D R n s) :
      WP isa (.block [.mov .rax (.mem (at_ .r15 lenO)), .store (at_ .r15 tlenO) .rax,
        .shift .shr .rax 4,.alu .test .rax (.reg .rax)]) s F := by
    have h := b.reg
    obtain ⟨e176,e200,e208,_,_,_,_,_,f⟩ := w192_eqs h.lay b.ob (BitVec.ofNat 64 n)
    refine (ob1_ok h.data.ok.lt h.env b.ob.len).mono fun u ⟨q,z,g,m,rd,wr⟩ => ?_
    have reg : SealRegions M Ctx W SP D S R n n u :=
      { h with
        env := h.env.keep (fun r hr => g _ (by simp only [List.mem_cons,List.not_mem_nil,or_false] at hr; rcases hr with rfl|rfl|rfl|rfl <;> decide)) rd wr
        rounds := ⟨by rw [m,e176]; exact h.rounds.1,h.rounds.2⟩
        data := h.data.of_eq rd wr
        srcCov := by rw [rd,wr]; exact h.srcCov
        ext := h.ext.keep rd wr (m ▸ f) (fun r hr => by
          obtain rfl := List.mem_singleton.mp hr; exact h.ext.cw.sub_right (Lay.wSub (by decide))) }
    exact ⟨z,reg,q,by rw [rd,wr]; exact b.read,by
      rw [m,f.readW (r:=⟨SP+8#64,8⟩) (Region.contains_self _ _) (fun r hr => by
        obtain rfl := List.mem_singleton.mp hr; exact b.apart.sub_right (Lay.wSub (by decide))) (by decide),b.src],
      by rw [m,e200,b.ob.dat],by rw [m,e208,b.ob.len]⟩
  unfold Contiguous.bulk
  refine RelCT.seq (rel_next (rel_taint [.r15] (fun _ _ h r hr => by
    obtain rfl := List.mem_singleton.mp hr; exact h.1.reg.env.r15.trans h.2.reg.env.r15.symm)
    ⟨_,by taint_decide⟩) (fun _ => pre) (fun _ => pre)) ?_
  refine rel_ite_e (fun _ _ h => h.1.1.trans h.2.1.symm)
    (rel_taint [] (fun _ _ _ _ hr => by cases hr) ⟨_,by taint_decide⟩) ?_
  apply RelCT.mono (P:=fun x y => KernelIn M Ctx W SP S D R n x ∧ KernelIn M Ctx W SP S D R n y) _ (fun _ _ h => ⟨h.1.1.2,h.1.2.2⟩) (fun _ _ h => h)
  refine RelCT.seq (rel_next ct (fun _ => kw) (fun _ => kw)) ?_
  exact rel_taint [.r15] (fun _ _ h r hr => by
    obtain rfl := List.mem_singleton.mp hr; exact h.1.r15.trans h.2.r15.symm) ⟨_,by taint_decide⟩

end VG.Proof.AesGcm.X86_64.ContiguousSeal

end

/-! Compose the common payload and finalization leakage theorems. -/
@[expose] public section
namespace VG.Proof.AesGcm.X86_64.ContiguousSeal
open VG VG.X86_64 VG.Impl.AesGcm.X86_64
open VG.Proof.Gcm.X86_64.Stitch (CtxMode)
open VG.Spec.Gcm (ctxH)
open VG.Spec.Aes (bytesAt)
open Short (SpanLayout ShortFacts rel_next)

structure AfterBulk (M : CtxMode) (Ctx W SP S D : Addr) (R n al : Nat) (u : State) : Prop where
  scalar : ScalarI Ctx W SP S (D+BitVec.ofNat 64 (16*(n/16))) R al n (n%16) u
  origin : ∃ s, AfterAad M Ctx W SP S D R n al s ∧ ObPost Ctx W SP D n s u
  slotWork : (⟨SP+8#64,8⟩ : Region).Disjoint ⟨W,2560⟩
  ext : CtxExt M Ctx (W+16#64) W SP (D+BitVec.ofNat 64 (16*(n/16))) (n%16) u

theorem AfterBulk.vec {Ctx W SP S D : Addr} {R n al : Nat} {M : CtxMode} {u : State} (h : AfterBulk M Ctx W SP S D R n al u) :
    TailI Ctx W SP S (D+BitVec.ofNat 64 (16*(n/16))) R n (n%16) u :=
  ⟨⟨h.scalar.tag.env,h.scalar.tag.rounds.1,h.scalar.tag.dat,h.scalar.tag.len⟩,h.scalar.slot,h.scalar.src,h.scalar.tag.tlen,h.slotWork⟩

theorem afterBulk_ok {M : CtxMode} {Ctx W SP S D : Addr} {R n al : Nat} {s u : State}
    (h : AfterAad M Ctx W SP S D R n al s) (p : ObPost Ctx W SP D n s u) :
    AfterBulk M Ctx W SP S D R n al u := by
  have re : n-16*(n/16)=n%16 := by omega_arith
  have off : n-n%16=16*(n/16) := by omega_arith
  have d := (h.reg.data.of_eq p.rd p.wr).drop (k:=16*(n/16)) (by omega_arith)
  have q := ((inputData h.reg).of_eq p.rd p.wr).drop (k:=16*(n/16)) (by omega_arith)
  have x := h.reg.ext.obPost p
  rw [re] at d q x
  have keep (i : Nat) (lo : 128≤i) (hi : i+8≤192) : u.mem.readW (W+BitVec.ofNat 64 i) 64=s.mem.readW (W+BitVec.ofNat 64 i) 64 :=
    (obFrame_B p.frame).readW (Region.contains_self _ _) (kept_oneFrameB h.reg.lay h.reg.data.ok.w h.ob.t_w (.inl ⟨lo,hi⟩)) (by decide)
  have tag : OneT Ctx W SP R al (D+BitVec.ofNat 64 (16*(n/16))) (n%16) n u :=
    ⟨p.env,⟨(keep 176 (by decide) (by decide)).trans h.reg.rounds.1,h.reg.rounds.2⟩,(keep 184 (by decide) (by decide)).trans h.alen,p.dat,p.len,d.ok,p.tlen⟩
  have src : u.mem.readW (SP+8#64) 64=S := by
    exact (bulkSlot p h.apart h.slotDst (by decide)).trans h.src
  refine ⟨⟨tag,by rw [p.rd,p.wr]; exact h.read,src,by rw [off]; exact q,d,?_⟩,⟨s,h,p⟩,h.apart,x⟩
  rw [off]
  rcases h.reg.sD with same|apart
  · exact .inl (by rw [same])
  · exact .inr ((apart.sub_left (Offset.sub_base _ (by omega_arith))).sub_right (Offset.sub_base _ (by omega_arith)))

def FinishCT (M : CtxMode) (f : Prog isa) : Prop :=
  ∀ {Ctx W SP S D : Addr} {R n al : Nat}, Lay Ctx (W+16#64) W SP → (R=10 ∨ R=12 ∨ R=14) →
    (⟨D,n⟩ : Region).Disjoint ⟨W,2560⟩ →
    RelCT isa (fun a b => AfterBulk M Ctx W SP S D R n al a ∧ AfterBulk M Ctx W SP S D R n al b) f (fun _ _ => True)

theorem finishPlain_ct (facts : ShortFacts) (v : GcmImpl) (vec wide : Bool) {M : CtxMode} :
    FinishCT M (if vec then Contiguous.finishVec false wide else Contiguous.finishScalar v.callees) := by
  intro Ctx W SP S D R n al L hR dw
  cases vec
  · exact (finishScalar_ct v L (Nat.mod_le _ _) (Nat.mod_lt _ (by decide)) (dw.sub_left
      (Offset.sub_base _ (show 16*(n/16)+n%16≤n by omega_arith)))).mono
      (fun _ _ h => ⟨h.1.scalar,h.2.scalar⟩) fun _ _ h => h
  · apply finishVec_ct false wide (Nat.mod_le _ _) hR (by omega_arith) (fun _ h => h.vec)
    intro u h
    have e := h.scalar.tag.env
    exact (facts.finPow u (by rw [e.r13,BitVec.ofInt_natCast]; exact e.perm.ctxR (by decide))).mono fun t ⟨_,_,_,_,o⟩ =>
      ⟨e.keep (fun r hr => o.gpr _ (by simp only [List.mem_cons,List.not_mem_nil,or_false] at hr;
                                        rcases hr with rfl|rfl|rfl|rfl <;> decide)) o.rd o.wr,o.mem,o.rd,o.wr⟩

theorem finishPrepared_ct (wide : Bool) {np : Nat} {hn : 8≤np ∧ np≤24} :
    FinishCT (CtxMode.preparedN np hn) (Contiguous.finishVec true wide) := by
  intro Ctx W SP S D R n al L hR dw
  apply finishVec_ct true wide (Nat.mod_le _ _) hR (by omega_arith) (fun _ h => h.vec)
  intro u h
  have e := h.scalar.tag.env
  exact (Fast.finPowP_run u e.r13 (in_off h.ext.cov (show 272+16≤1024 by decide) (show 1024<2^64 by decide))
    (in_off h.ext.cov (show 256+16≤1024 by decide) (show 1024<2^64 by decide))).mono fun t ⟨_,_,_,_,o⟩ =>
    ⟨e.keep (fun r hr => o.gpr _ (by simp only [List.mem_cons,List.not_mem_nil,or_false] at hr;
                                      rcases hr with rfl|rfl|rfl|rfl <;> decide)) o.rd o.wr,o.mem,o.rd,o.wr⟩

theorem run_ct {M : CtxMode} {k fin : Prog isa} {hash : Bool} (hb : BulkOk M (Contiguous.bulk k) hash)
    (hc : KernelCT M k) (hw : KernelKeeps M k) (hf : FinishCT M fin)
    {Ctx W SP S D : Addr} {R n al : Nat} (L : Lay Ctx (W+16#64) W SP) (hR : R=10 ∨ R=12 ∨ R=14)
    (dw : (⟨D,n⟩ : Region).Disjoint ⟨W,2560⟩) :
    RelCT isa (fun a b => AfterAad M Ctx W SP S D R n al a ∧ AfterAad M Ctx W SP S D R n al b)
      (.seq (Contiguous.bulk k) fin) (fun _ _ => True) := by
  have wp (s) (h : AfterAad M Ctx W SP S D R n al s) :=
    (hb h.reg h.ob h.src h.read h.apart).mono fun _ ⟨p,_⟩ => afterBulk_ok h p
  exact RelCT.seq (rel_next ((bulk_ct hc hw).mono (fun _ _ h => ⟨h.1.toBulkIn,h.2.toBulkIn⟩) (fun _ _ h => h)) wp wp)
    (hf L hR dw)

structure RecordInput (M : CtxMode) (o : State) (Ctx W SP Np A S D : Addr) (nl al n R : Nat) : Prop where
  ctx : OneCtx o 5 Ctx W SP Np A D nl al n
  ext : CtxExt M Ctx (W+16#64) W SP D n o
  geom : SpanLayout o S S D W SP n n
  nowrap : S.toNat+n≤2^64
  src : o.mem.readW (SP+8#64) 64=S
  dst : o.mem.readW (SP+16#64) 64=D
  nonce : o.gpr .rdx=Np
  nlEq : (o.gpr .rcx).toNat=nl
  alEq : (o.gpr .r9).toNat=al
  rounds : (o.gpr .rsi).toNat=R

def RecordCT (M : CtxMode) (record : Prog isa) : Prop :=
  ∀ {o p : State} {Ctx W SP Np A S D : Addr} {nl al n R : Nat},
    RecordInput M o Ctx W SP Np A S D nl al n R → RecordInput M p Ctx W SP Np A S D nl al n R →
    RelCT isa (fun a b => OneEntry o Ctx W SP A D n a ∧ OneEntry p Ctx W SP A D n b) record (fun _ _ => True)

theorem RecordInput.afterAad {M : CtxMode} {o u z : State} {Ctx W SP Np A S D : Addr} {nl al n R : Nat}
    (h : RecordInput M o Ctx W SP Np A S D nl al n R)
    (m : OneMid o Ctx W SP D n (ctxH o.mem Ctx) (bytesAt o.mem Np nl) (bytesAt o.mem A al) u.mem z) :
    AfterAad M Ctx W SP S D R n al z :=
  h.rounds ▸ afterAad_ok h.ctx h.ext h.geom h.nowrap h.alEq h.src h.dst m

theorem RecordInput.slot {M : CtxMode} {o u : State} {Ctx W SP Np A S D : Addr} {nl al n R : Nat}
    (h : RecordInput M o Ctx W SP Np A S D nl al n R) (e : OneEntry o Ctx W SP A D n u) :
    u.mem.readW (SP+8#64) 64=S := by
  rw [e.frame.readW (w:=64) (r:=⟨SP+8#64,8⟩) (Region.contains_self _ _) (fun b hb => by
    obtain rfl := List.mem_singleton.mp hb
    exact (h.ctx.dA.sub_left (Region.sub_prefix (show 8≤8*5 by decide))).sub_right (Lay.wSub (by decide))) (by decide),h.src]

theorem ordinaryAad_ct (v : GcmImpl) {M : CtxMode} {o p : State} {Ctx W SP Np A S D : Addr} {nl al n R : Nat}
    (a : RecordInput M o Ctx W SP Np A S D nl al n R) (b : RecordInput M p Ctx W SP Np A S D nl al n R) :
    RelCT isa (fun s t => OneEntry o Ctx W SP A D n s ∧ OneEntry p Ctx W SP A D n t) (oneAad v.callees)
      (fun x y => AfterAad M Ctx W SP S D R n al x ∧ AfterAad M Ctx W SP S D R n al y) := by
  have w {p : State} (h : RecordInput M p Ctx W SP Np A S D nl al n R) (s) (e : OneEntry p Ctx W SP A D n s) :=
    (oneMid_ok v h.ctx e h.nonce h.nlEq h.alEq).mono fun _ m => h.afterAad m
  exact rel_next ((oneAad_rel v a.ctx.lay a.ctx.dE (T:=none) (R:=R) (Np:=Np) (nl:=nl)).mono
    (P':=fun s t => OneEntry o Ctx W SP A D n s ∧ OneEntry p Ctx W SP A D n t)
    (fun _ _ h => ⟨h.1.aadPre a.ctx a.ext a.nonce a.nlEq a.alEq a.rounds,h.2.aadPre b.ctx b.ext b.nonce b.nlEq b.alEq b.rounds⟩)
    (fun _ _ _ => trivial)) (w a) (w b)

theorem plain_ct (facts : ShortFacts) (v : GcmImpl) (vec wide : Bool) {M : CtxMode} {k : Prog isa}
    (hb : BulkOk M (Contiguous.bulk k)) (hc : KernelCT M k) (hw : KernelKeeps M k) :
    RecordCT M (Contiguous.body v.callees vec wide false k) := by
  intro o p Ctx W SP Np A S D nl al n R a b
  exact RelCT.seq (ordinaryAad_ct v a b) (run_ct hb hc hw (finishPlain_ct facts v vec wide) a.ctx.lay (a.rounds ▸ a.ctx.rounds) a.ctx.dE)

theorem preparedAad_ct (facts : ShortFacts) (v : GcmImpl) (wide : Bool) {np : Nat} {hn : 8≤np ∧ np≤24}
    {o p : State} {Ctx W SP Np A S D : Addr} {nl al n R : Nat}
    (a : RecordInput (CtxMode.preparedN np hn) o Ctx W SP Np A S D nl al n R)
    (b : RecordInput (CtxMode.preparedN np hn) p Ctx W SP Np A S D nl al n R) :
    RelCT isa (fun s t => OneEntry o Ctx W SP A D n s ∧ OneEntry p Ctx W SP A D n t) (Contiguous.aad v.callees true wide true)
      (fun x y => AfterAad (CtxMode.preparedN np hn) Ctx W SP S D R n al x ∧ AfterAad (CtxMode.preparedN np hn) Ctx W SP S D R n al y) := by
  have w {p : State} (h : RecordInput (CtxMode.preparedN np hn) p Ctx W SP Np A S D nl al n R) (s) (e : OneEntry p Ctx W SP A D n s) :=
    (Fast.condE_ok (any:=!wide) h.ctx e h.nlEq h.alEq).mono fun _ ⟨z,f,_⟩ => And.intro z f
  have pre := rel_next (Fast.cond_rel (F₁:=OneEntry o Ctx W SP A D n) (F₂:=OneEntry p Ctx W SP A D n)
      (fun _ e => Short.condS_of e a.nlEq a.alEq) (fun _ e => Short.condS_of e b.nlEq b.alEq)
      (by rw [← a.nlEq]; exact BitVec.isLt _) (by rw [← a.alEq]; exact BitVec.isLt _) a.ctx.data.ok.lt) (w a) (w b)
  refine RelCT.seq pre (rel_ite_e (fun _ _ h => by rw [h.1.1,h.2.1]) ((ordinaryAad_ct v a b).mono
    (fun _ _ h => ⟨h.1.1.2,h.1.2.2⟩) (fun _ _ h => h)) ?_)
  by_cases fast : Fast.IsFast nl al n (!wide)
  · obtain ⟨h12,h17,_⟩ := fast
    subst h12
    have wf {p : State} (h : RecordInput (CtxMode.preparedN np hn) p Ctx W SP Np A S D 12 al n R) (s) (e : OneEntry p Ctx W SP A D n s) :=
      (Fast.aad_mid facts h.ctx h.ext e h.nonce h.nlEq h.alEq (by omega)).mono fun _ m => h.afterAad m
    apply RelCT.mono (rel_next ((Fast.aad_rel a.ctx.lay a.ctx.dE (M:=CtxMode.preparedN np hn) (R:=R) (Np:=Np) (A:=A) (al:=al) (by omega)).mono
      (P':=fun x y => OneEntry o Ctx W SP A D n x ∧ OneEntry p Ctx W SP A D n y)
      (fun _ _ h => ⟨h.1.aadPre a.ctx a.ext a.nonce a.nlEq a.alEq a.rounds,h.2.aadPre b.ctx b.ext b.nonce b.nlEq b.alEq b.rounds⟩)
      (fun _ _ _ => trivial)) (wf a) (wf b)) (fun _ _ h => ⟨h.1.1.2,h.1.2.2⟩) (fun _ _ h => h)
  · exact RelCT.of_false fun _ _ h => by have := h.1.1.1.symm.trans h.2; simp [fast] at this

theorem prepared_ct (facts : ShortFacts) (v : GcmImpl) (wide : Bool) {np : Nat} {hn : 8≤np ∧ np≤24}
    (pow : wide → Short.PowOk (CtxMode.preparedN np hn) VG.Impl.AesGcm.X86_64.Short.powersP VG.Impl.AesGcm.X86_64.Short.ghashP)
    (pc : wide → Short.PowCT VG.Impl.AesGcm.X86_64.Short.powersP VG.Impl.AesGcm.X86_64.Short.ghashP)
    {k : Prog isa} (hb : BulkOk (CtxMode.preparedN np hn) (Contiguous.bulk k)) (hc : KernelCT (CtxMode.preparedN np hn) k)
    (hw : KernelKeeps (CtxMode.preparedN np hn) k) : RecordCT (CtxMode.preparedN np hn) (Contiguous.body v.callees true wide true k) := by
  intro o p Ctx W SP Np A S D nl al n R a b
  have long := RelCT.seq (preparedAad_ct facts v wide a b) (run_ct hb hc hw (finishPrepared_ct wide) a.ctx.lay (a.rounds ▸ a.ctx.rounds) a.ctx.dE)
  cases wide
  · exact long
  · have w {p : State} (h : RecordInput (CtxMode.preparedN np hn) p Ctx W SP Np A S D nl al n R) (s) (e : OneEntry p Ctx W SP A D n s) :=
      (Short.condE_ok h.ctx e h.nlEq h.alEq true).mono fun _ ⟨z,f,_⟩ => And.intro z f
    have pre := rel_next (Short.cond_rel (F₁:=OneEntry o Ctx W SP A D n) (F₂:=OneEntry p Ctx W SP A D n)
      (fun _ e => Short.condS_of e a.nlEq a.alEq) (fun _ e => Short.condS_of e b.nlEq b.alEq)
      (by rw [← a.nlEq]; exact BitVec.isLt _) (by rw [← a.alEq]; exact BitVec.isLt _) a.ctx.data.ok.lt true) (w a) (w b)
    refine RelCT.seq pre (rel_ite_e (fun _ _ h => by rw [h.1.1,h.2.1]) (long.mono
      (fun _ _ h => ⟨h.1.1.2,h.1.2.2⟩) (fun _ _ h => h)) ?_)
    by_cases hs : Short.IsShortAt true nl al n
    · exact (bounded_relational facts (pc rfl) a.ctx b.ctx a.ext b.ext (pow rfl) a.geom b.geom (by decide)
        a.nonce a.nlEq a.alEq a.rounds b.nonce b.nlEq b.alEq b.rounds hs.full).mono (fun _ _ h =>
        ⟨⟨h.1.1.2,a.slot h.1.1.2⟩,h.1.2.2,b.slot h.1.2.2⟩) fun _ _ h => h
    · exact RelCT.of_false fun _ _ h => by have := h.1.1.1.symm.trans h.2; simp [hs] at this

end VG.Proof.AesGcm.X86_64.ContiguousSeal
