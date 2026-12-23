module

public import VerifiedGarbage.Impl.AesGcm.X86_64.BoundedSeal
public import VerifiedGarbage.Impl.AesGcm.X86_64.Contiguous
public import VerifiedGarbage.Proof.AesGcm.X86_64.DirectGather.Call
public import VerifiedGarbage.Proof.AesGcm.X86_64.OneBlocks.CT
public import VerifiedGarbage.Proof.AesGcm.X86_64.Short.BoundedSpans
public import VerifiedGarbage.Proof.AesGcm.X86_64.Short.CT
public import VerifiedGarbage.Proof.AesGcm.X86_64.Short.Finish
import VerifiedGarbage.Proof.AesGcm.X86_64.Absorb
import VerifiedGarbage.Proof.AesGcm.X86_64.Arith
import VerifiedGarbage.Proof.AesGcm.X86_64.CTBase
import VerifiedGarbage.Proof.AesGcm.X86_64.Callee
import VerifiedGarbage.Proof.AesGcm.X86_64.Crypt
import VerifiedGarbage.Proof.AesGcm.X86_64.CryptOk
import VerifiedGarbage.Proof.AesGcm.X86_64.DirectGather.Whole
import VerifiedGarbage.Proof.AesGcm.X86_64.Env
import VerifiedGarbage.Proof.AesGcm.X86_64.Fast.CT
import VerifiedGarbage.Proof.AesGcm.X86_64.Fast.TailCT
import VerifiedGarbage.Proof.AesGcm.X86_64.FinTagCT
import VerifiedGarbage.Proof.AesGcm.X86_64.Fn
import VerifiedGarbage.Proof.AesGcm.X86_64.Ghash1
import VerifiedGarbage.Proof.AesGcm.X86_64.OneBlocks.Facts
import VerifiedGarbage.Proof.AesGcm.X86_64.OneBlocks.Piece
import VerifiedGarbage.Proof.AesGcm.X86_64.Run
import VerifiedGarbage.Proof.AesGcm.X86_64.Seal
import VerifiedGarbage.Proof.AesGcm.X86_64.SealCT
import VerifiedGarbage.Proof.AesGcm.X86_64.Short.SealFin
import VerifiedGarbage.Proof.AesGcm.X86_64.Split.Body
import VerifiedGarbage.Proof.AesGcm.X86_64.Split.CT
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.X86_64.Exec
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
import VerifiedGarbage.Proof.Framework.X86_64.RelCT
import VerifiedGarbage.Proof.Gcm.Stream
import VerifiedGarbage.Proof.Gcm.StreamTo
meta import VerifiedGarbage.Impl.AesGcm.X86_64.Contiguous
meta import VerifiedGarbage.Proof.Framework.X86_64.RelCT
meta import VerifiedGarbage.Proof.Framework.X86_64.Taint

/-! The contiguous bulk caller supplies both cursors to the fused encryption
and authentication routine. -/
@[expose] public section
namespace VG.Proof.AesGcm.X86_64.ContiguousSeal
open VG VG.X86_64 VG.X86_64.RegUpd VG.Impl.AesGcm.X86_64
open VG.Proof.Gcm.X86_64.Stitch (CtxMode)
open VG.Spec.Gcm (blocksAt blockAt ctr32 ctxH ctxCiph ghashFrom inc32)
open Split (SealRegions callWr)

theorem fusedArgs_ok {Ctx St W SP : Addr} {R : Nat} {D S : Addr} {s : State} (he : Env Ctx St W SP s)
    (hR : RoundsAt s.mem W R) (read : InRegions (s.rd++s.wr) (SP+8#64) 8) (src : s.mem.readW (SP+8#64) 64 = S)
    (hdat : s.mem.readW (W + BitVec.ofNat 64 200) 64 = D) :
    WP isa (.block Contiguous.fusedArgs) s fun s₂ => s₂.gpr .rdi = Ctx ∧ s₂.gpr .rsi = BitVec.ofNat 64 R ∧
      s₂.gpr .rdx = St + BitVec.ofNat 64 48 ∧
      s₂.gpr .rcx = St + BitVec.ofNat 64 16 ∧ s₂.gpr .r8 = S ∧ s₂.gpr .r9 = s.gpr .rax ∧
      s₂.gpr .r10 = D ∧ s₂.gpr .rax = W + BitVec.ofNat 64 448 ∧
      (∀ r, r ≠ .rdi → r ≠ .rsi → r ≠ .rdx → r ≠ .rcx → r ≠ .r8 → r ≠ .r9 → r ≠ .r10 → r ≠ .rax → s₂.gpr r = s.gpr r) ∧
      s₂.mem = s.mem ∧ s₂.rd = s.rd ∧ s₂.wr = s.wr := by
  obtain q₁ := he.perm.wR (show 176 + 8 ≤ 2560 by decide)
  obtain q₂ := he.perm.wR (show 200 + 8 ≤ 2560 by decide)
  unfold Contiguous.fusedArgs
  apply WP.of_runBlock
  refine ⟨_, by xrun [Contiguous.src, he.rsp, he.r13, he.r14, he.r15, read, src, q₁, q₂, hR.1, hdat], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [gpr_setReg]
  · simp [gpr_setReg]
  · simp [gpr_setReg]
  · simp [gpr_setReg]
  · simp [gpr_setReg]
  · simp [gpr_setReg]
  · simp [gpr_setReg]
  · simp [gpr_setReg, bScrO]
  · intro r a b c d e f g i; simp [gpr_setReg, a, b, c, d, e, f, g, i]
  all_goals simp [mem_arithFlags, mem_setReg, rd_arithFlags, rd_setReg, wr_arithFlags, wr_setReg]

theorem fused_ok {M : CtxMode} (T : BlocksTo.SealFn M) {Ctx W SP D S : Addr} {R n q : Nat} {s : State}
    (h : SealRegions M Ctx W SP D S R n n s) (hq : 16*q ≤ n)
    (qreg : s.gpr .rax = BitVec.ofNat 64 q)
    (read : InRegions (s.rd++s.wr) (SP+8#64) 8) (src : s.mem.readW (SP+8#64) 64 = S)
    (dst : s.mem.readW (W+200#64) 64 = D) :
    WP isa (Contiguous.fused T.fn) s fun t =>
      (∀ r ∈ calleeSaved, t.gpr r = s.gpr r) ∧ t.rd = s.rd ∧ t.wr = s.wr ∧
      Frame (callWr W D q ++ [below SP 24]) s.mem t.mem ∧
      blocksAt t.mem D q = ctr32 (ctxCiph s.mem Ctx R) (blockAt s.mem (W + BitVec.ofNat 64 16 + BitVec.ofNat 64 48))
        (blocksAt s.mem S q) ∧
      blockAt t.mem (W + BitVec.ofNat 64 16 + BitVec.ofNat 64 48) =
        Nat.repeat inc32 q (blockAt s.mem (W + BitVec.ofNat 64 16 + BitVec.ofNat 64 48)) ∧
      blockAt t.mem (W + BitVec.ofNat 64 16 + BitVec.ofNat 64 16) =
        ghashFrom (ctxH s.mem Ctx) (blockAt s.mem (W + BitVec.ofNat 64 16 + BitVec.ofNat 64 16)) (blocksAt t.mem D q) := by
  unfold Contiguous.fused Contiguous.call
  apply WP.seq
  refine WP.mono (fusedArgs_ok h.env h.rounds read src dst) fun x ⟨k,r,c,y,i,qx,o,w,regs,mem,rd,wr⟩ => ?_
  have keep (z : Reg) (hz : z ∈ calleeSaved) : x.gpr z = s.gpr z := by
    simp only [calleeSaved,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> apply regs <;> decide
  refine WP.mono (Split.Compact.compactCall_ok h T hq (st:=x)
    ((keep _ (by decide)).trans h.env.rsp) rd wr mem k r c y i (qx.trans qreg) o w)
    fun t ⟨saved,dr,dw,fr,bl,ctr,hash⟩ => ?_
  exact ⟨fun z hz => (saved z hz).trans (keep z hz), dr.trans rd, dw.trans wr, mem ▸ fr, bl, ctr, hash⟩

theorem bulk_core (kernel : Prog isa) {M : CtxMode} {Ctx W SP : Addr} (L : Lay Ctx (W+16#64) W SP) {R : Nat} {D : Addr} {n : Nat} {s : State} (h : ObPre M Ctx W SP R D n s)
    {Out : State → State → Prop}
    (hframe : ∀ s₁, n/16 ≠ 0 → s₁.gpr .rax = BitVec.ofNat 64 (n/16) →
      s₁.mem = s.mem.writeW (W+192#64) (BitVec.ofNat 64 n) → s₁.rd = s.rd → s₁.wr = s.wr →
      Env Ctx (W+16#64) W SP s₁ → RoundsAt s₁.mem W R → s₁.mem.readW (W+200#64) 64 = D →
      WP isa kernel s₁ fun s₄ =>
        (∀ r ∈ calleeSaved, s₄.gpr r = s₁.gpr r) ∧ s₄.rd = s₁.rd ∧ s₄.wr = s₁.wr ∧
        Frame (obFrame (W+16#64) W SP D (n/16)) s₁.mem s₄.mem ∧ Out s₁ s₄)
    (h0 : n / 16 = 0 → ∀ s₁, s₁.mem = s.mem.writeW (W + BitVec.ofNat 64 192) (BitVec.ofNat 64 n) → Out s s₁)
    (hout : ∀ s₂ s₄ s₅, s₂.mem = s.mem.writeW (W + BitVec.ofNat 64 192) (BitVec.ofNat 64 n) → Out s₂ s₄ →
      Frame [⟨W + BitVec.ofNat 64 200, 16⟩] s₄.mem s₅.mem → Out s s₅) :
    WP isa (Contiguous.bulk kernel) s fun s' => ObPost Ctx W SP D n s s' ∧ Out s s' := by
  unfold Contiguous.bulk
  have hn : n < 2 ^ 64 := h.data.ok.lt
  have he := h.env
  obtain ⟨e176, e200, e208, -, -, -, -, -, f192⟩ := w192_eqs L h (BitVec.ofNat 64 n)
  refine WP.seq (WP.mono (ob1_ok hn he h.len) fun s₁ ⟨r₁, z₁, g₁, m₁, rd₁, wr₁⟩ => ?_)
  have he₁ : Env Ctx (W + BitVec.ofNat 64 16) W SP s₁ := he.keep (fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> exact g₁ _ (by decide)) rd₁ wr₁
  have t₁ : s₁.mem.readW (W + BitVec.ofNat 64 192) 64 = BitVec.ofNat 64 n := by rw [m₁, Mem.readW_writeW_self64]
  have hf₁ : Frame (⟨W + BitVec.ofNat 64 192, 24⟩ :: obFrame (W + BitVec.ofNat 64 16) W SP D (n / 16)) s.mem s₁.mem := by
    rw [m₁]; exact f192.mono fun r hr => by simp only [List.mem_singleton] at hr; subst hr; exact List.mem_cons_self ..
  refine WP.ite (decide (n / 16 = 0)) (by simp only [eval, z₁]) (fun hz => ?_) (fun hz => ?_)
  · simp only [decide_eq_true_eq] at hz
    refine WP.block_nil ⟨⟨he₁, rd₁, wr₁, hf₁, t₁, ?_, ?_⟩, h0 hz s₁ m₁⟩
    · rw [m₁, e200, h.dat, hz]; simp
    · rw [m₁, e208, h.len]; congr 1; omega_using [hz]
  · simp only [decide_eq_false_iff_not] at hz
    have hR₁ : RoundsAt s₁.mem W R := ⟨by rw [m₁, e176]; exact h.rounds.1, h.rounds.2⟩
    have hd₁ : s₁.mem.readW (W + BitVec.ofNat 64 200) 64 = D := by rw [m₁, e200, h.dat]
    refine WP.seq (WP.mono (hframe s₁ hz r₁ m₁ rd₁ wr₁ he₁ hR₁ hd₁) fun s₄ ⟨cs₄,rd₄,wr₄,fr₄,o₄⟩ => ?_)
    have he₄ := he₁.of_saved cs₄ rd₄ wr₄
    have kp : ∀ d, 176 ≤ d → d + 8 ≤ 240 →
        s₄.mem.readW (W + BitVec.ofNat 64 d) 64 = s₁.mem.readW (W + BitVec.ofNat 64 d) 64 := fun d h₁ h₂ => by
      rw [fr₄.readW (Region.contains_self _ _) (ob_slots L h.data.ok.w (by omega_using []) h.t_w h₁ h₂) (by decide)]
    have hd₄ : s₄.mem.readW (W + BitVec.ofNat 64 200) 64 = D := by rw [kp 200 (by decide) (by decide), hd₁]
    have hl₄ : s₄.mem.readW (W + BitVec.ofNat 64 208) 64 = BitVec.ofNat 64 n := by
      rw [kp 208 (by decide) (by decide), m₁, e208, h.len]
    refine WP.mono (ob3_ok hn he₄ hd₄ hl₄) fun s₅ ⟨g₅, d₅, l₅, f₅, rd₅, wr₅⟩ => ?_
    have he₅ : Env Ctx (W + BitVec.ofNat 64 16) W SP s₅ := he₄.keep (fun r hr => g₅ r (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl <;> decide) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl <;> decide)) rd₅ wr₅
    refine ⟨⟨he₅, rd₅.trans (rd₄.trans rd₁), wr₅.trans (wr₄.trans wr₁), ?_, ?_, d₅, l₅⟩,
      hout s₁ s₄ s₅ m₁ o₄ f₅⟩
    · refine hf₁.trans ?_
      refine (fr₄.mono fun r hr => List.mem_cons_of_mem _ hr).trans ?_
      exact f₅.sub fun r hr => ⟨_, List.mem_cons_self .., by
        simp only [List.mem_singleton] at hr; subst hr; exact Offset.sub _ (by decide) (by decide)⟩
    · rw [f₅.readW (Region.contains_self _ _) (fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr
        exact L.w_w (.inl (by decide)) (by decide) (by decide)) (by decide),
        kp 192 (by decide) (by decide), t₁]

/-- Both layouts read the plaintext from the original state at `S` and
authenticate the ciphertext written to `D`. -/
def BlocksResult (Ctx W : Addr) (R : Nat) (S D : Addr) (q : Nat) (s t : State) (hash : Bool := true) : Prop :=
  blocksAt t.mem D q = ctr32 (ctxCiph s.mem Ctx R) (blockAt s.mem (cbA W)) (blocksAt s.mem S q) ∧
  blockAt t.mem (cbA W) = Nat.repeat inc32 q (blockAt s.mem (cbA W)) ∧
  blockAt t.mem (yA W) = ghashFrom (ctxH s.mem Ctx) (blockAt s.mem (yA W)) (if hash then blocksAt t.mem D q else [])

theorem bulk_ok {M : CtxMode} (kernel : Prog isa) {hash : Bool} {Ctx W SP S D : Addr} {R n : Nat} {s : State}
    (op : ∀ {u : State}, SealRegions M Ctx W SP D S R n n u → u.gpr .rax = BitVec.ofNat 64 (n/16) →
      InRegions (u.rd++u.wr) (SP+8#64) 8 → u.mem.readW (SP+8#64) 64 = S →
      u.mem.readW (W+200#64) 64 = D → u.mem.readW (W+208#64) 64 = BitVec.ofNat 64 n →
      WP isa kernel u fun t => (∀ z ∈ calleeSaved, t.gpr z = u.gpr z) ∧ t.rd=u.rd ∧ t.wr=u.wr ∧
        Frame (obFrame (W+16#64) W SP D (n/16)) u.mem t.mem ∧ BlocksResult Ctx W R S D (n/16) u t hash)
    (h : SealRegions M Ctx W SP D S R n n s) (ob : ObPre M Ctx W SP R D n s)
    (src : s.mem.readW (SP+8#64) 64 = S) (slot : InRegions (s.rd++s.wr) (SP+8#64) 8)
    (apart : (⟨SP+8#64,8⟩ : Region).Disjoint ⟨W,2560⟩) :
    WP isa (Contiguous.bulk kernel) s fun t =>
      ObPost Ctx W SP D n s t ∧ BlocksResult Ctx W R S D (n/16) s t hash := by
  let v := BitVec.ofNat 64 n
  let w := W+BitVec.ofNat 64 192
  have ww : Region.Sub ⟨w,8⟩ ⟨W,2560⟩ := Lay.wSub (by decide)
  have writeFrame : Frame [⟨w,8⟩] s.mem (s.mem.writeW w v) :=
    (Frame.refl _ _).writeW (List.mem_singleton_self _) _ (Region.contains_self _ _)
  have one {r : Region} (sep : r.Disjoint ⟨W,2560⟩) : ∀ b ∈ [(⟨w,8⟩ : Region)], r.Disjoint b := by
    intro b hb; obtain rfl := List.mem_singleton.mp hb; exact sep.sub_right ww
  obtain ⟨-, -, eN, eK, eC, eY, -, eH, -⟩ := w192_eqs h.lay ob v
  have eS : blocksAt (s.mem.writeW w v) S (n / 16) = blocksAt s.mem S (n / 16) :=
    blocksAt_frame writeFrame (one (h.sW.sub_left (Region.sub_prefix (by omega_arith)))) (by have := h.sWrap; omega_arith)
  dsimp only [v,w] at eK eC eY eH eS eN
  refine bulk_core (Out := fun a b => BlocksResult Ctx W R S D (n/16) a b hash) _ h.lay ob (fun u _ q mem rd wr env rounds dst => ?_) (fun hz u m => ?_) (fun u t z m o fr => ?_)
  · have ext := h.ext.keep rd wr (by rw [mem]; exact writeFrame) (one h.ext.cw)
    have input : SealRegions M Ctx W SP D S R n n u :=
      { h with env := env, rounds := rounds, data := h.data.of_eq rd wr, srcCov := by rw [rd,wr]; exact h.srcCov, ext := ext }
    exact op input q (by rw [rd,wr]; exact slot)
      (by rw [mem,writeFrame.readW (Region.contains_self _ _) (one apart) (by decide)]; exact src) dst (by rw [mem,eN,ob.len])
  · rw [BlocksResult,hz,m,eC,eY]; cases hash <;> exact ⟨rfl,rfl,rfl⟩
  · obtain ⟨b,c,y⟩ := ob_after h.lay ob fr
    obtain ⟨ob,oc,oy⟩ := o
    simp only [ctxCiph,ctxH,m,eK,eC,eY,eH,eS] at ob oc oy
    exact ⟨b.trans ob,c.trans oc,by rw [y,b]; exact oy⟩

theorem fused_bulk_ok {M : CtxMode} (T : BlocksTo.SealFn M) {Ctx W SP S D : Addr} {R n : Nat} {s : State}
    (h : SealRegions M Ctx W SP D S R n n s) (ob : ObPre M Ctx W SP R D n s)
    (src : s.mem.readW (SP+8#64) 64 = S) (slot : InRegions (s.rd++s.wr) (SP+8#64) 8)
    (apart : (⟨SP+8#64,8⟩ : Region).Disjoint ⟨W,2560⟩) :
    WP isa (Contiguous.bulk (Contiguous.fused T.fn)) s fun t =>
      ObPost Ctx W SP D n s t ∧ BlocksResult Ctx W R S D (n/16) s t := by
  exact bulk_ok (hash:=true) _ (fun hu q read origin dest _ => fused_ok T hu (Nat.mul_div_le n 16) q read origin dest) h ob src slot apart

structure BulkIn (M : CtxMode) (Ctx W SP S D : Addr) (R n : Nat) (s : State) : Prop where
  reg : SealRegions M Ctx W SP D S R n n s
  ob : ObPre M Ctx W SP R D n s
  read : InRegions (s.rd++s.wr) (SP+8#64) 8
  src : s.mem.readW (SP+8#64) 64=S
  apart : (⟨SP+8#64,8⟩ : Region).Disjoint ⟨W,2560⟩

end VG.Proof.AesGcm.X86_64.ContiguousSeal

end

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

/-- `tailPtr_ok` into `r8`. -/
theorem tailPtr8_ok {Ctx W SP S : Addr} {n r : Nat} {s : State}
    (env : Env Ctx (W+16#64) W SP s) (slot : InRegions (s.rd++s.wr) (SP+8#64) 8)
    (src : s.mem.readW (SP+8#64) 64=S)
    (total : s.mem.readW (W+192#64) 64=BitVec.ofNat 64 n) (len : s.mem.readW (W+208#64) 64=BitVec.ofNat 64 r)
    (le : r≤n) :
    ∃ t, runBlock isa (Contiguous.regs .r8) s = some t ∧ t.gpr .r8=S+BitVec.ofNat 64 (n-r) ∧
      (∀ z, z≠.r8 → t.gpr z=s.gpr z) ∧ t.mem=s.mem ∧ t.rd=s.rd ∧ t.wr=s.wr := by
  have rt := env.perm.wR (show 192+8≤2560 by decide)
  have rr := env.perm.wR (show 208+8≤2560 by decide)
  have ptr : S+BitVec.ofNat 64 n-BitVec.ofNat 64 r = S+BitVec.ofNat 64 (n-r) := by
    rw [← Offset.ofNat_sub_ofNat le, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  unfold Contiguous.regs
  refine ⟨_,by xrun [Contiguous.src,env.rsp,env.r15,slot,src,total,len,rt,rr],?_,?_,?_,?_,?_⟩
  · simpa only [gpr_setReg_self] using ptr
  · intro z nz; simp [gpr_setReg,nz]
  all_goals rfl

/-- What `scalarArgs` leaves: the destination and length of the bytes left,
and their source at `W + 216`. -/
structure ScalarArgsOut (Ctx W SP S D : Addr) (n r : Nat) (u x : State) : Prop where
  dst : x.gpr .r12=D
  len : x.gpr .rbx=BitVec.ofNat 64 r
  env : Env Ctx (W+16#64) W SP x
  mem : x.mem=u.mem.writeW (W+BitVec.ofNat 64 216) (S+BitVec.ofNat 64 (n-r))
  rd : x.rd=u.rd
  wr : x.wr=u.wr

theorem scalarArgs_ok {Ctx W SP S D : Addr} {n r : Nat} {u : State}
    (env0 : Env Ctx (W+16#64) W SP u) (slot : InRegions (u.rd++u.wr) (SP+8#64) 8)
    (src : u.mem.readW (SP+8#64) 64=S) (total : u.mem.readW (W+192#64) 64=BitVec.ofNat 64 n)
    (len : u.mem.readW (W+208#64) 64=BitVec.ofNat 64 r) (dat : u.mem.readW (W+200#64) 64=D) (le : r≤n) :
    WP isa (.block Contiguous.scalarArgs) u (ScalarArgsOut Ctx W SP S D n r u) := by
  have r200 := env0.perm.wR (show 200+8≤2560 by decide)
  have r208 := env0.perm.wR (show 208+8≤2560 by decide)
  obtain ⟨t,run₁,bp,x12,regs,mem₁,rd₁,wr₁⟩ :
      ∃ t, runBlock isa [.mov .r12 (.mem (at_ .r15 dataO)), .mov .rbx (.mem (at_ .r15 lenO))] u = some t ∧
      t.gpr .rbx=BitVec.ofNat 64 r ∧ t.gpr .r12=D ∧
      (∀ z, z≠.r12 → z≠.rbx → t.gpr z=u.gpr z) ∧ t.mem=u.mem ∧ t.rd=u.rd ∧ t.wr=u.wr := by
    refine ⟨_,by xrun [env0.r15,r200,r208],?_,?_,?_,?_,?_,?_⟩
    · simpa only [gpr_setReg_self] using len
    · simpa [gpr_setReg] using dat
    · intro z a b; simp [gpr_setReg,a,b]
    all_goals rfl
  have env := env0.keep (fun z hz => by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl <;> exact regs _ (by decide) (by decide)) rd₁ wr₁
  obtain ⟨v,run₂,ptr,g,mem₂,rd₂,wr₂⟩ := tailPtr8_ok (S:=S) (n:=n) (r:=r) env (by rw [rd₁,wr₁]; exact slot) (by rw [mem₁]; exact src)
    (by rw [mem₁]; exact total) (by rw [mem₁]; exact len) le
  have env' := env.keep (fun z hz => by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl <;> exact g _ (by decide)) rd₂ wr₂
  have hw := env'.perm.wW (show 216+8≤2560 by decide)
  obtain ⟨x,run₃,mem₃,g₃,rd₃,wr₃⟩ : ∃ x, runBlock isa [.store (at_ .r15 auxO) .r8] v = some x ∧
      x.mem=v.mem.writeW (W+BitVec.ofNat 64 216) (S+BitVec.ofNat 64 (n-r)) ∧ x.gpr=v.gpr ∧ x.rd=v.rd ∧ x.wr=v.wr := by
    refine ⟨_,by unfold auxO; xrun [env'.r15,hw],?_,?_,?_,?_⟩
    · simp only [ptr]
    all_goals rfl
  refine WP.of_runBlock ⟨x,?_,?_,?_,?_,?_,rd₃.trans (rd₂.trans rd₁),wr₃.trans (wr₂.trans wr₁)⟩
  · unfold Contiguous.scalarArgs
    rw [runBlock_append,runBlock_append,run₁,Option.bind_some,run₂,Option.bind_some]; exact run₃
  · rw [g₃,g _ (by decide),x12]
  · rw [g₃,g _ (by decide),bp]
  · exact env'.keep (fun z _ => by rw [g₃]) rd₃ wr₃
  · rw [mem₃,mem₂,mem₁]

theorem scalarCipher_ok (v : GcmImpl) {M : CtxMode} {Ctx W SP S D : Addr} {R n : Nat}
    {s u : State} {icb : Block} (reg : SealRegions M Ctx W SP D S R n n s) (post : ObPost Ctx W SP D n s u)
    (slot : InRegions (s.rd++s.wr) (SP+8#64) 8) (src : u.mem.readW (SP+8#64) 64=S)
    (rounds : RoundsAt u.mem W R) (len : u.mem.readW (W+208#64) 64=BitVec.ofNat 64 (n-16*(n/16)))
    (hd : DataW Ctx (W+16#64) W SP u (D+BitVec.ofNat 64 (16*(n/16))) (n-16*(n/16))) :
    WP isa (.seq (.block Contiguous.scalarArgs) (cryptTailG v.callees true auxO)) u fun t =>
      ∃ sv : BitVec 64, CrOutQ Ctx (W+16#64) W SP R icb (16*(n/16)) (D+BitVec.ofNat 64 (16*(n/16)))
        (n-16*(n/16)) (u.mem.writeW (W+BitVec.ofNat 64 216) sv) (S+BitVec.ofNat 64 (16*(n/16))) 0 t ∧
        t.rd=u.rd ∧ t.wr=u.wr := by
  let off := 16*(n/16)
  let r := n-off
  have le : off≤n := Nat.mul_div_le _ _
  have eq : n-r=off := by dsimp only [r]; omega
  apply WP.seq
  refine (scalarArgs_ok post.env (by rw [post.rd,post.wr]; exact slot) src post.tlen len post.dat (Nat.sub_le ..)).mono ?_
  intro x hx
  have xm : x.mem=u.mem.writeW (W+BitVec.ofNat 64 216) (S+BitVec.ofNat 64 off) := by
    rw [hx.mem]; dsimp only [r] at eq ⊢; rw [eq]
  have fs : Frame [⟨W+BitVec.ofNat 64 216,8⟩] u.mem x.mem := by
    rw [xm]; exact (Frame.refl _ _).writeW (List.mem_singleton_self _) _ (Region.contains_self _ _)
  have rx : RoundsAt x.mem W R := rounds_frame fs (fun r hr => by
    rw [List.mem_singleton.mp hr]; exact Offset.disjoint _ (.inl (by decide)) (by decide) (by decide)) rounds
  have mid : CrMid Ctx (W+16#64) W SP R icb off (D+BitVec.ofNat 64 off) r x.mem 0 x := by
    refine ⟨hx.env,Nat.zero_le _,by simpa using hx.dst,by simpa using hx.len,hd.of_eq hx.rd hx.wr,rx,
      fun hh => by simpa using hh,fun _ => by simp [bytesAt]; rfl,rfl,.inr (by dsimp [off]; omega),
      Frame.refl _ _⟩
  have data := ((inputData reg).drop le).of_eq (hx.rd.trans post.rd) (hx.wr.trans post.wr)
  have lay : S+BitVec.ofNat 64 off=D+BitVec.ofNat 64 off ∨
      (⟨S+BitVec.ofNat 64 off,r⟩ : Region).Disjoint ⟨D+BitVec.ofNat 64 off,r⟩ := by
    rcases reg.sD with same|apart
    · exact .inl (by rw [same])
    · exact .inr ((apart.sub_left (Offset.sub_base _ (by dsimp [r]; omega))).sub_right (Offset.sub_base _ (by dsimp [r]; omega)))
  have origin : TailSrc true auxO (W+16#64) W SP x x.mem (D+BitVec.ofNat 64 off) 0 r (S+BitVec.ofNat 64 off) := by
    simp only [TailSrc,↓reduceIte,Nat.sub_zero]
    exact ⟨⟨by decide,by decide⟩,by rw [xm]; exact Mem.readW_writeW_self64 ..,data,by simpa using lay,trivial⟩
  refine (WP.with_rdwr (cryptTailG_ok v reg.lay true auxO mid (by dsimp [off,r]; omega) rfl origin)).mono
    fun t ⟨ho,dr,dw⟩ => ⟨S+BitVec.ofNat 64 off,by rw [← xm]; exact ho,dr.trans hx.rd,dw.trans hx.wr⟩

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

end

/-! The compact AVX-512 seal receives a single source span directly
from the ABI. Identical and disjoint buffers satisfy the same theorem. -/
@[expose] public section
namespace VG.Proof.AesGcm.X86_64.ContiguousSeal
open VG VG.X86_64 VG.X86_64.RegUpd VG.Impl.AesGcm.X86_64 VG.Impl.AesGcm.X86_64.Short
open VG.Proof.Gcm.X86_64.Stitch (CtxMode)
open VG.Proof.AesGcm.X86_64.Short
open VG.Spec.Aes (bytesAt)
variable {M : CtxMode} {o s o' : State} {Ctx W SP Np A S D : Addr} {nl al n R k : Nat}
private theorem args_ok (C : OneCtx o k Ctx W SP Np A D nl al n)
    (E : OneEntry o Ctx W SP A D n s) (hk : 0 < k)
    (src : s.mem.readW (SP+8#64) 64 = S) : WP isa (.block Contiguous.boundedArgs) s fun t =>
      OneEntry o Ctx W SP A D n t ∧ SpanEntryArgs S S n t := by
  have d : InRegions (s.rd++s.wr) (SP+8#64) 8 := by
    rw [E.rd,E.wr]; exact C.args 0 hk
  have l : InRegions (s.rd++s.wr) (W+208#64) 8 := in_left (in_off E.env.perm.w (by decide) (by decide))
  let t := ((s.setReg .rdi S).setReg .r10 (BitVec.ofNat 64 n)).setReg .r11 S
  refine WP.of_runBlock ⟨t,?_,?_,rfl,rfl,rfl⟩
  · unfold Contiguous.boundedArgs t
    xrun [Contiguous.src,E.env.r15,E.rsp,d,l,src,E.len]
  · refine OneEntry.keep C.lay E ?_ rfl rfl (Frame.refl _ _)
    intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem bounded_ok (hF : ShortFacts) (C : OneCtx o k Ctx W SP Np A D nl al n)
    (X : CtxExt M Ctx (W+16#64) W SP D n o) (pow : PowOk M powersP ghashP)
    (geo : SpanLayout o S S D W SP n n) (hk : 0 < k) (src : s.mem.readW (SP+8#64) 64 = S)
    (E : OneEntry o Ctx W SP A D n s) (hp : o.gpr .rdx = Np) (hl : (o.gpr .rcx).toNat = nl)
    (ha : (o.gpr .r9).toNat = al) (hs : IsShort nl al n) : WP isa Contiguous.bounded s
      (SealPostFrom o Ctx W SP D n (o.gpr .rsi).toNat al (Spec.Gcm.ctxH o.mem Ctx)
        (Spec.Gcm.j0 (Spec.Gcm.ctxH o.mem Ctx) (bytesAt o.mem Np nl)) (bytesAt o.mem A al) (bytesAt o.mem S n)) := by
  unfold Contiguous.bounded Contiguous.call
  apply WP.seq
  refine WP.mono (args_ok C E hk src) fun _ h => ?_
  have run := (run_cut hF C X pow h.1 geo hp hl ha hs h.2).wp
  refine WP.mono run fun t ht => ?_
  simpa only [SealRunPost,SealPostFrom,spanBytes,Nat.sub_self,bytesAt,List.range_zero,List.map_nil,List.append_nil] using ht

theorem bounded_relational (hF : ShortFacts) (hpc : PowCT powersP ghashP)
    (C : OneCtx o k Ctx W SP Np A D nl al n) (C' : OneCtx o' k Ctx W SP Np A D nl al n)
    (X : CtxExt M Ctx (W+16#64) W SP D n o) (X' : CtxExt M Ctx (W+16#64) W SP D n o')
    (pow : PowOk M powersP ghashP) (geo : SpanLayout o S S D W SP n n) (geo' : SpanLayout o' S S D W SP n n) (hk : 0 < k)
    (hp : o.gpr .rdx = Np) (hl : (o.gpr .rcx).toNat = nl) (ha : (o.gpr .r9).toNat = al)
    (hr : (o.gpr .rsi).toNat = R) (hp' : o'.gpr .rdx = Np) (hl' : (o'.gpr .rcx).toNat = nl)
    (ha' : (o'.gpr .r9).toNat = al) (hr' : (o'.gpr .rsi).toNat = R) (hs : IsShort nl al n) :
    RelCT isa (fun a b => (OneEntry o Ctx W SP A D n a ∧ a.mem.readW (SP+8#64) 64 = S) ∧
        (OneEntry o' Ctx W SP A D n b ∧ b.mem.readW (SP+8#64) 64 = S)) Contiguous.bounded
      (fun _ _ => True) := by
  unfold Contiguous.bounded Contiguous.call
  refine RelCT.seq (rel_next (rel_taint [.rsp,.r15] (fun _ _ h r hr => by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl|rfl
      · exact h.1.1.rsp.trans h.2.1.rsp.symm
      · exact h.1.1.env.r15.trans h.2.1.env.r15.symm) ⟨_,by taint_decide⟩)
    (fun _ h => args_ok C h.1 hk h.2) (fun _ h => args_ok C' h.1 hk h.2)) ?_
  refine CallRun.rel (fun _ _ h =>
    ⟨(run_cut hF C X pow h.1.1 geo hp hl ha hs h.1.2).mono (fun _ _ => trivial),
     (run_cut hF C' X' pow h.2.1 geo' hp' hl' ha' hs h.2.2).mono (fun _ _ => trivial)⟩)
    (fun _ _ h => h.1.1.rsp.trans h.2.1.rsp.symm) ?_
  exact bounded_rel hpc C C' (pow X).choose_spec (pow X').choose_spec geo geo'
    hp hl ha hr hp' hl' ha' hr' hs

end VG.Proof.AesGcm.X86_64.ContiguousSeal

end

/-! One contiguous record from AAD through ciphertext and authentication. -/
@[expose] public section
namespace VG.Proof.AesGcm.X86_64.ContiguousSeal
open VG VG.X86_64 VG.Impl.AesGcm.X86_64
open VG.Proof.Gcm.X86_64.Stitch (CtxMode)
open VG.Spec.Gcm (Block blockAt ctxH ctxCiph inc32 zeros padLen)
open VG.Spec.Aes (bytesAt)
open Split (SealRegions)
open Short (SpanLayout SealPostFrom)

def BulkOk (M : CtxMode) (program : Prog isa) (hash : Bool := true) : Prop :=
  ∀ {Ctx W SP S D : Addr} {R n : Nat} {s : State},
    SealRegions M Ctx W SP D S R n n s → ObPre M Ctx W SP R D n s →
    s.mem.readW (SP+8#64) 64=S → InRegions (s.rd++s.wr) (SP+8#64) 8 →
    (⟨SP+8#64,8⟩ : Region).Disjoint ⟨W,2560⟩ →
    WP isa program s fun t => ObPost Ctx W SP D n s t ∧ BlocksResult Ctx W R S D (n/16) s t hash

def FinishOk (M : CtxMode) (program : Prog isa) (hash : Bool := true) : Prop :=
  ∀ {Ctx W SP S D : Addr} {R n al : Nat} {s u : State} {H icb : Block} {a : List Byte},
    SealRegions M Ctx W SP D S R n n s → ObPre M Ctx W SP R D n s →
    ObPost Ctx W SP D n s u → BlocksResult Ctx W R S D (n/16) s u hash →
    blockAt s.mem (Ctx+240#64)=H → blockAt s.mem (cbA W)=icb →
    s.mem.readW (W+184#64) 64=BitVec.ofNat 64 al →
    Proof.Gcm.Absorbed s.mem (yA W) (W+16#64+32#64) H (a++zeros (padLen a.length)) →
    InRegions (s.rd++s.wr) (SP+8#64) 8 → u.mem.readW (SP+8#64) 64=S →
    (⟨SP+8#64,8⟩ : Region).Disjoint ⟨W,2560⟩ →
    InRegions (s.rd++s.wr) (SP+16#64) 8 → u.mem.readW (SP+16#64) 64=D →
    (⟨SP+16#64,8⟩ : Region).Disjoint ⟨D,n⟩ → (⟨SP+16#64,8⟩ : Region).Disjoint ⟨W,2560⟩ →
    WP isa program u (BodyPost Ctx W SP S D R n al H icb a s)

structure AfterAad (M : CtxMode) (Ctx W SP S D : Addr) (R n al : Nat) (u : State) extends BulkIn M Ctx W SP S D R n u where
  alen : u.mem.readW (W+184#64) 64=BitVec.ofNat 64 al
  dst : u.mem.readW (SP+16#64) 64=D
  slotRead : InRegions (u.rd++u.wr) (SP+16#64) 8
  dstWork : (⟨SP+16#64,8⟩ : Region).Disjoint ⟨W,2560⟩
  dstOut : (⟨SP+16#64,8⟩ : Region).Disjoint ⟨D,n⟩
  slotDst : (⟨SP+8#64,8⟩ : Region).Disjoint ⟨D,n⟩

private theorem aadFrameApart {W SP : Addr} {p : Addr} {k : Nat} (w : (⟨p,k⟩ : Region).Disjoint ⟨W,2560⟩) (sp : (⟨p,k⟩ : Region).Disjoint (below SP 8)) :
      ∀ b ∈ [(⟨W,2560⟩ : Region),below SP 8], (⟨p,k⟩ : Region).Disjoint b := by
  intro b hb
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl <;> with_reducible assumption

theorem afterAad_ok {M : CtxMode} {s₀ s₁ s₂ : State} {Ctx W SP Np A S D : Addr} {nl al n : Nat}
    (C : OneCtx s₀ 5 Ctx W SP Np A D nl al n) (X : CtxExt M Ctx (W+16#64) W SP D n s₀)
    (geo : SpanLayout s₀ S S D W SP n n) (nowrap : S.toNat+n≤2^64)
    (ha : (s₀.gpr .r9).toNat=al) (src : s₀.mem.readW (SP+8#64) 64=S)
    (dst : s₀.mem.readW (SP+16#64) 64=D)
    (m : OneMid s₀ Ctx W SP D n (ctxH s₀.mem Ctx) (bytesAt s₀.mem Np nl) (bytesAt s₀.mem A al) s₁.mem s₂) :
    AfterAad M Ctx W SP S D (s₀.gpr .rsi).toNat n al s₂ := by
  have b8 := below_sub (sp:=SP) (a:=8) (b:=24) (by decide) (by decide)
  have ext := X.keep m.rd m.wr m.frame (aadFrameApart X.cw (X.ct.sub_left b8).symm)
  have hd := C.data.of_eq m.rd m.wr
  have ob : ObPre M Ctx W SP (s₀.gpr .rsi).toNat D n s₂ :=
    ⟨m.env,m.rounds,m.dat,m.len,hd,C.t_c,C.t_w,C.t_d,C.sp24,ext⟩
  have reg : Split.SealRegions M Ctx W SP D S (s₀.gpr .rsi).toNat n n s₂ :=
    ⟨m.env,C.lay,m.rounds,hd,by rw [m.rd,m.wr]; exact geo.leftRead,geo.leftWork,geo.leftAlias,
     nowrap,Nat.le_refl _,C.t_w,C.t_d,geo.leftStack.symm,X.ct,C.sp24,ext⟩
  have read : InRegions (s₂.rd++s₂.wr) (SP+8#64) 8 := by rw [m.rd,m.wr]; exact C.args 0 (by decide)
  have dw := C.dA.sub_left (Region.sub_prefix (show 8≤8*5 by decide))
  have dq := C.dAD.sub_left (Region.sub_prefix (show 8≤8*5 by decide))
  have ds := Offset.disjoint_below SP (n:=24) (d:=8) (k:=8) (by decide)
  have orig : s₂.mem.readW (SP+8#64) 64=S := by
    rw [m.frame.readW (Region.contains_self _ _) (aadFrameApart dw (ds.sub_right b8)) (by decide),src]
  have alen : s₂.mem.readW (W+184#64) 64=BitVec.ofNat 64 al := by rw [m.alen,← ha,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  have sub : Region.Sub ⟨SP+16#64,8⟩ ⟨SP+8#64,8*5⟩ := by
    rw [show (16#64 : Addr)=BitVec.ofNat 64 (8+8) from rfl,← add_ofNat_assoc]; exact Offset.sub_base _ (by decide)
  have dest : s₂.mem.readW (SP+16#64) 64=D := by
    rw [m.frame.readW (Region.contains_self _ _) (aadFrameApart (C.dA.sub_left sub)
      ((Offset.disjoint_below SP (n:=24) (d:=16) (k:=8) (by decide)).sub_right b8)) (by decide),dst]
  exact ⟨⟨reg,ob,read,orig,dw⟩,alen,dest,by rw [m.rd,m.wr]; exact C.args 1 (by decide),
    C.dA.sub_left sub,C.dAD.sub_left sub,dq⟩

/-- The bulk step writes only workspace, destination and call stack. Its incoming
pointer arguments survive even when source and destination are identical. -/
theorem bulkSlot {Ctx W SP D : Addr} {n off : Nat} {s u : State} (p : ObPost Ctx W SP D n s u)
    (work : (⟨SP+BitVec.ofNat 64 off,8⟩ : Region).Disjoint ⟨W,2560⟩)
    (out : (⟨SP+BitVec.ofNat 64 off,8⟩ : Region).Disjoint ⟨D,n⟩) (h : off+8+24≤2^64) :
    u.mem.readW (SP+BitVec.ofNat 64 off) 64=s.mem.readW (SP+BitVec.ofNat 64 off) 64 := by
  apply p.frame.readW (Region.contains_self _ _) _ (by decide)
  intro r hr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl
  · exact work.sub_right (Lay.wSub (by decide))
  · rw [add_ofNat_assoc]; exact work.sub_right (Lay.wSub (by decide))
  · rw [add_ofNat_assoc]; exact work.sub_right (Lay.wSub (by decide))
  · exact out.sub_right (Region.sub_prefix (by omega_arith))
  · exact work.sub_right (Lay.wSub (by decide))
  · exact Offset.disjoint_below SP (by omega_arith)

theorem afterAad_to_seal {s₀ s₁ s₂ s₄ : State} {Ctx W SP Np A S D : Addr} {nl al n : Nat}
    (C : OneCtx s₀ 5 Ctx W SP Np A D nl al n) (geo : SpanLayout s₀ S S D W SP n n)
    (m : OneMid s₀ Ctx W SP D n (ctxH s₀.mem Ctx) (bytesAt s₀.mem Np nl) (bytesAt s₀.mem A al) s₁.mem s₂)
    (post : BodyPost Ctx W SP S D (s₀.gpr .rsi).toNat n al (ctxH s₀.mem Ctx)
      (inc32 (Spec.Gcm.j0 (ctxH s₀.mem Ctx) (bytesAt s₀.mem Np nl))) (bytesAt s₀.mem A al) s₂ s₄) :
    SealPostFrom s₀ Ctx W SP D n (s₀.gpr .rsi).toNat al (ctxH s₀.mem Ctx)
      (Spec.Gcm.j0 (ctxH s₀.mem Ctx) (bytesAt s₀.mem Np nl)) (bytesAt s₀.mem A al) (bytesAt s₀.mem S n) s₄ := by
  obtain ⟨env,rd,wr,fr,ct,tag⟩ := post
  have b8 := below_sub (sp:=SP) (a:=8) (b:=24) (by decide) (by decide)
  have kc : ciphOf s₂.mem Ctx (s₀.gpr .rsi).toNat = ctxCiph s₀.mem Ctx (s₀.gpr .rsi).toNat :=
    ciph_frame m.frame (aadFrameApart C.lay.cw' C.lay.kc.symm) C.rounds
  have pt := bytesAt_frame m.frame (aadFrameApart geo.leftWork (geo.leftStack.sub_right b8)) (by have := C.data.ok.lt; omega_arith)
  rw [kc,m.j0] at tag
  refine ⟨env,rd.trans m.rd,wr.trans m.wr,m.saved.frame fr (saved_oneFrameB C.lay C.dE C.t_w),?_,
    by rw [ct,kc,pt,Proof.Gcm.gctr_eq],tag⟩
  refine (m.frame.sub fun r hr => ?_).trans (fr.sub fun r hr => ?_)
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl
    · exact ⟨_,List.mem_cons_self ..,fun _ h => h⟩
    · exact ⟨below SP 24,by simp,b8⟩
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl
    · exact ⟨_,List.mem_cons_self ..,Region.sub_prefix (by decide)⟩
    · exact ⟨_,List.mem_cons_self ..,Lay.wSub (by decide)⟩
    · exact ⟨_,List.mem_cons_self ..,Lay.wSub (by decide)⟩
    · exact ⟨⟨D,n⟩,by simp,fun _ h => h⟩
    · exact ⟨below SP 24,by simp,fun _ h => h⟩

theorem bulkFinish_ok {M : CtxMode} {bulk fin : Prog isa} {hash : Bool}
    (hb : BulkOk M bulk hash) (hf : FinishOk M fin hash)
    {Ctx W SP S D : Addr} {R n al : Nat} {s₂ : State} {H icb : Block} {ad : List Byte}
    (a : AfterAad M Ctx W SP S D R n al s₂) (hH : blockAt s₂.mem (Ctx+240#64)=H)
    (cb : blockAt s₂.mem (cbA W)=icb)
    (abs : Proof.Gcm.Absorbed s₂.mem (yA W) (W+16#64+32#64) H (ad++zeros (padLen ad.length))) :
    WP isa (.seq bulk fin) s₂ (BodyPost Ctx W SP S D R n al H icb ad s₂) := by
  refine WP.seq ((hb a.reg a.ob a.src a.read a.apart).mono fun s₃ ⟨post,blocks⟩ => ?_)
  have orig := (bulkSlot post a.apart a.slotDst (by decide)).trans a.src
  have dest := (bulkSlot post a.dstWork a.dstOut (by decide)).trans a.dst
  exact hf a.reg a.ob post blocks hH cb a.alen abs a.read orig a.apart a.slotRead dest a.dstOut a.dstWork

theorem body_ok {M : CtxMode} {aad bulk fin : Prog isa} {hash : Bool} (hb : BulkOk M bulk hash) (hf : FinishOk M fin hash)
    {s₀ s₁ : State} {Ctx W SP Np A S D : Addr} {nl al n : Nat}
    (C : OneCtx s₀ 5 Ctx W SP Np A D nl al n) (X : CtxExt M Ctx (W+16#64) W SP D n s₀)
    (geo : SpanLayout s₀ S S D W SP n n) (nowrap : S.toNat+n≤2^64)
    (ha : (s₀.gpr .r9).toNat=al) (src : s₀.mem.readW (SP+8#64) 64=S)
    (dst : s₀.mem.readW (SP+16#64) 64=D)
    (aad_ok : WP isa aad s₁ (OneMid s₀ Ctx W SP D n (ctxH s₀.mem Ctx)
      (bytesAt s₀.mem Np nl) (bytesAt s₀.mem A al) s₁.mem)) :
    WP isa (.seq aad (.seq bulk fin)) s₁ (SealPostFrom s₀ Ctx W SP D n (s₀.gpr .rsi).toNat al (ctxH s₀.mem Ctx)
      (Spec.Gcm.j0 (ctxH s₀.mem Ctx) (bytesAt s₀.mem Np nl)) (bytesAt s₀.mem A al) (bytesAt s₀.mem S n)) := by
  refine WP.seq (aad_ok.mono fun s₂ m => ?_)
  have a := afterAad_ok C X geo nowrap ha src dst m
  exact (bulkFinish_ok hb hf a m.hH m.cb m.abs).mono fun _ p => afterAad_to_seal C geo m p

end VG.Proof.AesGcm.X86_64.ContiguousSeal

/-! Select the prepared or ordinary record strategy with common ciphertext semantics. -/
@[expose] public section
namespace VG.Proof.AesGcm.X86_64.ContiguousSeal
open VG VG.X86_64 VG.Impl.AesGcm.X86_64
open VG.Proof.Gcm.X86_64.Stitch (CtxMode)
open VG.Spec.Gcm (Block blockAt ctxH)
open VG.Spec.Aes (bytesAt)
open Short (ShortFacts SpanLayout SealPostFrom)
open Gcm.X86_64.Pclmul (Only)

private theorem powersPost {Ctx W SP : Addr} {s t : State} (e : Env Ctx (W+16#64) W SP s)
    {H : Block} {rs : List XReg} (o : Only rs s t) (z : t.xmm .xmm0=VG.Proof.Gcm.X86_64.revMask)
    (one : t.xmm .xmm1=VG.Impl.Gcm.X86_64.Pclmul.poly) (h1 : Short.IsH1 H (t.xmm .xmm3))
    (h2 : Short.IsH2 H (t.xmm .xmm3) (t.xmm .xmm6)) : VecPowerPost Ctx W SP H s t :=
  ⟨z,one,h1,h2,e.keep (fun r hr => o.gpr _ (by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl <;> decide)) o.rd o.wr,o.mem,o.rd,o.wr⟩

theorem finish_plain (facts : ShortFacts) (v : GcmImpl) (vec wide : Bool) {M : CtxMode} :
    FinishOk M (if vec then Contiguous.finishVec false wide else Contiguous.finishScalar v.callees) := by
  intro Ctx W SP S D R n al s u H icb a reg ob post bulk hH hcb hal habs read src apart _ _ _ _
  cases vec
  · exact finishScalar_ok v reg ob post bulk hH hcb hal habs read src
  · apply finishVec_ok false wide reg ob post bulk hH hcb hal habs read src apart
    obtain e := post.env
    have keep := ctx_oneFrameB reg.lay ob.data.ctx ob.t_c
    have eq : blockAt u.mem (Ctx+240#64) = H :=
      (blockAt_frame (obFrame_B post.frame) (fun r hr => (keep r hr).sub_left (Lay.ctxSub (by decide)))).trans hH
    refine (facts.finPow u (by rw [e.r13,BitVec.ofInt_natCast]; exact e.perm.ctxR (by decide))).mono fun t ⟨z,one,h1,h2,o⟩ => ?_
    rw [e.r13,BitVec.ofInt_natCast,eq] at h1 h2
    exact powersPost e o z one h1 h2

theorem finish_prepared (facts : ShortFacts) (wide : Bool) {np : Nat} {hn : 8≤np ∧ np≤24} :
    FinishOk (CtxMode.preparedN np hn) (Contiguous.finishVec true wide) := by
  intro Ctx W SP S D R n al s u H icb a reg ob post bulk hH hcb hal habs read src apart _ _ _ _
  apply finishVec_ok true wide reg ob post bulk hH hcb hal habs read src apart
  have X := reg.ext
  have fr := obFrame_B post.frame
  have keep : ∀ r ∈ oneFrameB W D SP n, (⟨Ctx,(CtxMode.preparedN np hn).len⟩ : Region).Disjoint r := by
    intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl
    · exact X.cw.sub_right (Region.sub_prefix (by decide))
    · exact X.cw.sub_right (Lay.wSub (by decide))
    · exact X.cw.sub_right (Lay.wSub (by decide))
    · exact X.cd
    · exact X.ct.symm
  have ext := X.keep post.rd post.wr fr keep
  have pp := ext.ok 0 (by have := hn.1; omega)
  simp only [Nat.mul_zero,Nat.add_zero] at pp
  have eq : ctxH u.mem Ctx = H := (blockAt_frame fr (fun r hr => (keep r hr).sub_left
    (Offset.sub_base _ (show 240+16≤1024 by decide)))).trans hH
  rw [eq] at pp
  refine (Fast.finPowP_ok facts u post.env.r13 (in_off ext.cov (show 272+16≤1024 by decide) (show 1024<2^64 by decide))
    (in_off ext.cov (show 256+16≤1024 by decide) (show 1024<2^64 by decide)) pp.2 pp.1).mono fun t ⟨z,one,h1,h2,o⟩ =>
    powersPost post.env o z one h1 h2

def RecordOk (M : CtxMode) (f : Prog isa) : Prop :=
  ∀ {o u : State} {Ctx W SP Np A S D : Addr} {nl al n : Nat},
    OneCtx o 5 Ctx W SP Np A D nl al n → CtxExt M Ctx (W+16#64) W SP D n o →
    SpanLayout o S S D W SP n n → S.toNat+n≤2^64 → o.mem.readW (SP+8#64) 64=S → o.mem.readW (SP+16#64) 64=D →
    OneEntry o Ctx W SP A D n u → o.gpr .rdx=Np → (o.gpr .rcx).toNat=nl → (o.gpr .r9).toNat=al →
    WP isa f u (SealPostFrom o Ctx W SP D n (o.gpr .rsi).toNat al (ctxH o.mem Ctx)
      (Spec.Gcm.j0 (ctxH o.mem Ctx) (bytesAt o.mem Np nl)) (bytesAt o.mem A al) (bytesAt o.mem S n))

theorem plain_ok (facts : ShortFacts) (v : GcmImpl) (vec wide : Bool) {M : CtxMode} (k : Prog isa)
    (hb : BulkOk M (Contiguous.bulk k)) : RecordOk M (Contiguous.body v.callees vec wide false k) := by
  intro o u Ctx W SP Np A S D nl al n C X geo wrap src dst E hp hl ha
  exact body_ok hb (finish_plain facts v vec wide) C X geo wrap ha src dst (oneMid_ok v C E hp hl ha)

theorem prepared_ok (facts : ShortFacts) (v : GcmImpl) (wide : Bool) {np : Nat} {hn : 8≤np ∧ np≤24}
    (pow : wide → Short.PowOk (CtxMode.preparedN np hn) Impl.AesGcm.X86_64.Short.powersP Impl.AesGcm.X86_64.Short.ghashP)
    (k : Prog isa) (hb : BulkOk (CtxMode.preparedN np hn) (Contiguous.bulk k)) :
    RecordOk (CtxMode.preparedN np hn) (Contiguous.body v.callees true wide true k) := by
  intro o u Ctx W SP Np A S D nl al n C X geo wrap src dst E hp hl ha
  have long {z : State} (init : OneEntry o Ctx W SP A D n z) : WP isa
      (.seq (Contiguous.aad v.callees true wide true) (.seq (Contiguous.bulk k) (Contiguous.finishVec true wide))) z
      (SealPostFrom o Ctx W SP D n (o.gpr .rsi).toNat al (ctxH o.mem Ctx)
        (Spec.Gcm.j0 (ctxH o.mem Ctx) (bytesAt o.mem Np nl)) (bytesAt o.mem A al) (bytesAt o.mem S n)) := by
    apply body_ok hb (finish_prepared facts wide) C X geo wrap ha src dst
    refine WP.seq ((Fast.condE_ok (any:=!wide) C init hl ha).mono fun t ⟨cond,f,keep⟩ => ?_)
    refine WP.ite (decide ¬Fast.IsFast nl al n (!wide)) (eval_e cond) (fun _ => ?_) (fun hh => ?_)
    · simpa only [keep.mem] using oneMid_ok v C f hp hl ha
    · obtain ⟨h12,h17,_⟩ := Decidable.not_not.mp (of_decide_eq_false hh)
      subst h12
      simpa only [keep.mem] using Fast.aad_mid facts C X f hp hl ha (by omega)
  cases wide
  · exact long E
  · refine WP.seq ((Short.condE_ok C E hl ha true).mono fun t ⟨cond,f,keep⟩ => ?_)
    refine WP.ite (decide ¬Short.IsShortAt true nl al n) (eval_e cond) (fun _ => long f) (fun hh => ?_)
    have orig := E.frame.readW (w:=64) (r:=⟨SP+8#64,8⟩) (Region.contains_self _ _) (fun b hb => by
      obtain rfl := List.mem_singleton.mp hb
      exact (C.dA.sub_left (Region.sub_prefix (show 8≤8*5 by decide))).sub_right (Lay.wSub (by decide))) (by decide)
    exact bounded_ok facts C X (pow rfl) geo (by decide) (by rw [keep.mem,orig,src]) f hp hl ha
      (Decidable.not_not.mp (of_decide_eq_false hh)).full

end VG.Proof.AesGcm.X86_64.ContiguousSeal

end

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
      (.seq (.block Contiguous.scalarArgs) (cryptTailG v.callees true auxO))
      (fun x y => OneT Ctx W SP R al D r n x ∧ OneT Ctx W SP R al D r n y) := by
  let Q := S+BitVec.ofNat 64 (n-r)
  let T := OneT Ctx W SP R al D r n
  let F (s : State) := T s ∧ CrMid Ctx (W+16#64) W SP R 0 0 D r s.mem 0 s ∧
    TailSrc true auxO (W+16#64) W SP s s.mem D 0 r Q ∧ SrcAt true auxO W s Q
  have setup (s) (h : ScalarI Ctx W SP S D R al n r s) :
      WP isa (.block Contiguous.scalarArgs) s F := by
    refine (scalarArgs_ok h.tag.env h.slot h.src h.tag.tlen h.tag.len h.tag.dat le).mono fun t a => ?_
    have fs : Frame [⟨W+BitVec.ofNat 64 216,8⟩] s.mem t.mem := by
      rw [a.mem]; exact (Frame.refl _ _).writeW (List.mem_singleton_self _) _ (Region.contains_self _ _)
    have kp (d : Nat) (hd : d+8≤216) : t.mem.readW (W+BitVec.ofNat 64 d) 64=s.mem.readW (W+BitVec.ofNat 64 d) 64 :=
      fs.readW (Region.contains_self _ _) (fun r hr => by
        rw [List.mem_singleton.mp hr]; exact Offset.disjoint _ (.inl hd) (by omega) (by decide)) (by decide)
    have tag : T t := ⟨a.env,rounds_frame fs (fun r hr => by
        rw [List.mem_singleton.mp hr]; exact Offset.disjoint _ (.inl (by decide)) (by decide) (by decide)) h.tag.rounds,
      by rw [kp 184 (by decide)]; exact h.tag.alen,by rw [kp 200 (by decide)]; exact h.tag.dat,
      by rw [kp 208 (by decide)]; exact h.tag.len,h.tag.dD.of_eq a.rd a.wr,by rw [kp 192 (by decide)]; exact h.tag.tlen⟩
    have sl : t.mem.readW (W+BitVec.ofNat 64 auxO) 64=Q := by rw [a.mem]; exact Mem.readW_writeW_self64 ..
    refine ⟨tag,⟨a.env,Nat.zero_le _,by simpa using a.dst,by simpa using a.len,h.output.of_eq a.rd a.wr,tag.rounds,
      fun hc => by simpa using hc,fun _ => by simp [Spec.Aes.bytesAt,Proof.Gcm.xorKs],rfl,.inr (by decide),Frame.refl _ _⟩,
      ?_,fun _ => ⟨⟨by decide,by decide⟩,sl⟩⟩
    simp only [TailSrc,↓reduceIte,Nat.sub_zero]
    exact ⟨⟨by decide,by decide⟩,sl,h.input.of_eq a.rd a.wr,by simpa using h.alias,trivial⟩
  have ctk : RelCT isa (fun x y => F x ∧ F y) (cryptTailG v.callees true auxO) (fun _ _ => True) := by
    apply Split.rel_each
    intro x y ⟨a,b⟩
    exact (cryptTailG_rel v L true auxO (.inr (.inl rfl)) (Q:=Q) (icb₁:=0) (icb₂:=0) (m₁:=x.mem) (m₂:=y.mem)
      (P₁:=0) (P₂:=0) (R:=R) (D:=D) (n:=r) (j:=0)).mono (fun _ _ ⟨hx,hy⟩ => by
        subst hx; subst hy; exact ⟨⟨a.2.1,a.2.2.2⟩,b.2.1,b.2.2.2⟩) fun _ _ h => h
  have wk (s) (h : F s) : WP isa (cryptTailG v.callees true auxO) s T := by
    refine (WP.with_rdwr (cryptTailG_ok v L true auxO h.2.1 (by simpa using short) rfl h.2.2.1)).mono
      fun t ⟨out,rd,wr⟩ => ?_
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
