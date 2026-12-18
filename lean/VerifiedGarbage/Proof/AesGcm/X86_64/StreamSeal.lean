module

public import VerifiedGarbage.Proof.AesGcm.X86_64.OpenSplit.Seal
public import VerifiedGarbage.Proof.AesGcm.X86_64.StreamCryptCT
public import VerifiedGarbage.Proof.AesGcm.X86_64.Frame
public import VerifiedGarbage.Proof.AesGcm.X86_64.Prepared16.Verified
public import VerifiedGarbage.Proof.AesGcm.X86_64.Prepared.Verified
public import VerifiedGarbage.Impl.Save.X86_64ArgScratch
import VerifiedGarbage.Proof.Framework.X86_64.RelCT
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.X86_64.Frame
import VerifiedGarbage.Proof.AesGcm.X86_64.Arith
import VerifiedGarbage.Proof.AesGcm.X86_64.FnCT
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
import VerifiedGarbage.Proof.Framework.X86_64.Exec
meta import VerifiedGarbage.Proof.AesGcm.X86_64.StreamCryptCT
meta import VerifiedGarbage.Proof.AesGcm.X86_64.Arith
meta import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
meta import VerifiedGarbage.Proof.Framework.X86_64.Exec
meta import VerifiedGarbage.Proof.Framework.Offset

/-!
# AES-GCM on x86-64: `vg_aes_gcm_stream_encrypt` through the seal leaf

Untrusted: everything here is checked by Lean. The stream's whole blocks by
a call of the out-of-place `vg_aes_gcm_seal_blocks` leaf (`BlocksTo.SealFn`)
in place, its output (`r10`) its input (`r8`): the call's facts for
`vg_aes_gcm_encrypt_blocks` (`BlkCall`) give the leaf's precondition when
the callee may read the data too (`BlkCall.preTo`, through `WP.call`'s
choice of the callee's regions); the call and its frame (`sealE_call`,
`obFrameS_ok`) give `CallOk` and `CallRel`, so that `streamEncryptTo`
meets `vg_aes_gcm_stream_encrypt`'s contract as `streamEncrypt` does.
-/

@[expose] public section

set_option linter.unusedSimpArgs false

namespace VG.Proof.AesGcm.X86_64

open VG VG.X86_64 VG.X86_64.RegUpd VG.Impl.AesGcm.X86_64
open VG.Proof.Gcm.X86_64.Stitch (CtxMode)
open VG.Spec.Aes (bytesAt)
open VG.Spec.Gcm (Block blockAt blocksAt ghashFrom ctr32 aesWith)

/-- The seal leaf's contract, as a contract: from `BT` (in place allowed,
the output in `r10`), the blocks at `r10`. -/
def sealToContract (M : CtxMode) : Contract isa where
  pre s := BlocksTo.BT M s true true
  post s t := Proof.AesGcm.blocksPostAt (s.gpr .r10) s t
  pub a b := BlocksTo.Pub a b true

theorem sealTo_callable {M : CtxMode} (T : BlocksTo.SealFn M) (s : State) (h : (sealToContract M).pre s) :
    ∃ t u, Exec isa T.fn.code s t u ∧ abiPreserved s u ∧ (sealToContract M).post s u := by
  obtain ⟨t, u, run, saved, post⟩ := T.wp s h
  exact ⟨t, u, run, abiPreserved_of_exec T.mx run saved, post⟩

namespace BlkCall

variable {M : CtxMode} {s : State} {K C Y D S : Addr} {R q : Nat} (h : BlkCall M s K C Y D S R q)
include h

/-- The regions the seal leaf may read, called in place: the data too. -/
abbrev rdTo (M : CtxMode) (s : State) (K D : Addr) (q : Nat) : List Region :=
  [⟨K, M.len⟩, ⟨D, q * 16⟩, ⟨s.gpr .rsp, 8⟩]

theorem arg_eqTo : stackArg (s.callEntry.withRegions (rdTo M s K D q) (wr C Y D S q)) 0 = S := by
  have hsa := stackArgAddr_eq (s := s) (rdTo M s K D q) (wr C Y D S q)
  have sep : Mem.Sep (s.gpr .rsp) (64 / 8) (s.gpr .rsp - 8) (64 / 8) := by
    have := Offset.sep_below (s.gpr .rsp) 8 (a := 0) (n := 8) (b := 8) (k := 8) (by decide) (by decide)
      (.inr (by decide)) (by decide) (by decide)
    simpa using this
  unfold stackArg; rw [hsa, State.withRegions_mem, State.callEntry_mem, Mem.readW_writeW_sep sep (by decide), h.arg]

/-- The seal leaf's precondition, in place, from what a call of
`vg_aes_gcm_encrypt_blocks` needs and the output in `r10`. -/
theorem preTo (h10 : s.gpr .r10 = D) :
    BlocksTo.BT M (s.callEntry.withRegions (rdTo M s K D q) (wr C Y D S q)) true true := by
  have hq : (BitVec.ofNat 64 q).toNat = q := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by have := h.w_d; omega_using [this])
  have hR : (BitVec.ofNat 64 R).toNat = R := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by rcases h.rounds with h | h | h <;> omega_using [h])
  have harg := h.arg_eqTo
  have hok : M.ok (s.callEntry.withRegions (rdTo M s K D q) (wr C Y D S q)).mem K := by
    rw [State.withRegions_mem]
    exact M.frame (callEntry_frame s) (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact (h.t_k.sub_left ret_sub).symm) h.w_k h.ok
  have e8 : s.gpr .rsp - 8 + BitVec.ofNat 64 8 = s.gpr .rsp := BitVec.sub_add_cancel _ _
  have bs := below_sub (s := s)
  have rs := ret_sub (s := s)
  have as := arg_sub (s := s)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (try simp only [BlocksTo.kR, BlocksTo.K, BlocksTo.cR, BlocksTo.C, BlocksTo.yR, BlocksTo.Y, BlocksTo.srcR,
      BlocksTo.Src, BlocksTo.n, BlocksTo.wR, BlocksTo.dR, BlocksTo.Dst, BlocksTo.sR, BlocksTo.S, BlocksTo.SP,
      BlocksTo.aR, BlocksTo.tR, BlocksTo.callBytes, BlocksTo.argCount, below, ↓reduceIte, State.withRegions_gpr,
      State.withRegions_rd, State.withRegions_wr, State.withRegions_mem, State.callEntry_rsp,
      State.callEntry_gpr s (by decide : Reg.rdi ≠ .rsp), State.callEntry_gpr s (by decide : Reg.rsi ≠ .rsp),
      State.callEntry_gpr s (by decide : Reg.rdx ≠ .rsp), State.callEntry_gpr s (by decide : Reg.rcx ≠ .rsp),
      State.callEntry_gpr s (by decide : Reg.r8 ≠ .rsp), State.callEntry_gpr s (by decide : Reg.r9 ≠ .rsp),
      State.callEntry_gpr s (by decide : Reg.r10 ≠ .rsp), h.rdi, h.rsi, h.rdx, h.rcx, h.r8, h.r9, h10, hq, hR,
      harg, e8]) <;>
    first | rfl | trivial | exact .inl rfl | exact .inl trivial | exact h.k_c | exact h.k_y | exact h.k_d | exact h.k_s | exact h.c_y | exact h.c_d | exact h.c_s | exact (h.t_c.sub_left as).symm | exact h.y_d | exact h.y_s | exact (h.t_y.sub_left as).symm | exact h.d_s | exact (h.t_d.sub_left as).symm | exact (h.t_s.sub_left as).symm | exact h.t_c.sub_left rs | exact h.t_y.sub_left rs | exact h.t_d.sub_left rs | exact h.t_s.sub_left rs | exact h.t_k.sub_left bs | exact h.t_c.sub_left bs | exact h.t_y.sub_left bs | exact h.t_d.sub_left bs | exact h.t_s.sub_left bs | exact h.w_k | exact h.w_c | exact h.w_y | exact h.w_d | exact h.w_s | exact h.w_sp | exact h.rounds | exact hok

/-- What the seal leaf may read, called in place, from what the caller may. -/
theorem readsTo : Covers (rdTo M s K D q ++ wr C Y D S q) (s.rd ++ s.wr) :=
  (Covers.of_mem fun r hr => by
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
    rcases hr with (rfl | rfl | rfl) | rfl | rfl | rfl | rfl <;> simp).trans h.reads

end BlkCall

/-- A call of the seal leaf in place (the output in `r10`, the input in
`r8`), from what a call of `vg_aes_gcm_encrypt_blocks` needs: what that call
leaves. -/
theorem sealE_call {M : CtxMode} (T : BlocksTo.SealFn M) {s : State} {K C Y D S : Addr} {R q : Nat}
    (h : BlkCall M s K C Y D S R q) (h10 : s.gpr .r10 = D) :
    WP isa (.call T.fn.name T.fn.code) s fun s' => BlkPost s C Y D S q s' ∧
      blocksAt s'.mem D q = ctr32 (aesWith R (Spec.Aes.bytesAt s.mem K (16 * (R + 1)))) (blockAt s.mem C)
        (blocksAt s.mem D q) ∧
      blockAt s'.mem C = Nat.repeat Spec.Gcm.inc32 q (blockAt s.mem C) ∧
      blockAt s'.mem Y = ghashFrom (blockAt s.mem (K + 240)) (blockAt s.mem Y) (blocksAt s'.mem D q) := by
  have hq : (BitVec.ofNat 64 q).toNat = q := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by have := h.w_d; omega_using [this])
  have hR : (BitVec.ofNat 64 R).toNat = R := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by rcases h.rounds with h | h | h <;> omega_using [h])
  refine WP.call (k := sealToContract M) (sealTo_callable T) T.noSp (by rw [T.depth]; decide)
    (rd := BlkCall.rdTo M s K D q) (wr := BlkCall.wr C Y D S q) (h.preTo h10) h.readsTo h.writes ?_
  intro s' hrd hwr hcs hf _ ⟨s₂, hm₂, _, hpost⟩
  rw [T.depth] at hf
  obtain ⟨eK, eC, eY, eD, eH⟩ := h.entry_eqs
  simp only [sealToContract, Proof.AesGcm.blocksPostAt, Spec.Gcm.ctxCiph, Spec.Gcm.ctxH, State.withRegions_gpr,
    State.withRegions_mem, State.callEntry_gpr s (by decide : Reg.rdi ≠ .rsp),
    State.callEntry_gpr s (by decide : Reg.rsi ≠ .rsp), State.callEntry_gpr s (by decide : Reg.rdx ≠ .rsp),
    State.callEntry_gpr s (by decide : Reg.rcx ≠ .rsp), State.callEntry_gpr s (by decide : Reg.r8 ≠ .rsp),
    State.callEntry_gpr s (by decide : Reg.r9 ≠ .rsp), State.callEntry_gpr s (by decide : Reg.r10 ≠ .rsp),
    h.rdi, h.rsi, h.rdx, h.rcx, h.r8, h.r9, h10, hq, hR, hm₂, eK, eC, eY, eD, eH] at hpost
  exact ⟨⟨hrd, hwr, hcs, hf⟩, hpost.1, hpost.2.1, by rw [hpost.1]; exact hpost.2.2⟩

/-- The seal leaf's public data, in two runs of calls in place with the same
arguments. -/
theorem sealTo_pub {M : CtxMode} {s₁ s₂ : State} {K C Y D S : Addr} {R q : Nat}
    (h₁ : BlkCall M s₁ K C Y D S R q) (h₂ : BlkCall M s₂ K C Y D S R q) (hsp : s₁.gpr .rsp = s₂.gpr .rsp)
    (e₁ : s₁.gpr .r10 = D) (e₂ : s₂.gpr .r10 = D) :
    BlocksTo.Pub (s₁.callEntry.withRegions (BlkCall.rdTo M s₁ K D q) (BlkCall.wr C Y D S q))
      (s₂.callEntry.withRegions (BlkCall.rdTo M s₂ K D q) (BlkCall.wr C Y D S q)) true := by
  constructor <;> simp only [BlocksTo.K, BlocksTo.C, BlocksTo.Y, BlocksTo.Src, BlocksTo.SP, BlocksTo.Dst,
    BlocksTo.S, ↓reduceIte, h₁.arg_eqTo, h₂.arg_eqTo, State.withRegions_gpr, State.callEntry_rsp,
    State.callEntry_gpr _ (by decide : Reg.rdi ≠ .rsp), State.callEntry_gpr _ (by decide : Reg.rsi ≠ .rsp),
    State.callEntry_gpr _ (by decide : Reg.rdx ≠ .rsp), State.callEntry_gpr _ (by decide : Reg.rcx ≠ .rsp),
    State.callEntry_gpr _ (by decide : Reg.r8 ≠ .rsp), State.callEntry_gpr _ (by decide : Reg.r9 ≠ .rsp),
    State.callEntry_gpr _ (by decide : Reg.r10 ≠ .rsp), h₁.rdi, h₁.rsi, h₁.rdx, h₁.rcx, h₁.r8, h₁.r9, h₂.rdi,
    h₂.rsi, h₂.rdx, h₂.rcx, h₂.r8, h₂.r9, e₁, e₂, hsp]

/-- Two calls of the seal leaf in place with the same public arguments leak
alike. -/
theorem sealE_rel {M : CtxMode} (T : BlocksTo.SealFn M) {P : State → State → Prop}
    (h : ∀ s₁ s₂, P s₁ s₂ → ∃ K C Y D S : Addr, ∃ R q : Nat,
      BlkCall M s₁ K C Y D S R q ∧ BlkCall M s₂ K C Y D S R q ∧ s₁.gpr .rsp = s₂.gpr .rsp ∧
        s₁.gpr .r10 = D ∧ s₂.gpr .r10 = D) :
    RelCT isa P (.call T.fn.name T.fn.code) fun _ _ => True := by
  refine RelCT.callEx (k := sealToContract M) (sealTo_callable T) T.ct fun s₁ s₂ hp => ?_
  obtain ⟨K, C, Y, D, S, R, q, h₁, h₂, hsp, e₁, e₂⟩ := h s₁ s₂ hp
  exact ⟨_, _, _, _, h₁.preTo e₁, h₂.preTo e₂, sealTo_pub h₁ h₂ hsp e₁ e₂, h₁.readsTo, h₁.writes, h₂.readsTo,
    h₂.writes, hsp⟩

/-- `ObIn` after a write of `r10`. -/
theorem ObIn.setR10 {M : CtxMode} {Ctx St W SP : Addr} {R : Nat} {D : Addr} {n q : Nat} {s : State}
    (h : ObIn M Ctx St W SP R D n q s) (v : BitVec 64) : ObIn M Ctx St W SP R D n q (s.setReg .r10 v) := by
  have g : ∀ r, r ≠ .r10 → (s.setReg .r10 v).gpr r = s.gpr r := fun r hr => by simp [gpr_setReg, hr]
  have hrd : (s.setReg .r10 v).rd = s.rd := by simp [rd_setReg]
  have hwr : (s.setReg .r10 v).wr = s.wr := by simp [wr_setReg]
  exact ⟨h.env.keep (fun r hr => g r (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl <;> decide))
      hrd hwr, h.data.of_eq hrd hwr, h.q_le, h.t_c, h.t_w, h.t_d, h.sp24, by rw [g _ (by decide)]; exact h.rdi,
    by rw [g _ (by decide)]; exact h.rsi, by rw [g _ (by decide)]; exact h.rdx, by rw [g _ (by decide)]; exact h.rcx,
    by rw [g _ (by decide)]; exact h.r8, by rw [g _ (by decide)]; exact h.r9, by rw [g _ (by decide)]; exact h.rax,
    h.rounds, h.t_s, ⟨h.ext.w, h.ext.cs, h.ext.cw, h.ext.cd, h.ext.ct, by rw [hrd, hwr]; exact h.ext.cov,
      by simp only [mem_setReg]; exact h.ext.ok⟩⟩

section
variable {Ctx St W SP : Addr} (L : Lay Ctx St W SP)
include L

/-- The call of the seal leaf in place, from `streamBlocksTo`: `r10` set to
the input, then the frame of the call. -/
theorem obFrameS_ok {M : CtxMode} (T : BlocksTo.SealFn M) {R : Nat} {D : Addr} {n q : Nat} {s : State}
    (h : ObIn M Ctx St W SP R D n q s) :
    WP isa (.seq (.block [.mov .r10 (.reg .r8)]) (blocksCall T.fn)) s fun s₄ =>
      (∀ r ∈ calleeSaved, s₄.gpr r = s.gpr r) ∧ s₄.rd = s.rd ∧ s₄.wr = s.wr ∧
      Frame (obFrame St W SP D q) s.mem s₄.mem ∧
      blocksAt s₄.mem D q = ctr32 (aesWith R (bytesAt s.mem Ctx (16 * (R + 1))))
        (blockAt s.mem (St + BitVec.ofNat 64 48)) (blocksAt s.mem D q) ∧
      blockAt s₄.mem (St + BitVec.ofNat 64 48) =
        Nat.repeat Spec.Gcm.inc32 q (blockAt s.mem (St + BitVec.ofNat 64 48)) ∧
      blockAt s₄.mem (St + BitVec.ofNat 64 16) = Spec.Gcm.ghashFrom (blockAt s.mem (Ctx + 240))
        (blockAt s.mem (St + BitVec.ofNat 64 16)) (blocksAt s₄.mem D q) := by
  refine WP.seq (WP.run (Q := fun s' => s' = s.setReg .r10 (s.gpr .r8)) ⟨_, by xrun [], rfl⟩ fun s₁ e₁ => ?_)
  subst e₁
  have h₁ := h.setR10 (s.gpr .r8)
  have g : ∀ r, r ≠ .r10 → (s.setReg .r10 (s.gpr .r8)).gpr r = s.gpr r := fun r hr => by simp [gpr_setReg, hr]
  have hrd : (s.setReg .r10 (s.gpr .r8)).rd = s.rd := by simp [rd_setReg]
  have hwr : (s.setReg .r10 (s.gpr .r8)).wr = s.wr := by simp [wr_setReg]
  have hm : (s.setReg .r10 (s.gpr .r8)).mem = s.mem := by simp [mem_setReg]
  have hsp := h₁.env.rsp
  obtain hn8 : 8 * [Reg.rax].length ≤ ((s.setReg .r10 (s.gpr .r8)).gpr .rsp).toNat := by
    rw [hsp]; have := h.sp24; simp; omega_arith
  obtain ⟨-, eK, eC, eY, eD, eH⟩ := ObIn.push_eqs L h₁
  have p10 : (pushed [.rax] (s.setReg .r10 (s.gpr .r8))).gpr .r10 = D := by
    rw [pushed_gpr _ _ (by decide), gpr_setReg]; simp [h.r8]
  refine WP.frame (by simp) (by decide) (by decide) hn8
    (WP.mono (sealE_call T (ObIn.call L h₁) p10) fun s₃ ⟨bp, o₁, o₂, o₃⟩ => ?_)
  obtain ⟨r₃, w₃, cs, rd, wr, fr⟩ := ObIn.popped L h₁ bp
  rw [eK, eC, eD] at o₁
  rw [eC] at o₂
  rw [eH, eY] at o₃
  refine ⟨r₃, w₃, fun m u fm => ?_⟩
  rw [popped_mem] at fr
  obtain ⟨fr', l₁, l₂, l₃⟩ := ObIn.lost h₁ fm fr
  dsimp only
  rw [hm] at fr' o₁ o₂ o₃
  refine ⟨fun r hr => ?_, rd.trans hrd, wr.trans hwr, fr', l₁.trans o₁, l₂.trans o₂, by rw [l₃, l₁]; exact o₃⟩
  exact (cs r hr).trans (g r (by intro e; subst e; simp [calleeSaved] at hr))

/-- `obFrameS_ok`, as `CallOk`. -/
theorem sealCall_callOk {M : CtxMode} (T : BlocksTo.SealFn M) :
    CallOk M Ctx St W SP true (.seq (.block [.mov .r10 (.reg .r8)]) (blocksCall T.fn)) :=
  fun h => obFrameS_ok L T h

/-- The call of the seal leaf in place in two runs: as `CallRel`. -/
theorem sealCall_callRel {M : CtxMode} (T : BlocksTo.SealFn M) {R : Nat} :
    CallRel M Ctx St W SP R (.seq (.block [.mov .r10 (.reg .r8)]) (blocksCall T.fn)) := by
  intro D' n' q
  let G := fun s => ObIn M Ctx St W SP R D' n' q s ∧ s.gpr .r10 = D'
  have g : ∀ s, ObIn M Ctx St W SP R D' n' q s → WP isa (.block [.mov .r10 (.reg .r8)]) s G := fun s h =>
    WP.run (Q := fun s' => s' = s.setReg .r10 (s.gpr .r8)) ⟨_, by xrun [], rfl⟩ fun s' e => by
      subst e; exact ⟨h.setR10 _, by simp [gpr_setReg, h.r8]⟩
  have a := rel_both (rel_envT (F := fun s => ObIn M Ctx St W SP R D' n' q s) [] (fun _ h => h.env)
    (fun _ _ _ _ _ h => by cases h) ⟨_, by taint_decide⟩) g g
  refine RelCT.seq a ?_
  exact RelCT.frame (fun _ _ h => by rw [h.1.1.env.rsp, h.2.1.env.rsp]) (sealE_rel T fun _ _ ⟨s₁, s₂, hp, ha, hb⟩ =>
    ⟨_, _, _, _, _, _, _, ha ▸ ObIn.call L hp.1.1, hb ▸ ObIn.call L hp.2.1,
      by rw [ha, hb, pushed_rsp, pushed_rsp, hp.1.1.env.rsp, hp.2.1.env.rsp],
      by rw [ha, pushed_gpr _ _ (by decide), hp.1.2], by rw [hb, pushed_gpr _ _ (by decide), hp.2.2]⟩)

end

section
variable (v : GcmImpl) {M : CtxMode} (B : BlkFn M) (T : BlocksTo.SealFn M)

theorem streamEncryptTo_mx : (streamEncryptTo (v.withBlk B) T.fn).allInstrs (fun i => !loadsMxcsr i) = true := by
  have e := T.mx
  have d := B.decMx
  simp only [e, d, ↓reduceIte, Bool.false_eq_true, init, streamInit, streamAad, streamEncrypt, streamEncryptTo, streamBlocksTo, streamDecrypt, streamFinish, streamVerify, «seal», «open», openBody, ghash1, absorbHead, absorbWhole, absorbTail, absorb, absorbPad, padTail, flush, lens, cryptHead, cryptWhole, cryptTail, cryptTailG, crypt, cryptAl, tag, j0hash, j0, firstFlush, streamText, streamTextP, streamLoad, streamSmall, streamHead, headPart, partWith, streamNext, streamBlocks, streamBlocksP, blocksCall, finTag, oneAad, oneTag, oneCrypt, oneCryptG, oneCryptBlk, Code.allInstrs, GcmImpl.withBlk, GcmImpl.callees, v.ctr.mxcsr, v.key.mxcsr, v.gh.mxcsr, Bool.true_and,
    Bool.and_true]
  decide +kernel

theorem streamEncryptTo_spSafe : (streamEncryptTo (v.withBlk B) T.fn).all (fun i => !X86_64.isa.writesSp i) = true := by
  have e := T.spAll
  have d := B.decSp
  simp only [e, d, ↓reduceIte, Bool.false_eq_true, init, streamInit, streamAad, streamEncrypt, streamEncryptTo, streamBlocksTo, streamDecrypt, streamFinish, streamVerify, «seal», «open», openBody, ghash1, absorbHead, absorbWhole, absorbTail, absorb, absorbPad, padTail, flush, lens, cryptHead, cryptWhole, cryptTail, cryptTailG, crypt, cryptAl, tag, j0hash, j0, firstFlush, streamText, streamTextP, streamLoad, streamSmall, streamHead, headPart, partWith, streamNext, streamBlocks, streamBlocksP, blocksCall, finTag, oneAad, oneTag, oneCrypt, oneCryptG, oneCryptBlk, Code.all, GcmImpl.withBlk, GcmImpl.callees, v.ctr.spSafe, v.key.spSafe, v.gh.spSafe, Bool.true_and,
    Bool.and_true]
  decide +kernel

theorem streamEncryptTo_xdepth : (streamEncryptTo (v.withBlk B) T.fn).x86_64Depth ≤ 24 := by
  have e := T.xd
  have d := B.decXd
  simp only [init, streamInit, streamAad, streamEncrypt, streamEncryptTo, streamBlocksTo, streamDecrypt, ghash1, absorbHead, absorbWhole, absorbTail, absorb, absorbPad, padTail, flush, lens, cryptHead, cryptWhole, cryptTail, cryptTailG, crypt, cryptAl, j0hash, j0, firstFlush, streamText, streamTextP, streamLoad, streamSmall, streamHead, headPart, partWith, streamNext, streamBlocks, streamBlocksP, blocksCall, oneAad, copyLoop, xorLoop, xorLoopG, minLen, j012, initState, Code.x86_64Depth, X86_64.Instr.frameBytes, List.length_cons, List.length_nil, GcmImpl.withBlk, GcmImpl.callees,
    v.ctr.noStack, v.key.noStack, v.gh.noStack, Nat.max_le, ↓reduceIte, Bool.false_eq_true]
  omega_using [e]

/-- `streamEncryptTo` meets `vg_aes_gcm_stream_encrypt`'s contract for a key
context of kind `M`, as `streamEncrypt` does. -/
theorem streamEncryptTo_correct (s : State) (hs : (Proof.AesGcm.streamEncryptX86_64M M).pre s) :
    ∃ t s', Exec isa (streamEncryptTo (v.withBlk B) T.fn) s t s' ∧ abiPreserved s s' ∧
      Proof.AesGcm.streamEncryptX86_64.post s s' := by
  obtain ⟨t, s', he, hg, hp⟩ := streamEncryptMP_wp v B (fun L => sealCall_callOk L T) hs
  exact ⟨t, s', he, abiPreserved_of_exec (streamEncryptTo_mx v B T) he hg, hp⟩

/-- `streamEncryptTo` in constant time, as `streamEncrypt`. -/
theorem streamEncryptTo_ct :
    ConstantTime isa (Proof.AesGcm.streamEncryptX86_64M M).pre Proof.AesGcm.streamEncryptX86_64.pub
      (streamEncryptTo (v.withBlk B) T.fn) :=
  ct_of_rel fun _ _ hp hp' hq => streamP_rel v B true (fun L => sealCall_callOk L T) (fun L => sealCall_callRel L T)
    hp.1 hp.2 hp'.1 hp'.2 hq

end

/-- `streamEncryptTo` on a key context of 16 prepared powers, in its stack
argument's scratch frame, meets the contract `streamEncrypt`'s does. -/
theorem streamEncryptToPrepared16_framed (v : GcmImpl) (B : BlkFn CtxMode.prepared16)
    (T : BlocksTo.SealFn CtxMode.prepared16) :
    Verified X86_64.target
      (Impl.StackScratch.X86_64.withStackArgScratch 2584 1 (streamEncryptTo (v.withBlk B) T.fn))
      (Proof.AesGcm.streamEncryptPrepared16RoundsContract X86_64.abi 2608) :=
  streamEncryptPrepared16Code_framed
    (streamEncryptPrepared16Code_verified (streamEncryptTo_correct v B T) (streamEncryptTo_ct v B T))
    (streamEncryptTo_spSafe v B T) (streamEncryptTo_xdepth v B T)
theorem streamEncryptToPrepared16_savedFramed (v : GcmImpl) (B : BlkFn CtxMode.prepared16)
    (T : BlocksTo.SealFn CtxMode.prepared16) :
    Verified X86_64.target
      (Impl.Save.X86_64.withSaveArgScratch 2592 1 (streamEncryptTo (v.withBlk B) T.fn))
      (Proof.AesGcm.streamEncryptPrepared16RoundsContract X86_64.abi 2624) :=
  streamEncryptPrepared16Code_savedFramed
    (streamEncryptPrepared16Code_verified (streamEncryptTo_correct v B T) (streamEncryptTo_ct v B T))
    (streamEncryptTo_spSafe v B T) (streamEncryptTo_xdepth v B T)

/-- `streamEncryptTo` on a key context of 48 prepared powers, as
`streamEncryptToPrepared16_framed`. -/
theorem streamEncryptToPrepared_framed (v : GcmImpl) (B : BlkFn CtxMode.prepared)
    (T : BlocksTo.SealFn CtxMode.prepared) :
    Verified X86_64.target
      (Impl.StackScratch.X86_64.withStackArgScratch 2584 1 (streamEncryptTo (v.withBlk B) T.fn))
      (Proof.AesGcm.streamEncryptPreparedRoundsContract X86_64.abi 2608) :=
  streamEncryptPreparedCode_framed
    (streamEncryptPreparedCode_verified (streamEncryptTo_correct v B T) (streamEncryptTo_ct v B T))
    (streamEncryptTo_spSafe v B T) (streamEncryptTo_xdepth v B T)

theorem streamEncryptToPrepared_savedFramed (v : GcmImpl) (B : BlkFn CtxMode.prepared)
    (T : BlocksTo.SealFn CtxMode.prepared) :
    Verified X86_64.target
      (Impl.Save.X86_64.withSaveArgScratch 2592 1 (streamEncryptTo (v.withBlk B) T.fn))
      (Proof.AesGcm.streamEncryptPreparedRoundsContract X86_64.abi 2624) :=
  streamEncryptPreparedCode_savedFramed
    (streamEncryptPreparedCode_verified (streamEncryptTo_correct v B T) (streamEncryptTo_ct v B T))
    (streamEncryptTo_spSafe v B T) (streamEncryptTo_xdepth v B T)

end VG.Proof.AesGcm.X86_64
