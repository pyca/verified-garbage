module

public import VerifiedGarbage.Proof.AesGcm.Flag
public import VerifiedGarbage.Proof.AesGcm.RoundsTo
public import VerifiedGarbage.Proof.AesGcm.X86_64.OpenTo.Fn
public import VerifiedGarbage.Proof.ChaCha20Poly1305.X86_64.Gather.LoopCT
public import VerifiedGarbage.Proof.Framework.Contract
public import VerifiedGarbage.Proof.Gcm.PrecomputedContract
public import VerifiedGarbage.Proof.Gcm.PreparedPowers
import VerifiedGarbage.Proof.Aes.X86_64.CodeLit
import VerifiedGarbage.Proof.Aes.X86_64.Lit
import VerifiedGarbage.Proof.AesGcm.ScratchPrepared
import VerifiedGarbage.Proof.AesGcm.ScratchPrepared16
import VerifiedGarbage.Proof.AesGcm.X86_64.Arith
import VerifiedGarbage.Proof.AesGcm.X86_64.Env
import VerifiedGarbage.Proof.AesGcm.X86_64.Run
import VerifiedGarbage.Proof.AesSiv.X86_64.Verified
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Sig
import VerifiedGarbage.Proof.Framework.SigEval
import VerifiedGarbage.Proof.Framework.X86_64.Lit
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
import VerifiedGarbage.Proof.Framework.X86_64.RelCT
import VerifiedGarbage.Proof.Framework.X86_64.Sse
meta import VerifiedGarbage.Impl.AesGcm.X86_64.OpenTo
meta import VerifiedGarbage.Impl.ChaCha20Poly1305.X86_64.SealGather
meta import VerifiedGarbage.Proof.AesGcm.X86_64.OpenTo.Fn
meta import VerifiedGarbage.Proof.AesGcm.X86_64.Run
meta import VerifiedGarbage.Proof.ChaCha20Poly1305.X86_64.Gather.LoopCT
meta import VerifiedGarbage.Proof.Framework.AddrArith
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.Range
meta import VerifiedGarbage.Proof.Framework.RegSetOrder
meta import VerifiedGarbage.Proof.Framework.X86_64.Exec
meta import VerifiedGarbage.Proof.Framework.X86_64.Lit
meta import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
meta import VerifiedGarbage.Proof.Framework.X86_64.RelCT
meta import VerifiedGarbage.Proof.Framework.X86_64.Sse

/-!
# AES-GCM decryption out of place, by a copy, x86-64: constant time

Untrusted: everything here is checked by Lean. Two runs whose arguments,
stack pointer and leak agree (`toPub`) leak the same trace, related piece
by piece from the states the correctness proof describes (`Eq2`,
`Gather/LoopCT.lean`): the frame is pushed and popped at `rsp`, the same in
both runs (`rel_frame`); the entry, the call's arguments and `wipe`'s are
read at `rsp`, and the copy and `wipe`'s loop run on `src`, `dst` and `len`
(the taint analysis from those registers); the call is constant time by its
callee's contract, whose public data (its arguments and whether it
succeeds, `Ready.leak`) agree (`call_rel`); and both runs take the same
branches after it: whether the tag is right is our leak, and `len` is
public (`after_rel`).
-/

@[expose] public section

set_option linter.unusedSimpArgs false

namespace VG.Proof.AesGcm.X86_64.OpenTo

open VG VG.X86_64 VG.X86_64.RegUpd
open VG.Impl.AesGcm.X86_64.OpenTo (frameRegs entry callRegs stArg callArgs wipeArgs wipeBody wipe after openTo)
open VG.Proof.ChaCha20Poly1305.X86_64.Gather (Eq2 TT rel_seq rel_regs rel_skip rel_ite ct_of)
open VG.Proof.Gcm.X86_64.Stitch (CtxMode)
open VG.Impl.ChaCha20Poly1305.X86_64.SealGather (Width)
open VG.Proof.AesGcm (arg)

/-- A frame, from two runs of its body from the states its push leaves. -/
theorem rel_frame {rs : List Reg} {r : Reg} {k : Nat} {body : Prog isa} {σ₁ σ₂ : State}
    (hsp : σ₁.gpr .rsp = σ₂.gpr .rsp) (hb : RelCT isa (Eq2 (pushed rs σ₁) (pushed rs σ₂)) body TT) :
    RelCT isa (Eq2 σ₁ σ₂) (.frame (.push rs) body (.pop r k)) TT :=
  RelCT.frame (fun _ _ h => by obtain ⟨rfl, rfl⟩ := h; exact hsp)
    (hb.mono (fun _ _ ⟨s₁, s₂, ⟨e₁, e₂⟩, hx, hy⟩ => by subst e₁ e₂; exact ⟨hx, hy⟩) fun _ _ h => h)

theorem entry_taint : ∃ h, (taint.check (Taint.ofRegs [.rsp]) (.block entry) h).isSome = true :=
  ⟨_, by taint_decide⟩

theorem copy_taint (w : Width) : ∃ h, (taint.check (Taint.ofRegs [.rsi, .rdi, .rcx])
    (Impl.ChaCha20Poly1305.X86_64.SealGather.copyBytes w) h).isSome = true := by
  cases w
  · exact ⟨_, by taint_decide⟩
  · exact ⟨_, by taint_decide⟩
  · exact ⟨_, by taint_decide⟩

theorem callArgs_taint : ∃ h, (taint.check (Taint.ofRegs [.rsp]) callArgs h).isSome = true :=
  ⟨_, by taint_decide⟩

theorem test_taint : ∃ h, (taint.check (Taint.ofRegs []) (.block [.alu32 .test .rax (.reg .rax)]) h).isSome = true :=
  ⟨_, by taint_decide⟩

theorem wipeArgs_taint : ∃ h, (taint.check (Taint.ofRegs [.rsp]) (.block wipeArgs) h).isSome = true :=
  ⟨_, by taint_decide⟩

theorem zeroLoop_taint : ∃ h, (taint.check (Taint.ofRegs [.rdi, .rcx, .r10]) (.loop (.block wipeBody) .ne) h).isSome
    = true :=
  ⟨_, by taint_decide⟩

/-- Whether the call failed, from what it left. -/
theorem Called.zero {s z : State} (hz : Called s z) : ((z.gpr .rax).setWidth 32 == 0) = (res s).isNone := by
  have ho := hz.out
  revert ho
  generalize res s = o
  cases o with
  | some pt => intro ho; rw [ho.1]; rfl
  | none => intro ho; rw [ho]; rfl

theorem hPe {σ₁ σ₂ : State} (hq : toPub σ₁ σ₂) : P σ₁ = P σ₂ := by
  obtain ⟨-, -, -, -, -, -, qsp, -⟩ := hq
  simp only [P, Bs, qsp]

section
variable {M : CtxMode} {σ₁ σ₂ : State} (h₁ : Lay M σ₁) (h₂ : Lay M σ₂) (hq : toPub σ₁ σ₂)
include h₁ h₂ hq

theorem resSome : (res σ₁).isSome = (res σ₂).isSome := by
  obtain ⟨-, -, -, -, -, -, -, -, ql, -⟩ := hq
  have r₁ := h₁.pre.rounds
  have r₂ := h₂.pre.rounds
  simp only [toLeak, r₁, r₂, not_true_eq_false, ↓reduceIte, List.cons.injEq, and_true] at ql
  revert ql
  cases (res σ₁).isSome <;> cases (res σ₂).isSome <;> simp

/-- The call, in two runs ready for it with the same public arguments. -/
theorem call_rel (F : OpenFn M) {c₁ c₂ : State} (hc₁ : Ready σ₁ c₁) (hc₂ : Ready σ₂ c₂) :
    RelCT isa (Eq2 c₁ c₂) (.call F.fn.name F.fn.code) TT := by
  obtain ⟨qdi, qsi, qdx, qcx, q8, q9, qsp, qa, ql, qm⟩ := hq
  have a1 := qa 1 (by decide)
  have a2 := qa 2 (by decide)
  have a4 := qa 4 (by decide)
  have a5 := qa 5 (by decide)
  have hP := hPe ⟨qdi, qsi, qdx, qcx, q8, q9, qsp, qa, ql, qm⟩
  have hrd : rdC M σ₂ = rdC M σ₁ := by
    simp only [rdC, kR, nR, aR, tR, K, Nn, NL, Ad, AL, Tg, TL, qdi, qdx, qcx, q8, q9, a4, a5, hP]
  have hwr : wrC σ₂ = wrC σ₁ := by simp only [wrC, dR, Dst, L, a1, a2]
  obtain ⟨cp₁, cv₁, cw₁⟩ := hc₁.callPre h₁
  obtain ⟨cp₂, cv₂, cw₂⟩ := hc₂.callPre h₂
  have hx₂ : xS M σ₂ c₂ = c₂.callEntry.withRegions (rdC M σ₁) (wrC σ₁) := by rw [← hrd, ← hwr]
  have xa₁ := hc₁.xa h₁
  have xa₂ := hc₂.xa h₂
  have lk₁ := hc₁.leak h₁
  have lk₂ := hc₂.leak h₂
  rw [hx₂] at cp₂ xa₂ lk₂
  rw [hrd, hwr] at cv₂
  rw [hwr] at cw₂
  have g₁ (r : Reg) (hr : r ≠ .rsp) : (xS M σ₁ c₁).gpr r = c₁.gpr r := xgpr_eq hr
  have g₂ (r : Reg) (hr : r ≠ .rsp) : (c₂.callEntry.withRegions (rdC M σ₁) (wrC σ₁)).gpr r = c₂.gpr r := by
    rw [State.withRegions_gpr, State.callEntry_gpr _ hr]
  refine (RelCT.call F.ok F.ct (rdC M σ₁) (wrC σ₁) fun x y ⟨e₁, e₂⟩ => ?_).mono (fun a b h => h) fun _ _ h => h
  subst e₁ e₂
  refine ⟨cp₁, cp₂, ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, fun i hi => ?_⟩, by rw [lk₁, lk₂, ql],
    by simp only [State.withRegions_mxcsr, State.callEntry_mxcsr, hc₁.mx, hc₂.mx, qm]⟩, cv₁, cw₁, cv₂, cw₂,
    by rw [hc₁.rsp, hc₂.rsp, hP]⟩
  · rw [g₁ _ (by decide), g₂ _ (by decide), hc₁.rdi, hc₂.rdi, K, K, qdi]
  · rw [g₁ _ (by decide), g₂ _ (by decide), hc₁.rsi, hc₂.rsi, qsi]
  · rw [g₁ _ (by decide), g₂ _ (by decide), hc₁.rdx, hc₂.rdx, Nn, Nn, qdx]
  · rw [g₁ _ (by decide), g₂ _ (by decide), hc₁.rcx, hc₂.rcx, qcx]
  · rw [g₁ _ (by decide), g₂ _ (by decide), hc₁.r8, hc₂.r8, Ad, Ad, q8]
  · rw [g₁ _ (by decide), g₂ _ (by decide), hc₁.r9, hc₂.r9, q9]
  · rw [State.withRegions_gpr, State.withRegions_gpr, State.callEntry_rsp, State.callEntry_rsp, hc₁.rsp, hc₂.rsp,
      hP]
  · obtain ⟨b₀, b₁, b₂, b₃⟩ := xa₁
    obtain ⟨c₀, c₁', c₂', c₃⟩ := xa₂
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega_using [hi]
    rcases this with rfl | rfl | rfl | rfl
    · rw [b₀, c₀, Dst, Dst, a2]
    · rw [b₁, c₁', a1]
    · rw [b₂, c₂', Tg, Tg, a4]
    · rw [b₃, c₃, a5]

/-- After the call, in two runs that it left as they should. -/
theorem after_rel {z₁ z₂ : State} (hz₁ : Called σ₁ z₁) (hz₂ : Called σ₂ z₂) :
    RelCT isa (Eq2 z₁ z₂) after TT := by
  obtain ⟨qdi, qsi, qdx, qcx, q8, q9, qsp, qa, ql, qm⟩ := hq
  have hP := hPe ⟨qdi, qsi, qdx, qcx, q8, q9, qsp, qa, ql, qm⟩
  have hres := resSome h₁ h₂ ⟨qdi, qsi, qdx, qcx, q8, q9, qsp, qa, ql, qm⟩
  have a1 := qa 1 (by decide)
  have a2 := qa 2 (by decide)
  have tw (z : State) : ∃ t, runBlock isa [.alu32 .test .rax (.reg .rax)] z = some t ∧
      t.zf = some ((z.gpr .rax).setWidth 32 == 0) ∧ t.gpr = z.gpr ∧ t.mem = z.mem ∧ t.rd = z.rd ∧ t.wr = z.wr ∧
      t.mxcsr = z.mxcsr :=
    ⟨arithFlags z ((z.gpr .rax).setWidth 32 &&& (z.gpr .rax).setWidth 32) false false, by xrun [],
      by simp [zf_arithFlags, BitVec.and_self], rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨t₁, run₁, zf₁, g₁, m₁, rd₁, wr₁, mx₁⟩ := tw z₁
  obtain ⟨t₂, run₂, zf₂, g₂, m₂, rd₂, wr₂, mx₂⟩ := tw z₂
  have hc (s z t : State) (hz : Called s z) (g : t.gpr = z.gpr) (m : t.mem = z.mem) (rd : t.rd = z.rd)
      (wr : t.wr = z.wr) (mx : t.mxcsr = z.mxcsr) : Called s t :=
    ⟨by rw [g, m]; exact hz.out, m ▸ hz.frame, fun r hr hsp => by rw [g]; exact hz.cs r hr hsp,
      by rw [g]; exact hz.rsp, rd.trans hz.rd, wr.trans hz.wr, by rw [mx]; exact hz.mx⟩
  have ht₁ := hc _ _ _ hz₁ g₁ m₁ rd₁ wr₁ mx₁
  have ht₂ := hc _ _ _ hz₂ g₂ m₂ rd₂ wr₂ mx₂
  refine rel_seq (rel_regs [] (by simp) test_taint) (WP.of_runBlock (Q := fun u => u = t₁) ⟨t₁, run₁, rfl⟩)
    (WP.of_runBlock (Q := fun u => u = t₂) ⟨t₂, run₂, rfl⟩) fun u₁ u₂ e₁ e₂ => ?_
  subst e₁ e₂
  have ev₁ : isa.eval .e u₁ = some (res σ₁).isNone := by simp only [eval, zf₁, hz₁.zero]
  have hn : (res σ₂).isNone = (res σ₁).isNone := by
    revert hres
    generalize res σ₁ = o₁
    generalize res σ₂ = o₂
    cases o₁ <;> cases o₂ <;> simp
  have ev₂ : isa.eval .e u₂ = some (res σ₁).isNone := by simp only [eval, zf₂, hz₂.zero, hn]
  refine rel_ite ev₁ ev₂ (fun _ => ?_) fun _ => rel_skip
  -- `wipe`, from the same public arguments.
  refine rel_seq (rel_regs [.rsp] (by simp [ht₁.rsp, ht₂.rsp, hP]) wipeArgs_taint) (wipeArgs_wp h₁ ht₁)
    (wipeArgs_wp h₂ ht₂) fun w₁ w₂ hw₁ hw₂ => ?_
  have hL : L σ₁ = L σ₂ := by simp only [L, a1]
  refine rel_ite (b := decide (0 = L σ₁)) (by simp only [eval, hw₁.zf]) (by simp only [eval, hw₂.zf, hL])
    (fun _ => rel_skip) fun _ => rel_regs [.rdi, .rcx, .r10] ?_ zeroLoop_taint
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨by rw [hw₁.rdi, hw₂.rdi, Dst, Dst, a2], by rw [hw₁.rcx, hw₂.rcx, hL], by rw [hw₁.r10, hw₂.r10]⟩

end

theorem openTo_rel (w : Width) {M : CtxMode} (F : OpenFn M) {σ₁ σ₂ : State} (p₁ : ToPre M σ₁)
    (p₂ : ToPre M σ₂) (hq : toPub σ₁ σ₂) : RelCT isa (Eq2 σ₁ σ₂) (openTo w F.fn) TT := by
  have h₁ := lay p₁
  have h₂ := lay p₂
  have hP := hPe hq
  obtain ⟨qdi, qsi, qdx, qcx, q8, q9, qsp, qa, ql, qm⟩ := hq
  have a0 := qa 0 (by decide)
  have a1 := qa 1 (by decide)
  have a2 := qa 2 (by decide)
  refine rel_frame qsp ?_
  -- The entry.
  refine rel_seq (rel_regs [.rsp] (by simp only [List.mem_singleton, forall_eq, hP, OpenTo.hP]) entry_taint)
    (entered_wp h₁) (entered_wp h₂) fun e₁ e₂ he₁ he₂ => ?_
  -- The copy.
  refine rel_seq (rel_regs [.rsi, .rdi, .rcx] ?_ (copy_taint w)) (copied_wp w h₁ he₁) (copied_wp w h₂ he₂)
    fun c₁ c₂ hc₁ hc₂ => ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨by rw [he₁.rsi, he₂.rsi, Src, Src, a0], by rw [he₁.rdi, he₂.rdi, Dst, Dst, a2],
      by rw [he₁.rcx, he₂.rcx, a1]⟩
  -- The call's arguments.
  refine rel_seq (rel_regs [.rsp] (by simp [hc₁.rsp, hc₂.rsp, hP]) callArgs_taint) (ready_wp h₁ hc₁)
    (ready_wp h₂ hc₂) fun r₁ r₂ hr₁ hr₂ => ?_
  -- The call, by its callee's contract, then what follows it.
  have hq : toPub σ₁ σ₂ := ⟨qdi, qsi, qdx, qcx, q8, q9, qsp, qa, ql, qm⟩
  exact rel_seq (call_rel h₁ h₂ hq F hr₁ hr₂) (called_wp F h₁ hr₁) (called_wp F h₂ hr₂)
    fun z₁ z₂ hz₁ hz₂ => after_rel h₁ h₂ hq hz₁ hz₂

theorem openTo_ct (w : Width) {M : CtxMode} (F : OpenFn M) :
    ConstantTime isa (toK M).pre (toK M).pub (openTo w F.fn) :=
  ct_of fun _ _ p₁ p₂ hq => openTo_rel w F p₁ p₂ hq

end VG.Proof.AesGcm.X86_64.OpenTo

end

-- separate module: the proof, which needs none of the variants' instances (`Instances.lean`), so that a change to them does not rebuild it

/-!
# AES-GCM decryption out of place, by a copy, x86-64: `Verified`

Untrusted: everything here is checked by Lean. The code's static facts (no
load of `mxcsr`, `rsp` written only in its frame, 2728 bytes of stack: its
frame of 88 and the call's), and, for a flagged key context, the contract
`Flag.openToFlaggedRoundsContract` on this target, with 2728 bytes of stack,
which the one the proof is written against (`toK`) implies (`flagged_implies`,
`openToFlagged_verified`). On the key context of `vg_aes_gcm_init`,
`vg_aes_gcm_open_to` decrypts in one pass (`OpenToSplit`).
-/

@[expose] public section

set_option linter.unusedSimpArgs false

namespace VG.Proof.AesGcm.X86_64.OpenTo

open VG VG.X86_64
open VG.Impl.AesGcm.X86_64 (Fn)
open VG.Impl.AesGcm.X86_64.OpenTo (openTo)
open VG.Proof.Gcm.X86_64.Stitch (CtxMode)
open VG.Impl.ChaCha20Poly1305.X86_64.SealGather (Width)
open VG.Proof.AesSiv.X86_64 (filter_true' filter_false' filterMap_some' filterMap_none' pairFacts_ro)

/-! ## The code -/

theorem openTo_spAll (w : Width) (f : Fn) (h : f.code.all (fun i => !X86_64.isa.writesSp i) = true) :
    (openTo w f).all (fun i => !X86_64.isa.writesSp i) = true := by
  simp only [openTo, Impl.AesGcm.X86_64.OpenTo.callArgs, Impl.AesGcm.X86_64.OpenTo.after,
    Impl.AesGcm.X86_64.OpenTo.wipe, Code.all, h, Bool.true_and, Bool.and_true]
  cases w <;> decide +kernel

/-! ## The contracts -/

theorem stackArgs_six (s : State) : List.map (stackArg s) (List.range 6) =
    [stackArg s 0, stackArg s 1, stackArg s 2, stackArg s 3, stackArg s 4, stackArg s 5] := rfl

/-! ## Satisfiability -/

/-- A state satisfying the precondition of `vg_aes_gcm_open_to`: no nonce,
additional data, text or tag; `src`, `dst` and `tag` at `0x4000`, `0x5000`
and `0x6000`. -/
def toSat : State where
  gpr r := match r with
    | .rdi => 0x1000 | .rsi => 10 | .rdx => 0x2000 | .r8 => 0x3000 | .rsp => 0x9000 | _ => 0
  cf := none
  zf := none
  sf := none
  of := none
  mem a := if 0x9000 ≤ a.toNat then
    (if a = 0x9009 then 0x40 else if a = 0x9019 then 0x50 else if a = 0x9029 then 0x60 else 0) else 0
  rd := [⟨0x1000, 256⟩, ⟨0x2000, 0⟩, ⟨0x3000, 0⟩, ⟨0x4000, 0⟩, ⟨0x6000, 0⟩, ⟨0x9008, 48⟩]
  wr := [⟨0x5000, 0⟩]

/-- The key context at `0x1000` is below the stack arguments. -/
theorem ctx_low {i : Nat} (hi : i < 128 * 8) : ¬ (0x9000 ≤ (0x1000 + BitVec.ofNat 64 i : Addr).toNat) := by
  have h : (0x1000 : Addr).toNat = 4096 := rfl
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := i) (by omega_using [hi]), h]
  omega_using [hi]

/-! ## On the prepared key context whose powers are present -/

theorem toPre_flagged {t : Nat} {s : State} (h : (Proof.AesGcm.Flag.openToFlaggedRoundsContract t X86_64.abi 2728).pre s) :
    ToPre (CtxMode.flaggedT t) s := by
  sig_pre [Proof.AesGcm.Flag.openToFlaggedRoundsContract, Spec.Gcm.openToPreparedSig, Proof.Gcm.wide_words, Proof.AesGcm.Flag.openToFlaggedPre, X86_64.abi, X86_64.argRegs,
    stackArgs_six, List.append_eq] at h
  rw [Sig.pairFacts, Sig.pairFacts, Sig.pairFacts, pairFacts_ro _ (by simp)] at h
  simp only [List.map_append, List.filter_append, List.filter_map, List.map_map, List.filterMap_append,
    List.filterMap_map, List.map_cons, List.map_nil, List.filter_cons, List.filter_nil, Function.comp_def,
    Bool.not_false, Bool.false_eq_true, ite_true, ite_false, filter_true', filter_false', filterMap_some',
    filterMap_none', List.map_id', Sig.conj_cons, Sig.conj_append, Sig.conj_map, Bool.cond_false, Bool.cond_true,
    List.filterMap_cons, List.filterMap_nil, List.append_nil, List.nil_append, Sig.conj, Bool.true_or, Bool.or_true,
    Bool.false_or, Bool.or_false, List.cons_append, List.singleton_append, Sig.descRegion] at h
  obtain ⟨w₁, w₂, rd, wr, ⟨kd, nd, ad, sd, dt, da⟩, rk, rn, ra, rs, rdd, rt, rarg, bk, bn, ba, bs, bd, bt, barg,
    wk, wn, wa, ws, wd, wt, ro, dl, hpw⟩ := h
  rw [dl] at wr kd nd ad sd dt da rdd bd wd
  exact ⟨rd, wr, kd, nd, ad, sd, dt, da, rk, rn, ra, rs, rdd, rt, rarg, bk, bn, ba, bs, bd, bt, barg, wk, wn, wa,
    ws, wd, wt, w₁, w₂, ro, dl, ⟨hpw.1, hpw.2.1, hpw.2.2.1, hpw.2.2.2.1⟩⟩

theorem toPost_flagged {t : Nat} {s s' : State} (h : toPost s s') :
    (Proof.AesGcm.Flag.openToFlaggedRoundsContract t X86_64.abi 2728).post s s' := by
  sig_post [Proof.AesGcm.Flag.openToFlaggedRoundsContract, Spec.Gcm.openToPreparedSig, Proof.Gcm.wide_words, Proof.AesGcm.openToRoundsPost, X86_64.abi, X86_64.argRegs,
    stackArgs_six, List.append_eq]
  exact fun _ => h

theorem toPub_flagged {t : Nat} {s₁ s₂ : State} (hp : (Proof.AesGcm.Flag.openToFlaggedRoundsContract t X86_64.abi 2728).pub s₁ s₂) :
    toPub s₁ s₂ := by
  sig_pub_keep [Proof.AesGcm.Flag.openToFlaggedRoundsContract, Spec.Gcm.openToPreparedSig, Proof.Gcm.wide_words, Spec.Gcm.openToLeak, X86_64.abi, X86_64.argRegs,
    stackArgs_six, List.append_eq] at hp
  simp only [List.getD_cons_succ, List.getD_cons_zero, Sig.descRegion] at hp
  obtain ⟨q₇, hm, hl, q₁, q₂, q₃, q₄, q₅, q₆, a₀, a₁, a₂, a₃, a₄, a₅⟩ := hp
  refine ⟨q₁, q₂, q₃, q₄, q₅, q₆, q₇, fun i hi => ?_, hl, hm⟩
  match i, hi with
  | 0, _ => exact a₀
  | 1, _ => exact a₁
  | 2, _ => exact a₂
  | 3, _ => exact a₃
  | 4, _ => exact a₄
  | 5, _ => exact a₅
  | n + 6, h => exact absurd h (by omega_using [])

theorem ctx_lowF {i : Nat} (hi : i < 129 * 8) : ¬ (0x9000 ≤ (0x1000 + BitVec.ofNat 64 i : Addr).toNat) := by
  have h : (0x1000 : Addr).toNat = 4096 := rfl
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := i) (by omega_using [hi]), h]
  omega_using [hi]

/-- `toSat`, with a prepared key context of 1032 bytes. -/
def toSatF : State :=
  { toSat with
    mem := fun a => if a = 0x1400 then 48 else toSat.mem a
    rd := [⟨0x1000, 1032⟩, ⟨0x2000, 0⟩, ⟨0x3000, 0⟩, ⟨0x4000, 0⟩, ⟨0x6000, 0⟩, ⟨0x9008, 48⟩] }

theorem toSatF_pre {t : Nat} (ht : t ≤ 48) : ∃ s, (Proof.AesGcm.Flag.openToFlaggedRoundsContract t X86_64.abi 2728).pre s := by
  refine ⟨toSatF, ?_⟩
  sig_pre [Proof.AesGcm.Flag.openToFlaggedRoundsContract, Spec.Gcm.openToPreparedSig, Proof.Gcm.wide_words,
    Proof.AesGcm.Flag.openToFlaggedPre, X86_64.abi, X86_64.argRegs, stackArgs_six, List.append_eq, toSatF, toSat, stackArg,
    stackArgAddr, Mem.readW, Mem.read]
  sig_and_intros
  all_goals first
    | rfl
    | decide
    | exact Region.disjoint_of_sep (by decide)
    | exact Proof.AesGcm.Flag.flaggedPowers_of_zeroMem ht
        (fun _ hi => by simp only [Proof.AesGcm.Flag.ctx_ne1024 hi, ctx_lowF (Nat.lt_of_lt_of_le hi (by decide)), ite_false])
        (by decide)

theorem flagged_implies {t : Nat} (ht : t ≤ 48) :
    (toK (CtxMode.flaggedT t)).Implies (Proof.AesGcm.Flag.openToFlaggedRoundsContract t X86_64.abi 2728) :=
  ⟨fun _ h => toPre_flagged h, fun _ _ _ h => toPost_flagged h, fun _ _ _ _ h => toPub_flagged h, toSatF_pre ht⟩

/-- `vg_aes_gcm_open_to_prepared`'s code on a context whose powers are present,
calling `vg_aes_gcm_open_prepared`. -/
theorem openToFlagged_verified {t : Nat} (ht : t ≤ 48) (w : Width) (F : OpenFn (CtxMode.flaggedT t)) :
    Verified X86_64.target (openTo w F.fn) (Proof.AesGcm.Flag.openToFlaggedRoundsContract t X86_64.abi 2728) :=
  Verified.of_correct (k := toK (CtxMode.flaggedT t)) (fun _ hs => by obtain ⟨t, s', he, ha, hp⟩ := openTo_wp w F hs; exact ⟨t, s', he, ha, hp⟩) (openTo_ct w F) (flagged_implies ht)

end VG.Proof.AesGcm.X86_64.OpenTo
