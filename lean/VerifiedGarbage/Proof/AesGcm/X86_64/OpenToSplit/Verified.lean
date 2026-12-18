module

public import VerifiedGarbage.Impl.StackScratch.X86_64
public import VerifiedGarbage.Impl.Save.X86_64ArgScratch
public import VerifiedGarbage.Proof.AesGcm.Flag
public import VerifiedGarbage.Proof.AesGcm.ScratchOpenTo
public import VerifiedGarbage.Proof.AesGcm.X86_64.OpenTo.Verified
public import VerifiedGarbage.Proof.AesGcm.X86_64.OpenToSplit.Fn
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
import VerifiedGarbage.Proof.Framework.EntryBranch
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Sig
import VerifiedGarbage.Proof.Framework.SigEval
import VerifiedGarbage.Proof.Framework.X86_64.Lit
import VerifiedGarbage.Proof.Framework.X86_64.Reduce
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
import VerifiedGarbage.Proof.Framework.X86_64.RelCT
import VerifiedGarbage.Proof.Framework.X86_64.StackArgScratch
import VerifiedGarbage.Proof.Framework.X86_64.SaveArgsScratch
meta import VerifiedGarbage.Impl.AesGcm.X86_64.OpenTo
meta import VerifiedGarbage.Impl.AesGcm.X86_64.OpenToSplit
meta import VerifiedGarbage.Proof.AesGcm.X86_64.OpenTo.Verified
meta import VerifiedGarbage.Proof.AesGcm.X86_64.OpenToSplit.Fn
meta import VerifiedGarbage.Proof.AesGcm.X86_64.Run
meta import VerifiedGarbage.Proof.Framework.AddrArith
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.Range
meta import VerifiedGarbage.Proof.Framework.RegSetOrder
meta import VerifiedGarbage.Proof.Framework.X86_64.Exec
meta import VerifiedGarbage.Proof.Framework.X86_64.Lit
meta import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
meta import VerifiedGarbage.Proof.Framework.X86_64.RelCT

/-!
# AES-GCM decryption out of place, in one pass, x86-64: constant time

Untrusted: everything here is checked by Lean. Two runs whose arguments,
stack pointer and leak agree (`toPubS`) leak the same trace, as
`open_to`'s (`OpenTo/CT.lean`): the frame is pushed and popped at `rsp`
(`OpenTo.rel_frame`); the call's arguments and `wipe`'s are read at `rsp`;
the call is constant time by its callee's contract, whose public data (its
arguments and whether it succeeds, `Ready.leak`) agree (`call_rel`); and
both runs take the same branches after it (`after_rel`).
-/

@[expose] public section

set_option linter.unusedSimpArgs false

namespace VG.Proof.AesGcm.X86_64.OpenToSplit

open VG VG.X86_64 VG.X86_64.RegUpd
open VG.Impl.AesGcm.X86_64.OpenTo (frameRegs wipeArgs wipeBody wipe after)
open VG.Impl.AesGcm.X86_64.OpenToSplit (callArgs openToSplit)
open VG.Proof.AesGcm.X86_64.OpenTo (K Nn Ad Src L Dst Tg res kR nR aR sR dR tR toLeak rel_frame test_taint
  wipeArgs_taint zeroLoop_taint)
open VG.Proof.ChaCha20Poly1305.X86_64.Gather (Eq2 TT rel_seq rel_regs rel_skip rel_ite ct_of)
open VG.Proof.Gcm.X86_64.Stitch (CtxMode)
open VG.Proof.AesGcm (arg)

theorem callArgs_taint : ∃ h, (taint.check (Taint.ofRegs [.rsp]) callArgs h).isSome = true :=
  ⟨_, by taint_decide⟩

/-- Whether the call failed, from what it left. -/
theorem Called.zero {s z : State} (hz : Called s z) : ((z.gpr .rax).setWidth 32 == 0) = (res s).isNone := by
  have ho := hz.out
  revert ho
  generalize res s = o
  cases o with
  | some pt => intro ho; rw [ho.1]; rfl
  | none => intro ho; rw [ho]; rfl

theorem hPe {σ₁ σ₂ : State} (hq : toPubS σ₁ σ₂) : P σ₁ = P σ₂ := by
  obtain ⟨⟨-, -, -, -, -, -, qsp, -⟩, -⟩ := hq
  simp only [P, Bs, qsp]

section
variable {M : CtxMode} {σ₁ σ₂ : State} (h₁ : Lay M σ₁) (h₂ : Lay M σ₂) (hq : toPubS σ₁ σ₂)
include h₁ h₂ hq

theorem resSome : (res σ₁).isSome = (res σ₂).isSome := by
  obtain ⟨-, ql⟩ := hq
  have r₁ := h₁.pre.rounds
  have r₂ := h₂.pre.rounds
  simp only [toLeak, r₁, r₂, not_true_eq_false, ↓reduceIte, List.cons.injEq, and_true] at ql
  revert ql
  cases (res σ₁).isSome <;> cases (res σ₂).isSome <;> simp

/-- The call, in two runs ready for it with the same public arguments. -/
theorem call_rel (F : OpenSplitFn M) {c₁ c₂ : State} (hc₁ : Ready σ₁ c₁) (hc₂ : Ready σ₂ c₂) :
    RelCT isa (Eq2 c₁ c₂) (.call F.fn.name F.fn.code) TT := by
  have hP := hPe hq
  obtain ⟨⟨qdi, qsi, qdx, qcx, q8, q9, qsp, qa⟩, ql⟩ := hq
  have a0 := qa 0 (by decide)
  have a1 := qa 1 (by decide)
  have a2 := qa 2 (by decide)
  have a4 := qa 4 (by decide)
  have a5 := qa 5 (by decide)
  have a6 := qa 6 (by decide)
  have hrd : rdC M σ₂ = rdC M σ₁ := by
    simp only [rdC, kR, nR, aR, tR, sR, K, Nn, OpenTo.NL, Ad, OpenTo.AL, Tg, OpenTo.TL, OpenTo.Src, L, qdi, qdx, qcx, q8, q9,
      a0, a1, a4, a5, hP]
  have hwr : wrC σ₂ = wrC σ₁ := by simp only [wrC, dR, wR, Wk, Dst, L, a1, a2, a6]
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
  have g₁ (r : Reg) (hr : r ≠ .rsp) (ha : r ≠ .rax) : (xS M σ₁ c₁).gpr r = σ₁.gpr r :=
    (xgpr_eq hr).trans (hc₁.infr.gpr r ha hr)
  have g₂ (r : Reg) (hr : r ≠ .rsp) (ha : r ≠ .rax) :
      (c₂.callEntry.withRegions (rdC M σ₁) (wrC σ₁)).gpr r = σ₂.gpr r := by
    rw [State.withRegions_gpr, State.callEntry_gpr _ hr]; exact hc₂.infr.gpr r ha hr
  refine (RelCT.call F.ok F.ct (rdC M σ₁) (wrC σ₁) fun x y ⟨e₁, e₂⟩ => ?_).mono (fun a b h => h) fun _ _ h => h
  subst e₁ e₂
  refine ⟨cp₁, cp₂, ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, fun i hi => ?_⟩, by rw [lk₁, lk₂, ql]⟩, cv₁, cw₁, cv₂, cw₂,
    by rw [hc₁.infr.rsp, hc₂.infr.rsp, hP]⟩
  · rw [g₁ _ (by decide) (by decide), g₂ _ (by decide) (by decide), qdi]
  · rw [g₁ _ (by decide) (by decide), g₂ _ (by decide) (by decide), qsi]
  · rw [g₁ _ (by decide) (by decide), g₂ _ (by decide) (by decide), qdx]
  · rw [g₁ _ (by decide) (by decide), g₂ _ (by decide) (by decide), qcx]
  · rw [g₁ _ (by decide) (by decide), g₂ _ (by decide) (by decide), q8]
  · rw [g₁ _ (by decide) (by decide), g₂ _ (by decide) (by decide), q9]
  · rw [State.withRegions_gpr, State.withRegions_gpr, State.callEntry_rsp, State.callEntry_rsp, hc₁.infr.rsp,
      hc₂.infr.rsp, hP]
  · obtain ⟨b₀, b₁, b₂, b₃, b₄, b₅, b₆⟩ := xa₁
    obtain ⟨c₀, c₁', c₂', c₃, c₄, c₅, c₆⟩ := xa₂
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega_using [hi]
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [b₀, c₀, Dst, Dst, a2]
    · rw [b₁, c₁', a1]
    · rw [b₂, c₂', Tg, Tg, a4]
    · rw [b₃, c₃, a5]
    · rw [b₄, c₄, OpenTo.Src, OpenTo.Src, a0]
    · rw [b₅, c₅, a1]
    · rw [b₆, c₆, Wk, Wk, a6]

/-- After the call, in two runs that it left as they should. -/
theorem after_rel {z₁ z₂ : State} (hz₁ : Called σ₁ z₁) (hz₂ : Called σ₂ z₂) :
    RelCT isa (Eq2 z₁ z₂) after TT := by
  have hP := hPe hq
  have hres := resSome h₁ h₂ hq
  obtain ⟨⟨-, -, -, -, -, -, -, qa⟩, -⟩ := hq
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

theorem openToSplit_rel {M : CtxMode} (F : OpenSplitFn M) {σ₁ σ₂ : State} (p₁ : ToPreS M σ₁)
    (p₂ : ToPreS M σ₂) (hq : toPubS σ₁ σ₂) : RelCT isa (Eq2 σ₁ σ₂) (openToSplit F.fn) TT := by
  have h₁ := lay p₁
  have h₂ := lay p₂
  have hP := hPe hq
  refine rel_frame hq.1.2.2.2.2.2.2.1 ?_
  -- The call's arguments.
  refine rel_seq (rel_regs [.rsp] (by simp only [List.mem_singleton, forall_eq, OpenToSplit.hP, hP]) callArgs_taint)
    (ready_wp h₁ (pushed_inFrame h₁)) (ready_wp h₂ (pushed_inFrame h₂)) fun r₁ r₂ hr₁ hr₂ => ?_
  -- The call, by its callee's contract, then what follows it.
  exact rel_seq (call_rel h₁ h₂ hq F hr₁ hr₂) (called_wp F h₁ hr₁) (called_wp F h₂ hr₂)
    fun z₁ z₂ hz₁ hz₂ => after_rel h₁ h₂ hq hz₁ hz₂

theorem openToSplit_ct {M : CtxMode} (F : OpenSplitFn M) :
    ConstantTime isa (toSK M).pre (toSK M).pub (openToSplit F.fn) :=
  ct_of fun _ _ p₁ p₂ hq => openToSplit_rel F p₁ p₂ hq

end VG.Proof.AesGcm.X86_64.OpenToSplit

end

-- separate module: the proof, which needs none of the variants' instances (`Instances.lean`), so that a change to them does not rebuild it

/-!
# AES-GCM decryption out of place, in one pass, x86-64: `Verified`

Untrusted: everything here is checked by Lean. `openToSplit` meets the contracts
of `Proof/AesGcm/RoundsTo.lean` for prepared key contexts with a working
space appended (`Proof/AesGcm/ScratchOpenTo.lean`) and 152 bytes of stack
(its frame of 88, the call's return address and the 56 bytes of
`vg_aes_gcm_open_split`), and so, in a frame of 2624 bytes holding its
working space (`Verified.stackArgScratch`), those contracts with 2776 bytes
of stack (`openToSplitFlagged_framed`). `openToSel` chooses on entry between
`open_to` by a copy (`OpenTo.openToFlagged_verified`, 2728 bytes) and that
frame (`Verified.entryBranch`): the comparison of `len` with the threshold
writes only `rax` and the flags, which no contract reads (`Same`), and leaks
only the address of `len`; the branch depends only on `len`, which is public
(`openToSelFlagged_verified`). For a key
context of `vg_aes_gcm_init`, `vg_aes_gcm_open_to` is that frame whatever the
length (`openToSplitBase_framed`).
-/

@[expose] public section

set_option linter.unusedSimpArgs false

namespace VG.Proof.AesGcm.X86_64.OpenToSplit

open VG VG.X86_64 VG.X86_64.RegUpd
open VG.Proof.Gcm.X86_64.Stitch (CtxMode)
open VG.Proof.AesSiv.X86_64 (filter_true' filter_false' filterMap_some' filterMap_none' pairFacts_ro)

theorem stackArgs_seven (s : State) : List.map (stackArg s) (List.range 7) =
    [stackArg s 0, stackArg s 1, stackArg s 2, stackArg s 3, stackArg s 4, stackArg s 5, stackArg s 6] := rfl

theorem sx_ofNat {n : Nat} (h : n < 2 ^ 31) : (BitVec.ofNat 32 n).signExtend 64 = BitVec.ofNat 64 n := by
  have hm : (BitVec.ofNat 32 n).msb = false := by
    rw [BitVec.msb_eq_decide]; simp only [BitVec.toNat_ofNat, decide_eq_false_iff_not]; omega_using [h]
  rw [BitVec.signExtend_eq_setWidth_of_msb_false hm]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega_using [h]

/-- The comparison of `len` with `thr`. -/
theorem entry_run {thr : Nat} (hT : thr < 2 ^ 31) (s : State)
    (hin : InRegions (s.rd ++ s.wr) (stackArgAddr s 1) 8) :
    ∃ u, execBlock isa (Impl.AesGcm.X86_64.OpenToSplit.cmpLen thr) s = some (u, [.addr (stackArgAddr s 1)]) ∧
      (∀ r, r ≠ .rax → u.gpr r = s.gpr r) ∧ u.mem = s.mem ∧ u.rd = s.rd ∧ u.wr = s.wr ∧ u.mxcsr = s.mxcsr ∧
      eval .ae u = some (decide (thr ≤ (stackArg s 1).toNat)) := by
  have ea : s.ea (Impl.AesGcm.X86_64.at_ .rsp 16) = stackArgAddr s 1 := rfl
  refine ⟨?u, ?h1, ?h2, ?h3, ?h4, ?h5, ?h6, ?h7⟩
  case h1 => simp [execBlock, Impl.AesGcm.X86_64.OpenToSplit.cmpLen, reduceExec, readSrc, ea, hin, addrs, srcAddrs,
    State.load64, execAlu]; rfl
  case h3 => rfl
  case h4 => rfl
  case h5 => rfl
  case h6 => rfl
  case h2 => intro r hr; simp [gpr_arithFlags, gpr_setReg, hr]
  case h7 =>
    simp only [eval, cf_arithFlags, gpr_setReg, ↓reduceIte, sx_ofNat hT, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show thr < 2 ^ 64 by omega_using [hT]), Option.map_some, ← decide_not, Nat.not_lt]
    rfl

/-! ## The code -/

theorem openToSplit_spAll (f : Impl.AesGcm.X86_64.Fn) (h : f.code.all (fun i => !X86_64.isa.writesSp i) = true) :
    (Impl.AesGcm.X86_64.OpenToSplit.openToSplit f).all (fun i => !X86_64.isa.writesSp i) = true := by
  simp only [Impl.AesGcm.X86_64.OpenToSplit.openToSplit, Impl.AesGcm.X86_64.OpenToSplit.callArgs,
    Impl.AesGcm.X86_64.OpenTo.after, Impl.AesGcm.X86_64.OpenTo.wipe, Code.all, h, Bool.true_and, Bool.and_true]
  decide +kernel

theorem openToSplit_xdepth (f : Impl.AesGcm.X86_64.Fn) (h : f.code.x86_64Depth ≤ 56) :
    (Impl.AesGcm.X86_64.OpenToSplit.openToSplit f).x86_64Depth ≤ 152 := by
  simp only [Impl.AesGcm.X86_64.OpenToSplit.openToSplit, Impl.AesGcm.X86_64.OpenToSplit.callArgs,
    Impl.AesGcm.X86_64.OpenTo.after, Impl.AesGcm.X86_64.OpenTo.wipe, Code.x86_64Depth, X86_64.Instr.frameBytes,
    List.length_cons, List.length_nil, Nat.max_le]
  omega_using [h]

theorem openToSel_spAll (thr : Nat) (w : Impl.ChaCha20Poly1305.X86_64.SealGather.Width) (f fS : Impl.AesGcm.X86_64.Fn)
    (h : f.code.all (fun i => !X86_64.isa.writesSp i) = true)
    (hS : fS.code.all (fun i => !X86_64.isa.writesSp i) = true) :
    (Impl.AesGcm.X86_64.OpenToSplit.openToSel thr w f fS).all (fun i => !X86_64.isa.writesSp i) = true := by
  simp only [Impl.AesGcm.X86_64.OpenToSplit.openToSel, Code.iteCold, Code.all,
    X86_64.withStackArgScratch_spSafe (openToSplit_spAll fS hS), OpenTo.openTo_spAll w f h, Bool.and_true]
  rfl

/-! ## Choosing by length -/

/-- `u` is `s` but for `rax` and the flags. -/
structure Same (s u : State) : Prop where
  gpr : ∀ r, r ≠ .rax → u.gpr r = s.gpr r
  mem : u.mem = s.mem
  rd : u.rd = s.rd
  wr : u.wr = s.wr
  mx : u.mxcsr = s.mxcsr

theorem Same.saa {s u : State} (h : Same s u) (i : Nat) : stackArgAddr u i = stackArgAddr s i := by
  simp only [stackArgAddr, h.gpr .rsp (by decide)]

theorem Same.sa {s u : State} (h : Same s u) (i : Nat) : stackArg u i = stackArg s i := by
  simp only [stackArg, h.saa, h.mem]

theorem Same.abi {s u s' : State} (h : Same s u) (a : abiPreserved u s') : abiPreserved s s' :=
  ⟨fun r hr => by rw [a.1 r hr, h.gpr r (by rintro rfl; simp [calleeSaved] at hr)],
    by rw [← h.gpr .rsp (by decide), a.2.1, h.mem], by rw [a.2.2, h.mx]⟩

/-! ## With 16 prepared powers -/

theorem toPre_base {s : State} (h : (Proof.AesGcm.openToScratchContract X86_64.abi 152).pre s) :
    ToPreS CtxMode.base s := by
  sig_pre [Proof.AesGcm.openToScratchContract, Proof.AesGcm.openToScratchSig,
    Spec.Gcm.openToPre, X86_64.abi, X86_64.argRegs, stackArgs_seven, List.append_eq] at h
  rw [Sig.pairFacts, Sig.pairFacts, Sig.pairFacts, Sig.pairFacts, pairFacts_ro _ (by simp)] at h
  simp only [List.map_append, List.filter_append, List.filter_map, List.map_map, List.filterMap_append,
    List.filterMap_map, List.map_cons, List.map_nil, List.filter_cons, List.filter_nil, Function.comp_def,
    Bool.not_false, Bool.false_eq_true, ite_true, ite_false, filter_true', filter_false', filterMap_some',
    filterMap_none', List.map_id', Sig.conj_cons, Sig.conj_append, Sig.conj_map, Bool.cond_false, Bool.cond_true,
    List.filterMap_cons, List.filterMap_nil, List.append_nil, List.nil_append, Sig.conj, Bool.true_or, Bool.or_true,
    Bool.false_or, Bool.or_false, List.cons_append, List.singleton_append, Sig.descRegion] at h
  obtain ⟨w₁, w₂, rd, wr, ⟨kd, kw, nd, nw, ad, aw, sd, sw, dt, dw, da, tw, wa'⟩, rk, rn, ra, rs, rdd, rt, rw, -,
    bk, bn, ba, bs, bd, bt, bw, barg, wk, wn, wa, ws, wd, wt, ww, ro, dl⟩ := h
  rw [dl] at wr kd nd ad sd dt da dw rdd bd wd
  exact ⟨rd, wr, kd, nd, ad, sd, dt, da, kw, nw, aw, sw, tw, dw, wa', rk, rn, ra, rs, rdd, rt, rw, bk, bn, ba, bs,
    bd, bt, bw, barg, wk, wn, wa, ws, wd, wt, ww, w₁, w₂, ro, dl, trivial⟩

/-! ## For a key context of `vg_aes_gcm_init` -/

theorem toPost_base {s s' : State} (h : OpenTo.toPost s s') :
    (Proof.AesGcm.openToScratchContract X86_64.abi 152).post s s' := by
  sig_post [Proof.AesGcm.openToScratchContract, Proof.AesGcm.openToScratchSig,
    Proof.AesGcm.openToRoundsPost, X86_64.abi, X86_64.argRegs, stackArgs_seven, List.append_eq]
  exact fun _ => h

theorem toPub_base {s₁ s₂ : State} (hp : (Proof.AesGcm.openToScratchContract X86_64.abi 152).pub s₁ s₂) :
    toPubS s₁ s₂ := by
  sig_pub [Proof.AesGcm.openToScratchContract, Proof.AesGcm.openToScratchSig, Spec.Gcm.openToLeak,
    X86_64.abi, X86_64.argRegs, stackArgs_seven, List.append_eq] at hp
  simp only [List.getD_cons_succ, List.getD_cons_zero, Sig.descRegion] at hp
  obtain ⟨q₇, hl, q₁, q₂, q₃, q₄, q₅, q₆, a₀, a₁, a₂, a₃, a₄, a₅, a₆⟩ := hp
  refine ⟨⟨q₁, q₂, q₃, q₄, q₅, q₆, q₇, fun i hi => ?_⟩, hl⟩
  match i, hi with
  | 0, _ => exact a₀
  | 1, _ => exact a₁
  | 2, _ => exact a₂
  | 3, _ => exact a₃
  | 4, _ => exact a₄
  | 5, _ => exact a₅
  | 6, _ => exact a₆
  | n + 7, h => exact absurd h (by omega_using [])

/-- A state satisfying the precondition of `openToSplit`: `OpenTo.toSat`, with
`work` at `0x7000`. -/
def toSatSB : State where
  gpr r := match r with
    | .rdi => 0x1000 | .rsi => 10 | .rdx => 0x2000 | .r8 => 0x3000 | .rsp => 0x9000 | _ => 0
  cf := none
  zf := none
  sf := none
  of := none
  mem a := if 0x9000 ≤ a.toNat then
    (if a = 0x9009 then 0x40 else if a = 0x9019 then 0x50 else if a = 0x9029 then 0x60 else
      if a = 0x9039 then 0x70 else 0) else 0
  rd := [⟨0x1000, 256⟩, ⟨0x2000, 0⟩, ⟨0x3000, 0⟩, ⟨0x4000, 0⟩, ⟨0x6000, 0⟩, ⟨0x9008, 56⟩]
  wr := [⟨0x5000, 0⟩, ⟨0x7000, 2560⟩]

theorem toSatSB_pre : ∃ s, (Proof.AesGcm.openToScratchContract X86_64.abi 152).pre s := by
  refine ⟨toSatSB, ?_⟩
  sig_pre [Proof.AesGcm.openToScratchContract, Proof.AesGcm.openToScratchSig,
    Spec.Gcm.openToPre, X86_64.abi, X86_64.argRegs, stackArgs_seven, List.append_eq, toSatSB, stackArg, stackArgAddr, Mem.readW, Mem.read]
  sig_and_intros
  all_goals first
    | rfl
    | decide
    | exact Region.disjoint_of_sep (by decide)
    | exact Proof.AesGcm.preparedPowersRepr_of_zeroMem fun _ hi => by simp only [OpenTo.ctx_low hi, ite_false]

theorem base_implies :
    (toSK CtxMode.base).Implies (Proof.AesGcm.openToScratchContract X86_64.abi 152) :=
  ⟨fun _ h => toPre_base h, fun _ _ _ h => toPost_base h, fun _ _ _ _ h => toPub_base h, toSatSB_pre⟩

/-- `openToSplit`, calling an instance of `vg_aes_gcm_open_split` for a prepared
key context, with its working space as an argument. -/
theorem openToSplitBase_core (F : OpenSplitFn CtxMode.base) :
    Verified X86_64.target (Impl.AesGcm.X86_64.OpenToSplit.openToSplit F.fn)
      (Proof.AesGcm.openToScratchContract X86_64.abi 152) :=
  Verified.of_correct (k := toSK CtxMode.base)
    (fun _ hs => by obtain ⟨t, s', he, ha, hp⟩ := openToSplit_wp F hs; exact ⟨t, s', he, ha, hp⟩) (openToSplit_ct F)
    base_implies

theorem toSatB2776_pre : ∃ s, (Proof.AesGcm.openToRoundsContract X86_64.abi 2776).pre s := by
  refine ⟨OpenTo.toSat, ?_⟩
  sig_pre [Proof.AesGcm.openToRoundsContract, Spec.Gcm.openToSig,
    Spec.Gcm.openToPre, X86_64.abi, X86_64.argRegs, OpenTo.stackArgs_six, List.append_eq, OpenTo.toSat,
    OpenTo.toSat, stackArg, stackArgAddr, Mem.readW, Mem.read]
  sig_and_intros
  all_goals first
    | rfl
    | decide
    | exact Region.disjoint_of_sep (by decide)
    | exact Proof.AesGcm.preparedPowersRepr_of_zeroMem fun _ hi => by simp only [OpenTo.ctx_low hi, ite_false]

/-- `openToSplit` in its frame of 2624 bytes, holding its working space. -/
theorem openToSplitBase_framed (F : OpenSplitFn CtxMode.base) :
    Verified X86_64.target
      (Impl.StackScratch.X86_64.withStackArgScratch 2624 6 (Impl.AesGcm.X86_64.OpenToSplit.openToSplit F.fn))
      (Proof.AesGcm.openToRoundsContract X86_64.abi 2776) :=
  X86_64.Verified.stackArgScratchPre (hpostOut := Proof.AesGcm.openToRoundsPostBaseOut_local _ _ (fun _ _ _ _ _ _ _ _ _ _ _ _ _ h => h.2)) (sig := Spec.Gcm.openToSig) (nm := "work") (e := .u64)
    (n := 320) (pre := Spec.Gcm.openToPre X86_64.abi.ptrBits)
    (post := Proof.AesGcm.openToRoundsPost X86_64.abi.ptrBits) (wa := true) (stack := 152)
    (leak := some (Spec.Gcm.openToLeak X86_64.abi.ptrBits)) (bytes := 2624) (openToSplitBase_core F)
    (by decide) (by decide) (by decide) (openToSplit_spAll F.fn F.spAll) (openToSplit_xdepth F.fn F.xd)
    (Proof.AesGcm.openToPre_local _) (Proof.AesGcm.openToRoundsPostBase_local _) toSatB2776_pre
    (hleak := Proof.AesGcm.openToLeakBase_local _)

theorem toSatB2792_pre : ∃ s, (Proof.AesGcm.openToRoundsContract X86_64.abi 2792).pre s := by
  refine ⟨OpenTo.toSat, ?_⟩
  sig_pre [Proof.AesGcm.openToRoundsContract, Spec.Gcm.openToSig,
    Spec.Gcm.openToPre, X86_64.abi, X86_64.argRegs, OpenTo.stackArgs_six, List.append_eq, OpenTo.toSat,
    OpenTo.toSat, stackArg, stackArgAddr, Mem.readW, Mem.read]
  sig_and_intros
  all_goals first
    | rfl
    | decide
    | exact Region.disjoint_of_sep (by decide)
    | exact Proof.AesGcm.preparedPowersRepr_of_zeroMem fun _ hi => by simp only [OpenTo.ctx_low hi, ite_false]

/-- `openToSplit` in a frame that saves `rbp`, holding its working space. -/
theorem openToSplitBase_savedFramed (F : OpenSplitFn CtxMode.base) :
    Verified X86_64.target
      (Impl.Save.X86_64.withSaveArgScratch 2632 6 (Impl.AesGcm.X86_64.OpenToSplit.openToSplit F.fn))
      (Proof.AesGcm.openToRoundsContract X86_64.abi 2792) :=
  X86_64.Verified.saveArgScratchPre (hpostOut := Proof.AesGcm.openToRoundsPostBaseOut_local _ _ (fun _ _ _ _ _ _ _ _ _ _ _ _ _ h => h.2)) (sig := Spec.Gcm.openToSig) (nm := "work") (e := .u64)
    (n := 320) (pre := Spec.Gcm.openToPre X86_64.abi.ptrBits)
    (post := Proof.AesGcm.openToRoundsPost X86_64.abi.ptrBits) (wa := true) (stack := 152)
    (leak := some (Spec.Gcm.openToLeak X86_64.abi.ptrBits)) (bytes := 2632) (openToSplitBase_core F)
    (by decide) (by decide) (by decide) (openToSplit_spAll F.fn F.spAll) (openToSplit_xdepth F.fn F.xd)
    (Proof.AesGcm.openToPre_local _) (Proof.AesGcm.openToRoundsPostBase_local _) toSatB2792_pre
    (hleak := Proof.AesGcm.openToLeakBase_local _)

/-! ## On the prepared key context whose powers are present -/

theorem toPre_flaggedS {t : Nat} {s : State} (h : (Proof.AesGcm.Flag.openToFlaggedScratchContract t X86_64.abi 152).pre s) :
    ToPreS (CtxMode.flaggedT t) s := by
  sig_pre [Proof.AesGcm.Flag.openToFlaggedScratchContract, Proof.AesGcm.Flag.openToFlaggedScratchSig,
    Proof.AesGcm.Flag.openToFlaggedPre, X86_64.abi, X86_64.argRegs, stackArgs_seven, List.append_eq] at h
  rw [Sig.pairFacts, Sig.pairFacts, Sig.pairFacts, Sig.pairFacts, pairFacts_ro _ (by simp)] at h
  simp only [List.map_append, List.filter_append, List.filter_map, List.map_map, List.filterMap_append,
    List.filterMap_map, List.map_cons, List.map_nil, List.filter_cons, List.filter_nil, Function.comp_def,
    Bool.not_false, Bool.false_eq_true, ite_true, ite_false, filter_true', filter_false', filterMap_some',
    filterMap_none', List.map_id', Sig.conj_cons, Sig.conj_append, Sig.conj_map, Bool.cond_false, Bool.cond_true,
    List.filterMap_cons, List.filterMap_nil, List.append_nil, List.nil_append, Sig.conj, Bool.true_or, Bool.or_true,
    Bool.false_or, Bool.or_false, List.cons_append, List.singleton_append, Sig.descRegion] at h
  obtain ⟨w₁, w₂, rd, wr, ⟨kd, kw, nd, nw, ad, aw, sd, sw, dt, dw, da, tw, wa'⟩, rk, rn, ra, rs, rdd, rt, rw, -,
    bk, bn, ba, bs, bd, bt, bw, barg, wk, wn, wa, ws, wd, wt, ww, ro, dl, hpw⟩ := h
  rw [dl] at wr kd nd ad sd dt da dw rdd bd wd
  exact ⟨rd, wr, kd, nd, ad, sd, dt, da, kw, nw, aw, sw, tw, dw, wa', rk, rn, ra, rs, rdd, rt, rw, bk, bn, ba, bs,
    bd, bt, bw, barg, wk, wn, wa, ws, wd, wt, ww, w₁, w₂, ro, dl, ⟨hpw.1, hpw.2.1, hpw.2.2.1, hpw.2.2.2.1⟩⟩

theorem toPost_flaggedS {t : Nat} {s s' : State} (h : OpenTo.toPost s s') :
    (Proof.AesGcm.Flag.openToFlaggedScratchContract t X86_64.abi 152).post s s' := by
  sig_post [Proof.AesGcm.Flag.openToFlaggedScratchContract, Proof.AesGcm.Flag.openToFlaggedScratchSig,
    Proof.AesGcm.openToRoundsPost, X86_64.abi, X86_64.argRegs, stackArgs_seven, List.append_eq]
  exact fun _ => h

theorem toPub_flaggedS {t : Nat} {s₁ s₂ : State} (hp : (Proof.AesGcm.Flag.openToFlaggedScratchContract t X86_64.abi 152).pub s₁ s₂) :
    toPubS s₁ s₂ := by
  sig_pub [Proof.AesGcm.Flag.openToFlaggedScratchContract, Proof.AesGcm.Flag.openToFlaggedScratchSig, Spec.Gcm.openToLeak,
    X86_64.abi, X86_64.argRegs, stackArgs_seven, List.append_eq] at hp
  simp only [List.getD_cons_succ, List.getD_cons_zero, Sig.descRegion] at hp
  obtain ⟨q₇, hl, q₁, q₂, q₃, q₄, q₅, q₆, a₀, a₁, a₂, a₃, a₄, a₅, a₆⟩ := hp
  refine ⟨⟨q₁, q₂, q₃, q₄, q₅, q₆, q₇, fun i hi => ?_⟩, hl⟩
  match i, hi with
  | 0, _ => exact a₀
  | 1, _ => exact a₁
  | 2, _ => exact a₂
  | 3, _ => exact a₃
  | 4, _ => exact a₄
  | 5, _ => exact a₅
  | 6, _ => exact a₆
  | n + 7, h => exact absurd h (by omega_using [])

/-- A state satisfying the precondition of `openToSplit`, with `work` at
`0x7000`. -/
def toSatSF : State where
  gpr r := match r with
    | .rdi => 0x1000 | .rsi => 10 | .rdx => 0x2000 | .r8 => 0x3000 | .rsp => 0x9000 | _ => 0
  cf := none
  zf := none
  sf := none
  of := none
  mem a := if a = 0x1400 then 48 else if 0x9000 ≤ a.toNat then
    (if a = 0x9009 then 0x40 else if a = 0x9019 then 0x50 else if a = 0x9029 then 0x60 else
      if a = 0x9039 then 0x70 else 0) else 0
  rd := [⟨0x1000, 1032⟩, ⟨0x2000, 0⟩, ⟨0x3000, 0⟩, ⟨0x4000, 0⟩, ⟨0x6000, 0⟩, ⟨0x9008, 56⟩]
  wr := [⟨0x5000, 0⟩, ⟨0x7000, 2560⟩]

theorem toSatSF_pre {t : Nat} (ht : t ≤ 48) : ∃ s, (Proof.AesGcm.Flag.openToFlaggedScratchContract t X86_64.abi 152).pre s := by
  refine ⟨toSatSF, ?_⟩
  sig_pre [Proof.AesGcm.Flag.openToFlaggedScratchContract, Proof.AesGcm.Flag.openToFlaggedScratchSig,
    Proof.AesGcm.Flag.openToFlaggedPre, X86_64.abi, X86_64.argRegs, stackArgs_seven, List.append_eq, toSatSF, stackArg, stackArgAddr, Mem.readW, Mem.read]
  sig_and_intros
  all_goals first
    | rfl
    | decide
    | exact Region.disjoint_of_sep (by decide)
    | exact Proof.AesGcm.Flag.flaggedPowers_of_zeroMem ht
        (fun _ hi => by simp only [Proof.AesGcm.Flag.ctx_ne1024 hi, OpenTo.ctx_lowF (Nat.lt_of_lt_of_le hi (by decide)), ite_false])
        (by decide)

theorem flaggedS_implies {t : Nat} (ht : t ≤ 48) :
    (toSK (CtxMode.flaggedT t)).Implies (Proof.AesGcm.Flag.openToFlaggedScratchContract t X86_64.abi 152) :=
  ⟨fun _ h => toPre_flaggedS h, fun _ _ _ h => toPost_flaggedS h, fun _ _ _ _ h => toPub_flaggedS h, toSatSF_pre ht⟩

/-- `openToSplit`, calling an instance of `vg_aes_gcm_open_split` for a prepared
key context, with its working space as an argument. -/
theorem openToSplitFlagged_core {t : Nat} (ht : t ≤ 48) (F : OpenSplitFn (CtxMode.flaggedT t)) :
    Verified X86_64.target (Impl.AesGcm.X86_64.OpenToSplit.openToSplit F.fn)
      (Proof.AesGcm.Flag.openToFlaggedScratchContract t X86_64.abi 152) :=
  Verified.of_correct (k := toSK (CtxMode.flaggedT t))
    (fun _ hs => by obtain ⟨t, s', he, ha, hp⟩ := openToSplit_wp F hs; exact ⟨t, s', he, ha, hp⟩) (openToSplit_ct F)
    (flaggedS_implies ht)

/-! ## In its frame -/

theorem toSatF2776_pre {t : Nat} (ht : t ≤ 48) : ∃ s, (Proof.AesGcm.Flag.openToFlaggedRoundsContract t X86_64.abi 2776).pre s := by
  refine ⟨OpenTo.toSatF, ?_⟩
  sig_pre [Proof.AesGcm.Flag.openToFlaggedRoundsContract, Spec.Gcm.openToPreparedSig, Proof.Gcm.wide_words,
    Proof.AesGcm.Flag.openToFlaggedPre, X86_64.abi, X86_64.argRegs, OpenTo.stackArgs_six, List.append_eq, OpenTo.toSatF,
    OpenTo.toSat, stackArg, stackArgAddr, Mem.readW, Mem.read]
  sig_and_intros
  all_goals first
    | rfl
    | decide
    | exact Region.disjoint_of_sep (by decide)
    | exact Proof.AesGcm.Flag.flaggedPowers_of_zeroMem ht
        (fun _ hi => by simp only [Proof.AesGcm.Flag.ctx_ne1024 hi, OpenTo.ctx_lowF (Nat.lt_of_lt_of_le hi (by decide)), ite_false])
        (by decide)

/-- `openToSplit` in its frame of 2624 bytes, holding its working space. -/
theorem openToSplitFlagged_framed {t : Nat} (ht : t ≤ 48) (F : OpenSplitFn (CtxMode.flaggedT t)) :
    Verified X86_64.target
      (Impl.StackScratch.X86_64.withStackArgScratch 2624 6 (Impl.AesGcm.X86_64.OpenToSplit.openToSplit F.fn))
      (Proof.AesGcm.Flag.openToFlaggedRoundsContract t X86_64.abi 2776) :=
  X86_64.Verified.stackArgScratchPre (hpostOut := Proof.AesGcm.Flag.openToFlaggedRoundsPostOut_local _ _ (fun _ _ _ _ _ _ _ _ _ _ _ _ _ h => h.2.1)) (sig := Spec.Gcm.openToPreparedSig) (nm := "work") (e := .u64)
    (n := 320) (pre := Proof.AesGcm.Flag.openToFlaggedPre t X86_64.abi.ptrBits)
    (post := Proof.AesGcm.openToRoundsPost X86_64.abi.ptrBits) (wa := true) (stack := 152)
    (leak := some (Spec.Gcm.openToLeak X86_64.abi.ptrBits)) (bytes := 2624) (openToSplitFlagged_core ht F)
    (by decide) (by decide) (by decide) (openToSplit_spAll F.fn F.spAll) (openToSplit_xdepth F.fn F.xd)
    (Proof.AesGcm.Flag.openToFlaggedPre_local t _) (Proof.AesGcm.Flag.openToFlaggedRoundsPost_local _) (toSatF2776_pre ht)
    (hleak := Proof.AesGcm.Flag.openToFlaggedLeak_local _)

/-! ## Choosing by length -/

/-- What `open_to`'s contract with 2776 bytes of stack gives of `OpenTo.toK`'s
precondition, with 2728. -/
theorem toPre2776_flagged {t : Nat} {s : State} (h : (Proof.AesGcm.Flag.openToFlaggedRoundsContract t X86_64.abi 2776).pre s) :
    OpenTo.ToPre (CtxMode.flaggedT t) s := by
  sig_pre [Proof.AesGcm.Flag.openToFlaggedRoundsContract, Spec.Gcm.openToPreparedSig, Proof.Gcm.wide_words,
    Proof.AesGcm.Flag.openToFlaggedPre, X86_64.abi, X86_64.argRegs, OpenTo.stackArgs_six, List.append_eq] at h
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
  have sb := Offset.sub_below (s.gpr .rsp) (a := 2728) (n := 2728) (b := 2776) (m := 2776) (by omega_using []) (by omega_using [])
  exact ⟨rd, wr, kd, nd, ad, sd, dt, da, rk, rn, ra, rs, rdd, rt, rarg, bk.sub_left sb, bn.sub_left sb,
    ba.sub_left sb, bs.sub_left sb, bd.sub_left sb, bt.sub_left sb, barg.sub_left sb, wk, wn, wa, ws, wd, wt,
    by omega_using [w₁], w₂, ro, dl, ⟨hpw.1, hpw.2.1, hpw.2.2.1, hpw.2.2.2.1⟩⟩

theorem toPub2776_flagged {t : Nat} {s₁ s₂ : State}
    (hp : (Proof.AesGcm.Flag.openToFlaggedRoundsContract t X86_64.abi 2776).pub s₁ s₂) : OpenTo.toPub s₁ s₂ := by
  sig_pub_keep [Proof.AesGcm.Flag.openToFlaggedRoundsContract, Spec.Gcm.openToPreparedSig, Proof.Gcm.wide_words,
    Spec.Gcm.openToLeak, X86_64.abi, X86_64.argRegs, OpenTo.stackArgs_six, List.append_eq] at hp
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

theorem pre2776_congrF {t : Nat} {s u : State} (h : Same s u)
    (hs : (Proof.AesGcm.Flag.openToFlaggedRoundsContract t X86_64.abi 2776).pre s) :
    (Proof.AesGcm.Flag.openToFlaggedRoundsContract t X86_64.abi 2776).pre u := by
  sig_pre [Proof.AesGcm.Flag.openToFlaggedRoundsContract, Spec.Gcm.openToPreparedSig, Proof.Gcm.wide_words,
    Proof.AesGcm.Flag.openToFlaggedPre, X86_64.abi, X86_64.argRegs, OpenTo.stackArgs_six, List.append_eq] at hs ⊢
  simp only [h.sa, h.saa, h.gpr .rdi (by decide), h.gpr .rsi (by decide), h.gpr .rdx (by decide),
    h.gpr .rcx (by decide), h.gpr .r8 (by decide), h.gpr .r9 (by decide), h.gpr .rsp (by decide), h.mem, h.rd, h.wr]
  exact hs

theorem post2776_congrF {t : Nat} {s u s' : State} (h : Same s u)
    (q : (Proof.AesGcm.Flag.openToFlaggedRoundsContract t X86_64.abi 2776).post u s') :
    (Proof.AesGcm.Flag.openToFlaggedRoundsContract t X86_64.abi 2776).post s s' := by
  sig_post [Proof.AesGcm.Flag.openToFlaggedRoundsContract, Spec.Gcm.openToPreparedSig, Proof.Gcm.wide_words,
    Proof.AesGcm.openToRoundsPost, X86_64.abi, X86_64.argRegs, OpenTo.stackArgs_six, List.append_eq] at q ⊢
  simp only [h.sa, h.gpr .rdi (by decide), h.gpr .rsi (by decide), h.gpr .rdx (by decide),
    h.gpr .rcx (by decide), h.gpr .r8 (by decide), h.gpr .r9 (by decide), h.mem] at q
  exact q

theorem pub2776_congrF {t : Nat} {s u s' u' : State} (h : Same s u) (h' : Same s' u')
    (q : (Proof.AesGcm.Flag.openToFlaggedRoundsContract t X86_64.abi 2776).pub s s') :
    (Proof.AesGcm.Flag.openToFlaggedRoundsContract t X86_64.abi 2776).pub u u' := by
  sig_pub_keep [Proof.AesGcm.Flag.openToFlaggedRoundsContract, Spec.Gcm.openToPreparedSig, Proof.Gcm.wide_words,
    Spec.Gcm.openToLeak, X86_64.abi, X86_64.argRegs, OpenTo.stackArgs_six, List.append_eq] at q ⊢
  simp only [h.sa, h.saa, h.gpr .rdi (by decide), h.gpr .rsi (by decide), h.gpr .rdx (by decide),
    h.gpr .rcx (by decide), h.gpr .r8 (by decide), h.gpr .r9 (by decide), h.gpr .rsp (by decide), h.mem,
    h'.sa, h'.saa, h'.gpr .rdi (by decide), h'.gpr .rsi (by decide), h'.gpr .rdx (by decide),
    h'.gpr .rcx (by decide), h'.gpr .r8 (by decide), h'.gpr .r9 (by decide), h'.gpr .rsp (by decide), h'.mem, h.mx, h'.mx]
  exact q

theorem pre_narrowF {t : Nat} {s : State} (h : (Proof.AesGcm.Flag.openToFlaggedRoundsContract t X86_64.abi 2776).pre s) :
    (Proof.AesGcm.Flag.openToFlaggedRoundsContract t X86_64.abi 2728).pre s := by
  sig_pre [Proof.AesGcm.Flag.openToFlaggedRoundsContract, Spec.Gcm.openToPreparedSig, Proof.Gcm.wide_words,
    Proof.AesGcm.Flag.openToFlaggedPre, X86_64.abi, X86_64.argRegs, OpenTo.stackArgs_six, List.append_eq] at h ⊢
  rw [Sig.pairFacts, Sig.pairFacts, Sig.pairFacts, pairFacts_ro _ (by simp)] at h ⊢
  simp only [List.map_append, List.filter_append, List.filter_map, List.map_map, List.filterMap_append,
    List.filterMap_map, List.map_cons, List.map_nil, List.filter_cons, List.filter_nil, Function.comp_def,
    Bool.not_false, Bool.false_eq_true, ite_true, ite_false, filter_true', filter_false', filterMap_some',
    filterMap_none', List.map_id', Sig.conj_cons, Sig.conj_append, Sig.conj_map, Bool.cond_false, Bool.cond_true,
    List.filterMap_cons, List.filterMap_nil, List.append_nil, List.nil_append, Sig.conj, Bool.true_or, Bool.or_true,
    Bool.false_or, Bool.or_false, List.cons_append, List.singleton_append, Sig.descRegion] at h ⊢
  obtain ⟨w₁, w₂, rd, wr, hd, rk, rn, ra, rs, rdd, rt, rarg, bk, bn, ba, bs, bd, bt, barg, rest⟩ := h
  have sb := Offset.sub_below (s.gpr .rsp) (a := 2728) (n := 2728) (b := 2776) (m := 2776) (by omega_using []) (by omega_using [])
  exact ⟨by omega_using [w₁], w₂, rd, wr, hd, rk, rn, ra, rs, rdd, rt, rarg, bk.sub_left sb, bn.sub_left sb, ba.sub_left sb,
    bs.sub_left sb, bd.sub_left sb, bt.sub_left sb, barg.sub_left sb, rest⟩

theorem post_widenF {t : Nat} {s u s' : State} (h : Same s u)
    (q : (Proof.AesGcm.Flag.openToFlaggedRoundsContract t X86_64.abi 2728).post u s') :
    (Proof.AesGcm.Flag.openToFlaggedRoundsContract t X86_64.abi 2776).post s s' := by
  sig_post [Proof.AesGcm.Flag.openToFlaggedRoundsContract, Spec.Gcm.openToPreparedSig, Proof.Gcm.wide_words,
    Proof.AesGcm.openToRoundsPost, X86_64.abi, X86_64.argRegs, OpenTo.stackArgs_six, List.append_eq] at q ⊢
  simp only [h.sa, h.gpr .rdi (by decide), h.gpr .rsi (by decide), h.gpr .rdx (by decide),
    h.gpr .rcx (by decide), h.gpr .r8 (by decide), h.gpr .r9 (by decide), h.mem] at q
  exact q

theorem pub_narrowF {t : Nat} {s u s' u' : State} (h : Same s u) (h' : Same s' u')
    (q : (Proof.AesGcm.Flag.openToFlaggedRoundsContract t X86_64.abi 2776).pub s s') :
    (Proof.AesGcm.Flag.openToFlaggedRoundsContract t X86_64.abi 2728).pub u u' := by
  have q' := pub2776_congrF h h' q
  sig_pub [Proof.AesGcm.Flag.openToFlaggedRoundsContract, Spec.Gcm.openToPreparedSig, Proof.Gcm.wide_words,
    Spec.Gcm.openToLeak, X86_64.abi, X86_64.argRegs, OpenTo.stackArgs_six, List.append_eq] at q' ⊢
  exact q'

/-- `vg_aes_gcm_open_to_prepared`'s code on a context whose powers are present:
by a copy below `thr` bytes, and in one pass from `thr` on, calling
`vg_aes_gcm_open_prepared`. -/
theorem openToSelFlagged_verified {t : Nat} (ht : t ≤ 48) (thr : Nat) (w : Impl.ChaCha20Poly1305.X86_64.SealGather.Width)
    (F : OpenTo.OpenFn (CtxMode.flaggedT t)) (FS : OpenSplitFn (CtxMode.flaggedT t)) (hT : thr < 2 ^ 31 := by decide) :
    Verified X86_64.target (Impl.AesGcm.X86_64.OpenToSplit.openToSel thr w F.fn FS.fn)
      (Proof.AesGcm.Flag.openToFlaggedRoundsContract t X86_64.abi 2776) := by
  have run (s : State) (hs : (Proof.AesGcm.Flag.openToFlaggedRoundsContract t X86_64.abi 2776).pre s) :
      ∃ u, execBlock isa (Impl.AesGcm.X86_64.OpenToSplit.cmpLen thr) s = some (u, [.addr (stackArgAddr s 1)]) ∧
        (∀ r, r ≠ .rax → u.gpr r = s.gpr r) ∧ u.mem = s.mem ∧ u.rd = s.rd ∧ u.wr = s.wr ∧ u.mxcsr = s.mxcsr ∧
        eval .ae u = some (decide (thr ≤ (stackArg s 1).toNat)) := by
    have hp := toPre2776_flagged hs
    refine entry_run hT s ⟨OpenTo.argR s, List.mem_append_left _ (by rw [hp.rd]; simp), ?_⟩
    have := hp.w₂
    show (⟨stackArgAddr s 0, 8 * 6⟩ : Region).Contains (stackArgAddr s 1) 8
    simp only [stackArgAddr, Nat.reduceMul, Nat.reduceAdd]
    exact Offset.contains _ (by omega_using []) (by omega_using []) (by omega_using [])
  refine Verified.entryBranch (p := fun s => decide (thr ≤ (stackArg s 1).toNat))
    (fun s => [.addr (stackArgAddr s 1)]) (openToSplitFlagged_framed ht FS) (OpenTo.openToFlagged_verified ht w F)
    (fun s hs => ?_) ?_ (toSatF2776_pre ht)
  · obtain ⟨u, e, g, hm, hrd, hwr, hmx, ev⟩ := run s hs
    have hS : Same s u := ⟨g, hm, hrd, hwr, hmx⟩
    exact ⟨u, e, ev, fun _ => ⟨pre2776_congrF hS hs, fun s' a q => ⟨hS.abi a, post2776_congrF hS q⟩⟩,
      fun _ => ⟨pre_narrowF (pre2776_congrF hS hs), fun s' a q => ⟨hS.abi a, post_widenF hS q⟩⟩⟩
  · intro s s' u u' hs hs' hq e e'
    obtain ⟨u₀, e₀, g, hm, hrd, hwr, hmx, -⟩ := run s hs
    obtain ⟨u₀', e₀', g', hm', hrd', hwr', hmx', -⟩ := run s' hs'
    rw [e₀] at e; rw [e₀'] at e'
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj e)
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj e')
    have hS : Same s u₀ := ⟨g, hm, hrd, hwr, hmx⟩
    have hS' : Same s' u₀' := ⟨g', hm', hrd', hwr', hmx'⟩
    obtain ⟨-, -, -, -, -, -, qsp, qa, -⟩ := toPub2776_flagged hq
    refine ⟨by simp only [stackArgAddr, qsp], by simp only [Proof.AesGcm.arg] at qa; rw [qa 1 (by decide)],
      fun _ => pub2776_congrF hS hS' hq, fun _ => pub_narrowF hS hS' hq⟩

end VG.Proof.AesGcm.X86_64.OpenToSplit
