module

public import VerifiedGarbage.Proof.MlDsa.X86_64.Message.Args
public import VerifiedGarbage.Proof.MlDsa.X86_64.Message.Hash
public import VerifiedGarbage.Proof.MlDsa.X86_64.Message.Rel
public import VerifiedGarbage.Spec.Zeroize.Contract
import VerifiedGarbage.Proof.Zeroize.X86_64Avx
import VerifiedGarbage.Proof.Framework.X86_64.CallWipe
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
import VerifiedGarbage.Proof.MlKem.Mem
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.MlKem.X86_64.Wp
import VerifiedGarbage.Proof.MlKem.X86_64.FragPrim
import VerifiedGarbage.Proof.Framework.X86_64.ModeSim
import VerifiedGarbage.Proof.Framework.Contract
meta import VerifiedGarbage.Proof.MlKem.X86_64.Wp

/-!
# ML-DSA on x86-64, `sign_message`: zeroing the 1 KiB `X`

`wipeE_ok`: `wipeE` zeroes the 1 KiB `X` (the Keccak state, the sponge
functions' working space and `μ`) by a call of `vg_zeroize_core`, writes
nothing else but the stack below the frame, and keeps `rax`; `wipeE_tr`:
two runs of it leak the same. `Ctx.after` starts a new `Ctx` after a call
that wrote memory apart from the frame, and `two_after` the relation of two
runs.
-/

@[expose] public section

namespace VG.Proof.MlDsa.X86_64.Message

open VG VG.X86_64 VG.Impl.MlDsa.X86_64.Message
open VG.Proof.MlDsa.Message
open VG.Proof.MlKem.X86_64 (Keep WP.keep)
open VG.Spec.Zeroize (zeros)
open VG.Spec.Sha3 (bytesAt)

section
variable {L : Lay} {g : Reg → BitVec 64} {mx : BitVec 32} {m₀ : Mem} {W : Nat}

/-- A state after one in `Ctx` that wrote only memory apart from the frame is
in `Ctx`, with its own memory as the memory on entry. -/
theorem Ctx.after {t t' : State} (hc : Ctx L g mx m₀ t) (hrd : t'.rd = t.rd) (hwr : t'.wr = t.wr)
    (hcs : ∀ r ∈ calleeSaved, t'.gpr r = t.gpr r)
    (hmx : t'.mxcsr.extractLsb' 6 10 = t.mxcsr.extractLsb' 6 10) {rs : List Region}
    (hf : Frame rs t.mem t'.mem) (hrs : ∀ r ∈ rs, L.FR.Disjoint r) : Ctx L g mx t'.mem t' := by
  have hdisj : ∀ d n, d + n ≤ 72 → ∀ r ∈ rs, Region.Disjoint ⟨L.SP + BitVec.ofNat 64 d, n⟩ r :=
    fun d n h₁ r hr => (hrs r hr).sub_left (Offset.sub_base _ h₁)
  have keep : ∀ d, d + 8 ≤ 72 →
      t'.mem.readW (L.SP + BitVec.ofNat 64 d) 64 = t.mem.readW (L.SP + BitVec.ofNat 64 d) 64 :=
    fun d h => hf.readW (Region.contains_self _ _) (hdisj d 8 h) (by decide)
  have khdr : bytesAt t'.mem L.SP 2 = bytesAt t.mem L.SP 2 :=
    Proof.MlKem.bytesAt_congr fun i hi => by
      have := hf.bytes (R := ⟨L.SP + BitVec.ofNat 64 0, 2⟩) (fun r hr => hdisj 0 2 (by omega_using []) r hr)
        (by show 2 ≤ 2 ^ 64; decide) hi
      simpa only [BitVec.add_zero] using this
  exact ⟨hrd.trans hc.rd, hwr.trans hc.wr, (hcs .rsp (by decide)).trans hc.rsp,
    fun r hr hr' => (hcs r hr).trans (hc.cs r hr hr'),
    hmx.trans hc.mx, (keep 8 (by omega_using [])).trans hc.pScr, (keep 16 (by omega_using [])).trans hc.pRnd,
    (keep 24 (by omega_using [])).trans hc.pSig, (keep 32 (by omega_using [])).trans hc.pCtxLen,
    (keep 40 (by omega_using [])).trans hc.pCtx, (keep 48 (by omega_using [])).trans hc.pLen,
    (keep 56 (by omega_using [])).trans hc.pMsg, (keep 64 (by omega_using [])).trans hc.pKey, khdr.trans hc.hdr,
    Frame.refl _ _⟩

theorem zeroize_nosp : NoSp Impl.Zeroize.X86_64.zeroize := by
  intro i hi
  have h : (instrs Impl.Zeroize.X86_64.zeroize).all (fun i => !Taint.clobbers i .rsp) = true := by decide +kernel
  simpa using List.all_eq_true.mp h i hi

theorem zeroize_r10 : ∀ i ∈ instrs Impl.Zeroize.X86_64.zeroize, Taint.clobbers i .r10 = false := by
  have h : (instrs Impl.Zeroize.X86_64.zeroize).all (fun i => !Taint.clobbers i .r10) = true := by decide +kernel
  intro i hi
  simpa using List.all_eq_true.mp h i hi

theorem wipeArgs_ok (hW : oE W < 2 ^ 31) : [aSt W, Arg.imm 1024].all Arg.ok = true := by
  simp only [List.all_cons, List.all_nil, Impl.MlDsa.X86_64.Message.aSt, Arg.ok, fScr, Bool.and_true,
    Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨by decide, hW⟩, by decide⟩

/-- The zeroize function's precondition, for `X`, after the moves of its arguments. -/
theorem zeroize_pre (hL : L.Ok) (hnX : L.X.toNat + 1024 ≤ 2 ^ 64) {t1 : State} (hc1 : Ctx L g mx m₀ t1)
    (e1 : t1.gpr .rdi = L.X) (e2 : t1.gpr .rsi = BitVec.ofNat 64 1024) :
    (Spec.Zeroize.zeroizeContract X86_64.abi).pre (t1.callEntry.withRegions [] [L.XS]) := by
  obtain kX : Region.Disjoint ⟨L.B, 168⟩ L.XS := by
    have := k32x hL (e := 0) (k := 1024) (by decide); simpa only [x0] using this
  refine VG.X86_64.zeroize_pre_of (n := 1024) ?_ (.inl rfl) rfl ?_ ?_ ?_
  · rw [gpr_ce t1 _ _ (by decide), e2]; rfl
  · rw [State.withRegions_wr, gpr_ce t1 _ _ (by decide), e1]
  · intro x hx
    simp only [stackBelow, List.mem_singleton] at hx
    subst hx
    rw [gpr_ce t1 _ _ (by decide : Reg.rdi ≠ .rsp), e1, rsp_ce, hc1.rsp, Lay.SP, sp_sub8]
    exact kX.sub_left (Offset.sub_base _ (by decide))
  · rw [gpr_ce t1 _ _ (by decide), e1]; exact hnX

/-- `wipeE` zeroes `X`, writes nothing else but the stack below the frame, and keeps `rax`. -/
theorem wipeE_ok (hL : L.Ok) (hE : oE W = L.E) (hnX : L.X.toNat + 1024 ≤ 2 ^ 64) {t : State}
    (hc : Ctx L g mx m₀ t) :
    WP isa (wipeE W) t fun t' => Ctx L g mx m₀ t' ∧ Frame [L.XS, ⟨L.B, 168⟩] t.mem t'.mem ∧
      t'.gpr .rax = t.gpr .rax ∧ Spec.Zeroize.bytesAt t'.mem L.X 1024 = zeros 1024 := by
  unfold wipeE callA
  refine WP.seq (WP.mono (WP.keep [.r10] (Q := fun s1 => s1.mem = t.mem ∧ s1.gpr .r10 = t.gpr .rax ∧
      s1.mxcsr = t.mxcsr) (by xrun [RegUpd.gpr_setReg_self, RegUpd.mxcsr_setReg]) (by decide))
    fun t0 ⟨⟨hm0, h10, hx0⟩, k0⟩ => ?_)
  obtain hc0 : Ctx L g mx m₀ t0 := hc.regs k0.2.1 k0.2.2 hm0 hx0 fun r hr => k0.gpr (by
    simp only [List.mem_singleton]; exact ne_cs hr (by decide))
  obtain hok := wipeArgs_ok (W := W) (by have := hL.hE; rw [hE]; omega_using [this])
  refine WP.seq (WP.seq (WP.mono (setArgs_ok _ hok t0 hc0.frOk) fun t1 ⟨⟨hA, hm, hx⟩, k⟩ => ?_))
  obtain hc1 : Ctx L g mx m₀ t1 := hc0.regs k.2.1 k.2.2 hm hx fun r hr => k.gpr (argRegs_cs r hr)
  obtain e1 : t1.gpr .rdi = L.X := (hA (.rdi, aSt W) (by simp [argRegs6])).trans (hc0.aSt W hE)
  obtain e2 : t1.gpr .rsi = BitVec.ofNat 64 1024 := hA (.rsi, .imm 1024) (by simp [argRegs6])
  obtain h10' : t1.gpr .r10 = t.gpr .rax := (k.gpr (by decide)).trans h10
  have hpre := zeroize_pre hL hnX hc1 e1 e2
  refine call_ok hL Proof.Zeroize.X86_64.verified.1 zeroize_nosp (by decide) hc1 hpre (by simp)
    (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; exact within_self _)
    fun s' hc' hf hg ⟨s₂, hm₂, _, hq⟩ => ?_
  rw [VG.X86_64.zeroize_post_iff] at hq
  simp only [gpr_ce t1 _ _ (by decide : Reg.rdi ≠ .rsp),
    gpr_ce t1 _ _ (by decide : Reg.rsi ≠ .rsp), e1, e2, hm₂] at hq
  obtain h10s : s'.gpr .r10 = t.gpr .rax := (hg .r10 zeroize_r10).trans h10'
  refine WP.mono (WP.keep [.rax] (Q := fun s1 => s1.mem = s'.mem ∧ s1.gpr .rax = s'.gpr .r10 ∧
      s1.mxcsr = s'.mxcsr) (by xrun [RegUpd.gpr_setReg_self, RegUpd.mxcsr_setReg]) (by decide))
    fun s3 ⟨⟨hm3, h3, hx3⟩, k3⟩ => ?_
  refine ⟨hc'.regs k3.2.1 k3.2.2 hm3 hx3 fun r hr => k3.gpr (by
    simp only [List.mem_singleton]; exact ne_cs hr (by decide)), ?_, h3.trans h10s, ?_⟩
  · rw [hm3, ← hm0, ← hm]; simpa using hf
  · rw [hm3]; exact hq

theorem zeroize_wsp : Impl.Zeroize.X86_64.zeroize.all (fun i => !isa.writesSp i) = true := by
  decide +kernel

theorem zeroize_mx : Impl.Zeroize.X86_64.zeroize.allInstrs (fun i => !touchesMxcsr i) = true := by
  decide +kernel

/-- Two runs from related states that keep `Ctx` with their own memory, and `Ψ`, end in related states. -/
theorem two_after {I : Lay → Mem → Mem → Prop} {c : Prog isa} {Φ : Lay → Mem → State → Prop}
    {Ψ : Lay → State → Prop} (hct : RelCT isa (Two I Φ) c fun _ _ => True)
    (hw : ∀ (L : Lay) g mx m₀ (t : State), L.Ok → Ctx L g mx m₀ t → Φ L m₀ t →
      WP isa c t fun t' => Ctx L g mx t'.mem t' ∧ Ψ L t') :
    RelCT isa (Two I Φ) c (Two (fun _ _ _ => True) fun L _ t => Ψ L t) := by
  intro s₁ s₂ t₁ t₂ s₁' s₂' hp e₁ e₂
  obtain ⟨ht, -⟩ := hct _ _ _ _ _ _ hp e₁ e₂
  obtain ⟨L, g₁, g₂, mx₁, mx₂, m₁, m₂, hL, _, c₁, c₂, f₁, f₂⟩ := hp
  obtain ⟨_, u₁, x₁, y₁⟩ := hw L g₁ mx₁ m₁ s₁ hL c₁ f₁
  obtain ⟨_, u₂, x₂, y₂⟩ := hw L g₂ mx₂ m₂ s₂ hL c₂ f₂
  obtain ⟨-, rfl⟩ := Exec.det e₁ x₁
  obtain ⟨-, rfl⟩ := Exec.det e₂ x₂
  exact ⟨ht, L, g₁, g₂, mx₁, mx₂, _, _, hL, trivial, y₁.1, y₂.1, y₁.2, y₂.2⟩

theorem mov_nomem (d r : Reg) : ∀ i ∈ ([.mov d (.reg r)] : List Instr), ∀ x, isa.addrs i x = [] := by
  intro i hi x; simp only [List.mem_singleton] at hi; subst hi; rfl

/-- Two runs of `wipeE` from related states leak the same. -/
theorem wipeE_tr {I : Lay → Mem → Mem → Prop} {Φ : Lay → Mem → State → Prop} (hW : oE W + 1024 < 2 ^ 31)
    (hΦ : ∀ L m t, Φ L m t → oE W = L.E ∧ L.X.toNat + 1024 ≤ 2 ^ 64) :
    RelCT isa (Two I Φ) (wipeE W) fun _ _ => True := by
  obtain hok := wipeArgs_ok (W := W) (by omega_using [hW])
  unfold wipeE callA
  refine RelCT.seq (two_wp (Ψ := fun L _ _ => oE W = L.E ∧ L.X.toNat + 1024 ≤ 2 ^ 64)
    (Proof.MlKem.X86_64.block_nomem_tr (mov_nomem _ _))
    fun L g mx m₀ t hL hc hφ => WP.mono (WP.keep [.r10] (Q := fun s1 => s1.mem = t.mem ∧ s1.mxcsr = t.mxcsr)
      (by xrun [RegUpd.mxcsr_setReg]) (by decide)) fun t0 ⟨⟨hm0, hx0⟩, k0⟩ =>
        ⟨hc.regs k0.2.1 k0.2.2 hm0 hx0 fun r hr => k0.gpr (by
          simp only [List.mem_singleton]; exact ne_cs hr (by decide)), hΦ L m₀ t hφ⟩)
    (RelCT.seq ?_ (Proof.MlKem.X86_64.block_nomem_tr (P := fun _ _ => True) (mov_nomem _ _)))
  have args : ∀ (L : Lay) g mx m₀ (t t1 : State), Ctx L g mx m₀ t → oE W = L.E →
      Moved [aSt W, Arg.imm 1024] t t1 →
      Ctx L g mx m₀ t1 ∧ t1.gpr .rdi = L.X ∧ t1.gpr .rsi = BitVec.ofNat 64 1024 :=
    fun L g mx m₀ t t1 hc hE ⟨⟨hA, hm, hx⟩, k⟩ =>
      ⟨hc.regs k.2.1 k.2.2 hm hx fun r hr => k.gpr (argRegs_cs r hr),
        (hA (.rdi, aSt W) (by simp [argRegs6])).trans (hc.aSt W hE), hA (.rsi, .imm 1024) (by simp [argRegs6])⟩
  refine call_tr (k := (Spec.Zeroize.zeroizeContract X86_64.abi).mxFree) hok Proof.Zeroize.X86_64.verified.1
    (Contract.ct_mxFree zeroize_mx Proof.Zeroize.X86_64.verified.2.1 fun _ _ h => h) (fun _ => []) (fun L => [L.XS])
    (fun L g mx m₀ t t1 hL hc hφ hm => ?_) (fun L g₁ g₂ mx₁ mx₂ m₁ m₂ a b a1 b1 hL _ c₁ c₂ φ₁ φ₂ f₁ f₂ _ _ => ?_)
    fun L _ _ m₀ t hL _ hφ => ?_
  · obtain ⟨hc1, e1, e2⟩ := args L g mx m₀ t t1 hc hφ.1 hm
    exact zeroize_pre hL hφ.2 hc1 e1 e2
  · obtain ⟨_, x1, x2⟩ := args L g₁ mx₁ m₁ a a1 c₁ φ₁.1 f₁
    obtain ⟨_, y1, y2⟩ := args L g₂ mx₂ m₂ b b1 c₂ φ₂.1 f₂
    sig_pub [Contract.mxFree, Spec.Zeroize.zeroizeSig, X86_64.abi, VG.X86_64.argRegs]
    simp only [x1, x2, y1, y2, f₁.2.gpr (by decide : Reg.rsp ∉ argRegs), f₂.2.gpr (by decide : Reg.rsp ∉ argRegs),
      c₁.rsp, c₂.rsp, and_self]
  · obtain ⟨R, hR, hX⟩ := hL.inX
    refine ⟨fun r hr => absurd hr List.not_mem_nil, fun r hr => ?_⟩
    simp only [List.mem_singleton] at hr; subst hr
    exact ⟨R, hR, hX⟩

end

end VG.Proof.MlDsa.X86_64.Message
