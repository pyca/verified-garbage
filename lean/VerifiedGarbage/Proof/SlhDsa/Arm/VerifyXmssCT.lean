module

public import VerifiedGarbage.Proof.SlhDsa.Arm.VerifyXmssMain
public import VerifiedGarbage.Proof.SlhDsa.Arm.VerifyXmssTaint
public import VerifiedGarbage.Proof.SlhDsa.Arm.VerifyForsCT
public import VerifiedGarbage.Proof.Framework.Arm.ScrubProved
public import VerifiedGarbage.Proof.Framework.Arm.Call
public import VerifiedGarbage.Proof.Framework.Arm.RelCT
public import VerifiedGarbage.Proof.Framework.Covers
import VerifiedGarbage.Proof.Framework.RelCTAssoc
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega

/-!
# SLH-DSA on ARMv7: `xmssPk` is constant time, and `Verified`

Two runs of `xmssPk` from states of its precondition that agree on its
public data, which include the message at `oMsg` and so the digits, leak
the same trace (`xmssPk_ct`). Each run keeps the facts of its own
correctness proof (`VerifyXmssChain`, `VerifyXmssPath`, `VerifyXmssMain`);
the registers the taint analysis of the blocks needs public
(`VerifyXmssTaint`) hold the same values in both runs, functions of `idx`,
the digits and the counters: so do the conditions of the branches and loops
(the branch on a chain's digit by `RelCT.ite`). The calls of `thash4` are
related by its contract (`tcall_ct`). Then `Verified` (`xmssPk_verified`),
a call of it (`xmssPkcall_ok`, by `WP.callCalls`), and what the cleanup of
its callers needs: it has no frames (`xmssPk_noFrames`) and calls nothing
indirectly (`xmssPk_codeOk`), given the same of `thash4`.
-/

@[expose] public section

namespace VG.Proof.SlhDsa.Arm.VerifyXmss

open VG VG.Arm VG.Arm.Steps
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.Arm (Layout thashCall)
open VG.Proof.SlhDsa.Arm.Blocks
open VG.Proof.SlhDsa.Arm.VerifyBase
open VG.Proof.SlhDsa.Arm.VerifyFors (taintC fA mA rB)
open VG.Proof.X25519.Arm (Rest)
open VG.Arm.Scrub (CodeOk)

variable {p : Params}

theorem xb_r4 {σ : State} {pk a : List Byte} {u x : State} {ws : List Reg} (hw : .r4 ∉ ws)
    (hu : XB p σ pk a u) (hr : Rest ws u x) : x.gpr .r4 = σ.gpr .r0 := by
  rw [hr.gpr _ hw, hu.r4]

theorem xb_scr {σ : State} (c : Ctx p σ) {pk a : List Byte} {u x : State} {ws : List Reg}
    (hu : XB p σ pk a u) (hr : Rest ws u x) : (⟨State.addr (σ.gpr .r0), 65536⟩ : Region) ∈ x.wr := by
  rw [hr.wr, hu.wr]; exact c.scr

section
variable (hP : VP p) (hV : VSet p) {σ₁ σ₂ : State} (c₁ : Ctx p σ₁) (c₂ : Ctx p σ₂)
  {pk₁ a₁ pk₂ a₂ : List Byte} (hD : Dg p σ₁ = Dg p σ₂)
  (hsp : σ₁.sp = σ₂.sp) (h0 : σ₁.gpr .r0 = σ₂.gpr .r0) (h1 : σ₁.gpr .r1 = σ₂.gpr .r1)
  (h2 : σ₁.gpr .r2 = σ₂.gpr .r2) (T : Thash4Impl p.family p.n) {f : Impl.SlhDsa.Arm.Shake.Fns}
  (ht4 : f.t4 = T.code)

include hP hV c₁ c₂ hsp h0 h1 h2 ht4

/-! ## A step of a chain -/

theorem step_rel {ch : Nat} (m : Nat) :
    RelCT isa (fun a b => SL p σ₁ pk₁ a₁ ch m a ∧ SL p σ₂ pk₂ a₂ ch m b) (Impl.SlhDsa.Arm.Verify.stepBody p f)
      fun _ _ => True := by
  have hn := hP.n32
  have hfit := c₁.fit
  unfold Impl.SlhDsa.Arm.Verify.stepBody
  refine relSeqK [.r12] (wo_sf28 hV) rfl (taintC _ (fun x y ⟨hx, hy⟩ r hr => ?_) (ck_sf28 hV))
    (fun a ha => by have := step_step hP c₁ T ht4 m a ha; unfold Impl.SlhDsa.Arm.Verify.stepBody at this; exact this)
    (fun b hb => by have := step_step hP c₂ T ht4 m b hb; unfold Impl.SlhDsa.Arm.Verify.stepBody at this; exact this) ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · rw [hx.2.2.ci.xb.r4, hy.2.2.ci.xb.r4, h0]
    · rw [hx.2.2.r8, hy.2.2.r8]
  rw [ht4]
  refine relSeq (B₁ := fun _ => True) (B₂ := fun _ => True) ?_ (fun x ⟨_, _, _, hw⟩ => WP.mono (WP.seq_iff.mp hw)
    fun _ _ => trivial) (fun y ⟨_, _, _, hw⟩ => WP.mono (WP.seq_iff.mp hw) fun _ _ => trivial)
    (taintC [] (fun _ _ _ _ h => absurd h List.not_mem_nil) ck_stepE)
  have hlen : (2 * p.n + 32) % 8 = 0 := by rcases hP.n with e | e <;> rw [e]
  exact tcall_ct (S := σ₁.gpr .r0) (o := Layout.oA) (st := Layout.strideA) (len := 2 * p.n + 32) (by xlay) (by xlay)
    (by omega) hlen (by xlay) (by xlay) hP.fam.lenF hfit T f.t4name
    (fun x ⟨a, ha, hr, _⟩ => ⟨xb_r4 (by decide) ha.2.2.ci.xb hr, xb_scr c₁ ha.2.2.ci.xb hr⟩)
    (fun y ⟨b, hb, hr, _⟩ => ⟨by rw [h0]; exact xb_r4 (by decide) hb.2.2.ci.xb hr,
      by rw [h0]; exact xb_scr c₂ hb.2.2.ci.xb hr⟩)
    (fun x y ⟨a, ha, hra, _⟩ ⟨b, hb, hrb, _⟩ => by
      rw [hra.sp, hrb.sp, ha.2.2.ci.xb.sp, hb.2.2.ci.xb.sp, hsp])

/-! ## A chain -/

include hD in
theorem chain_rel (m : Nat) :
    RelCT isa (fun a b => CL p σ₁ pk₁ a₁ m a ∧ CL p σ₂ pk₂ a₂ m b) (Impl.SlhDsa.Arm.Verify.chainBody p f)
      fun _ _ => True := by
  by_cases hm : 1 ≤ m ∧ m ≤ p.len
  swap
  · exact RelCT.of_false fun a b ⟨h, _⟩ => hm ⟨h.1, h.2.1⟩
  have ht : p.len - m < p.len := by omega
  unfold Impl.SlhDsa.Arm.Verify.chainBody
  show RelCT isa _ (.seq (.block (headB p)) _) _
  refine relSeqT (K₁ := fun _ v => SI p σ₁ pk₁ a₁ (p.len - m) (Dg p σ₁ (p.len - m)) v ∧
      v.z = decide (Dg p σ₁ (p.len - m) = 15))
    (K₂ := fun _ v => SI p σ₂ pk₂ a₂ (p.len - m) (Dg p σ₂ (p.len - m)) v ∧ v.z = decide (Dg p σ₂ (p.len - m) = 15))
    (taintC _ (fun x y ⟨hx, hy⟩ r hr => ?_) (ck_head hV))
    (fun a ha => by have := chain_step hP c₁ T ht4 m a ha; unfold Impl.SlhDsa.Arm.Verify.chainBody at this; exact this)
    (fun b hb => by have := chain_step hP c₂ T ht4 m b hb; unfold Impl.SlhDsa.Arm.Verify.chainBody at this; exact this)
    (fun a ha => head_ok hP c₁ ht ha.2.2) (fun b hb => head_ok hP c₂ ht hb.2.2) ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · rw [hx.2.2.xb.r4, hy.2.2.xb.r4, h0]
    · rw [hx.2.2.xb.r5, hy.2.2.xb.r5, h1]
    · rw [hx.2.2.r7, hy.2.2.r7]
    · rw [hx.2.2.r9, hy.2.2.r9, h2]
  refine relSeq (B₁ := SI p σ₁ pk₁ a₁ (p.len - m) 15) (B₂ := SI p σ₂ pk₂ a₂ (p.len - m) 15) ?_
    (fun x ⟨_, _, ⟨hs, hz⟩, _⟩ => steps_ok hP c₁ T ht4 hs hz) (fun y ⟨_, _, ⟨hs, hz⟩, _⟩ => steps_ok hP c₂ T ht4 hs hz)
    ?_
  · refine RelCT.ite (fun x y ⟨⟨_, _, ⟨_, hzx⟩, _⟩, ⟨_, _, ⟨_, hzy⟩, _⟩⟩ => by
        rw [eval_eq, eval_eq, hzx, hzy, hD]) (RelCT.block_nil fun _ _ _ => trivial) ?_
    refine RelCT.mono (P := fun a b => SL p σ₁ pk₁ a₁ (p.len - m) (15 - Dg p σ₁ (p.len - m)) a ∧
        SL p σ₂ pk₂ a₂ (p.len - m) (15 - Dg p σ₁ (p.len - m)) b)
      (relLoop (fun m => decide (m ≠ 1)) (· - 1) (step_rel hP hV c₁ c₂ hsp h0 h1 h2 T ht4)
        (step_step hP c₁ T ht4) (step_step hP c₂ T ht4) _) ?_ fun _ _ _ => trivial
    intro x y ⟨⟨⟨_, _, ⟨hsx, hzx⟩, _⟩, ⟨_, _, ⟨hsy, hzy⟩, _⟩⟩, hc⟩
    have hd := dg_lt hP σ₁ (p.len - m)
    rw [eval_eq, hzx] at hc
    have e : Dg p σ₁ (p.len - m) ≠ 15 := by simpa using hc
    refine ⟨⟨by omega, by omega, by rwa [show 15 - (15 - Dg p σ₁ (p.len - m)) = Dg p σ₁ (p.len - m) by omega]⟩,
      ⟨by omega, by omega, ?_⟩⟩
    rw [show 15 - (15 - Dg p σ₁ (p.len - m)) = Dg p σ₂ (p.len - m) by rw [← hD]; omega]
    exact hsy
  show RelCT isa _ (.block (ctailB p)) _
  refine taintC _ (fun x y ⟨hx, hy⟩ r hr => ?_) (ck_ctail hV)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · rw [hx.ci.xb.r4, hy.ci.xb.r4, h0]
  · rw [hx.ci.r7, hy.ci.r7]
  · rw [hx.ci.r9, hy.ci.r9, h2]

/-! ## A height -/

theorem path_rel (m : Nat) :
    RelCT isa (fun a b => PL p σ₁ pk₁ a₁ m a ∧ PL p σ₂ pk₂ a₂ m b) (Impl.SlhDsa.Arm.Verify.pathBody p f)
      fun _ _ => True := by
  have hn := hP.n32
  have hfit := c₁.fit
  unfold Impl.SlhDsa.Arm.Verify.pathBody
  refine RelCT.assoc (RelCT.assoc ?_)
  show RelCT isa _ (.seq (pathU p) _) _
  refine relSeqK [.r0, .r2, .r3, .r11, .r12] (wo_pathU hV) rfl (taintC _ (fun x y ⟨hx, hy⟩ r hr => ?_) (ck_pathU hV))
    (fun a ha => by
      have := path_step hP c₁ T ht4 m a ha; unfold Impl.SlhDsa.Arm.Verify.pathBody at this
      exact WP.assoc' (WP.assoc' this))
    (fun b hb => by
      have := path_step hP c₂ T ht4 m b hb; unfold Impl.SlhDsa.Arm.Verify.pathBody at this
      exact WP.assoc' (WP.assoc' this)) ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · rw [hx.2.2.xb.r4, hy.2.2.xb.r4, h0]
    · rw [hx.2.2.xb.r6, hy.2.2.xb.r6, h2]
    · rw [hx.2.2.r10, hy.2.2.r10]
    · rw [hx.2.2.r11, hy.2.2.r11, idxOf, idxOf, h1]
  rw [ht4]
  refine relSeq (B₁ := fun _ => True) (B₂ := fun _ => True) ?_ (fun x ⟨_, _, _, hw⟩ => WP.mono (WP.seq_iff.mp hw)
    fun _ _ => trivial) (fun y ⟨_, _, _, hw⟩ => WP.mono (WP.seq_iff.mp hw) fun _ _ => trivial)
    (taintC [] (fun _ _ _ _ h => absurd h List.not_mem_nil) (ck_pathE hV))
  have hlen : (3 * p.n + 32) % 8 = 0 := by rcases hP.n with e | e <;> rw [e]
  exact tcall_ct (S := σ₁.gpr .r0) (o := Layout.oA) (st := Layout.strideA) (len := 3 * p.n + 32) (by xlay) (by xlay)
    (by omega) hlen (by xlay) (by xlay) hP.fam.lenH hfit T f.t4name
    (fun x ⟨a, ha, hr, _⟩ => ⟨xb_r4 (by decide) ha.2.2.xb hr, xb_scr c₁ ha.2.2.xb hr⟩)
    (fun y ⟨b, hb, hr, _⟩ => ⟨by rw [h0]; exact xb_r4 (by decide) hb.2.2.xb hr,
      by rw [h0]; exact xb_scr c₂ hb.2.2.xb hr⟩)
    (fun x y ⟨a, ha, hra, _⟩ ⟨b, hb, hrb, _⟩ => by
      rw [hra.sp, hrb.sp, ha.2.2.xb.sp, hb.2.2.xb.sp, hsp])

/-! ## The WOTS⁺ public key -/

theorem wotsPk_rel :
    RelCT isa (fun a b => CI p σ₁ pk₁ a₁ p.len a ∧ CI p σ₂ pk₂ a₂ p.len b) (Impl.SlhDsa.Arm.Verify.wotsPk p f)
      fun _ _ => True := by
  have hn := hP.n32
  have hl := hP.len
  have hln : p.len * p.n ≤ 67 * 32 := Nat.mul_le_mul (by omega) hn
  have hfit := c₁.fit
  unfold Impl.SlhDsa.Arm.Verify.wotsPk
  show RelCT isa _ (.seq (.block (wpkF p)) (.seq _ (.block (wpkC p)))) _
  have hlen : (p.n + 32 + p.len * p.n) % 8 = 0 := by rcases hP.n with e | e <;> rw [hl, e]
  have hlB : p.n + 32 + p.len * p.n ≤ Layout.strideB := by xlay
  refine relSeqK [.r1, .r12] (wo_wpkF hV) rfl (taintC _ (fun x y ⟨hx, hy⟩ r hr => ?_) (ck_wpkF hV))
    (fun a ha => by have := wotsPk_ok hP c₁ T ht4 ha; unfold Impl.SlhDsa.Arm.Verify.wotsPk at this; exact this)
    (fun b hb => by have := wotsPk_ok hP c₂ T ht4 hb; unfold Impl.SlhDsa.Arm.Verify.wotsPk at this; exact this) ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · rw [hx.xb.r4, hy.xb.r4, h0]
    · rw [hx.xb.r5, hy.xb.r5, h1]
  rw [ht4]
  refine relSeqT (K₁ := TKeep) (K₂ := TKeep) ?_ (fun x ⟨_, _, _, hw⟩ => hw) (fun y ⟨_, _, _, hw⟩ => hw)
    (fun x ⟨a, ha, hr, _⟩ => tcall_keep (S := σ₁.gpr .r0) (by xlay) (by xlay) (by omega) hlen hlB (by xlay)
      hP.fam.lenT hfit T f.t4name (xb_r4 (by decide) ha.xb hr) (xb_scr c₁ ha.xb hr))
    (fun y ⟨b, hb, hr, _⟩ => tcall_keep (S := σ₂.gpr .r0) (by xlay) (by xlay) (by omega) hlen hlB (by xlay)
      hP.fam.lenT c₂.fit T f.t4name (xb_r4 (by decide) hb.xb hr) (xb_scr c₂ hb.xb hr))
    (taintC [.r4] (fun x y ⟨⟨x₀, ⟨a, ha, hra, _⟩, kx, _⟩, ⟨y₀, ⟨b, hb, hrb, _⟩, ky, _⟩⟩ r hr => by
      rw [List.mem_singleton.mp hr, kx.2.2.2 _ (by decide) (by decide), ky.2.2.2 _ (by decide) (by decide),
        xb_r4 (by decide) ha.xb hra, xb_r4 (by decide) hb.xb hrb, h0]) (ck_wpkC hV))
  exact tcall_ct (S := σ₁.gpr .r0) (o := Layout.oB) (st := Layout.strideB) (len := p.n + 32 + p.len * p.n) (by xlay)
    (by xlay) (by omega) hlen hlB (by xlay) hP.fam.lenT hfit T f.t4name
    (fun x ⟨a, ha, hr, _⟩ => ⟨xb_r4 (by decide) ha.xb hr, xb_scr c₁ ha.xb hr⟩)
    (fun y ⟨b, hb, hr, _⟩ => ⟨by rw [h0]; exact xb_r4 (by decide) hb.xb hr, by rw [h0]; exact xb_scr c₂ hb.xb hr⟩)
    (fun x y ⟨a, ha, hra, _⟩ ⟨b, hb, hrb, _⟩ => by rw [hra.sp, hrb.sp, ha.xb.sp, hb.xb.sp, hsp])

end

/-! ## Two runs of the whole function -/

theorem xmssPk_ct (hV : VSet p) (T : Thash4Impl p.family p.n) {f : Impl.SlhDsa.Arm.Shake.Fns}
    (ht4 : f.t4 = T.code) :
    ConstantTime isa (xmssPkContract p).pre (xmssPkContract p).pub (Impl.SlhDsa.Arm.Verify.xmssPk p f) := by
  have hP := VP.of hV
  intro s₁ s₂ t₁ t₂ s₁' s₂' hp₁ hp₂ hpub e₁ e₂
  obtain ⟨h0, h1, h2, hsp, -, hmsg⟩ := hpub
  obtain ⟨R₁, ⟨pk₁, a₁, E₁⟩, i₁⟩ := hp₁
  obtain ⟨R₂, ⟨pk₂, a₂, E₂⟩, i₂⟩ := hp₂
  have c₁ : Ctx p s₁ := ⟨R₁, i₁⟩
  have c₂ : Ctx p s₂ := ⟨R₂, i₂⟩
  have hD : Dg p s₁ = Dg p s₂ := by
    funext i; simp only [Dg, Msg]; rw [hmsg]
  have hct : RelCT isa (fun a b => a = s₁ ∧ b = s₂) (Impl.SlhDsa.Arm.Verify.xmssPk p f) fun _ _ => True := by
    unfold Impl.SlhDsa.Arm.Verify.xmssPk
    refine relSeq (B₁ := CL p s₁ pk₁ a₁ p.len) (B₂ := CL p s₂ pk₂ a₂ p.len)
      (taintC _ (fun x y ⟨hx, hy⟩ r hr => by
        rw [hx, hy]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl
        · exact h0
        · exact h1
        · exact h2) (ck_xentry hV))
      (fun x hx => by
        rw [hx]; exact WP.mono (entry_ok hP c₁ E₁) fun t h => ⟨by have := hP.len; omega, Nat.le_refl _,
          by rw [Nat.sub_self]; exact h⟩)
      (fun y hy => by
        rw [hy]; exact WP.mono (entry_ok hP c₂ E₂) fun t h => ⟨by have := hP.len; omega, Nat.le_refl _,
          by rw [Nat.sub_self]; exact h⟩) ?_
    refine relSeq (B₁ := CI p s₁ pk₁ a₁ p.len) (B₂ := CI p s₂ pk₂ a₂ p.len)
      (RelCT.mono (relLoop (fun m => decide (m ≠ 1)) (· - 1)
        (chain_rel hP hV c₁ c₂ hD hsp h0 h1 h2 T ht4) (chain_step hP c₁ T ht4) (chain_step hP c₂ T ht4) p.len)
        (fun _ _ h => h) fun _ _ _ => trivial)
      (fun _ h => wpLoop _ _ (chain_step hP c₁ T ht4) _ h) (fun _ h => wpLoop _ _ (chain_step hP c₂ T ht4) _ h) ?_
    refine relSeq (B₁ := fun w => XB p s₁ pk₁ a₁ w ∧ bytesAt w.mem (at' (s₁.gpr .r0) (mA p)) p.n = wpk p s₁ pk₁ a₁)
      (B₂ := fun w => XB p s₂ pk₂ a₂ w ∧ bytesAt w.mem (at' (s₂.gpr .r0) (mA p)) p.n = wpk p s₂ pk₂ a₂)
      (wotsPk_rel hP hV c₁ c₂ hsp h0 h1 h2 T ht4) (fun _ h => wotsPk_ok hP c₁ T ht4 h)
      (fun _ h => wotsPk_ok hP c₂ T ht4 h) ?_
    refine relSeq (B₁ := PL p s₁ pk₁ a₁ p.hp) (B₂ := PL p s₂ pk₂ a₂ p.hp)
      (taintC [] (fun _ _ _ _ h => absurd h List.not_mem_nil) ck_pstart)
      (fun _ h => WP.mono (pstart_ok h.1 h.2) fun _ h' => ⟨hP.hp1, Nat.le_refl _, by rw [Nat.sub_self]; exact h'⟩)
      (fun _ h => WP.mono (pstart_ok h.1 h.2) fun _ h' => ⟨hP.hp1, Nat.le_refl _, by rw [Nat.sub_self]; exact h'⟩) ?_
    refine relSeq (B₁ := PI p s₁ pk₁ a₁ p.hp) (B₂ := PI p s₂ pk₂ a₂ p.hp)
      (RelCT.mono (relLoop (fun m => decide (m ≠ 1)) (· - 1)
        (path_rel hP hV c₁ c₂ hsp h0 h1 h2 T ht4) (path_step hP c₁ T ht4) (path_step hP c₂ T ht4) p.hp)
        (fun _ _ h => h) fun _ _ _ => trivial)
      (fun _ h => wpLoop _ _ (path_step hP c₁ T ht4) _ h) (fun _ h => wpLoop _ _ (path_step hP c₂ T ht4) _ h) ?_
    show RelCT isa _ (.block (finB p)) _
    exact taintC [.r4] (fun x y ⟨hx, hy⟩ r hr => by rw [List.mem_singleton.mp hr, hx.xb.r4, hy.xb.r4, h0]) (ck_fin hV)
  exact (hct _ _ _ _ _ _ ⟨rfl, rfl⟩ e₁ e₂).1

/-! ## A state satisfying the precondition -/

/-- The witness: zeros everywhere; `scratch` at `0x100000`, the signature at
`0x200000`, `idx = 0`. -/
def xsat (p : Params) : State where
  gpr r := match r with
    | .r0 => 0x100000 | .r2 => 0x200000 | _ => 0
  sp := 0x400000
  n := false
  z := false
  c := false
  v := false
  mem := satMem 0x100000 p.n
  rd := [⟨State.addr 0x200000, p.xmssSigLen⟩]
  wr := [⟨State.addr 0x100000, scratchLen⟩, ⟨State.addr 0x100000, 0⟩]

theorem xsat_pre (hP : VP p) : (xmssPkContract p).pre (xsat p) := by
  have hsl := xmssSigLen_le hP
  have hS : (State.addr (0x100000 : BitVec 32)).toNat = 0x100000 := rfl
  have hG : (State.addr (0x200000 : BitVec 32)).toNat = 0x200000 := rfl
  refine ⟨⟨rfl, rfl, by show (0x100000 : BitVec 32).toNat + scratchLen ≤ _; decide,
      by show (State.addr (0x100000 : BitVec 32)).toNat + 0 ≤ _; rw [hS]; decide,
      Offset.disjoint_of_le (by show (State.addr (0x100000 : BitVec 32)).toNat + 0 ≤
          (State.addr (0x100000 : BitVec 32)).toNat; omega)
        (by show (State.addr (0x100000 : BitVec 32)).toNat + Layout.oSigTmp ≤ _; rw [hS]; decide),
      fun r hr => ?_, fun r hr => ?_⟩,
    ⟨List.replicate p.n 0, List.replicate 16 0, satEnv p hP.n32 0x100000⟩, ?_⟩
  · simp only [List.mem_singleton] at hr; subst hr
    show (State.addr (0x200000 : BitVec 32)).toNat + p.xmssSigLen ≤ _; rw [hG]; omega
  · simp only [List.mem_singleton] at hr; subst hr
    exact (Offset.disjoint_of_le (r₁ := ⟨State.addr (0x100000 : BitVec 32), scratchLen⟩)
      (r₂ := ⟨State.addr (0x200000 : BitVec 32), p.xmssSigLen⟩)
      (by show (State.addr (0x100000 : BitVec 32)).toNat + 65536 ≤ (State.addr (0x200000 : BitVec 32)).toNat
          rw [hS, hG]; decide)
      (by show (State.addr (0x200000 : BitVec 32)).toNat + p.xmssSigLen ≤ _; rw [hG]; omega)).symm
  · show (0 : BitVec 32).toNat < 2 ^ p.hp; exact Nat.two_pow_pos _

/-! ## `Verified`, frames, indirect calls, and calls of `xmssPk` -/

/-- `xmssPk` meets `xmssPkContract`, for the parameter sets of the ARMv7 code
and every implementation of `thash4` of the parameter set's family. -/
theorem xmssPk_verified (hV : VSet p) (T : Thash4Impl p.family p.n) {f : Impl.SlhDsa.Arm.Shake.Fns}
    (ht4 : f.t4 = T.code) :
    Verified Arm.target (Impl.SlhDsa.Arm.Verify.xmssPk p f) (xmssPkContract p) :=
  ⟨xmssPk_correct (VP.of hV) T ht4, xmssPk_ct hV T ht4, ⟨xsat p, xsat_pre (VP.of hV)⟩⟩

/-- `xmssPk` has no frames, as `thash4`. -/
theorem xmssPk_noFrames (p : Params) (f : Impl.SlhDsa.Arm.Shake.Fns) (h : f.t4.noFrames = true) :
    (Impl.SlhDsa.Arm.Verify.xmssPk p f).noFrames = true := by
  simp [Impl.SlhDsa.Arm.Verify.xmssPk, Impl.SlhDsa.Arm.Verify.chainBody, Impl.SlhDsa.Arm.Verify.stepBody,
    Impl.SlhDsa.Arm.Verify.wotsPk, Impl.SlhDsa.Arm.Verify.pathBody, Impl.SlhDsa.Arm.Xmss.digits, thashCall,
    Code.noFrames, h]

/-- What the cleanup of its callers needs of `xmssPk`: no frame and no
indirect call, given the same of `thash4`. -/
theorem xmssPk_codeOk (p : Params) (f : Impl.SlhDsa.Arm.Shake.Fns) (h : CodeOk f.t4 0) :
    CodeOk (Impl.SlhDsa.Arm.Verify.xmssPk p f) 0 := by
  have hcl : ∀ o st len, CodeOk (thashCall f.t4name f.t4 o st len 1) 0 := fun _ _ _ =>
    CodeOk.seq (CodeOk.block _) (CodeOk.call h)
  have step : CodeOk (Impl.SlhDsa.Arm.Verify.stepBody p f) 0 :=
    CodeOk.seq (CodeOk.block _) (CodeOk.seq (hcl _ _ _) (CodeOk.block _))
  have chain : CodeOk (Impl.SlhDsa.Arm.Verify.chainBody p f) 0 :=
    CodeOk.seq (CodeOk.block _) (CodeOk.seq (CodeOk.ite (CodeOk.block _) (CodeOk.loop step)) (CodeOk.block _))
  have wpk : CodeOk (Impl.SlhDsa.Arm.Verify.wotsPk p f) 0 :=
    CodeOk.seq (CodeOk.block _) (CodeOk.seq (hcl _ _ _) (CodeOk.block _))
  have path : CodeOk (Impl.SlhDsa.Arm.Verify.pathBody p f) 0 :=
    CodeOk.seq (CodeOk.block _) (CodeOk.seq (CodeOk.ite (CodeOk.block _) (CodeOk.block _))
      (CodeOk.seq (CodeOk.block _) (CodeOk.seq (hcl _ _ _) (CodeOk.block _))))
  exact CodeOk.seq (CodeOk.seq (CodeOk.block _) (CodeOk.seq (CodeOk.seq (CodeOk.block _) (CodeOk.seq (CodeOk.loop (CodeOk.block _)) (CodeOk.block _))) (CodeOk.block _))) (CodeOk.seq (CodeOk.loop chain) (CodeOk.seq wpk
    (CodeOk.seq (CodeOk.block _) (CodeOk.seq (CodeOk.loop path) (CodeOk.block _)))))

/-- A call of `xmssPk`, given its precondition at the call's entry (narrowed
to the regions `rd` and `wr`): it calls `thash4`, and has no frames
(`WP.callCalls`). -/
theorem xmssPkcall_ok (hV : VSet p) (T : Thash4Impl p.family p.n) {f : Impl.SlhDsa.Arm.Shake.Fns}
    (ht4 : f.t4 = T.code) (fn : String) {s : State} {rd wr : List Region}
    (hpre : (xmssPkContract p).pre (s.callEntry.withRegions rd wr))
    (hc : Covers (rd ++ wr) (s.rd ++ s.wr)) (hw : Covers wr s.wr) {Q : State → Prop}
    (hQ : ∀ s', s'.rd = s.rd → s'.wr = s.wr → s'.sp = s.sp → Frame wr s.mem s'.mem →
      (∀ r ∈ preserved, r ≠ .lr → s'.gpr r = s.gpr r) →
      (xmssPkContract p).post (s.callEntry.withRegions rd wr) (s'.withRegions rd wr) → Q s') :
    WP isa (.call fn (Impl.SlhDsa.Arm.Verify.xmssPk p f)) s Q :=
  WP.callCalls (xmssPk_correct (VP.of hV) T ht4) hpre hc hw (fun s' h₁ h₂ h₃ h₄ h₅ _ h₇ => hQ s' h₁ h₂ h₃ h₄ h₅ h₇)
    (xmssPk_noFrames p f (by rw [ht4]; exact T.noFrames))

end VG.Proof.SlhDsa.Arm.VerifyXmss
