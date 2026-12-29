module

public import VerifiedGarbage.Proof.MlDsa.X86_64.Message.Hash
public import VerifiedGarbage.Proof.MlDsa.X86_64.Message.Rel
public import VerifiedGarbage.Proof.MlDsa.X86_64.Message.SignCall
public import VerifiedGarbage.Proof.MlKem.X86_64.KCall
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Framework.X86_64.Syms
import VerifiedGarbage.Proof.MlDsa.X86_64.Message.SignCorrect
import VerifiedGarbage.Proof.MlDsa.X86_64.Message.Wipe
import VerifiedGarbage.Proof.MlKem.Mem
import VerifiedGarbage.Proof.MlKem.X86_64.Rel
import VerifiedGarbage.Proof.Sha3.X86_64.Stream.Pad
import VerifiedGarbage.Proof.Framework.X86_64.Reduce
meta import VerifiedGarbage.Proof.Framework.Contract
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.RegionsSub
meta import VerifiedGarbage.Proof.MlDsa.X86_64.Message.Hash
meta import VerifiedGarbage.Proof.MlDsa.X86_64.Message.Rel
meta import VerifiedGarbage.Proof.MlKem.X86_64.KCall
meta import VerifiedGarbage.Proof.Sha3.X86_64.Stream.Pad

/-!
# ML-DSA on x86-64, `sign_message` and `verify_message_cached`: SHAKE256 leaks only the layout

Untrusted: everything here is checked by Lean. Two runs (`Two`) of the
zeroing of the Keccak state and of the calls of the sponge functions, whose
arguments are the same in both runs (functions of the layout), leak the
same (`zeroSt_tr`, `kabs_tr`, `kpad_tr`, `ksqz_tr`); and so does `muHash`
(`muHash_tr`, or `muHash_tr_of` when where `tr` is follows from what the runs
keep rather than from the layout alone).
-/

@[expose] public section

namespace VG.Proof.MlDsa.X86_64.Message

open VG VG.X86_64 VG.Impl.MlDsa.X86_64.Message
open VG.Proof.MlDsa.Message
open VG.Proof.MlKem.X86_64 (Keep AbsorbArgs PadArgs SqueezeArgs absorb_pre pad_pre squeeze_pre)
open VG.Spec.MlDsa (Params)

section
variable {S : Sponge} {W : Nat} {I : Lay → Mem → Mem → Prop}

/-- The 1 KiB of the external functions is where the code puts it. -/
abbrev EOk (W : Nat) (L : Lay) : Prop := oE W = L.E

/-! ## Zeroing the state -/

theorem zeroSt_tr {Φ : Lay → Mem → State → Prop} (hΦ : ∀ L m t, Φ L m t → EOk W L) :
    RelCT isa (Two I Φ) (zeroSt W) fun _ _ => True := by
  have h1 := two_wp (I := I) (Φ := Φ) (Ψ := fun L _ t => t.gpr .rdi = L.ST) (c := .block ((aSt W).mov .rdi))
    (block_rsp_tr (arg_spOnly .rdi (by decide) _) fun _ _ h => h.rsp) fun L g mx m₀ t hL hc hφ => by
      have hok : (aSt W).ok = true := by
        simp only [Impl.MlDsa.X86_64.Message.aSt, Arg.ok, fScr, Bool.and_eq_true, decide_eq_true_eq]
        have := hL.hE; rw [hΦ L m₀ t hφ]; omega_arith
      refine WP.mono (Arg.mov_ok .rdi (aSt W) hok (by decide) t hc.frOk) fun t1 ⟨⟨h1, hm1, hx1⟩, k1⟩ =>
        ⟨hc.regs k1.2.1 k1.2.2 hm1 hx1 fun r hr => k1.gpr (by
          simp only [List.mem_singleton]; exact ne_cs hr (by decide)), by rw [h1, hc.aSt W (hΦ L m₀ t hφ)]⟩
  refine RelCT.seq h1 (RelCT.taint (A := taint) (Taint.ofRegs [.rsp, .rdi]) (fun a b hab => ?_) (by taint_decide))
  obtain ⟨L, _, _, _, _, _, _, _, _, c₁, c₂, f₁, f₂⟩ := hab
  refine Taint.agree_ofRegs fun r hr => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · rw [c₁.rsp, c₂.rsp]
  · rw [f₁, f₂]

/-! ## The sponge functions -/

/-- The arguments of a call of `vg_keccak_absorb`, after the moves. -/
theorem kabsArgs {L : Lay} (hL : L.Ok) (hE : EOk W L) {g mx m₀} {t t1 : State} (hc : Ctx L g mx m₀ t)
    {src len pos : Arg} (hm : Moved (absArgs W src len pos) t t1) {dp : Addr} {n q : Nat}
    (hdp : src.val t = dp) (hn : len.val t = BitVec.ofNat 64 n) (hq : pos.val t = BitVec.ofNat 64 q)
    (hql : q < 136) (hnl : n < 2 ^ 64) (dS : Region.Disjoint ⟨dp, n⟩ ⟨L.ST, 200⟩)
    (dK : Region.Disjoint ⟨dp, n⟩ ⟨L.KS, 640⟩) (kD : Region.Disjoint ⟨L.B, 168⟩ ⟨dp, n⟩) :
    AbsorbArgs t1 L.ST dp L.KS 136 q n := by
  have hc1 : Ctx L g mx m₀ t1 := hc.regs hm.2.2.1 hm.2.2.2 hm.1.2.1 hm.1.2.2 fun r hr => hm.2.gpr (argRegs_cs r hr)
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := argsIn6 hm.1.1
  rw [hc.aSt W hE] at e1
  rw [hc.aKs W hE] at e6
  rw [hdp] at e4
  rw [hn] at e5
  rw [hq] at e3
  exact ⟨e1, e2, e3, e4, e5, e6, by decide, hql, hnl, st_ks, dS, dK, k16 hc1 (k_st hL), k16 hc1 kD,
    k16 hc1 (k_ks hL)⟩

/-- Two runs of a call of `vg_keccak_absorb` whose arguments are the same
functions of the layout in both. -/
theorem kabs_tr_of (hK : SpOk S) {Φ : Lay → Mem → State → Prop} (hΦ : ∀ L m t, Φ L m t → EOk W L) {src len pos : Arg}
    (hok : (absArgs W src len pos).all Arg.ok = true) (dp : Lay → Addr) (n q : Lay → Nat)
    (hv : ∀ (L : Lay) g mx m (t : State), L.Ok → Ctx L g mx m t → Φ L m t →
      src.val t = dp L ∧ len.val t = BitVec.ofNat 64 (n L) ∧ pos.val t = BitVec.ofNat 64 (q L))
    (hs : ∀ (L : Lay) m (t : State), L.Ok → Φ L m t →
      q L < 136 ∧ n L < 2 ^ 64 ∧ (∃ R ∈ L.rd ++ L.FR :: L.wr, Within ⟨dp L, n L⟩ R) ∧
      Region.Disjoint ⟨dp L, n L⟩ ⟨L.ST, 200⟩ ∧ Region.Disjoint ⟨dp L, n L⟩ ⟨L.KS, 640⟩ ∧
      Region.Disjoint ⟨L.B, 168⟩ ⟨dp L, n L⟩) :
    RelCT isa (Two I Φ) (kabs S W src len pos) fun _ _ => True := by
  have args : ∀ (L : Lay) g mx m₀ (t t1 : State), L.Ok → Ctx L g mx m₀ t → Φ L m₀ t →
      Moved (absArgs W src len pos) t t1 → AbsorbArgs t1 L.ST (dp L) L.KS 136 (q L) (n L) :=
    fun L g mx m₀ t t1 hL hc hφ hm => by
      obtain ⟨h1, h2, h3⟩ := hv L g mx m₀ t hL hc hφ
      obtain ⟨s1, s2, _, s4, s5, s6⟩ := hs L m₀ t hL hφ
      exact kabsArgs hL (hΦ L m₀ t hφ) hc hm h1 h2 h3 s1 s2 s4 s5 s6
  refine call_tr hok hK.absorb.ok hK.absorb.ct (fun L => [⟨dp L, n L⟩]) (fun L => [⟨L.ST, 200⟩, ⟨L.KS, 640⟩])
    (fun L g mx m₀ t t1 hL hc hφ hm => absorb_pre (args L g mx m₀ t t1 hL hc hφ hm))
    (fun L g₁ g₂ mx₁ mx₂ m₁ m₂ a b a1 b1 hL _ c₁ c₂ φ₁ φ₂ f₁ f₂ _ _ => ?_) fun L _ _ m₀ t hL _ hφ => ?_
  · have x := args L g₁ mx₁ m₁ a a1 hL c₁ φ₁ f₁
    have y := args L g₂ mx₂ m₂ b b1 hL c₂ φ₂ f₂
    simp only [Proof.Sha3.absorbX86_64, gpr_ce _ _ _ (by decide : Reg.rdi ≠ .rsp),
      gpr_ce _ _ _ (by decide : Reg.rsi ≠ .rsp), gpr_ce _ _ _ (by decide : Reg.rdx ≠ .rsp),
      gpr_ce _ _ _ (by decide : Reg.rcx ≠ .rsp), gpr_ce _ _ _ (by decide : Reg.r8 ≠ .rsp),
      gpr_ce _ _ _ (by decide : Reg.r9 ≠ .rsp), rsp_ce, x.rdi, x.rsi, x.rdx, x.rcx, x.r8, x.r9, y.rdi, y.rsi,
      y.rdx, y.rcx, y.r8, y.r9, f₁.2.gpr (by decide : Reg.rsp ∉ argRegs), f₂.2.gpr (by decide : Reg.rsp ∉ argRegs),
      c₁.rsp, c₂.rsp, and_self]
  · obtain ⟨_, _, hin, _, _, _⟩ := hs L m₀ t hL hφ
    obtain ⟨R, hR, hX⟩ := hL.inX
    refine ⟨fun r hr => ?_, fun r hr => ?_⟩
    · simp only [List.mem_singleton] at hr; subst hr; exact hin
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      exacts [⟨R, hR, w_st.trans hX⟩, ⟨R, hR, w_ks.trans hX⟩]

theorem kabs_tr (hK : SpOk S) {Φ : Lay → Mem → State → Prop} (hΦ : ∀ L m t, Φ L m t → EOk W L) {src len pos : Arg}
    (hok : (absArgs W src len pos).all Arg.ok = true) (dp : Lay → Addr) (n q : Lay → Nat)
    (hv : ∀ (L : Lay) g mx m (t : State), L.Ok → Ctx L g mx m t → Φ L m t →
      src.val t = dp L ∧ len.val t = BitVec.ofNat 64 (n L) ∧ pos.val t = BitVec.ofNat 64 (q L))
    (hs : ∀ L : Lay, L.Ok → q L < 136 ∧ n L < 2 ^ 64 ∧ (∃ R ∈ L.rd ++ L.FR :: L.wr, Within ⟨dp L, n L⟩ R) ∧
      Region.Disjoint ⟨dp L, n L⟩ ⟨L.ST, 200⟩ ∧ Region.Disjoint ⟨dp L, n L⟩ ⟨L.KS, 640⟩ ∧
      Region.Disjoint ⟨L.B, 168⟩ ⟨dp L, n L⟩) :
    RelCT isa (Two I Φ) (kabs S W src len pos) fun _ _ => True :=
  kabs_tr_of hK hΦ hok dp n q hv fun L _ _ hL _ => hs L hL

theorem kpad_tr (hK : SpOk S) {Φ : Lay → Mem → State → Prop} (hΦ : ∀ L m t, Φ L m t → EOk W L) {pos : Arg}
    (hok : (padArgs W pos).all Arg.ok = true) (q : Lay → Nat)
    (hv : ∀ (L : Lay) g mx m (t : State), L.Ok → Ctx L g mx m t → Φ L m t → pos.val t = BitVec.ofNat 64 (q L))
    (hs : ∀ L : Lay, L.Ok → q L < 136) :
    RelCT isa (Two I Φ) (kpad S W pos) fun _ _ => True := by
  have args : ∀ (L : Lay) g mx m₀ (t t1 : State), L.Ok → Ctx L g mx m₀ t → Φ L m₀ t →
      Moved (padArgs W pos) t t1 → PadArgs t1 L.ST L.KS 136 (q L) :=
    fun L g mx m₀ t t1 hL hc hφ hm => by
      have hc1 : Ctx L g mx m₀ t1 :=
        hc.regs hm.2.2.1 hm.2.2.2 hm.1.2.1 hm.1.2.2 fun r hr => hm.2.gpr (argRegs_cs r hr)
      obtain ⟨e1, e2, e3, _, e5⟩ := argsIn5 hm.1.1
      rw [hc.aSt W (hΦ L m₀ t hφ)] at e1
      rw [hc.aKs W (hΦ L m₀ t hφ)] at e5
      rw [hv L g mx m₀ t hL hc hφ] at e3
      exact ⟨e1, e2, e3, e5, by decide, hs L hL, st_ks, k16 hc1 (k_st hL), k16 hc1 (k_ks hL)⟩
  refine call_tr hok hK.pad.ok hK.pad.ct
    (fun _ => []) (fun L => [⟨L.ST, 200⟩, ⟨L.KS, 640⟩])
    (fun L g mx m₀ t t1 hL hc hφ hm => pad_pre (args L g mx m₀ t t1 hL hc hφ hm))
    (fun L g₁ g₂ mx₁ mx₂ m₁ m₂ a b a1 b1 hL _ c₁ c₂ φ₁ φ₂ f₁ f₂ _ _ => ?_) fun L _ _ m₀ t hL _ hφ => ?_
  · have x := args L g₁ mx₁ m₁ a a1 hL c₁ φ₁ f₁
    have y := args L g₂ mx₂ m₂ b b1 hL c₂ φ₂ f₂
    simp only [Proof.Sha3.padX86_64, gpr_ce _ _ _ (by decide : Reg.rdi ≠ .rsp),
      gpr_ce _ _ _ (by decide : Reg.rsi ≠ .rsp), gpr_ce _ _ _ (by decide : Reg.rdx ≠ .rsp),
      gpr_ce _ _ _ (by decide : Reg.r8 ≠ .rsp), rsp_ce, x.rdi, x.rsi, x.rdx, x.r8, y.rdi, y.rsi, y.rdx, y.r8,
      f₁.2.gpr (by decide : Reg.rsp ∉ argRegs), f₂.2.gpr (by decide : Reg.rsp ∉ argRegs), c₁.rsp, c₂.rsp,
      and_self]
  · obtain ⟨R, hR, hX⟩ := hL.inX
    refine ⟨fun r hr => by simp at hr, fun r hr => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    exacts [⟨R, hR, w_st.trans hX⟩, ⟨R, hR, w_ks.trans hX⟩]

theorem ksqz_tr (hK : SpOk S) {Φ : Lay → Mem → State → Prop} (hΦ : ∀ L m t, Φ L m t → EOk W L)
    (hok : (sqzArgs W).all Arg.ok = true) :
    RelCT isa (Two I Φ) (ksqz S W) fun _ _ => True := by
  have args : ∀ (L : Lay) g mx m₀ (t t1 : State), L.Ok → Ctx L g mx m₀ t → Φ L m₀ t →
      Moved (sqzArgs W) t t1 → SqueezeArgs t1 L.ST L.MU L.KS 136 0 64 :=
    fun L g mx m₀ t t1 hL hc hφ hm => by
      have hc1 : Ctx L g mx m₀ t1 :=
        hc.regs hm.2.2.1 hm.2.2.2 hm.1.2.1 hm.1.2.2 fun r hr => hm.2.gpr (argRegs_cs r hr)
      obtain ⟨e1, e2, e3, e4, e5, e6⟩ := argsIn6 hm.1.1
      rw [hc.aSt W (hΦ L m₀ t hφ)] at e1
      rw [hc.aKs W (hΦ L m₀ t hφ)] at e6
      rw [hc.aMu W (hΦ L m₀ t hφ)] at e4
      exact ⟨e1, e2, e3, e4, e5, e6, by decide, by decide, by decide, st_mu, st_ks, mu_ks, k16 hc1 (k_st hL),
        k16 hc1 (k_mu hL), k16 hc1 (k_ks hL)⟩
  refine call_tr hok hK.squeeze.ok hK.squeeze.ct (fun _ => []) (fun L => [⟨L.ST, 200⟩, ⟨L.MU, 64⟩, ⟨L.KS, 640⟩])
    (fun L g mx m₀ t t1 hL hc hφ hm => squeeze_pre (args L g mx m₀ t t1 hL hc hφ hm))
    (fun L g₁ g₂ mx₁ mx₂ m₁ m₂ a b a1 b1 hL _ c₁ c₂ φ₁ φ₂ f₁ f₂ _ _ => ?_) fun L _ _ m₀ t hL _ hφ => ?_
  · have x := args L g₁ mx₁ m₁ a a1 hL c₁ φ₁ f₁
    have y := args L g₂ mx₂ m₂ b b1 hL c₂ φ₂ f₂
    simp only [Proof.Sha3.squeezeX86_64, gpr_ce _ _ _ (by decide : Reg.rdi ≠ .rsp),
      gpr_ce _ _ _ (by decide : Reg.rsi ≠ .rsp), gpr_ce _ _ _ (by decide : Reg.rdx ≠ .rsp),
      gpr_ce _ _ _ (by decide : Reg.rcx ≠ .rsp), gpr_ce _ _ _ (by decide : Reg.r8 ≠ .rsp),
      gpr_ce _ _ _ (by decide : Reg.r9 ≠ .rsp), rsp_ce, x.rdi, x.rsi, x.rdx, x.rcx, x.r8, x.r9, y.rdi, y.rsi,
      y.rdx, y.rcx, y.r8, y.r9, f₁.2.gpr (by decide : Reg.rsp ∉ argRegs), f₂.2.gpr (by decide : Reg.rsp ∉ argRegs),
      c₁.rsp, c₂.rsp, and_self]
  · obtain ⟨R, hR, hX⟩ := hL.inX
    refine ⟨fun r hr => by simp at hr, fun r hr => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    exacts [⟨R, hR, w_st.trans hX⟩, ⟨R, hR, w_mu.trans hX⟩, ⟨R, hR, w_ks.trans hX⟩]

/-! ## `μ` and `tr` -/

/-- Where the two bytes of the formatted message are. -/
theorem hdrSide {L : Lay} (hL : L.Ok) : 64 < 136 ∧ 2 < 2 ^ 64 ∧ (∃ R ∈ L.rd ++ L.FR :: L.wr, Within ⟨L.SP, 2⟩ R) ∧
    Region.Disjoint ⟨L.SP, 2⟩ ⟨L.ST, 200⟩ ∧ Region.Disjoint ⟨L.SP, 2⟩ ⟨L.KS, 640⟩ ∧
    Region.Disjoint ⟨L.B, 168⟩ ⟨L.SP, 2⟩ :=
  ⟨by decide, by decide, ⟨L.FR, by simp, within_base _ (by decide)⟩,
    by have := hL.stk_x (d := 168) (n := 2) (e := 0) (k := 200) (by decide) (by decide); simpa only [x0] using this,
    hL.stk_x (d := 168) (n := 2) (by decide) (by decide), Offset.base_disjoint _ (by decide) (by decide)⟩

/-- Where the context string is. -/
theorem ctxSide {L : Lay} (hL : L.Ok) : 66 < 136 ∧ L.ctxLen.toNat < 2 ^ 64 ∧
    (∃ R ∈ L.rd ++ L.FR :: L.wr, Within ⟨L.ctx, L.ctxLen.toNat⟩ R) ∧
    Region.Disjoint ⟨L.ctx, L.ctxLen.toNat⟩ ⟨L.ST, 200⟩ ∧ Region.Disjoint ⟨L.ctx, L.ctxLen.toNat⟩ ⟨L.KS, 640⟩ ∧
    Region.Disjoint ⟨L.B, 168⟩ ⟨L.ctx, L.ctxLen.toNat⟩ :=
  ⟨by decide, L.ctxLen.isLt, ⟨L.CTX, List.mem_append_left _ hL.inCtx, within_self _⟩,
    by have := hL.x_r hL.xCtx (e := 0) (k := 200) (by decide); simpa only [x0] using this.symm,
    (hL.x_r hL.xCtx (e := 200) (k := 640) (by decide)).symm,
    hL.stk0_r hL.kCtx (by decide)⟩

/-- Where the message is. -/
theorem msgSide {L : Lay} (hL : L.Ok) {q : Nat} (hq : q < 136) : q < 136 ∧ L.len.toNat < 2 ^ 64 ∧
    (∃ R ∈ L.rd ++ L.FR :: L.wr, Within ⟨L.msg, L.len.toNat⟩ R) ∧
    Region.Disjoint ⟨L.msg, L.len.toNat⟩ ⟨L.ST, 200⟩ ∧ Region.Disjoint ⟨L.msg, L.len.toNat⟩ ⟨L.KS, 640⟩ ∧
    Region.Disjoint ⟨L.B, 168⟩ ⟨L.msg, L.len.toNat⟩ :=
  ⟨hq, L.len.isLt, ⟨L.MSG, List.mem_append_left _ hL.inMsg, within_self _⟩,
    by have := hL.x_r hL.xMsg (e := 0) (k := 200) (by decide); simpa only [x0] using this.symm,
    (hL.x_r hL.xMsg (e := 200) (k := 640) (by decide)).symm,
    hL.stk0_r hL.kMsg (by decide)⟩

theorem absOk' (hE : oE W + 1024 < 2 ^ 31) {src len pos : Arg} (h1 : src.ok = true) (h2 : len.ok = true)
    (h3 : pos.ok = true) : (absArgs W src len pos).all Arg.ok = true := by
  simp only [absArgs, List.all_cons, List.all_nil, h1, h2, h3, Bool.and_true, Bool.true_and]
  simp only [Impl.MlDsa.X86_64.Message.aSt, Impl.MlDsa.X86_64.Message.aKs, Arg.ok, fScr, Bool.and_eq_true,
    decide_eq_true_eq]
  omega_arith

/-- The position after the context string. -/
abbrev qCtx (L : Lay) : Nat := (66 + L.ctxLen.toNat) % 136
/-- The position after the message. -/
abbrev qMsg (L : Lay) : Nat := (qCtx L + L.len.toNat) % 136

/-- `muHash`, with `tr` where a property `G` of the layout, which the runs
keep, says it is. -/
theorem muHash_tr_of (hK : SpOk S) (hE : oE W + 1024 < 2 ^ 31) {Φ : Lay → Mem → State → Prop} {G : Lay → Prop}
    (hΦ : ∀ L m t, Φ L m t → EOk W L ∧ G L) {tr : Arg} (hok : tr.ok = true) (trp : Lay → Addr)
    (htr : ∀ (L : Lay) g mx m (t : State), Ctx L g mx m t → EOk W L → tr.val t = trp L)
    (hs : ∀ L : Lay, L.Ok → G L → (∃ R ∈ L.rd ++ L.FR :: L.wr, Within ⟨trp L, 64⟩ R) ∧
      Region.Disjoint ⟨trp L, 64⟩ ⟨L.ST, 200⟩ ∧ Region.Disjoint ⟨trp L, 64⟩ ⟨L.KS, 640⟩ ∧
      Region.Disjoint ⟨L.B, 168⟩ ⟨trp L, 64⟩) :
    RelCT isa (Two I Φ) (muHash S W tr) fun _ _ => True := by
  -- The relation keeps only `EOk` and the position in `rax`.
  let Ψ : (Lay → Nat) → Lay → Mem → State → Prop := fun q L _ t => EOk W L ∧ (t.gpr .rax).toNat = q L
  have z := two_wp (I := I) (Ψ := fun L _ _ => EOk W L ∧ G L) (zeroSt_tr fun L m t h => (hΦ L m t h).1)
    fun L g mx m₀ t hL hc hφ => WP.mono (zeroSt_ok hL (hΦ L m₀ t hφ).1 hc) fun t' ⟨hc', _⟩ =>
      ⟨hc', hΦ L m₀ t hφ⟩
  have a1 := two_wp (I := I) (Ψ := Ψ fun _ => 64)
    (kabs_tr_of hK (Φ := fun L _ _ => EOk W L ∧ G L) (fun _ _ _ h => h.1) (absOk' hE hok rfl rfl) trp (fun _ => 64)
      (fun _ => 0) (fun L g mx m t _ hc hφ => ⟨htr L g mx m t hc hφ.1, rfl, rfl⟩)
      fun L _ _ hL hG => ⟨by decide, by decide, (hs L hL hG.2).1, (hs L hL hG.2).2.1, (hs L hL hG.2).2.2.1,
        (hs L hL hG.2).2.2.2⟩)
    fun L g mx m₀ t hL hc hφ => by
      obtain ⟨a, b, c, d⟩ := hs L hL hφ.2
      exact WP.mono (kabs_ok hK hL hφ.1 hc (src := tr) (len := .imm 64) (pos := .imm 0) (n := 64) (q := 0)
        (absOk' hE hok rfl rfl) (htr L g mx m₀ t hc hφ.1) rfl rfl (by decide)
        (by decide) a b c d) fun t' ⟨hc', _, _, hx⟩ => ⟨hc', hφ.1, hx⟩
  have a2 := two_wp (I := I) (Φ := Ψ fun _ => 64) (Ψ := Ψ fun _ => 66)
    (kabs_tr hK (src := .sp) (len := .imm 2) (pos := .imm 64) (fun _ _ _ h => h.1) (absOk' hE rfl rfl rfl) (fun L => L.SP) (fun _ => 2) (fun _ => 64)
      (fun L g mx m t _ hc _ => ⟨hc.rsp, rfl, rfl⟩) fun L hL => hdrSide hL)
    fun L g mx m₀ t hL hc hφ => by
      obtain ⟨a, b, c, d, e, f⟩ := hdrSide hL
      exact WP.mono (kabs_ok hK hL hφ.1 hc (src := .sp) (len := .imm 2) (pos := .imm 64) (n := 2) (q := 64)
        (absOk' hE rfl rfl rfl) hc.rsp rfl rfl a b c d e f)
        fun t' ⟨hc', _, _, hx⟩ => ⟨hc', hφ.1, hx⟩
  have a3 := two_wp (I := I) (Φ := Ψ fun _ => 66) (Ψ := Ψ qCtx)
    (kabs_tr hK (src := .slot fCtx) (len := .slot fCtxLen) (pos := .imm 66) (fun _ _ _ h => h.1)
      (absOk' hE (by decide) (by decide) (by decide)) (fun L => L.ctx)
      (fun L => L.ctxLen.toNat) (fun _ => 66)
      (fun L g mx m t _ hc _ => ⟨by rw [hc.slot, fCtx, hc.pCtx], by rw [hc.slot, fCtxLen, hc.pCtxLen,
        ofNat_toNat_self], rfl⟩) fun L hL => ctxSide hL)
    fun L g mx m₀ t hL hc hφ => by
      obtain ⟨a, b, c, d, e, f⟩ := ctxSide hL
      exact WP.mono (kabs_ok hK hL hφ.1 hc (src := .slot fCtx) (len := .slot fCtxLen) (pos := .imm 66) (q := 66)
        (absOk' hE (by decide) (by decide) (by decide))
        (by rw [hc.slot, fCtx, hc.pCtx]) (by rw [hc.slot, fCtxLen, hc.pCtxLen, ofNat_toNat_self]) rfl a b c d e f)
        fun t' ⟨hc', _, _, hx⟩ => ⟨hc', hφ.1, hx⟩
  have a4 := two_wp (I := I) (Φ := Ψ qCtx) (Ψ := Ψ qMsg)
    (kabs_tr hK (src := .slot fMsg) (len := .slot fLen) (pos := .ret) (fun _ _ _ h => h.1)
      (absOk' hE (by decide) (by decide) rfl) (fun L => L.msg)
      (fun L => L.len.toNat) qCtx
      (fun L g mx m t _ hc hφ => ⟨by rw [hc.slot, fMsg, hc.pMsg], by rw [hc.slot, fLen, hc.pLen,
        ofNat_toNat_self], ofNat_toNat_eq hφ.2⟩) fun L hL => msgSide hL (Nat.mod_lt _ (by decide)))
    fun L g mx m₀ t hL hc hφ => by
      obtain ⟨a, b, c, d, e, f⟩ := msgSide hL (Nat.mod_lt (66 + L.ctxLen.toNat) (by decide : 136 > 0))
      exact WP.mono (kabs_ok hK hL hφ.1 hc (src := .slot fMsg) (len := .slot fLen) (pos := .ret)
        (absOk' hE (by decide) (by decide) rfl)
        (by rw [hc.slot, fMsg, hc.pMsg]) (by rw [hc.slot, fLen, hc.pLen, ofNat_toNat_self])
        (ofNat_toNat_eq hφ.2) a b c d e f)
        fun t' ⟨hc', _, _, hx⟩ => ⟨hc', hφ.1, hx⟩
  have pd := kpad_tr hK (I := I) (Φ := Ψ qMsg) (fun _ _ _ h => h.1) (pos := .ret) (by
      simp only [padArgs, Impl.MlDsa.X86_64.Message.aSt, Impl.MlDsa.X86_64.Message.aKs, List.all_cons,
        List.all_nil, Arg.ok, fScr, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq, true_and]
      omega_arith) qMsg (fun L g mx m t _ _ hφ => ofNat_toNat_eq hφ.2) fun L _ => Nat.mod_lt _ (by decide)
  have pd' := two_wp (I := I) (Φ := Ψ qMsg) (Ψ := fun L _ _ => EOk W L) pd
    fun L g mx m₀ t hL hc hφ => WP.mono (kpad_ok hK hL hφ.1 hc (pos := .ret) (by
      simp only [padArgs, Impl.MlDsa.X86_64.Message.aSt, Impl.MlDsa.X86_64.Message.aKs, List.all_cons,
        List.all_nil, Arg.ok, fScr, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq, true_and]
      omega_arith) (ofNat_toNat_eq hφ.2) (Nat.mod_lt _ (by decide))) fun t' ⟨hc', _⟩ => ⟨hc', hφ.1⟩
  have sq := ksqz_tr hK (I := I) (Φ := fun L _ _ => EOk W L) (fun _ _ _ h => h) (by
    simp only [sqzArgs, Impl.MlDsa.X86_64.Message.aSt, Impl.MlDsa.X86_64.Message.aMu,
      Impl.MlDsa.X86_64.Message.aKs, List.all_cons, List.all_nil, Arg.ok, fScr, Bool.and_true,
      Bool.and_eq_true, decide_eq_true_eq]
    omega_arith)
  exact RelCT.seq (RelCT.mono z (fun a b h => h) fun _ _ h => h)
    (a1.seq (a2.seq (a3.seq (a4.seq (pd'.seq sq)))))

theorem muHash_tr (hK : SpOk S) (hE : oE W + 1024 < 2 ^ 31) {Φ : Lay → Mem → State → Prop}
    (hΦ : ∀ L m t, Φ L m t → EOk W L) {tr : Arg} (hok : tr.ok = true) (trp : Lay → Addr)
    (htr : ∀ (L : Lay) g mx m (t : State), Ctx L g mx m t → EOk W L → tr.val t = trp L)
    (hs : ∀ L : Lay, L.Ok → (∃ R ∈ L.rd ++ L.FR :: L.wr, Within ⟨trp L, 64⟩ R) ∧
      Region.Disjoint ⟨trp L, 64⟩ ⟨L.ST, 200⟩ ∧ Region.Disjoint ⟨trp L, 64⟩ ⟨L.KS, 640⟩ ∧
      Region.Disjoint ⟨L.B, 168⟩ ⟨trp L, 64⟩) :
    RelCT isa (Two I Φ) (muHash S W tr) fun _ _ => True :=
  muHash_tr_of hK hE (G := fun _ => True) (fun L m t h => ⟨hΦ L m t h, trivial⟩) hok trp htr fun L hL _ => hs L hL

end

end VG.Proof.MlDsa.X86_64.Message

end

/-!
# ML-DSA on x86-64, `sign_message`: constant time

Untrusted: everything here is checked by Lean. Two runs from states that
satisfy the contract and agree on its public data, which includes what
`signMessageLeak` says (`signI`), leak the same: the branch on `ctx_len`,
the moves and the frame depend only on the pointers and the lengths; the
hashing leaks only the layout (`muHash_tr`); and the call of the signing
function on `μ` leaks only `signLeak` of the key, `μ` and `rnd`, which is
`signMessageLeak` of the inputs (`signCall_tr`).
-/

@[expose] public section

namespace VG.Proof.MlDsa.X86_64.Message

open VG VG.X86_64 VG.Impl.MlDsa.X86_64.Message
open VG.Proof.MlDsa.Message
open VG.Proof.MlKem.X86_64 (Keep RelCT.postDep)
open VG.Proof.MlDsa.X86_64.Sign (signK scrLen)
open VG.Spec.MlDsa
open VG.Impl.MlDsa (KeyForm signWords)
open VG.Impl.MlDsa.X86_64 (callFlag)
open VG.Spec.Sha3 (bytesAt)

section
variable {S : Sponge} {p : Params} {key : KeyForm}

/-- What the contract says two runs agree on, beyond the pointers and lengths. -/
def signI (p : Params) (key : KeyForm) (L : Lay) (m₁ m₂ : Mem) : Prop :=
  signMessageLeak p (bytesAt m₁ L.key p.skLen) (bytesAt m₁ L.msg L.len.toNat) (bytesAt m₁ L.ctx L.ctxLen.toNat)
      (bytesAt m₁ L.rnd 32) =
    signMessageLeak p (bytesAt m₂ L.key p.skLen) (bytesAt m₂ L.msg L.len.toNat)
      (bytesAt m₂ L.ctx L.ctxLen.toNat) (bytesAt m₂ L.rnd 32) ∧
    keyFlag p.skLen key m₁ L.key = keyFlag p.skLen key m₂ L.key

/-- The layout is that of a run of `sign_message` from a state with the
memory `m`, past the branch on `ctx_len`. -/
def SOk (p : Params) (key : KeyForm) (L : Lay) (m : Mem) : Prop :=
  ∃ σ ys, SPre p key σ ∧ (σ.gpr .r8).toNat < 256 ∧ slay p key σ ys = L ∧ σ.mem = m

/-- The state names the addresses of the layout for the callee's callees `N`. -/
abbrev SyOk (N : List String) (L : Lay) (t : State) : Prop := L.nsy = N.map t.syms

/-- `μ` at `X + 840`. -/
def MuOk (L : Lay) (m : Mem) (t : State) : Prop :=
  bytesAt t.mem L.MU 64 = H (bytesAt m (L.key + BitVec.ofNat 64 64) 64 ++ hdrBytes L ++
    bytesAt m L.ctx L.ctxLen.toNat ++ bytesAt m L.msg L.len.toNat) 64

/-- What `sign_message` leaks is what the signing function on `μ` leaks, for
the `μ` it computes. -/
theorem leak_eq {L : Lay} (hk : 128 ≤ p.skLen) (hL : L.Ok) (m : Mem) :
    signMessageLeak p (bytesAt m L.key p.skLen) (bytesAt m L.msg L.len.toNat) (bytesAt m L.ctx L.ctxLen.toNat)
        (bytesAt m L.rnd 32) =
      signLeak p (bytesAt m L.key p.skLen) (H (bytesAt m (L.key + BitVec.ofNat 64 64) 64 ++ hdrBytes L ++
        bytesAt m L.ctx L.ctxLen.toNat ++ bytesAt m L.msg L.len.toNat) 64) (bytesAt m L.rnd 32) := by
  rw [signMessageLeak, formatMessage_some (by rw [Proof.MlKem.bytesAt_length]; exact hL.ctxLt)]
  simp only [messageRep, skTr, hdrBytes, Proof.MlKem.bytesAt_length, List.append_assoc]
  rw [Proof.MlKem.bytesAt_slice _ _ (by omega_using [hk])]

/-- What a layout of `sign_message` says of `rnd`, `sig` and `scratch`. -/
structure SFacts (p : Params) (key : KeyForm) (L : Lay) : Prop where
  len : L.keyLen = keyLen p key
  keyGe : p.skLen ≤ L.keyLen
  sk : 128 ≤ p.skLen
  e : oE (signWords p key) = L.E
  xRnd : L.XS.Disjoint ⟨L.rnd, 32⟩
  kRnd : L.STK.Disjoint ⟨L.rnd, 32⟩
  inRnd : (⟨L.rnd, 32⟩ : Region) ∈ L.rd
  inSig : (⟨L.sig, p.sigLen⟩ : Region) ∈ L.wr
  inScr : ∃ R ∈ L.wr, Within ⟨L.scr, 8 * signWords p key⟩ R
  inMu : ∃ R ∈ L.wr, Within ⟨L.MU, 64⟩ R

theorem SOk.facts (hp : p ∈ params) {L : Lay} {m : Mem} (h : SOk p key L m) : SFacts p key L := by
  obtain ⟨σ, ys, hσ, _, rfl, -⟩ := h
  exact ⟨rfl, (keyLen_ge hp key).2.2, (skLen_ge hp).1, rfl, hσ.rndScr.symm.sub_left (slay_X p key σ ys).sub, hσ.kRnd ys,
    by simp [slay, hσ.rd], by simp [slay, hσ.wr],
    ⟨rScr p key σ, by simp [slay, hσ.wr], within_base _ (by rw [mScr_eq p key]; simp [oE])⟩,
    ⟨rScr p key σ, by simp [slay, hσ.wr], mu_within p key σ ys⟩⟩

/-- The registers after the moves of the arguments of the signing function on `μ`. -/
theorem signRegsL {L : Lay} (hE : oE (signWords p key) = L.E) {g : Reg → BitVec 64} {mx : BitVec 32} {m₀ : Mem} {t t1 : State}
    (hc : Ctx L g mx m₀ t) (hm : SMoved p key L.key m₀ t t1) :
    t1.gpr .rdi = L.key ∧ t1.gpr .rsi = L.MU ∧ t1.gpr .rdx = L.rnd ∧ t1.gpr .rcx = L.sig ∧
      t1.gpr .r8 = L.scr ∧ t1.gpr .r9 = keyFlag p.skLen key m₀ L.key := by
  obtain ⟨e1, e2, e3, e4, e5⟩ := argsIn5 hm.args
  rw [hc.slot, fKey, hc.pKey] at e1
  rw [hc.aMu _ hE] at e2
  rw [hc.slot, fRnd, hc.pRnd] at e3
  rw [hc.slot, fSig, hc.pSig] at e4
  rw [hc.slot, fScr, hc.pScr] at e5
  exact ⟨e1, e2, e3, e4, e5, hm.val⟩

/-- Two runs of the call of the signing function on `μ`. -/
theorem signCall_tr {N : List String} {n : String} {c : Prog isa} (hS : SignFn p N c) (hp : p ∈ params) :
    RelCT isa (Two (signI p key) fun L m t => SOk p key L m ∧ MuOk L m t ∧ SyOk N L t)
      (callK n c (signArgs p key) .r9 p.skLen key (callFlag .r9 key)) fun _ _ => True := by
  refine callK_tr (flagCall_flag key) (Z := fun f => key = .matrix → f ≠ 0) (k := Sign.signKN p 192 N) (signArgs_ok hp key) (by decide) (by decide) (signArgs_flag p key)
    (fun _ _ _ ⟨⟨_, _, _, _, h, _⟩, _⟩ => by rw [← h]; rfl) (fun _ _ _ h => h.2) hS.ok hS.ct
    (fun L m => [⟨L.key, keyUse p p.skLen (keyFlag p.skLen key m L.key)⟩, ⟨L.MU, 64⟩, ⟨L.rnd, 32⟩]) 
    (fun L m => [⟨L.sig, p.sigLen⟩, ⟨L.scr, scrUse p (keyFlag p.skLen key m L.key)⟩])
    (fun L g mx m₀ t t1 hL hc hφ hm hz => ?_) (fun L g₁ g₂ mx₁ mx₂ m₁ m₂ a b a1 b1 hL hi c₁ c₂ φ₁ φ₂ f₁ f₂ ya yb => ?_)
    (fun L g mx m₀ t hL hc hφ => ?_)
  · obtain ⟨⟨σ, ys, hσ, h8, rfl, hm₀⟩, -⟩ := hφ
    subst hm₀
    exact signK_pre hp hσ h8 hc rfl hm hz
  refine ⟨?_, fun f hf => ?_⟩
  swap
  · have e := List.map_inj_left.mp (φ₁.2.2.symm.trans φ₂.2.2) f hf
    exact (congrFun ya f).trans (e.trans (congrFun yb f).symm)
  · have F := φ₁.1.facts hp
    obtain ⟨x1, x2, x3, x4, x5, x6⟩ := signRegsL F.e c₁ f₁
    obtain ⟨y1, y2, y3, y4, y5, y6⟩ := signRegsL F.e c₂ f₂
    simp only [signK, State.withRegions_mem, gpr_ce _ _ _ (by decide : Reg.rdi ≠ .rsp),
      gpr_ce _ _ _ (by decide : Reg.rsi ≠ .rsp), gpr_ce _ _ _ (by decide : Reg.rdx ≠ .rsp),
      gpr_ce _ _ _ (by decide : Reg.rcx ≠ .rsp), gpr_ce _ _ _ (by decide : Reg.r8 ≠ .rsp), rsp_ce,
      x1, x2, x3, y1, y2, y3, f₁.keep.gpr (by decide : Reg.rsp ∉ argRegs), f₂.keep.gpr (by decide : Reg.rsp ∉ argRegs),
      c₁.rsp, c₂.rsp, true_and]
    refine ⟨x4.trans y4.symm, x5.trans y5.symm, ?_, by
      rw [gpr_ce _ _ _ (by decide : Reg.r9 ≠ .rsp), gpr_ce _ _ _ (by decide : Reg.r9 ≠ .rsp), x6, y6]; exact hi.2⟩
    have hk := hL.hKey
    have hkk := F.keyGe
    have kK : L.STK.Disjoint ⟨L.key, p.skLen⟩ := hL.kKey.sub_right (Region.sub_prefix hkk)
    have xK : L.XS.Disjoint ⟨L.key, p.skLen⟩ := hL.xKey.sub_right (Region.sub_prefix hkk)
    have ek : ∀ {g mx m₀} {a a1 : State}, Ctx L g mx m₀ a → SMoved p key L.key m₀ a a1 →
        bytesAt a1.callEntry.mem L.key p.skLen = bytesAt m₀ L.key p.skLen := fun c f => by
      rw [(f.ctx c).ce_bytesAt
        (hL.stk_r (r := ⟨L.key, p.skLen⟩) kK (d := 160) (n := 8) (by decide)) (by omega_using [hk, hkk]),
        f.mem, c.bytesAt_eq xK kK (by omega_using [hk, hkk])]
    have er : ∀ {g mx m₀} {a a1 : State}, Ctx L g mx m₀ a → SMoved p key L.key m₀ a a1 →
        bytesAt a1.callEntry.mem L.rnd 32 = bytesAt m₀ L.rnd 32 := fun c f => by
      rw [(f.ctx c).ce_bytesAt
        (hL.stk_r F.kRnd (d := 160) (n := 8) (by decide)) (by decide), f.mem,
        c.bytesAt_eq F.xRnd F.kRnd (by decide)]
    have eμ : ∀ {g mx m₀} {a a1 : State}, Ctx L g mx m₀ a → SMoved p key L.key m₀ a a1 →
        bytesAt a1.callEntry.mem L.MU 64 = bytesAt a.mem L.MU 64 := fun c f => by
      rw [(f.ctx c).ce_bytesAt
        (hL.stk_x (d := 160) (n := 8) (e := 840) (k := 64) (by decide) (by decide)) (by decide), f.mem]
    rw [ek c₁ f₁, ek c₂ f₂, er c₁ f₁, er c₂ f₂, eμ c₁ f₁, eμ c₂ f₂, φ₁.2.1, φ₂.2.1,
      ← leak_eq F.sk hL, ← leak_eq F.sk hL]
    exact hi.1
  · have F := hφ.1.facts hp
    refine ⟨fun r hr => ?_, fun hz r hr => ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · refine ⟨_, List.mem_append_left _ hL.inKey, within_base _ ?_⟩
        rw [F.len]; exact keyUse_le p p.skLen key _ _
      · obtain ⟨R, hR, hw⟩ := F.inMu; exact ⟨R, by simp [hR], hw⟩
      · exact ⟨_, List.mem_append_left _ F.inRnd, within_self _⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact ⟨_, F.inSig, within_self _⟩
      · obtain ⟨R, hR, hw⟩ := F.inScr
        exact ⟨R, hR, Within.trans (within_base _ (scrUse_le p hz)) hw⟩

/-- The public data of the contract, spelled out. -/
structure SPub (p : Params) (key : KeyForm) (s₁ s₂ : State) : Prop where
  rsp : s₁.gpr .rsp = s₂.gpr .rsp
  leak : signMessageLeak p (bytesAt s₁.mem (s₁.gpr .rdi) p.skLen) (bytesAt s₁.mem (s₁.gpr .rsi) (s₁.gpr .rdx).toNat)
      (bytesAt s₁.mem (s₁.gpr .rcx) (s₁.gpr .r8).toNat) (bytesAt s₁.mem (s₁.gpr .r9) 32) =
    signMessageLeak p (bytesAt s₂.mem (s₂.gpr .rdi) p.skLen) (bytesAt s₂.mem (s₂.gpr .rsi) (s₂.gpr .rdx).toNat)
      (bytesAt s₂.mem (s₂.gpr .rcx) (s₂.gpr .r8).toNat) (bytesAt s₂.mem (s₂.gpr .r9) 32)
  rdi : s₁.gpr .rdi = s₂.gpr .rdi
  rsi : s₁.gpr .rsi = s₂.gpr .rsi
  rdx : s₁.gpr .rdx = s₂.gpr .rdx
  rcx : s₁.gpr .rcx = s₂.gpr .rcx
  r8 : s₁.gpr .r8 = s₂.gpr .r8
  r9 : s₁.gpr .r9 = s₂.gpr .r9
  a0 : stackArg s₁ 0 = stackArg s₂ 0
  a1 : stackArg s₁ 1 = stackArg s₂ 1
  flag : keyFlag p.skLen key s₁.mem (s₁.gpr .rdi) = keyFlag p.skLen key s₂.mem (s₂.gpr .rdi)

theorem sPub_of {s₁ s₂ : State} (h : (signMessageContract p X86_64.abi 272).pub s₁ s₂) : SPub p .encoded s₁ s₂ := by
  sig_pub [signMessageContract, signMessageSig, X86_64.abi, X86_64.argRegs, List.range, List.range.loop] at h
  obtain ⟨a, b, c, d, e, f, g, h, i, j⟩ := h
  exact ⟨a, b, c, d, e, f, g, h, i, j, rfl⟩

theorem sPubM_of {s₁ s₂ : State} (h : (matrixSignMessageContract p X86_64.abi 272).pub s₁ s₂) :
    SPub p .matrix s₁ s₂ := by
  sig_pub [matrixSignMessageContract, matrixSignMessageSig, X86_64.abi, X86_64.argRegs, List.range,
    List.range.loop] at h
  obtain ⟨a, b, c, d, e, f, g, h, i, j⟩ := h
  obtain ⟨hf, b⟩ := matrixLeak_inj b
  exact ⟨a, b, c, d, e, f, g, h, i, j, hf⟩

/-- Two runs from states agreeing on the public data have the same layout. -/
theorem slay_eq {s₁ s₂ : State} (h₁ : SPre p key s₁) (h₂ : SPre p key s₂) (h : SPub p key s₁ s₂) (ys : List Addr) :
    slay p key s₁ ys = slay p key s₂ ys := by
  have e1 : s₁.rd = s₂.rd := by
    rw [h₁.rd, h₂.rd]; simp only [rSk, rMsg, rCtx, rRnd, rArgs, stackArgAddr, h.rdi, h.rsi, h.rdx, h.rcx, h.r8,
      h.r9, h.rsp]
  have e2 : s₁.wr = s₂.wr := by
    rw [h₁.wr, h₂.wr]; simp only [rSig, rScr, h.a0, h.a1]
  simp only [slay, h.rsp, h.rdi, h.rsi, h.rdx, h.rcx, h.r8, h.r9, h.a0, h.a1, e1, e2]

/-- The body of the frame. -/
theorem signBody_tr (hK : SpOk S) {N : List String} {n : String} {c : Prog isa} (hS : SignFn p N c) (hp : p ∈ params) :
    RelCT isa (Two (signI p key) fun L m t => SOk p key L m ∧ SyOk N L t)
      (.seq (muHash S (signWords p key) (.slotOff fKey 64)) (.seq (callK n c (signArgs p key) .r9 p.skLen key (callFlag .r9 key))
        (wipeE (signWords p key)))) fun _ _ => True := by
  have hE := oE_lt hp key
  have mh := muHash_tr hK (I := signI p key) (Φ := fun L m t => SOk p key L m ∧ SyOk N L t) hE
    (fun _ _ _ h => (h.1.facts hp).e)
    (tr := .slotOff fKey 64) (by decide) (fun L => L.key + BitVec.ofNat 64 64)
    (fun L g mx m t hc _ => by rw [hc.slotOff, fKey, hc.pKey])
    fun L hL => by
      have := hL.hKey
      have w : Within ⟨L.key + BitVec.ofNat 64 64, 64⟩ L.KEY := within_off _ (by omega_using [this])
      exact ⟨⟨_, List.mem_append_left _ hL.inKey, w⟩,
        (hL.xKey.symm.sub_left w.sub).sub_right (Region.sub_prefix (by decide : 200 ≤ 1024)),
        (hL.xKey.symm.sub_left w.sub).sub_right (Offset.sub_base _ (by decide : 200 + 640 ≤ 1024)),
        (hL.stk0_r hL.kKey (n := 168) (by decide)).sub_right w.sub⟩
  have mh' := two_wp (I := signI p key) (Φ := fun L m t => SOk p key L m ∧ SyOk N L t)
    (Ψ := fun L m t => SOk p key L m ∧ MuOk L m t ∧ SyOk N L t) mh
    fun L g mx m₀ t hL hc hφ => by
      have := hL.hKey
      have w : Within ⟨L.key + BitVec.ofNat 64 64, 64⟩ L.KEY := within_off _ (by omega_using [this])
      refine WP.mono_syms (muHash_ok hK hL (hφ.1.facts hp).e hc (tr := .slotOff fKey 64) (by decide)
        (fun t' hc' => by rw [hc'.slotOff, fKey, hc'.pKey]) ⟨_, List.mem_append_left _ hL.inKey, w⟩
        ((hL.xKey.symm.sub_left w.sub).sub_right (Region.sub_prefix (by decide : 200 ≤ 1024)))
        ((hL.xKey.symm.sub_left w.sub).sub_right (Offset.sub_base _ (by decide : 200 + 640 ≤ 1024)))
        ((hL.stk0_r hL.kKey (n := 168) (by decide)).sub_right w.sub))
        fun t' ⟨hc', _, hμ⟩ hy => ⟨hc', hφ.1, ?_, by rw [SyOk, hy]; exact hφ.2⟩
      unfold MuOk
      rw [hμ, hc.bytesAt_eq (hL.xKey.sub_right w.sub) (hL.kKey.sub_right w.sub) (by decide)]
  have sc := two_after (Ψ := fun L _ => oE (signWords p key) = L.E ∧ L.X.toNat + 1024 ≤ 2 ^ 64) (signCall_tr (n := n) hS hp)
    fun L g mx m₀ t _ hc hφ => by
      obtain ⟨⟨σ, ys, hσ, h8, rfl, hm₀⟩, -, -⟩ := hφ
      exact WP.mono (signCall_after (n := n) hS hp hσ h8 hc hm₀) fun t' ⟨hc', _⟩ => ⟨hc', rfl, slay_nX hσ⟩
  exact mh'.seq (sc.seq (wipeE_tr hE fun _ _ _ h => h))

/-- The entry states of two runs: the precondition and the public data. -/
abbrev SP2 (p : Params) (key : KeyForm) (N : List String) (x y : State) : Prop :=
  SPre p key x ∧ SPre p key y ∧ SPub p key x y ∧ ∀ f ∈ N, x.syms f = y.syms f

/-- After `cmp`. -/
abbrev ACmp (x x1 : State) : Prop :=
  x1.gpr = x.gpr ∧ x1.mem = x.mem ∧ x1.rd = x.rd ∧ x1.wr = x.wr ∧ x1.mxcsr = x.mxcsr ∧
    isa.eval .b x1 = some (decide ((x.gpr .r8).toNat < 256)) ∧ x1.syms = x.syms

/-- After the moves before the push. -/
abbrev AMov (x x2 : State) : Prop :=
  (x.gpr .r8).toNat < 256 ∧ ((x2.gpr .r10 = stackArg x 0 ∧ x2.gpr .r11 = stackArg x 1 ∧ x2.gpr .rax = 0 ∧
    x2.mem = x.mem ∧ x2.mxcsr = x.mxcsr) ∧ (∀ r, r ∉ [Reg.r10, .r11, .rax] → x2.gpr r = x.gpr r) ∧
    x2.rd = x.rd ∧ x2.wr = x.wr ∧ x2.syms = x.syms)

theorem spOnly_nomem {i : Instr} (h : ∀ s, isa.addrs i s = []) (hc : Taint.clobbers i .rsp = false) : SpOnly i :=
  ⟨fun s₁ s₂ _ => by rw [h, h], hc⟩

theorem signMessage_ct (hK : SpOk S) {N : List String} {n : String} {c : Prog isa} (hS : SignFn p N c) (hp : p ∈ params) :
    ConstantTime isa (SPre p key) (fun s₁ s₂ => SPub p key s₁ s₂ ∧ ∀ f ∈ N, s₁.syms f = s₂.syms f)
      (signMessage S n c p key) := by
  refine RelCT.constantTime (Q := fun _ _ => True) ?_
  have e0 : (fun s₁ s₂ => SPre p key s₁ ∧ SPre p key s₂ ∧ (SPub p key s₁ s₂ ∧ ∀ f ∈ N, s₁.syms f = s₂.syms f)) =
      Ghost (SP2 p key N) (fun x a => a = x) := by
    funext a b; apply propext
    exact ⟨fun h => ⟨a, b, h, rfl, rfl⟩, fun ⟨_, _, h, e₁, e₂⟩ => e₁ ▸ e₂ ▸ h⟩
  rw [e0]
  unfold signMessage top
  -- `cmp r8, 256`.
  have hcmp := ghost_step (P := SP2 p key N) (A := fun x a => a = x) (B := ACmp) (c := .block [.alu .cmp .r8 (.imm 256)])
    (block_rsp_tr (fun i hi => by
        simp only [List.mem_singleton] at hi; subst hi; exact spOnly_nomem (fun _ => rfl) rfl)
      fun a b ⟨x, y, hxy, e₁, e₂⟩ => by subst e₁ e₂; exact hxy.2.2.1.rsp)
    fun x y a b _ e₁ e₂ => by
      subst e₁ e₂
      exact ⟨WP.mono_syms (cmp_ok _) fun _ h hy => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2, hy⟩,
        WP.mono_syms (cmp_ok _) fun _ h hy => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2, hy⟩⟩
  refine RelCT.seq hcmp (RelCT.ite (fun a b ⟨x, y, hxy, f₁, f₂⟩ => by
    rw [f₁.2.2.2.2.2.1, f₂.2.2.2.2.2.1, hxy.2.2.1.r8]) ?_ ?_)
  · -- `ctx_len < 256`.
    have hmov := ghost_step (P := SP2 p key N) (A := fun x a => ACmp x a ∧ (x.gpr .r8).toNat < 256) (B := AMov)
      (c := .block [.mov .r10 (.mem (stk 8)), .mov .r11 (.mem (stk 16)), .mov32 .rax (.imm 0)])
      (block_rsp_tr (fun i hi => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
          rcases hi with rfl | rfl | rfl
          · exact ⟨fun s₁ s₂ h => by simp [reduceAddrs, srcAddrs, State.ea, stk, h], rfl⟩
          · exact ⟨fun s₁ s₂ h => by simp [reduceAddrs, srcAddrs, State.ea, stk, h], rfl⟩
          · exact spOnly_nomem (fun _ => rfl) rfl)
        fun a b ⟨x, y, hxy, f₁, f₂⟩ => by rw [f₁.1.1, f₂.1.1]; exact hxy.2.2.1.rsp)
      fun x y a b hxy f₁ f₂ => by
        have mv : ∀ {x a : State}, SPre p key x → ACmp x a →
            (x.gpr .r8).toNat < 256 → WP isa (.block [.mov .r10 (.mem (stk 8)), .mov .r11 (.mem (stk 16)),
              .mov32 .rax (.imm 0)]) a (AMov x) := fun hx f h8 =>
          WP.mono_syms (signMov_ok hx f.1 f.2.1 f.2.2.1) fun x2 ⟨h, k⟩ hy =>
            ⟨h8, ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.trans f.2.2.2.2.1⟩,
              fun r hr => (k.gpr hr).trans (by rw [f.1]), k.2.1.trans f.2.2.1, k.2.2.trans f.2.2.2.1,
              hy.trans f.2.2.2.2.2.2⟩
        exact ⟨mv hxy.1 f₁.1 f₁.2, mv hxy.2.1 f₂.1 f₂.2⟩
    refine RelCT.seq (RelCT.mono hmov (fun a b ⟨⟨x, y, hxy, f₁, f₂⟩, hc⟩ => ⟨x, y, hxy, ⟨f₁, ?_⟩, ⟨f₂, ?_⟩⟩)
      fun _ _ h => h) ?_
    · rw [f₁.2.2.2.2.2.1] at hc; simpa using hc
    · rw [f₁.2.2.2.2.2.1, hxy.2.2.1.r8, ← f₂.2.2.2.2.2.1] at hc
      rw [f₂.2.2.2.2.2.1] at hc; simpa using hc
    refine RelCT.frame (R := fun _ _ => True) (fun a b ⟨x, y, hxy, f₁, f₂⟩ => by
      rw [f₁.2.2.1 _ (by decide), f₂.2.2.1 _ (by decide)]; exact hxy.2.2.1.rsp) ?_
    -- The frame's body, from the push.
    let A : State → State → Prop := fun x a => ∃ s₁, AMov x s₁ ∧ a = pushed signRegs s₁
    let B : State → State → Prop := fun x t => (x.gpr .r8).toNat < 256 ∧
      Ctx (slay p key x (N.map x.syms)) x.gpr x.mxcsr x.mem t ∧ t.syms = x.syms
    have hdr := ghost_step (P := SP2 p key N) (A := A) (B := B) (c := .block setHdr)
      (block_rsp_tr (fun i hi => by
          simp only [setHdr, List.mem_singleton] at hi; subst hi
          exact ⟨fun s₁ s₂ h => by simp [reduceAddrs, State.ea, stk, h], rfl⟩)
        fun a b ⟨x, y, hxy, ⟨s₁, f₁, e₁⟩, ⟨s₂, f₂, e₂⟩⟩ => by
          subst e₁ e₂
          rw [pushed_rsp, pushed_rsp, f₁.2.2.1 _ (by decide), f₂.2.2.1 _ (by decide), hxy.2.2.1.rsp])
      fun x y a b hxy fa fb => by
        have en : ∀ {x a : State}, SPre p key x → A x a →
            WP isa (.block setHdr) a (B x) := fun {x _} hx ⟨s₁, f, e⟩ => by
          subst e
          have h := hx
          have hL := slay_ok hp h f.1 (N.map x.syms)
          refine WP.mono_syms (entry_ok hL rfl (by decide) (by rw [f.2.2.1 _ (by decide), slay_B _ _ _ _])
            (f.2.2.2.1.trans rfl) (f.2.2.2.2.1.trans rfl) (signRegs_vals f.2.2.1 f.2.1.1 f.2.1.2.1 f.2.1.2.2.1)
            (f.2.2.1 _ (by decide))) fun t ⟨hc, _, _⟩ hy =>
            ⟨f.1, hc.congr (fun r hr _ => f.2.2.1 r (cs_tmp r hr)) f.2.1.2.2.2.2 f.2.1.2.2.2.1,
              hy.trans ((pushRegs_syms _ _).trans f.2.2.2.2.2)⟩
        exact ⟨en hxy.1 fa, en hxy.2.1 fb⟩
    refine RelCT.seq (RelCT.mono hdr (fun a b ⟨s₁, s₂, ⟨x, y, hxy, f₁, f₂⟩, e₁, e₂⟩ =>
      ⟨x, y, hxy, ⟨s₁, f₁, e₁⟩, ⟨s₂, f₂, e₂⟩⟩) fun a b ⟨x, y, hxy, ⟨h8x, ca, sa⟩, ⟨h8y, cb, sb⟩⟩ => ?_)
      (signBody_tr hK hS hp)
    have hx := hxy.1
    have hy := hxy.2.1
    have hpub := hxy.2.2.1
    have ey : N.map x.syms = N.map y.syms := List.map_congr_left hxy.2.2.2
    have e : slay p key x (N.map x.syms) = slay p key y (N.map y.syms) := by rw [← ey]; exact slay_eq hx hy hpub _
    refine ⟨slay p key x (N.map x.syms), x.gpr, y.gpr, x.mxcsr, y.mxcsr, x.mem, y.mem,
      slay_ok hp hx h8x (N.map x.syms), ?_, ca, e ▸ cb, ⟨⟨x, _, hx, h8x, rfl, rfl⟩, by rw [SyOk, sa]; rfl⟩,
      ⟨⟨y, _, hy, h8y, e.symm, rfl⟩, by rw [SyOk, sb]; exact ey⟩⟩
    have lk := hpub.leak
    rw [← hpub.rdi, ← hpub.rsi, ← hpub.rdx, ← hpub.rcx, ← hpub.r8, ← hpub.r9] at lk
    have fl := hpub.flag
    rw [← hpub.rdi] at fl
    exact ⟨lk, fl⟩
  · exact block_rsp_tr (fun i hi => by
        simp only [List.mem_singleton] at hi; subst hi; exact spOnly_nomem (fun _ => rfl) rfl)
      fun a b ⟨⟨x, y, hxy, f₁, f₂⟩, _⟩ => by rw [f₁.1, f₂.1]; exact hxy.2.2.1.rsp

end

end VG.Proof.MlDsa.X86_64.Message
