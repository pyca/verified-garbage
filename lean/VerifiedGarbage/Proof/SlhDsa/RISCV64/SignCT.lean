module

public import VerifiedGarbage.Proof.SlhDsa.RISCV64.SignBody
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.RISCV64.Taint
meta import VerifiedGarbage.Proof.SlhDsa.RISCV64.Blocks
meta import VerifiedGarbage.Impl.SlhDsa.RISCV64.Shake
meta import VerifiedGarbage.Proof.SlhDsa.RISCV64.SignBody

/-!
# SLH-DSA on RISC-V, `sign`: constant time

The blocks by the taint analysis, from the registers that hold the same
public values in both runs (`ct_*`); the hashes by the hypotheses of
`bodyWith_ct` (their own two runs), `prepCall` by `PrepCT`, the calls of
`forsSign` and `xmssTree` by their contracts (`RelCT.call`), whose public
data are pointers; each from the states the correctness proofs describe
(`relSeq`). Then `signWith_verified`, against `signContract` with `W` bytes
of stack, as on AArch64 (`Proof/SlhDsa/AArch64/SignCT.lean`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.RISCV64.Sign

open VG VG.RISCV64 VG.RISCV64.Steps VG.Proof.SlhDsa.RISCV64.Blocks VG.Proof.SlhDsa.RISCV64.Top
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.RISCV64
open VG.Impl.SlhDsa.RISCV64.Shake (topSaved)
open VG.Proof.SlhDsa (layerTree treeAdrs forsAdrs)
open VG.Proof.SlhDsa.X86_64.VerifyTop (VPar)
open VG.Proof.SlhDsa.X86_64.SignTop (hsFold hsSig hsFold_succ hsFold_leaf)
open VG.Proof.SlhDsa.RISCV64.KeyGen (Sets4)

section
variable {p : Params} {P : State → State → Prop}

theorem ct_pro (hp : Sets4 p)
    (hr : ∀ x y, P x y → x.sp = y.sp ∧ ∀ r ∈ [Reg.a0, .a1, .a2, .a3, .a4, .a5, .a6, .a7], x.gpr r = y.gpr r) :
    RelCT isa P (.block (proCode p)) fun _ _ => True := by
  rcases hp with rfl | rfl | rfl | rfl <;> exact taintR _ hr (by taint_decide)

theorem ct_fblock (hp : Sets4 p) (hr : ∀ x y, P x y → x.sp = y.sp ∧ ∀ r ∈ [Reg.s2, .s8], x.gpr r = y.gpr r) :
    RelCT isa P (.block (fblock p)) fun _ _ => True := by
  rcases hp with rfl | rfl | rfl | rfl <;> exact taintR _ hr (by taint_decide)

theorem ct_init (hp : Sets4 p) (hr : ∀ x y, P x y → x.sp = y.sp ∧ ∀ r ∈ [Reg.s8], x.gpr r = y.gpr r) :
    RelCT isa P (.block (([.li .s4 0] : List Instr) ++ lea .s3 .s8 (p.n + p.forsSigLen))) fun _ _ => True := by
  rcases hp with rfl | rfl | rfl | rfl <;> exact taintR _ hr (by taint_decide)

theorem ct_lblock (hp : Sets4 p) (hr : ∀ x y, P x y → x.sp = y.sp ∧ ∀ r ∈ [Reg.s2, .s3, .s4], x.gpr r = y.gpr r) :
    RelCT isa P (.block (Shake.treeLanes p .s4 .s5 ++
      ([Thash4.mov .a0 .s2, Thash4.mov .a1 .s6, Thash4.mov .a2 .s3] : List Instr))) fun _ _ => True := by
  rcases hp with rfl | rfl | rfl | rfl <;> exact taintR _ hr (by taint_decide)

theorem ct_next (hp : Sets4 p) (hr : ∀ x y, P x y → x.sp = y.sp ∧ ∀ r ∈ [Reg.s3, .s4], x.gpr r = y.gpr r) :
    RelCT isa P (.block (movV .t2 p.xmssSigLen ++ ([.add .s3 .s3 .t2] : List Instr) ++ movV .t3 (2 ^ p.hp - 1) ++
      ([.logic .and .s6 .s5 .t3, .shift .srl .d .s5 .s5 p.hp, .addi .s4 .s4 1, .addi .t0 .s4 (-(p.d : Int))] :
        List Instr))) fun _ _ => True := by
  rcases hp with rfl | rfl | rfl | rfl <;> exact taintR _ hr (by taint_decide)

theorem ct_epi (hr : ∀ x y, P x y → x.sp = y.sp ∧ ∀ r ∈ [Reg.s2], x.gpr r = y.gpr r) :
    RelCT isa P (.block (restoreRegsAt Layout.oTop topSaved ++ ([.li .a0 1] : List Instr))) fun _ _ => True :=
  taintR _ hr (by taint_decide)

theorem ct_srl (hr : ∀ x y, P x y → x.sp = y.sp ∧ ∀ r ∈ [Reg.a4], x.gpr r = y.gpr r) :
    RelCT isa P (.block [.shift .srl .d .t0 .a4 8]) fun _ _ => True :=
  taintR _ hr (by taint_decide)

theorem ct_ret2 (hr : ∀ x y, P x y → x.sp = y.sp ∧ ∀ r ∈ ([] : List Reg), x.gpr r = y.gpr r) :
    RelCT isa P (.block [.li .a0 2]) fun _ _ => True :=
  taintR _ hr (by taint_decide)

end

/-! ## The layers -/

/-- What two runs share: the pointers and lengths, and `sp`. -/
structure PubE (σ₁ σ₂ : State) : Prop where
  regs : ∀ r ∈ [Reg.a0, .a1, .a2, .a3, .a4, .a5, .a6, .a7], σ₁.gpr r = σ₂.gpr r
  sp : σ₁.sp = σ₂.sp

section
variable {p : Params} {W : Nat}

/-- Before a layer's call. -/
structure LB (p : Params) (W : Nat) (σ : State) (j : Nat) (u : State) : Prop where
  ctx : Ctx p W σ u
  env : ∃ pk a16, Env p u.mem (σ.gpr .a7) pk a16
  a0 : u.gpr .a0 = σ.gpr .a7
  a1 : (u.gpr .a1).toNat < 2 ^ 32
  a2 : u.gpr .a2 = σ.gpr .a6 + BitVec.ofNat 64 (p.n + p.forsSigLen + j * p.xmssSigLen)
  s3 : u.gpr .s3 = σ.gpr .a6 + BitVec.ofNat 64 (p.n + p.forsSigLen + j * p.xmssSigLen)
  s4 : u.gpr .s4 = BitVec.ofNat 64 j

theorem lb_wp {f : Shake.Fns} (h : SgOk p f) {σ t : State} (hK : SG p W σ) {pre M₀ : List Byte} {T₀ I₀ j : Nat}
    (hI : I₀ < 2 ^ p.hp) (hL : LI p W σ pre M₀ T₀ I₀ j t) :
    WP isa (.block (Shake.treeLanes p .s4 .s5 ++
      ([Thash4.mov .a0 .s2, Thash4.mov .a1 .s6, Thash4.mov .a2 .s3] : List Instr))) t (LB p W σ j) := by
  have hpow : 2 ^ p.hp ≤ 2 ^ 9 := Nat.pow_le_pow_right (by decide) h.vp.hp9
  have hI' := hsFold_leaf p (M := M₀) (skSeed := chunk (skB p σ) p.n 0)
    (pkSeed := chunk (skB p σ) p.n 2) (idxTree := T₀) hI j
  obtain ⟨a, he⟩ := hL.env
  exact lblock_ok h.sz hK hL.ctx he fun u hcu heu hgu h0 h1 h2 _ => ⟨hcu, ⟨_, _, heu⟩, h0,
    by rw [h1, hL.s6, BitVec.toNat_ofNat]; omega, by rw [h2, hL.s3], by rw [hgu _ (by decide), hL.s3],
    by rw [hgu _ (by decide), hL.s4]⟩

/-- After a layer's call. -/
structure LC (p : Params) (σ : State) (j : Nat) (u : State) : Prop where
  sp : u.sp = σ.sp
  s3 : u.gpr .s3 = σ.gpr .a6 + BitVec.ofNat 64 (p.n + p.forsSigLen + j * p.xmssSigLen)
  s4 : u.gpr .s4 = BitVec.ofNat 64 j

theorem layer_ct (hS : Sets4 p) {f : Shake.Fns} (h : SgOk p f) (hW : t4Stack ≤ W)
    {σ₁ σ₂ : State} (hK₁ : SG p W σ₁) (hK₂ : SG p W σ₂) (hE : PubE σ₁ σ₂)
    {pre₁ M₁ pre₂ M₂ : List Byte} {T₁ I₁ T₂ I₂ j : Nat} (hI₁ : I₁ < 2 ^ p.hp) (hI₂ : I₂ < 2 ^ p.hp)
    (hj : j < p.d) :
    RelCT isa (fun a b => LI p W σ₁ pre₁ M₁ T₁ I₁ j a ∧ LI p W σ₂ pre₂ M₂ T₂ I₂ j b)
      (Shake.layerBody p f) fun _ _ => True := by
  have hp := h.vp
  have hoff : p.n + p.forsSigLen + j * p.xmssSigLen + p.xmssSigLen ≤ p.sigLen := by
    rw [hp.sigLen]; have := Nat.mul_le_mul_right p.xmssSigLen (show j + 1 ≤ p.d by omega)
    rw [Nat.add_mul, Nat.one_mul] at this; omega
  have e6 : σ₁.gpr .a6 = σ₂.gpr .a6 := hE.regs .a6 (by decide)
  have e7 : σ₁.gpr .a7 = σ₂.gpr .a7 := hE.regs .a7 (by decide)
  unfold Shake.layerBody
  refine relSeq (ct_lblock hS fun x y ⟨hx', hy'⟩ => ⟨by rw [hx'.ctx.sp, hy'.ctx.sp, hE.sp], fun r hr => ?_⟩)
    (fun a ha => lb_wp h hK₁ hI₁ ha) (fun b hb => lb_wp h hK₂ hI₂ hb) ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · rw [hx'.ctx.s2, hy'.ctx.s2, e7]
    · rw [hx'.s3, hy'.s3, e6]
    · rw [hx'.s4, hy'.s4]
  have cwp : ∀ {σ : State}, SG p W σ → ∀ u, LB p W σ j u →
      WP isa (.call f.xmssName (Shake.xmssCode p f)) u (LC p σ j) := fun hK u hu => by
    obtain ⟨pk, a, he⟩ := hu.env
    exact xmssCall_ok h hW hK hu.ctx hu.a0 hu.a1 hu.a2 hoff he
      fun s' hcs hpres _ _ _ _ => ⟨hcs.sp, by rw [hpres .s3 (by decide), hu.s3], by rw [hpres .s4 (by decide), hu.s4]⟩
  refine relSeq (RelCT.call h.xmssV h.xmssCT [] [⟨σ₁.gpr .a7, scratchLen⟩,
      ⟨σ₁.gpr .a6 + BitVec.ofNat 64 (p.n + p.forsSigLen + j * p.xmssSigLen), p.xmssSigLen⟩] fun a b ⟨ha, hb⟩ => ?_)
    (cwp hK₁) (cwp hK₂) (ct_next hS fun x y ⟨hx', hy'⟩ => ⟨by rw [hx'.sp, hy'.sp, hE.sp], fun r hr => ?_⟩)
  · obtain ⟨pk₁, a₁, he₁⟩ := ha.env
    obtain ⟨pk₂, a₂, he₂⟩ := hb.env
    obtain ⟨q₁, c₁, w₁⟩ := xmss_pre h hW hK₁ ha.ctx ha.a0 ha.a1 ha.a2 hoff he₁
    obtain ⟨q₂, c₂, w₂⟩ := xmss_pre h hW hK₂ hb.ctx hb.a0 hb.a1 hb.a2 hoff he₂
    rw [← e6, ← e7] at q₂ c₂ w₂
    refine ⟨q₁, q₂, ?_, c₁, w₁, c₂, w₂⟩
    simp only [xmssContract, State.withRegions_gpr]
    rw [State.callEntry_gpr _ (by decide), State.callEntry_gpr _ (by decide), State.callEntry_gpr _ (by decide),
      State.callEntry_gpr _ (by decide), ha.a0, hb.a0, ha.a2, hb.a2, e6, e7]
    exact ⟨rfl, rfl, by simp only [State.withRegions, State.callEntry]; rw [ha.ctx.sp, hb.ctx.sp, hE.sp]⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · rw [hx'.s3, hy'.s3, e6]
    · rw [hx'.s4, hy'.s4]

/-- A pass of the loop, as `relLoop` takes it, from the measure `m = d - j`. -/
theorem loop_step {f : Shake.Fns} (h : SgOk p f) (hW : t4Stack ≤ W) {σ : State} (hK : SG p W σ)
    {pre M₀ : List Byte} {T₀ I₀ : Nat} (hT : T₀ < 2 ^ 64) (hI : I₀ < 2 ^ p.hp) (m : Nat) (u : State)
    (hu : 1 ≤ m ∧ m ≤ p.d ∧ LI p W σ pre M₀ T₀ I₀ (p.d - m) u) :
    WP isa (Shake.layerBody p f) u fun s' => isa.eval (.nonzero .t0) s' = some (m != 1) ∧
      ((m != 1) = false → LI p W σ pre M₀ T₀ I₀ p.d s') ∧
      ((m != 1) = true → m - 1 < m ∧ 1 ≤ m - 1 ∧ m - 1 ≤ p.d ∧ LI p W σ pre M₀ T₀ I₀ (p.d - (m - 1)) s') := by
  have hd := h.vp.d22
  obtain ⟨h1, h2, hu⟩ := hu
  refine WP.mono (layer_ok h hW hK hT hI (by omega) hu) fun w ⟨hw, h0⟩ => ⟨?_, fun hc => ?_, fun hc => ?_⟩
  · rw [eval_nonzero, h0, sub_bne (by omega) (by omega)]
    congr 1
    rw [Bool.eq_iff_iff]
    simp only [decide_eq_true_eq, bne_iff_ne, ne_eq]
    omega
  · have e : m = 1 := by simpa using hc
    subst e
    rwa [show p.d - 1 + 1 = p.d by omega] at hw
  · have e : m ≠ 1 := by simpa using hc
    refine ⟨by omega, by omega, by omega, ?_⟩
    rwa [show p.d - m + 1 = p.d - (m - 1) by omega] at hw

theorem loop_ct (hS : Sets4 p) {f : Shake.Fns} (h : SgOk p f) (hW : t4Stack ≤ W)
    {σ₁ σ₂ : State} (hK₁ : SG p W σ₁) (hK₂ : SG p W σ₂) (hE : PubE σ₁ σ₂)
    {pre₁ M₁ pre₂ M₂ : List Byte} {T₁ I₁ T₂ I₂ : Nat} (hT₁ : T₁ < 2 ^ 64) (hT₂ : T₂ < 2 ^ 64)
    (hI₁ : I₁ < 2 ^ p.hp) (hI₂ : I₂ < 2 ^ p.hp) :
    RelCT isa (fun a b => LI p W σ₁ pre₁ M₁ T₁ I₁ 0 a ∧ LI p W σ₂ pre₂ M₂ T₂ I₂ 0 b)
      (.loop (Shake.layerBody p f) (.nonzero .t0)) fun a b =>
        LI p W σ₁ pre₁ M₁ T₁ I₁ p.d a ∧ LI p W σ₂ pre₂ M₂ T₂ I₂ p.d b := by
  have hd1 := h.vp.d1
  refine RelCT.mono (relLoop (I₁ := fun m u => 1 ≤ m ∧ m ≤ p.d ∧ LI p W σ₁ pre₁ M₁ T₁ I₁ (p.d - m) u)
      (I₂ := fun m u => 1 ≤ m ∧ m ≤ p.d ∧ LI p W σ₂ pre₂ M₂ T₂ I₂ (p.d - m) u) (fun m => m != 1) (fun m => m - 1)
      (fun m => by
        by_cases hm : 1 ≤ m ∧ m ≤ p.d
        · exact RelCT.mono (layer_ct hS h hW hK₁ hK₂ hE hI₁ hI₂ (j := p.d - m) (by omega))
            (fun a b ⟨⟨_, _, ha⟩, ⟨_, _, hb⟩⟩ => ⟨ha, hb⟩) fun _ _ h => h
        · exact RelCT.of_false fun a b ⟨⟨h1, h2, _⟩, _⟩ => hm ⟨h1, h2⟩)
      (fun m u hu => loop_step h hW hK₁ hT₁ hI₁ m u hu) (fun m u hu => loop_step h hW hK₂ hT₂ hI₂ m u hu) p.d)
    (fun a b ⟨ha, hb⟩ => ⟨⟨hd1, Nat.le_refl _, by rw [Nat.sub_self]; exact ha⟩,
      ⟨hd1, Nat.le_refl _, by rw [Nat.sub_self]; exact hb⟩⟩) fun _ _ h => h

end

/-! ## The body -/

section
variable {p : Params} {W : Nat}

theorem notT0 : ∀ r ∈ [Reg.a0, .a1, .a2, .a3, .a4, .a5, .a6, .a7], r ∉ [Reg.t0] := by decide

/-- Two runs of the body of `sign` with the hashes `hR` and `hD`, given the
hashes' own two runs. -/
theorem bodyWith_ct (hS : Sets4 p) {f : Shake.Fns} (h : SgOk p f) (hW : t4Stack ≤ W)
    {σ₁ σ₂ : State} (hK₁ : SG p W σ₁) (hK₂ : SG p W σ₂) (hE : PubE σ₁ σ₂) {hR hD : Prog isa}
    (h4 : (σ₁.gpr .a4).toNat < 256)
    (hRok : ∀ σ t, SG p W σ → (σ.gpr .a4).toNat < 256 → Ctx p W σ t → HRegs σ t →
      WP isa hR t fun t' => Ctx p W σ t' ∧ HRegs σ t' ∧ bytesAt t'.mem (σ.gpr .a6) p.n = Rv p σ)
    (hDok : ∀ σ t, SG p W σ → (σ.gpr .a4).toNat < 256 → Ctx p W σ t → HRegs σ t →
      bytesAt t.mem (σ.gpr .a6) p.n = Rv p σ →
      WP isa hD t fun t' => Ctx p W σ t' ∧ bytesAt t'.mem (σ.gpr .a6) p.n = Rv p σ ∧
        bytesAt t'.mem (at' (σ.gpr .a7) Layout.oDigest) p.m = Dv p σ)
    (hRct : RelCT isa (fun a b => (Ctx p W σ₁ a ∧ HRegs σ₁ a) ∧ (Ctx p W σ₂ b ∧ HRegs σ₂ b)) hR fun _ _ => True)
    (hDct : RelCT isa (fun a b => (Ctx p W σ₁ a ∧ HRegs σ₁ a ∧ bytesAt a.mem (σ₁.gpr .a6) p.n = Rv p σ₁) ∧
      (Ctx p W σ₂ b ∧ HRegs σ₂ b ∧ bytesAt b.mem (σ₂.gpr .a6) p.n = Rv p σ₂)) hD fun _ _ => True) :
    RelCT isa (fun a b => Only [.t0] σ₁ a ∧ Only [.t0] σ₂ b) (Shake.signBodyWith p f hR hD) fun _ _ => True := by
  have hz := h.sz
  have hp := h.vp
  have hn := hz.n32
  have hfsl : p.n + p.forsSigLen ≤ p.sigLen := by rw [hp.sigLen]; omega
  have e : ∀ r ∈ [Reg.a0, .a1, .a2, .a3, .a4, .a5, .a6, .a7], σ₁.gpr r = σ₂.gpr r := hE.regs
  have e6 := e .a6 (by decide)
  have e7 := e .a7 (by decide)
  rw [signBodyWith_eq]
  -- the prologue
  refine relSeq (ct_pro hS fun x y ⟨hx', hy'⟩ => ⟨by rw [hx'.sp, hy'.sp, hE.sp], fun r hr => by
      rw [hx'.get r (notT0 r hr), hy'.get r (notT0 r hr), e r hr]⟩)
    (fun a ha => pro_ok hz hK₁ ha) (fun b hb => pro_ok hz hK₂ hb) ?_
  -- the hashes
  have h4' : (σ₂.gpr .a4).toNat < 256 := by rw [← e .a4 (by decide)]; exact h4
  refine relSeq hRct (fun a ⟨ca, ra⟩ => hRok σ₁ a hK₁ h4 ca ra) (fun b ⟨cb, rb⟩ => hRok σ₂ b hK₂ h4' cb rb) ?_
  refine relSeq hDct (fun a ⟨ca, ra, Ra⟩ => hDok σ₁ a hK₁ h4 ca ra Ra)
    (fun b ⟨cb, rb, Rb⟩ => hDok σ₂ b hK₂ h4' cb rb Rb) ?_
  -- `prepCall`
  refine relSeq (h.pct fun x y ⟨⟨cx, _, _⟩, ⟨cy, _, _⟩⟩ => ⟨by rw [cx.sp, cy.sp, hE.sp], fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr; rw [cx.s2, cy.s2, e7]⟩)
    (fun a ⟨ca, Ra, Da⟩ => prep_step hz h.prep hp.m64 hK₁ ca Ra Da)
    (fun b ⟨cb, Rb, Db⟩ => prep_step hz h.prep hp.m64 hK₂ cb Rb Db) ?_
  -- the indices and the lanes
  refine relSeq (ct_fblock hS fun x y ⟨⟨cx, _⟩, ⟨cy, _⟩⟩ => ⟨by rw [cx.sp, cy.sp, hE.sp], fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · rw [cx.s2, cy.s2, e7]
      · rw [cx.s8, cy.s8, e6]⟩)
    (fun a ⟨ca, Ra, Da, Ta⟩ => fblock_ok hp hz hK₁ ca Ra Da Ta)
    (fun b ⟨cb, Rb, Db, Tb⟩ => fblock_ok hp hz hK₂ cb Rb Db Tb) ?_
  -- FORS
  have hpow : 2 ^ p.hp ≤ 2 ^ 9 := Nat.pow_le_pow_right (by decide) hp.hp9
  refine relSeq (RelCT.call h.forsV h.forsCT [] [⟨σ₁.gpr .a7, scratchLen⟩,
      ⟨σ₁.gpr .a6 + BitVec.ofNat 64 p.n, p.forsSigLen⟩] fun a b ⟨ha, hb⟩ => ?_)
    (fun a ha => fors_ok h hW hK₁ ha) (fun b hb => fors_ok h hW hK₂ hb) ?_
  · have i₁ := Iv_lt hp (Dv p σ₁)
    have i₂ := Iv_lt hp (Dv p σ₂)
    obtain ⟨q₁, c₁, w₁⟩ := fors_pre h hW hK₁ ha.ctx ha.a0 (by rw [ha.a2, BitVec.toNat_ofNat]; omega) ha.a1
      hfsl ha.env
    obtain ⟨q₂, c₂, w₂⟩ := fors_pre h hW hK₂ hb.ctx hb.a0 (by rw [hb.a2, BitVec.toNat_ofNat]; omega) hb.a1
      hfsl hb.env
    rw [← e6, ← e7] at q₂ c₂ w₂
    refine ⟨q₁, q₂, ?_, c₁, w₁, c₂, w₂⟩
    simp only [forsContract, State.withRegions_gpr]
    rw [State.callEntry_gpr _ (by decide), State.callEntry_gpr _ (by decide), State.callEntry_gpr _ (by decide),
      State.callEntry_gpr _ (by decide), ha.a0, hb.a0, ha.a1, hb.a1, e6, e7]
    exact ⟨rfl, rfl, by simp only [State.withRegions, State.callEntry]; rw [ha.ctx.sp, hb.ctx.sp, hE.sp]⟩
  -- the layers
  refine relSeq (ct_init hS fun x y ⟨hx', hy'⟩ => ⟨by rw [hx'.ctx.sp, hy'.ctx.sp, hE.sp], fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr; rw [hx'.ctx.s8, hy'.ctx.s8, e6]⟩)
    (fun a ha => init_wp hp hn ha) (fun b hb => init_wp hp hn hb) ?_
  refine relSeq (RelCT.mono (loop_ct hS h hW hK₁ hK₂ hE (Tv_lt hp _) (Tv_lt hp _) (Iv_lt hp _) (Iv_lt hp _))
      (fun _ _ h => h) fun _ _ _ => trivial)
    (fun a ha => loop_ok h hW hK₁ (Tv_lt hp _) (Iv_lt hp _) ha)
    (fun b hb => loop_ok h hW hK₂ (Tv_lt hp _) (Iv_lt hp _) hb) ?_
  exact ct_epi fun x y ⟨hx', hy'⟩ => ⟨by rw [hx'.ctx.sp, hy'.ctx.sp, hE.sp], fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr; rw [hx'.ctx.s2, hy'.ctx.s2, e7]⟩

/-! ## The function -/

theorem srl_wp (σ : State) : WP isa (.block [.shift .srl .d .t0 .a4 8]) σ fun s =>
    Only [.t0] σ s ∧ s.gpr .t0 = σ.gpr .a4 >>> 8 :=
  wp_srl (by decide) fun s u => WP.block_nil ⟨upd_only u, u.gpr⟩

/-- `sign` with the body `b` is constant time, given the body's two runs. -/
theorem signWith_ct {b : Prog isa}
    (hb : ∀ σ₁ σ₂, SG p W σ₁ → SG p W σ₂ → PubE σ₁ σ₂ → (σ₁.gpr .a4).toNat < 256 →
      RelCT isa (fun a b => Only [.t0] σ₁ a ∧ Only [.t0] σ₂ b) b fun _ _ => True) :
    ConstantTime isa (sgK p W).pre (sgK p W).pub (Shake.signWith b) := by
  intro s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ hpub e₁ e₂
  obtain ⟨p0, p1, p2, p3, p4, p5, p6, p7, psp⟩ := hpub
  have hK₁ : SG p W s₁ := h₁
  have hK₂ : SG p W s₂ := h₂
  have hE : PubE s₁ s₂ := ⟨fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> with_reducible assumption, psp⟩
  have hct : RelCT isa (fun a b => a = s₁ ∧ b = s₂) (Shake.signWith b) fun _ _ => True := by
    unfold Shake.signWith
    refine relSeq (ct_srl fun x y ⟨hx', hy'⟩ => ⟨by rw [hx', hy', psp], fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr; rw [hx', hy', p4]⟩)
      (fun a ha => by rw [ha]; exact srl_wp s₁) (fun b hb => by rw [hb]; exact srl_wp s₂) ?_
    refine RelCT.ite (fun a b ⟨⟨_, ha⟩, ⟨_, hb⟩⟩ => by rw [eval_nonzero, eval_nonzero, ha, hb, p4])
      (ct_ret2 fun x y ⟨⟨⟨ox, _⟩, ⟨oy, _⟩⟩, _⟩ => ⟨by rw [ox.sp, oy.sp, psp], fun _ h => absurd h List.not_mem_nil⟩) ?_
    by_cases hl : (s₁.gpr .a4).toNat < 256
    · exact RelCT.mono (hb s₁ s₂ hK₁ hK₂ hE hl) (fun a b ⟨⟨⟨oa, _⟩, ⟨ob, _⟩⟩, _⟩ => ⟨oa, ob⟩) fun _ _ h => h
    · refine RelCT.of_false fun a b ⟨⟨⟨_, ha⟩, _⟩, hc⟩ => hl ?_
      rw [eval_nonzero, ha, Option.some.injEq, srl8_eq, decide_eq_false_iff_not] at hc; omega
  exact (hct _ _ _ _ _ _ ⟨rfl, rfl⟩ e₁ e₂).1

/-- `sign` with the body `b` meets `signContract` with `W` bytes of stack in
constant time, given the body's correctness and its two runs. -/
theorem signWith_verified {b : Prog isa} (himp : (sgK p W).Implies (signContract p RISCV64.abi W))
    (hbody : ∀ σ s, SG p W σ → (σ.gpr .a4).toNat < 256 → Only [.t0] σ s → WP isa b s (BodyPost p σ))
    (hb : ∀ σ₁ σ₂, SG p W σ₁ → SG p W σ₂ → PubE σ₁ σ₂ → (σ₁.gpr .a4).toNat < 256 →
      RelCT isa (fun a b => Only [.t0] σ₁ a ∧ Only [.t0] σ₂ b) b fun _ _ => True) :
    Verified RISCV64.target (Shake.signWith b) (signContract p RISCV64.abi W) :=
  Verified.of_correct (k := sgK p W) (fun _ h => by
      obtain ⟨t, s', e, ha, hq⟩ := signWith_wp hbody h
      exact ⟨t, s', e, ha, hq⟩)
    (signWith_ct hb) himp

end

end VG.Proof.SlhDsa.RISCV64.Sign
