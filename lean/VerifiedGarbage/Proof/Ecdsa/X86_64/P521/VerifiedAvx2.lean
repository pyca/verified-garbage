module

public import VerifiedGarbage.Proof.Framework.X86_64.InstrBits
public import VerifiedGarbage.Proof.P521.X86_64.Shared
meta import VerifiedGarbage.Proof.P521.X86_64.Shared
import VerifiedGarbage.Proof.Framework.X86_64.OutlineVerified
public import VerifiedGarbage.Proof.Framework.X86_64.Parts
meta import VerifiedGarbage.Proof.Framework.X86_64.Parts
public import VerifiedGarbage.Proof.Ecdsa.X86_64.Main
public import VerifiedGarbage.Impl.Ecdsa.P521.X86_64.Avx2
public import VerifiedGarbage.Proof.Fe48.X86_64.P521HCombAvx2
public import VerifiedGarbage.Proof.Ecdsa.X86_64.P521.VerifiedIfma
public import VerifiedGarbage.Proof.Ecdsa.X86_64.P521.Verified
import VerifiedGarbage.Proof.Ecdsa.X86_64.P521.VerifiedAdx
import VerifiedGarbage.Proof.Weierstrass.TCombWords
import VerifiedGarbage.Proof.Ecdsa.X86_64.CombLays
import VerifiedGarbage.Proof.Ecdsa.X86_64.MulFn
import VerifiedGarbage.Proof.Weierstrass.X86_64.SpillUnch
import VerifiedGarbage.Proof.P521.HComb64
import VerifiedGarbage.Proof.P521.Point
import VerifiedGarbage.Proof.P521.Order
public import VerifiedGarbage.Proof.Ecdsa.X86_64.Layout
public import VerifiedGarbage.Proof.Ecdsa.Contract
import VerifiedGarbage.Proof.Framework.KernelRfl
import VerifiedGarbage.Proof.P521.X86_64.TaintSumsAdx
import VerifiedGarbage.Proof.P521.X86_64.TaintSums
import VerifiedGarbage.Proof.Framework.X86_64.Abi
import VerifiedGarbage.Proof.Framework.X86_64.CallInline
import VerifiedGarbage.Proof.P521.Prime
import VerifiedGarbage.Proof.Weierstrass.X86_64.CallVerified
import VerifiedGarbage.Proof.Framework.X86_64.CallInlineSig
import VerifiedGarbage.Proof.Ecdsa.X86_64.P521.LitAvx2
import VerifiedGarbage.Proof.Weierstrass.X86_64.FieldErase
meta import VerifiedGarbage.Proof.Ecdsa.X86_64.P521.Verified
meta import VerifiedGarbage.Proof.Ecdsa.X86_64.Layout
meta import VerifiedGarbage.Proof.P521.X86_64.TaintSumsAdx
meta import VerifiedGarbage.Proof.P521.X86_64.TaintSums
meta import VerifiedGarbage.Proof.Framework.X86_64.Abi
meta import VerifiedGarbage.Proof.Framework.X86_64.CallInline
meta import VerifiedGarbage.Proof.P521.Prime
meta import VerifiedGarbage.Proof.P521.Point
meta import VerifiedGarbage.Proof.Weierstrass.X86_64.CallVerified
meta import VerifiedGarbage.Proof.Framework.X86_64.CallInlineSig
meta import VerifiedGarbage.Proof.Ecdsa.X86_64.Main
meta import VerifiedGarbage.Impl.Ecdsa.P521.X86_64.Avx2
meta import VerifiedGarbage.Proof.Ecdsa.X86_64.P521.LitAvx2
meta import VerifiedGarbage.Proof.Weierstrass.X86_64.FieldErase

/-!
# ECDSA over P-521 on x86-64 with AVX2: `Verified`

The signature's proof (`sign_okP`) takes any program that computes `[k]G`
(`GMul`): here the comb in AVX2 vectors, between saving and restoring the
callee-saved registers.
-/

@[expose] public section

namespace VG.Proof.Ecdsa.X86_64.P521

open VG VG.X86_64 VG.Impl.Mont.X86_64 VG.Impl.Mont VG.Impl.Weierstrass.X86_64 VG.Impl.Weierstrass VG.Impl.Ecdsa.X86_64
open VG.Proof.Mont.X86_64 VG.Proof.Mont VG.Proof.Weierstrass.X86_64 VG.Proof.Weierstrass Spec.Weierstrass
open VG.Proof.Fe48.X86_64.P521 (MP tm Cv)
open VG.Proof.Fe48.X86_64.Comb (words_eq)
open VG.Impl.Ecdsa.X86_64 (p521s p521h)
open VG.Spec.P521 (p)

attribute [local irreducible] VG.Spec.P521.p

namespace NoAdx

/-! ## Without ADX: the comb in vectors with the baseline's products (`p521`) -/

/-- What `vg_p521_mul_base_avx2_noadx` writes: the comb's, and where it keeps the callee-saved registers. -/
abbrev mbW : List (Nat × Nat) := (2152, 72) :: VG.Proof.Fe48.X86_64.P521.Avx2.HComb.fW

theorem fixed_mbW : FixedOk p521s mbW := by unfold FixedOk; decide

theorem saved_at : ∀ q ∈ p521s.mulBaseSaved, 2152 ≤ q.2 ∧ q.2 + 8 ≤ 2224 := by decide

theorem n9 : p521s.n = 9 := rfl

theorem fprog_inlineOk : (fprogB p521s.MP' VG.Proof.Fe48.X86_64.P521.wOps).InlineOk = true := by decide +kernel

theorem mulBaseAvx2_gMul (hI : InvSounds) (hL : Law Spec.P521.curve) (hO : PrimeOrder Spec.P521.curve) :
    GMul p521s true mulBaseP521Avx2NoAdx.inlineAll mbW := by
  have hc := (p521s_ok hI).toBaseCfgOk
  refine ⟨by decide, fixed_mbW, by decide, fun {hs s₀} hp {s} hS => ?_⟩
  obtain ⟨hTM, hout⟩ := tbl_of_held_mem (S := wide) (gtab_mem_consts (c := p521s) (d := p521h.d) rfl) hp.tbls
    (.of_mem (by rw [hp.wr]; simp)) (fun r hr => by rw [hS.rd, hp.rd]; simp [hr]) (hS.unch.cover (by decide))
  have hsW : Scr s (s₀.gpr .r8) wide := ⟨hS.scr.rdi, by rw [hS.wr, hp.wr]; exact .of_mem (by simp), hp.sc_fit⟩
  rw [← hS.syms] at hTM hout
  generalize hb : s₀.gpr .r8 = base at *
  have hs := hsW
  have hn := hs.nowrap
  have hsz : wide = 8192 := rfl
  show WP isa (.seq (.block (Spill.saveCode .rdi p521s.mulBaseSaved ++ [.movqR .rsi .xmm10])) (.seq (Impl.Fe48.X86_64.P521.Avx2.HComb.comb p521s.MP').inlineAll
    (.block (Spill.restoreCode .rdi p521s.mulBaseSaved)))) s _
  refine WP.seq (WP.mono_syms (Spill.save_park_ok .rdi p521s.mulBaseSaved .rsi .xmm10 s fun q hq => ?_) fun s₁ ⟨g₁, rd₁, wr₁, m₁⟩ sy₁ => ?_)
  · rw [hs.rdi]
    have := saved_at q hq
    exact hs.wr.inRegions (Offset.contains_base base (by omega_using [hsz, this]) (by omega_using [hn, this]))
  rw [hs.rdi] at m₁
  have U₁ : Unch base [(2152, 72)] s.mem s₁.mem := m₁ ▸ saveMem_unch_of _ _ _ _ _ fun q hq => by
    have := saved_at q hq
    exact ⟨_, List.mem_singleton_self _, this.1, by dsimp only; omega_using [this], by dsimp only; omega_using []⟩
  have sv₁ : Spill.Saved s₁.mem base s.gpr p521s.mulBaseSaved := m₁ ▸ Spill.saveMem_saved _ _ _ _ (mulBaseSaved_spill hc (by decide))
  have hs₁ : Scr s₁ base wide := ⟨by rw [g₁ _ (by decide)]; exact hs.rdi, by rw [wr₁]; exact hs.wr, hn⟩
  have F₁ := hS.fixed.unch hc.n10 hn (by unfold FixedOk; decide) U₁
  have hTM₁ := hTM.of_unch (s' := s₁) (by rw [rd₁, wr₁]) U₁ (by decide) hout
  have hlen : (tcombWords 9 (2 ^ (64 * 9)) p p521h.d.tbl).length = 12672 := by
    have e := p521sW_length
    dsimp only [p521sW] at e
    rw [words9 (c := p521s) rfl rfl rfl p521h.d] at e
    exact e
  rw [words9 (c := p521s) rfl rfl rfl p521h.d] at hTM₁ hout
  have hk : wordsVal s₁.mem base 2296 9 = kv p521s s₀ := (U₁.wordsVal (by decide) (by decide)).trans hS.k
  have hT6 := Proof.P521.hcomb64Ok hL
  refine WP.seq (WP.mono_syms (VG.Proof.Fe48.X86_64.P521.Avx2.HComb.comb_ok ⟨rfl, rfl, rfl⟩ fprog_inlineOk hs₁ (modPW_of hc F₁.mp)
    (htab_of (by rw [sy₁]; rfl) (by decide +kernel) (p_lt9 (n := p521s.n) (m := p521s.C.p) rfl rfl hc.p_lt) hTM₁ hlen hout)
    hL (p521s_ok hI).am3 hO hT6.onP (fun h => by unfold ptN at h; cases h) hT6.dbl hT6.ord (hent_of hL) hk) fun s₂ ⟨K₂, U₂, M₂, L₂, R₂⟩ sy₂ => ?_)
  have sv₂ : Spill.Saved s₂.mem base s.gpr p521s.mulBaseSaved := fun q hq => by
    have := saved_at q hq
    refine (U₂.word (d := q.2) (fun w hw => ?_) (by omega_using [hn, this])).trans (sv₁ q hq)
    have ap : 2224 ≤ w.1 ∨ w.1 + w.2 ≤ 2152 := (by decide : ∀ w ∈ VG.Proof.Fe48.X86_64.P521.Avx2.HComb.fW, 2224 ≤ w.1 ∨ w.1 + w.2 ≤ 2152) w hw
    omega_using [ap, this]
  have rdi₂ : s₂.gpr .rdi = base := by rw [K₂.gpr _ (by decide), g₁ _ (by decide), hs.rdi]
  refine WP.mono_syms (Spill.restore_ok .rdi p521s.mulBaseSaved s.gpr s₂ (by decide) (fun q hq => ?_) (by rw [rdi₂]; exact sv₂))
    fun s' ⟨gs, go, ms, rds, wrs⟩ sy' => ?_
  · rw [rdi₂, K₂.wr, wr₁]
    have := saved_at q hq
    exact (hs.wr.append _).inRegions (Offset.contains_base base (by omega_using [hsz, this]) (by omega_using [hn, this]))
  refine ⟨⟨fun r hr => ?_, by rw [rds, K₂.rd, rd₁], by rw [wrs, K₂.wr, wr₁]⟩, by rw [ms]; exact U₁.trans U₂, by rw [ms]; exact modP_of hc M₂.val, by rw [ms]; exact L₂, fun h h' => ?_⟩
  · by_cases h : r ∈ p521s.mulBaseSaved.map Prod.fst
    · exact gs r h
    · rw [go r h, K₂.gpr r hr, g₁ r (by rintro rfl; exact hr (by decide))]
  · have := R₂ h h'
    rw [← ms, ← tm9 (s := s') n9, ← tm9 (s := s') n9, ← tm9 (s := s') n9] at this
    exact this

theorem sign_checks_avx2 : signP521Avx2NoAdx.InlineOkNB 3 (bMx + bFp) = true := by lit_decide

/-- `InlineOk`, checked once for every theorem that needs it. -/
theorem sign_inlineOk_avx2 : signP521Avx2NoAdx.InlineOkN 3 = true := Code.inlineOkN_of_B sign_checks_avx2

theorem sign_inlineAll_avx2 : (signP521Avx2NoAdx.joinCallsTo "vg_divsteps14").inlineAll = signP p521s mulBaseP521Avx2NoAdx.inlineAll := by kernel_rfl

private theorem sign_parkP_avx2 : parkP (signP521Avx2NoAdx.joinCallsTo "vg_divsteps14").inlineAll = true := by lit_decide

private theorem sign_tailXP_avx2 : tailXP (signP521Avx2NoAdx.joinCallsTo "vg_divsteps14").inlineAll = true := by lit_decide

theorem sign_x86_avx2 (hL : Law Spec.P521.curve) (hO : PrimeOrder Spec.P521.curve)
    (hI : InvSounds) (s : State)
    (hs : signX86_64S.pre s) :
    ∃ t s', Exec isa signP521Avx2NoAdx.inlineAll s t s' ∧ abiPreserved s s' ∧ signX86_64S.post s s' := by
  obtain ⟨t, s', he, hsv, hpost⟩ := sign_okV (p521s_ok hI).toBaseCfgOk hL (mulBaseAvx2_gMul hI hL hO)
    (by have h := sign_parkP_avx2; rw [sign_inlineAll_avx2] at h; exact h)
    (by have h := sign_tailXP_avx2; rw [sign_inlineAll_avx2] at h; exact h) (preS_of hs)
  replace he := SameRuns.of_joinCallsTo sign_inlineAll_avx2 _ _ _ he
  have hsp := Code.clobbers_rsp_of_inlineOkN sign_inlineOk_avx2
  have hmx : signP521Avx2NoAdx.inlineAll.allInstrs (fun i => !loadsMxcsr i) = true := by
    exact Code.allInstrs_inlineAll (Code.noMx_of_bits rfl (Code.allInstrs_of_inlineOkNB sign_checks_avx2))
  have F := (Exec.regions he (Code.noCalls_inlineAll sign_inlineOk_avx2)).2.2
  obtain ⟨-, hwr, -, -, -, -, -, -, -, hro, hrs, -, -, -⟩ := hs
  refine ⟨t, s', he, abiPreserved_of_exec hmx he
    ⟨fun r hr => ?_, ?_⟩, hpost⟩
  · simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hsv _ (by decide)
    · exact Exec.gpr (Code.clobbers_of_allInstrs (Code.allInstrs_inlineAll (Code.noRbp_of_bits rfl (Code.allInstrs_of_inlineOkNB sign_checks_avx2)))) he
    · exact Exec.gpr hsp he
    · exact hsv _ (by decide)
    · exact hsv _ (by decide)
    · exact hsv _ (by decide)
    · exact hsv _ (by decide)
  · rw [hwr] at F
    exact F.readW (r := ⟨s.gpr .rsp, 8⟩) (Region.contains_self _ _) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro r (rfl | rfl)
      · exact hro
      · exact hrs) (by decide)

theorem sign_ct_avx2 : ConstantTime isa signX86_64S.pre signX86_64S.pub signP521Avx2NoAdx := by
  obtain ⟨_, hc⟩ : ∃ h, ((taintSym ["VG_P521_HCOMB64"]).check
      (Taint.ofRegs [.rdi, .rsi, .rdx, .rcx, .r8, .rsp]) signP521Avx2NoAdx h).isSome = true := by
    taint_decide_sum [Proof.P521.X86_64.invPSumS]
  refine VG.Taint.constantTime (A := taintSym ["VG_P521_HCOMB64"])
    (Taint.ofRegs [.rdi, .rsi, .rdx, .rcx, .r8, .rsp]) ?_ hc
  exact fun _ _ _ _ ⟨h0, h1, h2, h3, h4, h5, hsy⟩ => ⟨Taint.agree_ofRegs fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
      · exact h1
      · exact h2
      · exact h3
      · exact h4
      · exact h5
      · exact h0, fun n hn => by simp only [List.mem_singleton] at hn; subst hn; exact hsy⟩

theorem signS_inlineOk_avx2 : signP521Avx2NoAdxS.InlineOkN 3 = true := by lit_decide

/-- `sign_call_x86` with AVX2. -/
theorem sign_call_x86_avx2 (hL : Law Spec.P521.curve) (hO : PrimeOrder Spec.P521.curve)
    (hI : InvSounds) (s : State) (hs : signX86_64S.pre s) (hc : Clear (holeN (s.gpr .rsp) 3) s) :
    ∃ t s', Exec isa signP521Avx2NoAdxS s t s' ∧ abiPreserved s s' ∧ signX86_64S.post s s' :=
  ok_of_inlineAll (k := signX86_64S) signS_inlineOk_avx2 (by decide)
    (fun s hs => let ⟨t, s', he, h⟩ := sign_x86_avx2 hL hO hI s hs; ⟨t, s', (Proof.P521.X86_64.Shared.same signP521Avx2NoAdx) _ _ _ he, h⟩)
    (fun s b hv u hs hc hp => post_patchS s b hv u hs hc hp) s ⟨hs, hc⟩

/-- Constant time, as `signP521Avx2NoAdx` is. -/
theorem signS_ct_avx2 (hL : Law Spec.P521.curve) (hO : PrimeOrder Spec.P521.curve)
    (hI : InvSounds) : ConstantTime isa (signX86_64S.clearN 3).pre signX86_64S.pub signP521Avx2NoAdxS :=
  ConstantTime.outlined sign_inlineOk_avx2 signS_inlineOk_avx2 (Proof.P521.X86_64.Shared.same signP521Avx2NoAdx) (by decide)
    (fun s hs => let ⟨t, s', he, _⟩ := sign_x86_avx2 hL hO hI s hs.1; ⟨t, s', he⟩) (fun _ h => h.2) (fun _ _ _ _ h => h.1)
    fun _ _ _ _ _ _ h₁ h₂ => sign_ct_avx2 _ _ _ _ _ _ h₁.1 h₂.1

end NoAdx

end VG.Proof.Ecdsa.X86_64.P521

