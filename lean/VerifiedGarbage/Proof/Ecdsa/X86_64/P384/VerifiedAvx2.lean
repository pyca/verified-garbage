module

public import VerifiedGarbage.Proof.Ecdsa.X86_64.Main
public import VerifiedGarbage.Impl.Ecdsa.P384.X86_64.Avx2
public import VerifiedGarbage.Proof.Fe48.X86_64.P384HCombAvx2
import VerifiedGarbage.Proof.Ecdsa.X86_64.MulBaseH
import VerifiedGarbage.Proof.P384.HComb6
import VerifiedGarbage.Proof.P384.HCombK1
public import VerifiedGarbage.Proof.Ecdsa.X86_64.P384.VerifiedIfma
public import VerifiedGarbage.Proof.Ecdsa.X86_64.P384.Verified
import VerifiedGarbage.Proof.Ecdsa.X86_64.P384.VerifiedAdx
import VerifiedGarbage.Proof.Weierstrass.TCombWords
import VerifiedGarbage.Proof.Ecdsa.X86_64.CombLays
import VerifiedGarbage.Proof.Ecdsa.X86_64.MulFn
import VerifiedGarbage.Proof.Weierstrass.X86_64.SpillUnch
import VerifiedGarbage.Proof.P384.Point
import VerifiedGarbage.Proof.P384.Order
public import VerifiedGarbage.Proof.Ecdsa.X86_64.Layout
public import VerifiedGarbage.Proof.Ecdsa.Contract
import VerifiedGarbage.Proof.Framework.KernelRfl
import VerifiedGarbage.Proof.Ecdsa.X86_64.RspMxcsr
import VerifiedGarbage.Proof.P384.Prime
import VerifiedGarbage.Proof.Weierstrass.X86_64.CallVerified
import VerifiedGarbage.Proof.Framework.X86_64.CallInlineSig
import VerifiedGarbage.Proof.Ecdsa.X86_64.P384.LitAvx2
import VerifiedGarbage.Proof.Weierstrass.X86_64.FieldErase
meta import VerifiedGarbage.Proof.Ecdsa.X86_64.P384.Verified
meta import VerifiedGarbage.Proof.Ecdsa.X86_64.Layout
meta import VerifiedGarbage.Proof.Ecdsa.X86_64.RspMxcsr
meta import VerifiedGarbage.Proof.P384.Prime
meta import VerifiedGarbage.Proof.P384.Point
meta import VerifiedGarbage.Proof.Weierstrass.X86_64.CallVerified
meta import VerifiedGarbage.Proof.Framework.X86_64.CallInlineSig
meta import VerifiedGarbage.Proof.Ecdsa.X86_64.Main
meta import VerifiedGarbage.Proof.Ecdsa.X86_64.P384.LitAvx2
meta import VerifiedGarbage.Proof.Weierstrass.X86_64.FieldErase

/-!
# ECDSA over P-384 on x86-64 with AVX2: `Verified`

The signature's proof (`sign_okP`) takes any program that computes `[k]G`
(`GMul`): here the signed comb in AVX2 vectors and the results for the
scalars its last addition fails for, between saving and restoring the
callee-saved registers, which it keeps past `1 / R`.
-/

@[expose] public section

namespace VG.Proof.Ecdsa.X86_64.P384

open VG VG.X86_64 VG.Impl.Mont.X86_64 VG.Impl.Mont VG.Impl.Weierstrass.X86_64 VG.Impl.Weierstrass VG.Impl.Ecdsa.X86_64
open VG.Proof.Mont.X86_64 VG.Proof.Mont VG.Proof.Weierstrass.X86_64 VG.Proof.Weierstrass Spec.Weierstrass
open VG.Proof.Fe48.X86_64.P384 (Cv)
open VG.Proof.Weierstrass.OddComb (Hyp)
open VG.Proof.Fe48.X86_64.P384.Comb (MP tm Tab)
open VG.Proof.Fe48.X86_64.P384.Avx2.HComb (fW comb_ok)
open VG.Spec.P384 (p)

attribute [local irreducible] VG.Spec.P384.p

/-- What `vg_p384_mul_base_avx2_noadx` writes: the comb's, the slots of the
results it sets after it, and where it keeps the callee-saved registers. -/
abbrev mbWA : List (Nat × Nat) := (6080, 48) :: fW ++ slW p384s [DX, DY, TX, TY, TZ, RX, RY, RZ]

theorem saved_atA : ∀ q ∈ mulBaseSavedP384Avx2, 6080 ≤ q.2 ∧ q.2 + 8 ≤ 6128 := by decide

theorem slotsA : Spill.Slots mulBaseSavedP384Avx2 := by decide

namespace NoAdx

/-! ## Without ADX: the signed comb in vectors with the baseline's products (`p384s`) -/

theorem n6 : p384s.n = 6 := rfl

theorem fixed_mbWA : FixedOk p384s mbWA := by unfold FixedOk; decide

theorem fix_okA (hL : Law Spec.P384.curve) : ∀ f ∈ Impl.Fe48.X86_64.P384.HComb.fix,
    f.1 < p384s.C.n ∧ f.2.1 < p384s.C.p ∧ f.2.2 < p384s.C.p ∧ mul f.1 (G p384s.C) = ptN p384s.C f.2 := fun f hf => by
  simp only [Impl.Fe48.X86_64.P384.HComb.fix, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, Proof.P384.mulK1 hL⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, Proof.P384.mulNK1 hL⟩

theorem mulBaseAvx2_gMul (hI : InvSounds) (hL : Law Spec.P384.curve) (hO : PrimeOrder Spec.P384.curve) :
    GMul p384s true mulBaseP384Avx2NoAdx.inline mbWA := by
  have hc := (p384s_ok hI).toBaseCfgOk
  refine ⟨fixed_mbWA, by decide, fun {hs s₀} hp {s} hS => ?_⟩
  obtain ⟨hTM, hout⟩ := tbl_of_gtab (d := p384h.d) rfl hp hS.rd hS.unch
  rw [← hS.syms] at hTM hout
  generalize hb : s₀.gpr .r8 = base at *
  have hs := hS.scr
  have hn := hs.nowrap
  have hsz : size = 8192 := rfl
  show WP isa (.seq (.block (Spill.saveCode .rdi mulBaseSavedP384Avx2)) (.seq (Impl.Fe48.X86_64.P384.Avx2.HComb.comb p384s.MP').inline
    (.block (Impl.Fe48.X86_64.P384.HComb.fix.flatMap p384s.hfixOne ++ Spill.restoreCode .rdi mulBaseSavedP384Avx2)))) s _
  refine WP.seq (WP.mono_syms (Spill.save_ok .rdi mulBaseSavedP384Avx2 s fun q hq => ?_) fun s₁ ⟨g₁, rd₁, wr₁, m₁⟩ sy₁ => ?_)
  · rw [hs.rdi]
    have := saved_atA q hq
    exact ⟨_, hs.wr, Offset.contains_base base (by omega_using [hsz, this]) (by omega_using [hn, this])⟩
  rw [hs.rdi] at m₁
  have U₁ : Unch base [(6080, 48)] s.mem s₁.mem := m₁ ▸ saveMem_unch_of _ _ _ _ _ fun q hq => by
    have := saved_atA q hq
    exact ⟨_, List.mem_singleton_self _, this.1, by dsimp only; omega_using [this], by dsimp only; omega_using []⟩
  have sv₁ : Spill.Saved s₁.mem base s.gpr mulBaseSavedP384Avx2 := m₁ ▸ Spill.saveMem_saved _ _ _ _ slotsA
  have hs₁ : Scr s₁ base size := ⟨by rw [g₁]; exact hs.rdi, by rw [wr₁]; exact hs.wr, hn⟩
  have F₁ := hS.fixed.unch hc.n10 hn (by unfold FixedOk; decide) U₁
  have hTM₁ := hTM.of_unch (s' := s₁) (by rw [rd₁, wr₁]) U₁ (by decide) hout
  have hlen : (tcombWords 6 (2 ^ (64 * 6)) p p384h.d.tbl).length = 12288 := by
    have e := p384sW_length
    dsimp only [p384sW] at e
    rw [words6 (c := p384s) rfl rfl p384h.d] at e
    exact e
  rw [words6 (c := p384s) rfl rfl p384h.d] at hTM₁ hout
  have hk : wordsVal s₁.mem base 1552 6 = kv p384s s₀ := (U₁.wordsVal (by decide) (by decide)).trans hS.k
  have hT6 := Proof.P384.hcomb6Ok hL
  refine WP.seq (WP.mono_syms (comb_ok ⟨rfl, rfl, rfl⟩ hs₁ (modP_of hc F₁.mp)
    (htab_of (by rw [sy₁]; rfl) (by decide +kernel) (p_lt6 (n := p384s.n) (m := p384s.C.p) rfl rfl hc.p_lt) hTM₁ hlen hout)
    hL (p384s_ok hI).am3 hO hT6.onP (fun h => by unfold ptN at h; cases h) hT6.dbl hT6.ord (hent_of hL) hk) fun s₂ ⟨K₂, U₂, M₂, L₂, R₂⟩ sy₂ => ?_)
  have hs₂ : Scr s₂ base size := hs₁.of_keepRegs K₂ (by decide)
  have hk₂ : wordsVal s₂.mem base (p384s.sl K) p384s.n = kv p384s s₀ := (U₂.wordsVal (by decide) (by decide)).trans hk
  rw [WP.block_append_iff]
  refine WP.mono (hfixes_ok hc hL (Q := 0 < kv p384s s₀ ∧ kv p384s s₀ ≠ Impl.Fe48.X86_64.P384.HComb.k1 ∧
      kv p384s s₀ ≠ Spec.P384.curve.n - Impl.Fe48.X86_64.P384.HComb.k1) _ (fix_okA hL) hs₂ hk₂ L₂ fun hkn ⟨q0, q1, q2⟩ => by
    have := R₂ q0 hkn q1 q2
    rw [← tm6 (s := s₂) n6, ← tm6 (s := s₂) n6, ← tm6 (s := s₂) n6] at this
    exact this) fun s₃ ⟨K₃, U₃, L₃, R₃⟩ => ?_
  have U₂₃ : Unch base mbWA s.mem s₃.mem := ((U₁.trans U₂).trans U₃).cover (by decide)
  have sv₃ : Spill.Saved s₃.mem base s.gpr mulBaseSavedP384Avx2 := fun q hq => by
    have := saved_atA q hq
    refine (U₃.word (d := q.2) (fun w hw => ?_) (by omega_using [hn, this])).trans
      ((U₂.word (d := q.2) (fun w hw => ?_) (by omega_using [hn, this])).trans (sv₁ q hq))
    · have ap : 6128 ≤ w.1 ∨ w.1 + w.2 ≤ 6080 := (by decide : ∀ w ∈ slW p384s [DX, DY, TX, TY, TZ, RX, RY, RZ], 6128 ≤ w.1 ∨ w.1 + w.2 ≤ 6080) w hw
      omega_using [ap, this]
    · have ap : 6128 ≤ w.1 ∨ w.1 + w.2 ≤ 6080 := (by decide : ∀ w ∈ fW, 6128 ≤ w.1 ∨ w.1 + w.2 ≤ 6080) w hw
      omega_using [ap, this]
  have K₂₃ : KeepRegs (powClob 6) s₁ s₃ := K₂.trans (K₃.mono (by decide))
  have rdi₃ : s₃.gpr .rdi = base := by rw [K₂₃.gpr _ (by decide), g₁, hs.rdi]
  refine WP.mono_syms (Spill.restore_ok .rdi mulBaseSavedP384Avx2 s.gpr s₃ (by decide) (fun q hq => ?_) (by rw [rdi₃]; exact sv₃))
    fun s' ⟨gs, go, ms, rds, wrs⟩ sy' => ?_
  · rw [rdi₃, K₂₃.wr, wr₁]
    have := saved_atA q hq
    exact ⟨_, List.mem_append_right _ hs.wr, Offset.contains_base base (by omega_using [hsz, this]) (by omega_using [hn, this])⟩
  refine ⟨⟨fun r hr => ?_, by rw [rds, K₂₃.rd, rd₁], by rw [wrs, K₂₃.wr, wr₁]⟩, by rw [ms]; exact U₂₃,
    by rw [ms]; exact M₂.unch U₃ (by decide) hn, by rw [ms]; exact L₃, fun h h' => ?_⟩
  · by_cases h : r ∈ mulBaseSavedP384Avx2.map Prod.fst
    · exact gs r h
    · rw [go r h, K₂₃.gpr r hr, g₁]
  · have := R₃ h' (by
      by_cases e1 : kv p384s s₀ = Impl.Fe48.X86_64.P384.HComb.k1
      · exact .inr ⟨_, List.mem_cons_self .., e1.symm⟩
      · by_cases e2 : kv p384s s₀ = Spec.P384.curve.n - Impl.Fe48.X86_64.P384.HComb.k1
        · exact .inr ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), e2.symm⟩
        · exact .inl ⟨h, e1, e2⟩)
    have e (x : Nat) : tmv p384s.C p384s.n base s' x = tmv p384s.C p384s.n base s₃ x := by unfold tmv; rw [ms]
    rw [e, e, e]
    exact this

/-- `InlineOk`, checked once for every theorem that needs it. -/
theorem sign_inlineOk_avx2 : signP384Avx2NoAdx.InlineOkN 2 = true := by lit_decide

theorem sign_inlineAll_avx2 : signP384Avx2NoAdx.inlineAll = signP p384s mulBaseP384Avx2NoAdx.inline := by kernel_rfl

theorem sign_x86_avx2 (hL : Law Spec.P384.curve) (hO : PrimeOrder Spec.P384.curve)
    (hI : InvSounds) (s : State)
    (hs : signX86_64S.pre s) :
    ∃ t s', Exec isa signP384Avx2NoAdx.inlineAll s t s' ∧ abiPreserved s s' ∧ signX86_64S.post s s' := by
  obtain ⟨t, s', he, hsv, hpost⟩ := sign_okP (p384s_ok hI).toBaseCfgOk hL (mulBaseAvx2_gMul hI hL hO) (preS_of hs)
  rw [← sign_inlineAll_avx2] at he
  have hsp := Code.clobbers_rsp_of_inlineOkN sign_inlineOk_avx2
  have hmx : signP384Avx2NoAdx.inlineAll.allInstrs (fun i => !loadsMxcsr i) = true := by
    exact Code.allInstrs_inlineAll (by lit_decide)
  have F := (Exec.regions he (Code.noCalls_inlineAll sign_inlineOk_avx2)).2.2
  obtain ⟨-, hwr, -, -, -, -, -, -, -, hro, hrs, -, -, -⟩ := hs
  refine ⟨t, s', he, abiPreserved_of_exec hmx he
    ⟨fun r hr => ?_, ?_⟩, hpost⟩
  · simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hsv _ (by decide)
    · exact hsv _ (by decide)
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

theorem sign_ct_avx2 : ConstantTime isa signX86_64S.pre signX86_64S.pub signP384Avx2NoAdx := by
  refine VG.Taint.constantTime (A := taintSym ["VG_P384_HCOMB6"])
    (Taint.ofRegs [.rdi, .rsi, .rdx, .rcx, .r8, .rsp]) ?_ (by taint_decide)
  exact fun _ _ _ _ ⟨h0, h1, h2, h3, h4, h5, hsy⟩ => ⟨Taint.agree_ofRegs fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
      · exact h1
      · exact h2
      · exact h3
      · exact h4
      · exact h5
      · exact h0, fun n hn => by simp only [List.mem_singleton] at hn; subst hn; exact hsy⟩

/-- `sign_call_x86` with AVX2. -/
theorem sign_call_x86_avx2 (hL : Law Spec.P384.curve) (hO : PrimeOrder Spec.P384.curve)
    (hI : InvSounds) (s : State) (hs : signX86_64S.pre s) (hc : Clear (holeN (s.gpr .rsp) 2) s) :
    ∃ t s', Exec isa signP384Avx2NoAdx s t s' ∧ abiPreserved s s' ∧ signX86_64S.post s s' :=
  ok_of_inlineAll (k := signX86_64S) sign_inlineOk_avx2 (by decide) (sign_x86_avx2 hL hO hI)
    (fun s b hv u hs hc hp => post_patchS s b hv u hs hc hp) s ⟨hs, hc⟩

end NoAdx

end VG.Proof.Ecdsa.X86_64.P384

