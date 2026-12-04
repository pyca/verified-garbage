module

public import VerifiedGarbage.Proof.Ecdsa.X86_64.Main
public import VerifiedGarbage.Impl.Ecdsa.P521.X86_64.Ifma
public import VerifiedGarbage.Proof.Fe48.X86_64.P521Comb
public import VerifiedGarbage.Proof.Ecdsa.X86_64.P521.Verified
import VerifiedGarbage.Proof.Ecdsa.X86_64.P521.VerifiedAdx
import VerifiedGarbage.Proof.Weierstrass.TCombWords
import VerifiedGarbage.Proof.Ecdsa.X86_64.CombLays
import VerifiedGarbage.Proof.Ecdsa.X86_64.MulFn
import VerifiedGarbage.Proof.Weierstrass.X86_64.SpillUnch
import VerifiedGarbage.Proof.P521.Comb75
import VerifiedGarbage.Proof.P521.Point
import VerifiedGarbage.Proof.P521.Order
public import VerifiedGarbage.Proof.Ecdsa.X86_64.Layout
public import VerifiedGarbage.Proof.Ecdsa.Contract
import VerifiedGarbage.Proof.Framework.KernelRfl
import VerifiedGarbage.Proof.P521.X86_64.TaintSumsAdx
import VerifiedGarbage.Proof.Ecdsa.X86_64.RspMxcsr
import VerifiedGarbage.Proof.P521.Prime
import VerifiedGarbage.Proof.Weierstrass.X86_64.CallVerified
import VerifiedGarbage.Proof.Framework.X86_64.CallInlineSig
import VerifiedGarbage.Proof.Ecdsa.X86_64.P521.LitIfma
import VerifiedGarbage.Proof.Weierstrass.X86_64.FieldErase
meta import VerifiedGarbage.Proof.Ecdsa.X86_64.P521.Verified
meta import VerifiedGarbage.Proof.Ecdsa.X86_64.Layout
meta import VerifiedGarbage.Proof.P521.X86_64.TaintSumsAdx
meta import VerifiedGarbage.Proof.Ecdsa.X86_64.RspMxcsr
meta import VerifiedGarbage.Proof.P521.Prime
meta import VerifiedGarbage.Proof.P521.Point
meta import VerifiedGarbage.Proof.Weierstrass.X86_64.CallVerified
meta import VerifiedGarbage.Proof.Framework.X86_64.CallInlineSig
meta import VerifiedGarbage.Proof.Ecdsa.X86_64.Main
meta import VerifiedGarbage.Proof.Ecdsa.X86_64.P521.LitIfma
meta import VerifiedGarbage.Proof.Weierstrass.X86_64.FieldErase

/-!
# ECDSA over P-521 on x86-64 with AVX512_IFMA: `Verified`

The signature's proof (`sign_okP`) takes any program that computes `[k]G`
(`GMul`): here the comb in vectors, between saving and restoring the
callee-saved registers.
-/

@[expose] public section

namespace VG.Proof.Ecdsa.X86_64.P521

open VG VG.X86_64 VG.Impl.Mont.X86_64 VG.Impl.Mont VG.Impl.Weierstrass.X86_64 VG.Impl.Weierstrass VG.Impl.Ecdsa.X86_64
open VG.Proof.Mont.X86_64 VG.Proof.Mont VG.Proof.Weierstrass.X86_64 VG.Proof.Weierstrass Spec.Weierstrass
open VG.Proof.Fe48.X86_64.P521 (MP tm Cv)
open VG.Proof.Fe48.X86_64.Comb (words_eq)
open VG.Proof.Weierstrass.OddComb (Hyp)
open VG.Proof.Fe48.X86_64.P521.Comb (Tab fW comb_ok)
open VG.Spec.P521 (p)

attribute [local irreducible] VG.Spec.P521.p

/-- The tables' entries. -/
def xy (j e : Nat) : Fin p × Fin p := (Fin.ofNat p (combAt Impl.P521.p521Comb75 j e).1, Fin.ofNat p (combAt Impl.P521.p521Comb75 j e).2)

theorem tbl_at {m : Mem} {T : Addr} (a b : Nat) : wordsVal m (T + BitVec.ofNat 64 a) b 9 = wordsVal m T (a + b) 9 :=
  words_eq 9 b (a + b) fun i _ => by
    unfold Mont.word off
    rw [Offset.add_add, Nat.add_assoc]

theorem mont_xy {R : Nat} (hR : UnitMod p R) (hp : 0 < p) {a b X Y : Nat} (ex : X = a * R % p) (ey : Y = b * R % p) :
    (X < p ∧ Y < p) ∧ (Fin.ofNat p a, Fin.ofNat p b) = (toM p R X, toM p R Y) := by
  subst ex ey
  rw [toM_mont hR, toM_mont hR]
  exact ⟨⟨Nat.mod_lt _ hp, Nat.mod_lt _ hp⟩, rfl⟩

theorem tab_of {base T : Addr} {s : State} (hs : s.syms "VG_P521_COMB" = T) (hp : p % 2 = 1) (hl : p < 2 ^ (64 * 9)) (hT : TblMem s T (tcombWords 9 (2 ^ (64 * 9)) p Impl.P521.p521Comb75))
    (hlen : (tcombWords 9 (2 ^ (64 * 9)) p Impl.P521.p521Comb75).length = 86400)
    (hout : ∀ i < (tcombWords 9 (2 ^ (64 * 9)) p Impl.P521.p521Comb75).length, ∀ b < 8, 8192 ≤ ofs base (T + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 b)) : Tab base T xy s := by
  rw [hlen] at hout
  refine ⟨hs, by have := hT.rd; rw [hlen] at this; exact this, fun i hi => ?_, fun j hj e he => ?_⟩
  · have := hout (i / 8) (by omega) (i % 8) (by omega)
    rw [Offset.add_add, Nat.div_add_mod] at this
    exact this
  · have hx : ∀ x, x * 2 ^ (64 * 9) % p < p := fun x => Nat.mod_lt _ (by omega_using [hp])
    obtain ⟨ex, ey⟩ := tbl_entry hT Proof.P521.p521Comb75_length Proof.P521.p521Comb75_rows hj he (Nat.lt_trans (hx _) hl) (Nat.lt_trans (hx _) hl)
    rw [tbl_at, show j * (16 * 9 * 64) + 16 * 9 * e = 9216 * j + 144 * e by omega_using []] at ex
    rw [tbl_at, show j * (16 * 9 * 64) + (16 * 9 * e + 8 * 9) = 9216 * j + 144 * e + 72 by omega_using []] at ey
    have hR := unitMod_pow_two hp (64 * 9)
    have h0 : 0 < p := by omega_using [hp]
    clear hx hl
    generalize 2 ^ (64 * 9) = R at ex ey hR ⊢
    exact mont_xy hR h0 ex ey

theorem booth_521 (hL : Law Cv) : BoothOk Cv 7 75 (2 ^ 521) := Proof.P521.booth (J := 75) (k := 521) hL rfl rfl

theorem hyp_of (hL : Law Cv) (hT : CombOkW Cv 7 75 Impl.P521.p521Comb75 Impl.P521.p521Comb75Start) (ha : AM3 Cv) {k : Nat} (h : k % 2 = 1) (hk : k < 2 ^ 521) : Hyp Cv 75 (2 ^ 521) xy k where
  law := hL
  am3 := ha
  gen := Proof.P521.onCurve_G
  booth := booth_521 hL
  ord := ⟨520, by decide, by decide +kernel⟩
  odd := h
  lt := hk
  rep j hj e he := by
    rw [combPtW]
    have := hT.entry j hj e he
    rw [this]
    exact rep_affine' hL _ _

/-- What `vg_p521_mul_base_ifma` writes: the comb's, and where it keeps the callee-saved registers. -/
abbrev mbW : List (Nat × Nat) := (2152, 72) :: fW

theorem fixed_mbW : FixedOk p521x mbW := by unfold FixedOk; decide

theorem p_lt9 {n m : Nat} (hn : n = 9) (hm : m = p) (h : m < 2 ^ (64 * n)) : p < 2 ^ (64 * 9) := by
  subst hn hm; exact h

theorem words9 {c : Cfg} (hn : c.n = 9) (hp : c.C.p = p) (d : CombData) : c.combWords d = tcombWords 9 (2 ^ (64 * 9)) p d.tbl := by
  unfold Cfg.combWords Cfg.R
  rw [hn, hp]

theorem n9 : p521x.n = 9 := rfl
theorem cp : p521x.C.p = p := rfl

theorem tm9 {n : Nat} (hn : n = 9) {base : Addr} {s : State} {x : Nat} : tmv Cv n base s x = tm base s.mem x := by
  subst hn; rfl

theorem saved_at : ∀ q ∈ p521x.mulBaseSaved, 2152 ≤ q.2 ∧ q.2 + 8 ≤ 2224 := by decide

theorem mulBaseIfma_gMul (hI : InvSounds) (hL : Law Spec.P521.curve)
    (hT : CombOkW Spec.P521.curve 7 75 Impl.P521.p521Comb75 Impl.P521.p521Comb75Start) :
    GMul p521x true mulBaseP521Ifma.inline mbW := by
  have hc := (p521x_ok hI).toBaseCfgOk
  refine ⟨fixed_mbW, by decide, fun {hs s₀} hp {s} hS => ?_⟩
  obtain ⟨hTM, hout⟩ := tbl_of (d := p521d) (by rw [p521x_comb]; rfl) hp hS.rd hS.unch
  rw [← hS.syms] at hTM hout
  generalize hb : s₀.gpr .r8 = base at *
  have hs := hS.scr
  have hn := hs.nowrap
  have hsz : size = 8192 := rfl
  show WP isa (.seq (.block (Spill.saveCode .rdi p521x.mulBaseSaved)) (.seq (Impl.Fe48.X86_64.P521.Comb.comb p521x.MP').inline
    (.block (Spill.restoreCode .rdi p521x.mulBaseSaved)))) s _
  refine WP.seq (WP.mono_syms (Spill.save_ok .rdi p521x.mulBaseSaved s fun q hq => ?_) fun s₁ ⟨g₁, rd₁, wr₁, m₁⟩ sy₁ => ?_)
  · rw [hs.rdi]
    have := saved_at q hq
    exact ⟨_, hs.wr, Offset.contains_base base (by omega_using [hsz, this]) (by omega_using [hn, this])⟩
  rw [hs.rdi] at m₁
  have U₁ : Unch base [(2152, 72)] s.mem s₁.mem := m₁ ▸ saveMem_unch_of _ _ _ _ _ fun q hq => by
    have := saved_at q hq
    exact ⟨_, List.mem_singleton_self _, this.1, by dsimp only; omega_using [this], by dsimp only; omega_using []⟩
  have sv₁ : Spill.Saved s₁.mem base s.gpr p521x.mulBaseSaved := m₁ ▸ Spill.saveMem_saved _ _ _ _ (mulBaseSaved_spill hc (by decide))
  have hs₁ : Scr s₁ base size := ⟨by rw [g₁]; exact hs.rdi, by rw [wr₁]; exact hs.wr, hn⟩
  have F₁ := hS.fixed.unch hc.n10 hn (by unfold FixedOk; decide) U₁
  have hTM₁ := hTM.of_unch (s' := s₁) (by rw [rd₁, wr₁]) U₁ (by decide) hout
  have hlen : (p521.combWords p521d).length = 86400 := p521W_length
  rw [words9 rfl rfl p521d] at hlen
  rw [words9 n9 cp p521d] at hTM₁ hout
  have hk : wordsVal s₁.mem base 2296 9 = kv p521x s₀ := (U₁.wordsVal (by decide) (by decide)).trans hS.k
  refine WP.seq (WP.mono_syms (comb_ok ⟨rfl, rfl, rfl⟩ hs₁ (modP_of hc F₁.mp) F₁.zero
    (tab_of (by rw [sy₁]) (by decide +kernel) (p_lt9 (n := p521x.n) (m := p521x.C.p) rfl rfl hc.p_lt) hTM₁ hlen hout)
    (fun k' h h' => hyp_of hL hT (p521x_ok hI).am3 h h') (by decide +kernel) hk) fun s₂ ⟨K₂, U₂, M₂, L₂, R₂⟩ sy₂ => ?_)
  have sv₂ : Spill.Saved s₂.mem base s.gpr p521x.mulBaseSaved := fun q hq => by
    have := saved_at q hq
    refine (U₂.word (d := q.2) (fun w hw => ?_) (by omega_using [hn, this])).trans (sv₁ q hq)
    have ap : 2224 ≤ w.1 ∨ w.1 + w.2 ≤ 2152 := (by decide : ∀ w ∈ fW, 2224 ≤ w.1 ∨ w.1 + w.2 ≤ 2152) w hw
    omega_using [ap, this]
  have rdi₂ : s₂.gpr .rdi = base := by rw [K₂.gpr _ (by decide), g₁, hs.rdi]
  refine WP.mono_syms (Spill.restore_ok .rdi p521x.mulBaseSaved s.gpr s₂ (by decide) (fun q hq => ?_) (by rw [rdi₂]; exact sv₂))
    fun s' ⟨gs, go, ms, rds, wrs⟩ sy' => ?_
  · rw [rdi₂, K₂.wr, wr₁]
    have := saved_at q hq
    exact ⟨_, List.mem_append_right _ hs.wr, Offset.contains_base base (by omega_using [hsz, this]) (by omega_using [hn, this])⟩
  refine ⟨⟨fun r hr => ?_, by rw [rds, K₂.rd, rd₁], by rw [wrs, K₂.wr, wr₁]⟩, by rw [ms]; exact U₁.trans U₂, by rw [ms]; exact M₂, by rw [ms]; exact L₂, fun h h' => ?_⟩
  · by_cases h : r ∈ p521x.mulBaseSaved.map Prod.fst
    · exact gs r h
    · rw [go r h, K₂.gpr r hr, g₁]
  · have := R₂ h h'
    rw [← ms, ← tm9 (s := s') n9, ← tm9 (s := s') n9, ← tm9 (s := s') n9] at this
    exact this
/-- `InlineOk`, checked once for every theorem that needs it. -/
theorem sign_inlineOk_ifma : signP521Ifma.InlineOkN 2 = true := by lit_decide

theorem sign_inlineAll_ifma : signP521Ifma.inlineAll = signP p521x mulBaseP521Ifma.inline := by kernel_rfl

theorem sign_x86_ifma (hL : Law Spec.P521.curve)
    (hT : CombOkW Spec.P521.curve 7 75 Impl.P521.p521Comb75 Impl.P521.p521Comb75Start)
    (hI : InvSounds) (s : State)
    (hs : signX86_64.pre s) :
    ∃ t s', Exec isa signP521Ifma.inlineAll s t s' ∧ abiPreserved s s' ∧ signX86_64.post s s' := by
  obtain ⟨t, s', he, hsv, hpost⟩ := sign_okP (p521x_ok hI).toBaseCfgOk hL (mulBaseIfma_gMul hI hL hT) (pre_of_x hs)
  rw [← sign_inlineAll_ifma] at he
  have hsp := Code.clobbers_rsp_of_inlineOkN sign_inlineOk_ifma
  have hmx : signP521Ifma.inlineAll.allInstrs (fun i => !loadsMxcsr i) = true := by
    exact Code.allInstrs_inlineAll (by lit_decide)
  have F := (Exec.regions he (Code.noCalls_inlineAll sign_inlineOk_ifma)).2.2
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

theorem sign_ct_ifma : ConstantTime isa signX86_64.pre signX86_64.pub signP521Ifma := by
  obtain ⟨_, hc⟩ : ∃ h, ((taintSym ["VG_P521_COMB"]).check
      (Taint.ofRegs [.rdi, .rsi, .rdx, .rcx, .r8, .rsp]) signP521Ifma h).isSome = true := by
    taint_decide_sum [Proof.P521.X86_64.combGXSum, Proof.P521.X86_64.invPXSum]
  refine VG.Taint.constantTime (A := taintSym ["VG_P521_COMB"])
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

/-- `sign_call_x86` with AVX512_IFMA. -/
theorem sign_call_x86_ifma (hL : Law Spec.P521.curve)
    (hT : CombOkW Spec.P521.curve 7 75 Impl.P521.p521Comb75 Impl.P521.p521Comb75Start)
    (hI : InvSounds) (s : State) (hs : signX86_64.pre s) (hc : Clear (holeN (s.gpr .rsp) 2) s) :
    ∃ t s', Exec isa signP521Ifma s t s' ∧ abiPreserved s s' ∧ signX86_64.post s s' :=
  ok_of_inlineAll (k := signX86_64) sign_inlineOk_ifma (by decide) (sign_x86_ifma hL hT hI)
    (fun s b hv u hs hc hp => post_patch s b hv u hs hc hp) s ⟨hs, hc⟩

end VG.Proof.Ecdsa.X86_64.P521

