module

import VerifiedGarbage.Proof.Weierstrass.AArch64.MontModuli
public import VerifiedGarbage.Proof.Ecdsa.AArch64.Main
import VerifiedGarbage.Proof.Ecdsa.AArch64.CombCall
public import VerifiedGarbage.Proof.Ecdsa.AArch64.P521.Contract
public import VerifiedGarbage.Proof.Ecdsa.AArch64.Layout
public import VerifiedGarbage.Proof.Weierstrass.CombW
public import VerifiedGarbage.Proof.Ecdsa.Contract
import VerifiedGarbage.Proof.Ecdsa.AArch64.P521.Lit
import VerifiedGarbage.Proof.P521.Point
import VerifiedGarbage.Proof.Framework.AArch64.TaintSym
import VerifiedGarbage.Proof.Ecdsa.AArch64.Abi
import VerifiedGarbage.Proof.P521.Prime
meta import VerifiedGarbage.Proof.Weierstrass.AArch64.MontModuli
meta import VerifiedGarbage.Proof.Ecdsa.AArch64.Main
meta import VerifiedGarbage.Proof.Ecdsa.AArch64.CombCall
meta import VerifiedGarbage.Proof.Ecdsa.AArch64.P521.Contract
meta import VerifiedGarbage.Proof.Ecdsa.AArch64.Layout
meta import VerifiedGarbage.Proof.Weierstrass.CombW
meta import VerifiedGarbage.Proof.Ecdsa.AArch64.P521.Lit
meta import VerifiedGarbage.Proof.P521.Point
meta import VerifiedGarbage.Proof.Framework.AArch64.TaintSym
meta import VerifiedGarbage.Proof.Ecdsa.AArch64.Abi
meta import VerifiedGarbage.Proof.P521.Prime
import VerifiedGarbage.Proof.Ecdsa.AArch64.AbiOnce
import VerifiedGarbage.Proof.Ecdsa.AArch64.CombLays
import VerifiedGarbage.Proof.Weierstrass.AArch64.TCombJ
import VerifiedGarbage.Proof.P521.Order
import VerifiedGarbage.Proof.Weierstrass.AArch64.BytesLen
import VerifiedGarbage.Proof.Weierstrass.AArch64.WinJStep
import VerifiedGarbage.Proof.Weierstrass.AArch64.WindowSum
meta import VerifiedGarbage.Proof.Ecdsa.AArch64.AbiOnce
meta import VerifiedGarbage.Proof.Ecdsa.AArch64.CombLays
meta import VerifiedGarbage.Proof.Weierstrass.AArch64.TCombJ
meta import VerifiedGarbage.Proof.P521.Order
meta import VerifiedGarbage.Proof.Weierstrass.AArch64.BytesLen
meta import VerifiedGarbage.Proof.Weierstrass.AArch64.WinJStep
meta import VerifiedGarbage.Proof.Weierstrass.AArch64.WindowSum

/-!
# ECDSA over P-521 on AArch64: `Verified`

P-521 is a curve the proof supports (`p521_ok`, given the inversions' soundness `InvSounds`, and `Law` for its group
law, which the registration file supplies: `Proof.P521.law` and `invSound_of_toM`), so `sign_ok` gives
the contract's postcondition; `x19`–`x25` are restored, and no instruction
writes the other callee-saved registers, `sp` or a SIMD register
(`abiPreserved_of`). Constant time by taint tracking: the only branches are on
loop counters, and every address is an argument plus a constant or a counter.
-/

@[expose] public section

namespace VG.Proof.Ecdsa.AArch64.P521

open VG VG.AArch64 VG.Impl.Mont.AArch64 VG.Impl.Mont VG.Impl.Weierstrass.AArch64 VG.Impl.Weierstrass
open VG.Impl.Ecdsa.AArch64
open VG.Proof.Mont.AArch64 VG.Proof.Mont VG.Proof.Weierstrass.AArch64 VG.Proof.Weierstrass Spec.Weierstrass

theorem p521_nBits : Spec.Ecdsa.nBits p521.C = 521 := by
  show Spec.P521.curve.n.log2 + 1 = 521
  have h1 : 520 ≤ Spec.P521.curve.n.log2 :=
    (Nat.le_log2 (by decide +kernel)).mpr (by decide +kernel)
  have h2 : Spec.P521.curve.n.log2 < 521 :=
    (Nat.log2_lt (by decide +kernel)).mpr (by decide +kernel)
  omega_using [h1, h2]

/-- A hash of `66` bytes drops its last 7 bits. -/
theorem p521_sh : p521.sh = 7 := by
  unfold Cfg.sh
  rw [p521_nBits]
  rfl

theorem p521_ok (hI : Weierstrass.AArch64.InvSounds) : CfgOk p521 where
  window_tmp := by decide +kernel
  n0 := by decide
  n10 := by decide
  onG := Proof.P521.onCurve_G
  p_odd := by decide +kernel
  n_odd := by decide +kernel
  p_lt := by decide +kernel
  n_lt := by decide +kernel
  p_ge := by decide +kernel
  n_ge := by decide +kernel
  p_lt_2n := by decide +kernel
  minv_p := by decide +kernel
  minv_n := by decide +kernel
  red_p := by decide +kernel
  red_n := by decide +kernel
  len8 := by decide
  len_lo := by decide
  len_hi := by decide
  sh := by rw [p521_sh]; decide
  n4 := by decide
  sound_p := hI (by
    show IsPrime Spec.P521.curve.p
    rw [show Spec.P521.curve.p =
      6864797660130609714981900799081393217269435300143305409394463459185543183397656052122559640661454554977296311391480858037121987999716643812574028291115057151
      by decide +kernel]
    exact Proof.P521.prime_6864797660130609714981900799081393217269435300143305409394463459185543183397656052122559640661454554977296311391480858037121987999716643812574028291115057151)
  inv_p := InvOk.ofMod (by decide +kernel) (by decide +kernel)
  inv_n := fun _ => ⟨hI Proof.P521.n_prime, InvOk.ofMod (by decide +kernel) (by decide +kernel)⟩
  chain_n := fun h => absurd h (by decide)
  am3 := by unfold AM3; decide +kernel
  call_p := fun _ _ h => by
    have e : (Mont.callOf p521.MP').map Prod.snd = some p521.C.p := by decide +kernel
    obtain rfl : _ = _ := Option.some.inj (e.symm.trans (congrArg (Option.map Prod.snd) h))
    exact ⟨rfl, Mont.p521p_ok⟩
  call_n := fun _ _ h => by
    have e : (Mont.callOf p521.MN').map Prod.snd = some p521.C.n := by decide +kernel
    obtain rfl : _ = _ := Option.some.inj (e.symm.trans (congrArg (Option.map Prod.snd) h))
    exact ⟨rfl, Mont.p521n_ok⟩
  inv_at := .inr (by decide +kernel)
  inv_fn := fun _ => ⟨by decide, by lit_decide, by lit_decide, by lit_decide, by lit_decide⟩
  padd := fun h => absurd rfl h
  check_fn := fun _ => ⟨by lit_decide, by lit_decide, by lit_decide⟩

theorem pre_of {s : State} (h : signAArch64.pre s) : Pre p521 s := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, held, fit, hdw⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11,
    ⟨by rw [h1]; simp, held, fit, hdw _ (by simp)⟩⟩

/-- The functions of the comb's field operations. -/
def fns : WinCfg.LinFns := ⟨"vg_p521_add_mod_p", "vg_p521_sub_mod_p"⟩

/-- The comb's code is `linIf`'s. -/
private theorem combJS_eq (sel : Prog isa) : comb521.combJS combArith521 sel = comb521.combJS (linIf fns) sel := by
  have h₁ : linIf fns comb521.M (maddJ comb521.S comb521.A comb521.E comb521.D) =
      combArith521 comb521.M (maddJ comb521.S comb521.A comb521.E comb521.D) := ite_eq_left (by decide +kernel)
  have h₂ : linIf fns comb521.M comb521.outOps = combArith521 comb521.M comb521.outOps :=
    ite_eq_left (by decide +kernel)
  unfold TCombCfg.combJS TCombCfg.stepJS
  rw [h₁, h₂]

/-- The comb's layout: `p521.combCfg`'s, with fewer digits. -/
theorem comb521_lay (hc : BaseCfgOk p521) : TCombLay comb521 size := by
  have L := tcombLay hc
  exact {
    comb := { lay := L.comb.lay, add := L.comb.add, ro := L.comb.ro, nodup := L.comb.nodup
              J := by rw [TCombCfg.toComb_J]; decide
              bits := by rw [TCombCfg.toComb_J]; decide
              bits4 := L.comb.bits4
              bits_w := by
                intro w hw
                have := L.comb.bits_w w hw
                rw [TCombCfg.toComb_J] at this ⊢
                have e : 4 * comb521.J ≤ 4 * p521.combCfg.J := by decide
                exact this.imp (fun h => Nat.le_trans (Nat.add_le_add_left e _) h) id }
    w := L.w, kbytes := by decide, bits := by decide, bits8 := fun h => absurd h (by decide), bitsw := by decide
    bits_w := by decide +kernel, bits_sl := by decide +kernel, n8 := L.n8, n2 := L.n2, e16 := L.e16, tbl := L.tbl }

/-- Zero stored to the `m` bytes at `o`. -/
theorem zbytes_ok {s : State} {base : Addr} (hs : Scr s base size) (hz : s.gpr .x7 = 0) {o : Nat} (ho : o + 4 ≤ 4096) :
    ∀ m ≤ 4, WP isa (.block ((List.range m).map fun i => .strb .x7 .x0 (o + i))) s fun s' =>
      KeepRegs [] s s' ∧ Outside base o m s.mem s'.mem ∧ ∀ d < m, s'.mem (off base (o + d)) = 0
  | 0, _ => WP.block_nil ⟨⟨fun _ _ => rfl, rfl, rfl, rfl⟩, Outside.refl _ _ _ _,
      fun d hd => absurd hd (by omega_using [])⟩
  | m + 1, hm => by
    have hn := hs.nowrap
    have hsz : size = 8192 := rfl
    rw [List.range_succ, List.map_append, WP.block_append_iff]
    refine WP.mono (zbytes_ok hs hz ho m (by omega_using [hm])) fun s₁ ⟨k₁, O₁, z₁⟩ => ?_
    obtain hs₁ := hs.of_keepRegs k₁ (by simp)
    refine WP.mono (strb_ok s₁ (t := .x7) (n := .x0) (off := o + m) (by omega_using [hm, ho])
      ⟨_, hs₁.wr, hs₁.x0 ▸ hs₁.contains (by omega_using [hm, ho, hsz]) (by decide)⟩) fun s₂ h₂ => ?_
    subst h₂
    obtain hx7 : s₁.gpr .x7 = 0 := (k₁.gpr _ (by simp)).trans hz
    rw [hx7, hs₁.x0]
    have Ow := writeW8_outside s₁.mem base (d := o + m) (BitVec.ofNat 8 (0 : BitVec 64).toNat) (by omega_using [hm, ho])
    refine ⟨⟨k₁.gpr, k₁.rd, k₁.wr, k₁.sp⟩, fun x hx => (Ow x (by omega_using [hx])).trans (O₁ x (by omega_using [hx])),
      fun d hd => ?_⟩
    by_cases h : d = m
    · subst h; exact writeW8_self _ _ _
    · exact (Ow _ (by rw [ofs_off0 base (by omega_using [hd, hm, ho])]; omega_using [hd, h])).trans
        (z₁ d (by omega_using [hd, h]))

/-- `tcombJS_ok` for `J` digits of `kbytes` bits of the scalar, for any curve, so that nothing
evaluates a curve's powers. -/
private theorem combJS_ok {c : Cfg} (hc : CfgOk c) (hC : Law c.C) {kbytes J : Nat}
    (hL : TCombLay { c.combCfg with kbytes := kbytes, J := J } size) {arithmetic : Mod → List FOp → Prog isa}
    (hcomp : FieldCompilerOn c.combCfg.M c.C [] arithmetic size) (hJ : J < 4096) (hb : 1 ≤ c.combCfg.bits)
    (hT : CombOkW c.C Cfg.combW J c.tbl c.start) {kmax : Nat} (hB : BoothOk c.C Cfg.combW J kmax)
    {k : Nat} (hk : k < kmax) {sel : Prog isa} (hsel : SelCode { c.combCfg with kbytes := kbytes, J := J } sel)
    {base : Addr} {T : Addr} {s : State} (hs : Scr s base size) (hm : ModOkA c.combCfg.M size c.C.p s.mem base)
    (hf : TCombFixed { c.combCfg with kbytes := kbytes, J := J } c.C base size s k T c.combWords) :
    WP isa (TCombCfg.combJS { c.combCfg with kbytes := kbytes, J := J } arithmetic sel) s fun s' =>
      KeepRegs (tcombClob c.combCfg.M.n) s s' ∧
      Unch base (tcombW { c.combCfg with kbytes := kbytes, J := J }) s.mem s'.mem ∧
      ModOkA c.combCfg.M size c.C.p s'.mem base ∧
      (∀ x ∈ [c.combCfg.A.x, c.combCfg.A.y, c.combCfg.A.z], wordsVal s'.mem base x c.combCfg.M.n < c.C.p) ∧
      Rep c.C (tmv c.C c.combCfg.M.n base s' c.combCfg.A.x) (tmv c.C c.combCfg.M.n base s' c.combCfg.A.y)
        (tmv c.C c.combCfg.M.n base s' c.combCfg.A.z) (mul k (G c.C)) := by
  have A := combA hc.toBaseCfgOk
  exact tcombJS_ok hL ⟨A.sl, A.mod, A.call⟩ hcomp (by simp) hJ hC hc.am3 hc.onG
    (tcombValsJ hc.toBaseCfgOk hC kbytes hT) hc.p_lt hb hB hk hsel hs hm hf

/-- The comb does what `CombCorrect` asks: it computes `[k mod 2⁵²¹]G`. -/
theorem combP521_correct (hL : Weierstrass.Law Spec.P521.curve) (hI : Weierstrass.AArch64.InvSounds)
    (hT : CombOkW Spec.P521.curve 7 75 Impl.P521.p521Comb75 Impl.P521.p521Comb75Start) :
    CombCorrect p521 combP521 := by
  intro base k T s hs hm hf
  have hc := p521_ok hI
  -- A variable, so that no one evaluates the power.
  obtain ⟨n, hn521⟩ : ∃ n, n = 521 := ⟨_, rfl⟩
  have h7 := hc.n10
  have hn := hs.nowrap
  have hn9 : p521.n = 9 := rfl
  have hb : comb521.bits = bitsAt p521.n 0 := rfl
  have hb4 : comb521.bits + 576 ≤ 4096 := by decide
  unfold combP521 clearTop521
  refine WP.seq ?_
  rw [← List.singleton_append, WP.block_append_iff]
  refine WP.mono_syms (zero7_ok s) fun s₁ ⟨z₁, k₁⟩ sy₁ => ?_
  obtain hs₁ := hs.of_keeps k₁ (by decide)
  refine WP.mono_syms (zbytes_ok hs₁ z₁ (o := comb521.bits + 521) (by omega_using [hb4]) 4 (Nat.le_refl _))
    fun s₂ ⟨k₂, O₂, z₂⟩ sy₂ => ?_
  rw [k₁.mem] at O₂
  obtain hs₂ := hs₁.of_keepRegs k₂ (by simp)
  obtain U₂ : Unch base [(bitsAt p521.n 0, 64 * p521.n)] s.mem s₂.mem :=
    O₂.unch.cover fun w hw => by
      rw [List.mem_singleton.mp hw]
      exact ⟨_, List.mem_singleton_self _, by show _ ≤ comb521.bits + 521; omega_using [hb],
        by show comb521.bits + 521 + 4 ≤ _; omega_using [hb, hn9]⟩
  obtain hm₂ : ModOkA comb521.M size p521.C.p s₂.mem base := hm.unch U₂ (apart_tbl (i := MP) (by decide) 0 h7) hn
  have hk' : ∀ b, n ≤ b → k % 2 ^ n < 2 ^ b := fun b h =>
    Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos n)) (Nat.pow_le_pow_right (by decide) h)
  obtain hf₂ : TCombFixed comb521 p521.C base size s₂ (k % 2 ^ n) T p521.combWords := by
    refine tcombFixed_bits (kbytes := comb521.kbytes) (J := comb521.J) hc.toBaseCfgOk hn hf U₂ (by rw [k₂.rd, k₁.rd]) (by rw [k₂.wr, k₁.wr]) (by rw [sy₂, sy₁])
      (fun t ht => ?_)
      (hk' comb521.kbytes (by rw [hn521]; decide))
    have ht : t < 525 := ht
    rw [Nat.testBit_mod_two_pow, ← hb]
    by_cases h : t < n
    · rw [O₂ _ (by rw [ofs_off0 base (by omega_using [hb4, h, hn521])]; omega_using [h, hn521]), decide_eq_true h, Bool.true_and]
      exact hf.bits t (by show t < 576; omega_using [h, hn521])
    · have := z₂ (t - 521) (by omega_using [ht, h, hn521])
      rw [show comb521.bits + 521 + (t - 521) = comb521.bits + t by omega_using [h, hn521]] at this
      rw [this, decide_eq_false h]; rfl
  rw [combJS_eq]
  refine WP.mono (combJS_ok hc hL (comb521_lay hc.toBaseCfgOk) (linIf_ok fns _ _) (by decide) (by decide) hT
    (Proof.P521.booth hL rfl hn521) (Nat.mod_lt _ (Nat.two_pow_pos n)) (.call _ (by lit_decide)) hs₂ hm₂ hf₂)
    fun s' ⟨K, U, M, L, R⟩ => ⟨?_, ?_, M, L, fun h => ?_⟩
  · refine ((Keeps.regs k₁).mono fun r hr => ?_).trans ((k₂.mono fun r hr => absurd hr List.not_mem_nil).trans K)
    rw [List.mem_singleton.mp hr]; simp [tcombClob, combClob, clob]
  · refine (U₂.trans U).cover fun w hw => ?_
    rcases List.mem_append.mp hw with hw | hw
    · exact ⟨w, List.mem_append_right _ hw, Nat.le_refl _, Nat.le_refl _⟩
    · rcases List.mem_append.mp hw with hw | hw
      · exact ⟨w, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hw)), Nat.le_refl _, Nat.le_refl _⟩
      · rw [List.mem_singleton.mp hw]
        exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), by decide, by decide⟩
  · rw [Nat.mod_eq_of_lt (Nat.lt_trans h (by rw [hn521]; decide +kernel))] at R
    exact R

/-- A call of `vg_p521_comb` does what the comb does (`combCorrect_call`). -/
theorem gMulP521_correct (hL : Weierstrass.Law Spec.P521.curve) (hI : Weierstrass.AArch64.InvSounds)
    (hT : CombOkW Spec.P521.curve 7 75 Impl.P521.p521Comb75 Impl.P521.p521Comb75Start) : CombCorrect p521 gMulP521 :=
  combCorrect_call (comb := combP521) (combP521_correct hL hI hT) (by lit_decide)

theorem sign_a64 (hL : Weierstrass.Law Spec.P521.curve) (hI : Weierstrass.AArch64.InvSounds)
    (hT : CombOkW Spec.P521.curve 7 75 Impl.P521.p521Comb75 Impl.P521.p521Comb75Start) (s : State)
    (hs : signAArch64.pre s) :
    ∃ t s', Exec isa signP521 s t s' ∧ abiPreserved s s' ∧ signAArch64.post s s' := by
  -- In steps: elaborated in one term, the unifier would compare P-521's
  -- terms before the literals' facts are known.
  have ha : abiK signP521 = true := by lit_decide
  obtain ⟨t, s', he, hsv, hpost⟩ := signWith_ok (p521_ok hI).toBaseCfgOk hL _ (gMulP521_correct hL hI hT) (pre_of hs)
  exact ⟨t, s', he, abiPreserved_ofK he ha hsv, hpost⟩

theorem sign_ct : ConstantTime isa signAArch64.pre signAArch64.pub signP521 :=
  VG.Taint.constantTime (A := taintS [p521.tsym]) (Taint.ofRegs [.x0, .x1, .x2, .x3, .x4])
    (fun _ _ _ _ ⟨h0, h1, h2, h3, h4, hsp, hsy⟩ => ⟨⟨hsp, fun r hr => by
      simp only [Taint.mem_ofRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl
      · exact h0
      · exact h1
      · exact h2
      · exact h3
      · exact h4⟩, fun n hn => by
      simp only [List.mem_singleton] at hn; subst hn; exact hsy⟩) (by taint_decide)

end VG.Proof.Ecdsa.AArch64.P521
