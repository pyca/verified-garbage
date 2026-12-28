module

public import VerifiedGarbage.Proof.Ecdsa.AArch64.CombWG
public import VerifiedGarbage.Proof.Ecdsa.AArch64.CombFix
public import VerifiedGarbage.Proof.P224.HComb5
public import VerifiedGarbage.Impl.Ecdsa.P224.AArch64
import VerifiedGarbage.Proof.Weierstrass.AArch64.Forward.P224Madd
import VerifiedGarbage.Proof.Weierstrass.HambSafeTwo
import VerifiedGarbage.Proof.Weierstrass.AArch64.Fprog
import VerifiedGarbage.Proof.P224.Prime
import VerifiedGarbage.Proof.Ecdsa.AArch64.Layout
import VerifiedGarbage.Proof.Ecdsa.AArch64.Fixed
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Ecdsa.AArch64.CombCall
import VerifiedGarbage.Proof.Ecdsa.AArch64.Lays
import VerifiedGarbage.Proof.Ecdsa.Verify.AArch64.Points
public import VerifiedGarbage.Proof.Framework.AArch64.LaneRestore
import VerifiedGarbage.Proof.Ecdsa.AArch64.P224.Lit

/-!
# ECDSA over P-224 on AArch64: the comb's function

`vg_p224_comb`'s body (`combP224`): the woven comb of 22 combs of 5 teeth and a top comb of 2
(`combWG_ok`) over the table `Impl.P224.hcomb5`, whose certificate (`Proof.P224.HComb5`) gives
its rows, then `[211]G` or `[n - 211]G` where the comb's last addition cannot give them
(`fix_ok`): for every scalar `k < n` at `XM`, `[k]G` (`combP224_ok`).
-/

-- separate module: P-224's sign, public key and verification import it, which change far less
-- often than the comb's proof.

@[expose] public section

namespace VG.Proof.Ecdsa.AArch64.P224

open VG VG.AArch64 VG.Impl.Mont.AArch64 VG.Impl.Mont VG.Impl.Weierstrass.AArch64 VG.Impl.Weierstrass
open VG.Impl.Ecdsa.AArch64
open VG.Proof.Mont.AArch64 VG.Proof.Mont VG.Proof.Weierstrass.AArch64 VG.Proof.Weierstrass Spec.Weierstrass
open VG.Proof.Ecdsa.AArch64
open VG.Proof.Ecdsa.Verify.AArch64 (HFixed GMulOk GW copySl_ok)

/-! ## The table -/

/-- What the woven comb needs of P-224's table: the certificate's rows. -/
theorem hcomb5Ok (hL : Law Spec.P224.curve) :
    CombWOk p224 5 22 2 (ptN Spec.P224.curve Proof.P224.hcomb5P) where
  len := by decide
  hamb := hambOk_of_gRows (Proof.P224.hcomb5Rows hL) (nf := 22) (by decide)
    (fun c hc => (by decide : ∀ c < 22, Proof.P224.hcomb5Spec.getD c (0, 0) = (c * 5, 5)) c hc)
  top := hRows_top hL (Proof.P224.hcomb5Rows hL) (nf := 22) (by decide) (by decide)
  wb := by decide
  tb := by decide
  nfb := by decide
  N := by decide
  n2 := by decide +kernel
  nle := by decide +kernel
  n8 := by decide
  npr := Proof.P224.n_prime

/-! ## The last addition -/

/-- The first digit of a comb of five teeth two bits apart is at most `341`. -/
theorem hDig52_le (B : Nat) : -341 ≤ hDig B 5 2 0 0 ∧ hDig B 5 2 0 0 ≤ 341 := by
  have e0 := hEps_pm B ((0 * 5 + 0) * 2 + 0)
  have e1 := hEps_pm B ((0 * 5 + 1) * 2 + 0)
  have e2 := hEps_pm B ((0 * 5 + 2) * 2 + 0)
  have e3 := hEps_pm B ((0 * 5 + 3) * 2 + 0)
  have e4 := hEps_pm B ((0 * 5 + 4) * 2 + 0)
  simp only [hDig, isum]
  omega

theorem c0P224_eq : CombW.c0 p224 5 22 2 = 2366589668354058090379710443940577 := by decide +kernel

/-- The comb's last addition is of distinct points for every `k < n` but `211` and `n - 211`. -/
theorem safe52 : ∀ k < Spec.P224.curve.n, k ≠ 211 → k ≠ Spec.P224.curve.n - 211 →
    ¬ (Spec.P224.curve.n : Int) ∣ ((k : Int) - hDig (k + CombW.c0 p224 5 22 2) 5 2 0 0) := by
  intro k hk a1 a2 ⟨m, hm⟩
  rw [c0P224_eq] at hm
  obtain ⟨b1, b2⟩ := hDig52_le (k + 2366589668354058090379710443940577)
  obtain hn : 1000 < Spec.P224.curve.n := by decide +kernel
  have hm01 : m = 0 ∨ m = 1 := by
    rcases Int.lt_or_le m 0 with h | h
    · have : (Spec.P224.curve.n : Int) * m ≤ -(Spec.P224.curve.n : Int) := by
        have := Int.mul_le_mul_of_nonneg_left (show m ≤ -1 by omega) (Int.natCast_nonneg Spec.P224.curve.n)
        omega
      omega
    · rcases Int.lt_or_le 1 m with h' | h'
      · have : (Spec.P224.curve.n : Int) * 2 ≤ (Spec.P224.curve.n : Int) * m :=
          Int.mul_le_mul_of_nonneg_left (by omega) (Int.natCast_nonneg _)
        omega
      · omega
  rcases hm01 with rfl | rfl
  · exact Proof.P224.hcomb5Lo k (by omega) a1 (by omega)
  · have := Proof.P224.hcomb5Hi (Spec.P224.curve.n - 1 - k) (by omega) (by omega)
    rw [show Spec.P224.curve.n - 1 - (Spec.P224.curve.n - 1 - k) = k by omega] at this
    exact this (by omega)

/-! ## The comb's function -/

/-- The doubling's and the conversion's field programs, whose products are calls. -/
theorem arP224_correct : FieldCompilerCorrect arP224 (size p224) :=
  fun _ _ _ _ _ hL hAl hm ops _ _ _ hI hS hLo hR => fprogL_ok (by decide) hL hAl hm ops hI hS hLo hR

/-- The woven addition's code: its scalar code storing within the working space, writing no
vector register nor `x30`, woven with a selection that reads only the table. -/
theorem madd_checks : HWChecks cfg5P224 8192 mixedP224 := by
  refine ⟨by decide, by decide, ?_, by decide +kernel, ?_, ?_⟩
  · rw [show mixedP224 = Forward.P224Madd.optimized from rfl, Forward.P224Madd.optimized_lit]; decide +kernel
  · rw [show mixedP224 = Forward.P224Madd.optimized from rfl, Forward.P224Madd.optimized_lit]; decide +kernel
  · rw [show mixedP224 = Forward.P224Madd.optimized from rfl, Forward.P224Madd.optimized_lit]; decide +kernel

/-- The slots the fix writes are the comb's. -/
private theorem fixW_sub : ∀ w ∈ slW p224 [DX, DY, DZ, TX, RX, RY, RZ], w ∈ hPrepW p224 ++ tcombW cfg5P224 := by
  intro w hw
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw
  refine List.mem_append_right _ ?_
  rw [show tcombW cfg5P224 = slW p224 [RX, RY, RZ, TX, TY, TZ, EXPP, T0, T1, T2,
    T3, T4, T5, DX, DY, DZ, TMP] ++ [(bitsAt p224.n 0 + 2 * 5 * 22, 8 * cfg5P224.zw)] from rfl]
  exact List.mem_append_left _ (List.mem_map_of_mem (f := fun i => (p224.sl i, 8 * p224.n))
    ((by decide : ∀ j ∈ [DX, DY, DZ, TX, RX, RY, RZ],
      j ∈ [RX, RY, RZ, TX, TY, TZ, EXPP, T0, T1, T2, T3, T4, T5, DX, DY, DZ, TMP]) i hi))

/-- The body of `vg_p224_comb`: for `k < n` at `XM`, `R = [k]G`, with only the comb's slots
written. -/
theorem combP224_ok (hc : BaseCfgOk p224) (hL : Law Spec.P224.curve) {base : Addr} {k : Nat} {T : Addr}
    {s : State} (hs : Scr s base (size p224)) (hm : ModOkA p224.combCfg.M (size p224) p224.C.p s.mem base)
    (hf : HFixed p224 base s T) (hkK : sv p224 base s XM = k) :
    WP isa combP224 s fun s' =>
      KeepRegs (tcombClob p224.combCfg.M.n) s s' ∧
      Unch base (hPrepW p224 ++ tcombW cfg5P224) s.mem s'.mem ∧
      ModOkA p224.combCfg.M (size p224) p224.C.p s'.mem base ∧
      (∀ x ∈ [p224.combCfg.A.x, p224.combCfg.A.y, p224.combCfg.A.z],
        wordsVal s'.mem base x p224.combCfg.M.n < p224.C.p) ∧
      sv p224 base s' XM = k ∧
      (k < p224.C.n → Rep p224.C (tmv p224.C p224.combCfg.M.n base s' p224.combCfg.A.x)
        (tmv p224.C p224.combCfg.M.n base s' p224.combCfg.A.y)
        (tmv p224.C p224.combCfg.M.n base s' p224.combCfg.A.z) (mul k (G p224.C))) := by
  have h7 := hc.n10
  have hn := hs.nowrap
  unfold combP224 maddP224
  refine WP.seq (WP.mono (combWG_ok hc hL (hcomb5Ok hL) (Forward.P224Madd.compiler_correct (by decide))
    Forward.P224Madd.madd_block madd_checks (by decide) (arP224_correct.on _ _)
    (fun _ h => absurd h List.not_mem_nil) (src := XM) (by decide) (by decide) (by decide)
    hs hm hf hkK) fun s₁ ⟨K₁, U₁, M₁, L₁, k₁, R₁⟩ => ?_)
  obtain hs₁ := hs.of_keepRegs K₁ (by decide)
  refine WP.mono (fix_ok hc hL hs₁ (src := XM) (by decide) (by decide) k₁
    (by decide +kernel) (fun i hi => L₁ (p224.sl i) ((by decide : ∀ j ∈ [RX, RY, RZ],
      p224.sl j ∈ [p224.combCfg.A.x, p224.combCfg.A.y, p224.combCfg.A.z]) i hi))
    (Proof.P224.mul211HComb5 hL) (Proof.P224.mulN211HComb5 hL)
    (Q := k < p224.C.n ∧ ¬ (p224.C.n : Int) ∣ ((k : Int) - hDig (k + CombW.c0 p224 5 22 2) 5 2 0 0))
    fun ⟨a, b⟩ => R₁ a b) fun t ⟨K₂, U₂, L₂, R₂⟩ => ?_
  refine ⟨K₁.trans (K₂.mono fun r hr => ?_), (U₁.trans U₂).mono fun w hw => ?_,
    M₁.unch U₂ (apart_slW (c := p224) (i := MP) (by decide)) hn, fun x hx => ?_, ?_, fun hk => ?_⟩
  · revert r; decide
  · rcases List.mem_append.mp hw with hw | hw
    · exact hw
    · exact fixW_sub w hw
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact L₂ RX (by simp)
    · exact L₂ RY (by simp)
    · exact L₂ RZ (by simp)
  · rw [← k₁]; exact sv_unch U₂ h7 hn (i := XM) (by decide) (apart_slW (by decide))
  · refine R₂ ?_
    by_cases e1 : k = 211
    · exact .inr (.inl e1)
    by_cases e2 : k = Spec.P224.curve.n - 211
    · exact .inr (.inr e2)
    exact .inl ⟨hk, safe52 k hk e1 e2⟩

/-! ## Its call -/

/-- `HFixed` holds in a state with the same memory, regions and symbols. -/
theorem hfixed_of_same {base T : Addr} {s t : State} (h : HFixed p224 base s T)
    (hm : t.mem = s.mem) (hrd : t.rd = s.rd) (hwr : t.wr = s.wr) (hsy : t.syms = s.syms) :
    HFixed p224 base t T := by
  obtain ⟨a, b, ro, z, tsym, ⟨trd, tval⟩, out⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ⟨?_, ?_⟩, out⟩
  · show toM _ _ (wordsVal t.mem _ _ _) = _; rw [hm]; exact a
  · show toM _ _ (wordsVal t.mem _ _ _) = _; rw [hm]; exact b
  · rw [hm]; exact ro
  · rw [hm]; exact z
  · rw [hsy]; exact tsym
  · rw [hrd, hwr]; exact trd
  · rw [hm]; exact tval

/-- A call of code that keeps lane 1 of `v`, its return address there: what the code does
from any state with the caller's memory, regions, symbols and `x0`, for a postcondition of the
memory alone. -/
theorem combCall_lane {n : Nat} {body : Prog isa} {v : VReg} (hk : body.allInstrs (keepsLane v 1) = true)
    {name : String} {s : State} {Φ : State → Prop} (hΦ : ∀ a b : State, a.mem = b.mem → Φ a → Φ b)
    (h : ∀ s₁ : State, s₁.mem = s.mem → s₁.rd = s.rd → s₁.wr = s.wr → s₁.syms = s.syms →
      s₁.gpr .x0 = s.gpr .x0 → WP isa body s₁ fun s₂ => KeepRegs (tcombClob n) s₁ s₂ ∧ Φ s₂) :
    WP isa (combCall name (.lane v) body) s fun u => KeepRegs (tcombClob n) s u ∧ Φ u := by
  obtain hL := linkRegs_tcombClob n
  obtain K₀ : ∀ r, r ∉ tcombClob n → s.callEntry.gpr r = s.gpr r :=
    fun r hr => State.callEntry_gpr s fun h => hr (hL r h)
  unfold combCall
  refine WP.callBody ?_
  refine WP.seq (WP.mono (save_lane_ok _ v) fun s₁ e₁ => ?_)
  subst e₁
  obtain ⟨t, s₂, he, K, Φ₂⟩ := h (s.callEntry.setV v (setLane (s.callEntry.v v) 64 1 (s.callEntry.gpr .x30)))
    (State.callEntry_mem s) (State.callEntry_rd s) (State.callEntry_wr s) rfl
    (by rw [RegUpd.gpr_setV]; exact State.callEntry_gpr s (by decide))
  obtain h₂ : laneOf s₂ v 1 = s.callEntry.gpr .x30 := by
    rw [Exec.lane (by decide) (fun i hi => List.all_eq_true.mp ((Code.allInstrs_eq _ _) ▸ hk) i hi) he,
      laneOf, RegUpd.v_setV_self, extract_setLane64 _ _ (by decide) (by decide)]
    simp only [ite_true]
  refine WP.seq ⟨t, s₂, he, WP.mono (restore_lane_ok s₂ v) fun s₃ e₃ => ?_⟩
  subst e₃
  refine ⟨by rw [write_x_self, h₂], ⟨fun q hq => ?_, K.rd.trans (State.callEntry_rd s),
    K.wr.trans (State.callEntry_wr s), K.sp.trans (State.callEntry_sp s)⟩, hΦ s₂ _ rfl Φ₂⟩
  rw [RegUpd.gpr_write_of_ne _ _ _ (fun e : q = .x30 => hq (by rw [e]; simp [tcombClob])), K.gpr q hq,
    RegUpd.gpr_setV, K₀ q hq]

/-- A call of `vg_p224_comb`: for `k < n` at `XM`, `R = [k]G`, with only the comb's slots
written. -/
theorem gMulVP224_ok (hc : BaseCfgOk p224) (hL : Law Spec.P224.curve) {base : Addr} {T : Addr}
    {s : State} (hs : Scr s base (size p224)) (hm : ModOkA p224.combCfg.M (size p224) p224.C.p s.mem base)
    (hf : HFixed p224 base s T) :
    WP isa gMulVP224 s fun s' =>
      KeepRegs (tcombClob p224.combCfg.M.n) s s' ∧
      Unch base (hPrepW p224 ++ tcombW cfg5P224) s.mem s'.mem ∧
      ModOkA p224.combCfg.M (size p224) p224.C.p s'.mem base ∧
      (∀ x ∈ [p224.combCfg.A.x, p224.combCfg.A.y, p224.combCfg.A.z],
        wordsVal s'.mem base x p224.combCfg.M.n < p224.C.p) ∧
      (sv p224 base s XM < p224.C.n → Rep p224.C (tmv p224.C p224.combCfg.M.n base s' p224.combCfg.A.x)
        (tmv p224.C p224.combCfg.M.n base s' p224.combCfg.A.y)
        (tmv p224.C p224.combCfg.M.n base s' p224.combCfg.A.z) (mul (sv p224 base s XM) (G p224.C))) := by
  refine combCall_lane (by lit_decide) (fun a b e ⟨U, M, L, R⟩ => ⟨by rw [← e]; exact U, by rw [← e]; exact M,
    by rw [← e]; exact L, fun h => ?_⟩) fun s₁ e₁ e₂ e₃ e₄ e₅ => ?_
  · show Rep _ (toM _ _ (wordsVal b.mem _ _ _)) (toM _ _ (wordsVal b.mem _ _ _)) (toM _ _ (wordsVal b.mem _ _ _)) _
    rw [← e]; exact R h
  · obtain hs₁ : Scr s₁ base (size p224) := ⟨by rw [e₅]; exact hs.x0, by rw [e₃]; exact hs.wr, hs.nowrap, hs.enc⟩
    refine WP.mono (combP224_ok hc hL hs₁ (by rw [e₁]; exact hm) (hfixed_of_same hf e₁ e₂ e₃ e₄)
      (k := sv p224 base s XM) (by show wordsVal _ _ _ _ = _; rw [e₁]))
      fun s' ⟨K, U, M, L, _, R⟩ => ⟨K, by rw [← e₁]; exact U, M, L, R⟩

/-- What the comb writes is among what the verification's `[u]G` may write. -/
theorem combW_GW {base : Addr} {m m' : Mem} (U : Unch base (hPrepW p224 ++ tcombW cfg5P224) m m') :
    Unch base (GW p224) m m' := by
  rw [show tcombW cfg5P224 = slW p224 [RX, RY, RZ, TX, TY, TZ, EXPP, T0, T1, T2,
    T3, T4, T5, DX, DY, DZ, TMP] ++ [(bitsAt p224.n 0 + 2 * 5 * 22, 8 * cfg5P224.zw)] from rfl] at U
  refine Unch.cover U fun w hw => ?_
  obtain hbt : ∀ o l, bitsAt p224.n 0 ≤ o → o + l ≤ bitsAt p224.n 0 + (64 * p224.n + 64) →
      ∃ w' ∈ GW p224, w'.1 ≤ o ∧ o + l ≤ w'.1 + w'.2 := fun o l h1 h2 =>
    ⟨(bitsAt p224.n 0, 64 * p224.n + 64), List.mem_append_right _ (List.mem_singleton_self _), h1, h2⟩
  obtain hsl : ∀ i ∈ [RX, RY, RZ, TX, TY, TZ, EXPP, T0, T1, T2, T3, T4, T5, DX, DY, DZ, TMP],
      ∃ w' ∈ GW p224, w'.1 ≤ p224.sl i ∧ p224.sl i + 8 * p224.n ≤ w'.1 + w'.2 := fun i hi =>
    ⟨(p224.sl i, 8 * p224.n), List.mem_append_left _ (List.mem_map_of_mem (f := fun i => (p224.sl i, 8 * p224.n)) hi),
      Nat.le_refl _, Nat.le_refl _⟩
  rcases List.mem_append.mp hw with hw | hw <;> rcases List.mem_append.mp hw with hw | hw
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw
    exact hsl i ((by decide : ∀ j ∈ [T0, T1],
      j ∈ [RX, RY, RZ, TX, TY, TZ, EXPP, T0, T1, T2, T3, T4, T5, DX, DY, DZ, TMP]) i hi)
  · rw [List.mem_singleton.mp hw]; exact hbt _ _ (Nat.le_refl _) (by decide)
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw
    exact hsl i hi
  · rw [List.mem_singleton.mp hw]; exact hbt _ _ (by decide) (by decide)

/-- The verification's `[u]G`: a call of `vg_p224_comb`, `u` at `XM`. -/
theorem gMulV_ok (hc : BaseCfgOk p224) (hL : Law Spec.P224.curve) : GMulOk p224 gMulVP224 := by
  intro base T s hs hm hf hr
  have hpa := combAddOk hc
  obtain hbS : p224.combCfg.S.b3 ∈ combSlots p224.combCfg.toComb := by decide
  obtain hfar : AddFar p224.combCfg.M p224.combCfg.S (hPrepW p224 ++ tcombW cfg5P224) p224.padd := by
    intro w hw
    rw [show tcombW cfg5P224 = slW p224 [RX, RY, RZ, TX, TY, TZ, EXPP, T0, T1, T2,
      T3, T4, T5, DX, DY, DZ, TMP] ++ [(bitsAt p224.n 0 + 2 * 5 * 22, 8 * cfg5P224.zw)] from rfl] at hw
    obtain hbits : ∀ i, i < 45 → i ≠ TMP → ∀ w ∈ [(bitsAt p224.n 0 + 2 * 5 * 22, 8 * cfg5P224.zw)],
        p224.sl i + 8 * p224.n ≤ w.1 ∨ w.1 + w.2 ≤ p224.sl i := fun i hi hT w hw => by
      rw [List.mem_singleton.mp hw]; exact .inl (sl_below_bits p224 hi 0 _ hT)
    exact ⟨apart_append (apart_hPrepW (i := EM) (by decide) (by decide) (by decide))
        (apart_append (apart_slW (i := EM) (by decide)) (hbits EM (by decide) (by decide))) w hw,
      apart_append (apart_hPrepW (i := BM) (by decide) (by decide) (by decide))
        (apart_append (apart_slW (i := BM) (by decide)) (hbits BM (by decide) (by decide))) w hw⟩
  exact WP.mono (gMulVP224_ok hc hL hs hm hf) fun s' ⟨K, U, M, L, R⟩ =>
    ⟨K, combW_GW U, M, L, R, hr.unch hpa hbS (by decide) U hfar⟩

/-- `[k]G`: `k` copied to `XM`, then a call of `vg_p224_comb`. -/
theorem gMulP224_correct (hc : BaseCfgOk p224) (hL : Law Spec.P224.curve) : CombCorrect p224 gMulP224 := by
  intro base k T s hs hm hf ⟨hk, _⟩
  have h7 := hc.n10
  have hn := hs.nowrap
  unfold gMulP224
  refine WP.seq (WP.mono_syms (copySl_ok hc hs (o := XM) (a := K) (by decide) (by decide) (by decide))
    fun s₁ ⟨e₁, k₁, O₁⟩ sy₁ => ?_)
  obtain U₁ : Unch base (slW p224 [XM]) s.mem s₁.mem := fun x hx => O₁ x (hx _ (List.mem_singleton_self _))
  obtain hs₁ := hs.of_keepRegs k₁ (by decide)
  obtain svu : ∀ i, i < 45 → i ≠ XM → wordsVal s₁.mem base (p224.sl i) p224.n = wordsVal s.mem base (p224.sl i) p224.n :=
    fun i hi hne => sv_unch U₁ h7 hn hi (apart_slW (l := [XM]) (by simpa using hne))
  obtain tv : ∀ i, i < 45 → i ≠ XM → tmv p224.C p224.n base s₁ (p224.sl i) = tmv p224.C p224.n base s (p224.sl i) :=
    fun i hi hne => by show toM _ _ _ = toM _ _ _; rw [svu i hi hne]
  obtain hW₁ : ∀ w ∈ slW p224 [XM], w.1 + w.2 ≤ size p224 := fun w hw => by
    rw [List.mem_singleton.mp hw]; exact sl_le p224 h7 (i := XM) (by decide)
  obtain hf' := hf.hfixed
  obtain hf₁ : HFixed p224 base s₁ T := by
    refine ⟨(tv AP (by decide) (by decide)).trans hf'.a, (tv BM (by decide) (by decide)).trans hf'.b,
      fun x hx => ?_, (svu ZERO (by decide) (by decide)).trans hf'.zero,
      by rw [sy₁]; exact hf'.tsym, TblMem.of_unch hf'.tbl (by rw [k₁.rd, k₁.wr]) U₁ hW₁ hf'.out, hf'.out⟩
    have := hf'.ro_lt x hx
    simp only [combRo, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · show wordsVal s₁.mem base (p224.sl AP) p224.n < _; rw [svu AP (by decide) (by decide)]; exact this
    · show wordsVal s₁.mem base (p224.sl BM) p224.n < _; rw [svu BM (by decide) (by decide)]; exact this
    · show wordsVal s₁.mem base (p224.sl ZERO) p224.n < _; rw [svu ZERO (by decide) (by decide)]; exact this
  obtain hm₁ : ModOkA p224.combCfg.M (size p224) p224.C.p s₁.mem base :=
    hm.unch U₁ (apart_slW (c := p224) (i := MP) (l := [XM]) (by decide)) hn
  obtain hx₁ : sv p224 base s₁ XM = k := by rw [e₁]; exact hk
  refine WP.mono (gMulVP224_ok hc hL hs₁ hm₁ hf₁) fun s' ⟨K, U, M, L, R⟩ =>
    ⟨(k₁.mono fun r hr => ?_).trans K, ((U₁.mono (W' := combPW p224) fun w hw => ?_).trans (combWGW_cover (by decide) U)).mono
      fun w hw => ?_, M, L, fun _ hlt => hx₁ ▸ R (hx₁ ▸ hlt)⟩
  · simp only [List.mem_singleton] at hr; subst hr; simp [tcombClob, combClob, maskRegs]
  · rw [List.mem_singleton.mp hw]; decide
  · rcases List.mem_append.mp hw with hw | hw <;> exact hw

end VG.Proof.Ecdsa.AArch64.P224
