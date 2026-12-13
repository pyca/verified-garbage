module

public import VerifiedGarbage.Proof.Ecdsa.X86.HComb
public import VerifiedGarbage.Proof.Weierstrass.X86.TCombS
public import VerifiedGarbage.Proof.Weierstrass.X86.TCombSW
import VerifiedGarbage.Proof.Weierstrass.X86.Loop
import VerifiedGarbage.Proof.Mont.X86.Instr
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Ecdsa.X86.Lays
import VerifiedGarbage.Proof.Ecdsa.X86.Stages
import VerifiedGarbage.Proof.Weierstrass.HambFinal
import VerifiedGarbage.Proof.Weierstrass.TCombWords
import VerifiedGarbage.Proof.Weierstrass.X86.Copy

/-!
# ECDSA on x86 (32-bit): the comb of `TCombCfg.combS`

The comb with one XYZZ accumulator and a narrower top comb (`Cfg.scomb`,
`Cfg.short = some (J, w')`), on the curve's layout: its configurations'
layouts (`scombHLay`, `stopELay`), what it reads after `Cfg.sPrep` (`sFixed`),
and `scomb_ok`: `R = [k]G` from the bits of `B = k' + c₀`, `k' ≡ k (mod n)`,
`k' < n`, as `hcomb_ok` gives it for Hamburg's comb, but the scalars of
`Cfg.fix`; and `sFix_ok`, which sets `R` for those, from the masks of the
bits of `B` being theirs (`sEq_ok`, `eqB_iff`).
-/

@[expose] public section

namespace VG.Proof.Ecdsa.X86

open VG VG.X86 VG.X86.Wp VG.Impl.Mont.X86 VG.Impl.Mont VG.Impl.Weierstrass.X86 VG.Impl.Weierstrass
  VG.Impl.Ecdsa.X86 VG.Proof.Mont.X86 VG.Proof.Mont VG.Proof.Weierstrass.X86 VG.Proof.Weierstrass
open VG.Proof.Weierstrass.X86.TCombH Spec.Weierstrass

variable {c : Cfg}

/-! ## The layouts -/

theorem scombW_eq (c : Cfg) (d : CombData) (J w' : Nat) : combW (c.scombCfg d J w').toComb =
    slW c [RX, RY, RZ, TX, TY, TZ, PT, T0, T1, T2, T3, T4, T5, DX, DY, DZ, TMP] := rfl

theorem scombSlots_eq (c : Cfg) (d : CombData) (J w' : Nat) : combSlots (c.scombCfg d J w').toComb =
    [AP, EM, ZERO, RX, RY, RZ, TX, TY, TZ, PT, T0, T1, T2, T3, T4, T5, DX, DY, DZ].map c.sl := rfl

/-- The comb's slots' layout, for its `2 J` combs. -/
theorem scombCombLay {d : CombData} (hc : CfgOk c) {J w' : Nat} (hJ : 1 ≤ J ∧ J < 256) :
    CombLay (c.scombCfg d J w').toComb size := by
  have hn := hc.n0
  have h7 := hc.n10
  have hJ' : (c.scombCfg d J w').toComb.J = 2 * J := by rw [TCombCfg.toComb_J]; rfl
  have hl : ∀ i ∈ [RX, RY, RZ, TX, TY, TZ, PT, T0, T1, T2, T3, T4, T5, DX, DY, DZ, TMP], i < 45 := by decide
  refine ⟨?_, rcbApart_of hn (lw := [T0, T1, T2, T3, T4, T5, DX, DY, DZ])
      (lr := [AP, EM, RX, RY, RZ, TX, TY, TZ]) rfl rfl (by decide) (by decide), ?_,
    map_sl_nodup hn (l := [RX, RY, RZ, TX, TY, TZ, PT, T0, T1, T2, T3, T4, T5, DX, DY, DZ])
      (by decide), ⟨by rw [hJ']; omega_using [hJ.1], by rw [hJ']; omega_using [hJ.2]⟩,
    ?_, ?_, ?_⟩
  · exact lay_map hc rfl rfl rfl (l := [AP, EM, ZERO, RX, RY, RZ, TX, TY, TZ, PT, T0, T1, T2, T3,
      T4, T5, DX, DY, DZ]) (by decide)
  · exact map_sl_disj hn (l₁ := [AP, EM, ZERO])
      (l₂ := [RX, RY, RZ, TX, TY, TZ, PT, T0, T1, T2, T3, T4, T5, DX, DY, DZ]) (by decide)
  · rw [hJ']; show c.wk + 4 * (2 * J) ≤ 8192; rw [wk_eq]; omega_using [h7, hJ.2]
  · show c.wk + 3 < 4096; rw [wk_eq]; omega_using [hn]
  · intro w hw
    rw [scombW_eq] at hw
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw
    exact Or.inr (sl_below_wk c (hl i hi))

theorem sBits_eq (c : Cfg) {N : Nat} (hN : N % 4 = 0) : c.sBits N = bitsAt c.n 3 := by
  unfold Cfg.sBits; rw [hN]; rfl

/-- The comb's layout. -/
theorem scombLay {d : CombData} (hc : CfgOk c) (hw : 6 ≤ d.w ∧ d.w ≤ 8) {J w' : Nat} (hJ : 1 ≤ J ∧ J < 256)
    (hk4 : 2 * d.w * J % 4 = 0) (hN : Cfg.sN d.w J w' ≤ 64 * c.n) (hN4 : Cfg.sN d.w J w' % 4 = 0) : TCombLay (c.scombCfg d J w') size := by
  have hn := hc.n0
  have h7 := hc.n10
  have eW : d.w * (2 * J) = 2 * d.w * J := by rw [Nat.mul_left_comm, Nat.mul_assoc]
  have hz : (c.scombCfg d J w').zw = 0 := by
    show (d.w * (2 * J) - 2 * d.w * J + 3) / 4 = 0
    rw [eW]; omega_using []
  have hbits : (c.scombCfg d J w').bits = bitsAt c.n 3 := sBits_eq c hN4
  have hk : (c.scombCfg d J w').kbytes = 2 * d.w * J := rfl
  have e3 := bitsAt_eq c 3
  have hNJ : 2 * d.w * J ≤ Cfg.sN d.w J w' := by unfold Cfg.sN; rw [Nat.mul_assoc]; omega_using []
  have hl : ∀ i ∈ [RX, RY, RZ, TX, TY, TZ, PT, T0, T1, T2, T3, T4, T5, DX, DY, DZ, TMP], i < 45 := by decide
  have hl' : ∀ i ∈ [AP, EM, ZERO, RX, RY, RZ, TX, TY, TZ, PT, T0, T1, T2, T3, T4, T5, DX, DY, DZ], i < 45 := by
    decide
  refine ⟨scombCombLay hc hJ, rfl, ?_, sl_below_wk c (i := MP) (by decide),
    sl_below_wk c (i := TMP) (by decide), .inr ?_, (by change 64 ≤ 8192; decide),
    ?_, ?_, ?_, ⟨by show 1 ≤ d.w; omega_using [hw.1], by show d.w < 9; omega_using [hw.2]⟩, by rw [hk]; show 2 * d.w * J ≤ d.w * (2 * J); rw [eW], ?_, ?_, ?_, ?_,
    ⟨hn, show c.n ≤ 12 by omega_using [h7]⟩, ?_, ?_⟩
  · intro x hx
    rw [scombSlots_eq] at hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    exact sl_below_wk c (hl' i hi)
  · rw [hbits]; exact wk_below_bits c 3
  · intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | rfl | hx
    · exact .inl (by change 64 ≤ c.sl MP; rw [sl_eq]; omega_using [])
    · exact .inl (by change 64 ≤ c.sl TMP; rw [sl_eq]; omega_using [])
    · rw [scombSlots_eq] at hx
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
      exact .inl (by change 64 ≤ c.sl i; rw [sl_eq]; omega_using [])
  · change 64 ≤ c.wk; rw [wk_eq]; omega_using [h7]
  · exact .inl (by rw [hbits, e3]; change 64 ≤ _; omega_using [])
  · rw [hbits, hk, hz, e3]; change _ ≤ 8192; omega_using [h7, hN, hNJ]
  · rw [hbits, hk, e3]; omega_using [hk4]
  · intro w hw
    rw [scombW_eq] at hw
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw
    exact .inr (by rw [hbits]; have := sl_below_bits c (hl i hi) 3 0; omega_using [this])
  · intro x hx
    rw [hbits, hk]
    have eMn : (c.scombCfg d J w').M.n = c.n := rfl
    rcases List.mem_cons.mp hx with rfl | hx
    · exact .inr (by
        have := sl_below_bits c (i := MP) (by decide) 3 0
        have emo : (c.scombCfg d J w').M.mo = c.sl MP := rfl
        omega_using [this, eMn, emo])
    · rw [scombSlots_eq] at hx
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
      exact .inr (by have := sl_below_bits c (hl' i hi) 3 0; omega_using [this, eMn])
  · show 64 + 8 * c.n * 21 = 64 + 8 * c.n * 20 + 8 * c.n
    rw [Nat.mul_succ]; omega_using []
  · show 16 * c.n * 2 ^ (d.w - 1) < 2 ^ 31
    have : 2 ^ (d.w - 1) ≤ 2 ^ 7 := Nat.pow_le_pow_right (by decide) (by omega_using [hw.2])
    have : 16 * c.n * 2 ^ (d.w - 1) ≤ 16 * 9 * 2 ^ 7 := Nat.mul_le_mul (by omega_using [h7]) this
    omega_using [this]

/-- The comb's configuration, for `HLay`: two rounds of `J` combs, the rows a
multiple of `2^10` bytes apart (for an even `n`) or selected from the counter's low byte (`rowR`). -/
theorem scombHLay {d : CombData} (hc : CfgOk c) (hw : 6 ≤ d.w ∧ d.w ≤ 8) {J w' : Nat} (hJ : 1 ≤ J ∧ J < 256)
    (hk4 : 2 * d.w * J % 4 = 0) (hN : Cfg.sN d.w J w' ≤ 64 * c.n) (hN4 : Cfg.sN d.w J w' % 4 = 0) (hev : c.rowR = true ∨ c.n % 2 = 0) :
    HLay (c.scombCfg d J w') size 2 J := by
  refine ⟨scombLay hc hw hJ hk4 hN hN4, rfl, by show 2 * d.w * J = d.w * 2 * J; rw [Nat.mul_comm 2 d.w],
    by show 2 ≤ d.w; omega_using [hw.1], by decide, by decide, hJ.1, hJ.2, ?_⟩
  rcases hev with hR | hev
  · exact Or.inl hR
  refine Or.inr ?_
  show 16 * c.n * 2 ^ (d.w - 1) * 4194304 % 4294967296 = 0
  obtain ⟨u, hu⟩ : ∃ u, c.n = 2 * u := ⟨c.n / 2, by omega_using [hev]⟩
  obtain ⟨v, hv⟩ : ∃ v, d.w - 1 = 5 + v := ⟨d.w - 6, by omega_using [hw.1]⟩
  rw [hu, hv, Nat.pow_add, show 16 * (2 * u) * (2 ^ 5 * 2 ^ v) * 4194304 = (u * 2 ^ v) * 4294967296 by
    rw [show (4294967296 : Nat) = 16 * 2 * 2 ^ 5 * 4194304 by decide]; ac_rfl]
  exact Nat.mul_mod_left _ _

/-- Its top comb's configuration in round `i`, for `ELay`: its `2 w'` bits
from bit `12 J + i`, its row's address at `sPtr`. -/
theorem stopELay {d : CombData} (hc : CfgOk c) (hw : 6 ≤ d.w ∧ d.w ≤ 8) {J w' : Nat} (hJ : 1 ≤ J ∧ J < 256)
    (hk4 : 2 * d.w * J % 4 = 0) (hN : Cfg.sN d.w J w' ≤ 64 * c.n) (hN4 : Cfg.sN d.w J w' % 4 = 0) (hw' : 2 ≤ w' ∧ w' ≤ 8) {i : Nat} (hi : i < 2) :
    ELay ((c.scombCfg d J w').topK J w' i c.sPtr) size := by
  have hn := hc.n0
  have h7 := hc.n10
  have hL := scombLay (d := d) hc hw hJ hk4 hN hN4
  have hbits : ((c.scombCfg d J w').topK J w' i c.sPtr).bits = bitsAt c.n 3 + 2 * d.w * J + i := by
    show c.sBits (Cfg.sN d.w J w') + 2 * d.w * J + i = _
    rw [sBits_eq c hN4]
  have hz : ((c.scombCfg d J w').topK J w' i c.sPtr).zw ≤ 4 * J := by
    show (w' * (2 * J) - 2 * w' + 3) / 4 ≤ 4 * J
    have : w' * (2 * J) ≤ 16 * J := by
      rw [show 16 * J = 8 * (2 * J) by omega_using []]; exact Nat.mul_le_mul_right _ hw'.2
    omega_using [this]
  have e3 := bitsAt_eq c 3
  have hNJ : 2 * d.w * J + 2 * w' ≤ Cfg.sN d.w J w' := by unfold Cfg.sN; rw [Nat.mul_assoc]; omega_using []
  have eMn : ((c.scombCfg d J w').topK J w' i c.sPtr).M.n = c.n := rfl
  have ewk : ((c.scombCfg d J w').topK J w' i c.sPtr).wk = c.wk := rfl
  refine ⟨hL.comb, hL.sz, hL.wsl, hL.wmo, hL.wtmp, .inr ?_, ?_,
    ⟨by show 1 ≤ w'; omega_using [hw'.1], by show w' < 9; omega_using [hw'.2]⟩,
    ?_, fun w hw => ?_, hL.n, hL.exy, ?_⟩
  · rw [hbits, ewk, eMn]; have := wk_below_bits c 3; omega_using [this]
  · show bitsAt c.n 3 + 64 * c.n + 64 + 4 ≤ 8192; rw [e3]; omega_using [h7]
  · have h12 : 12 * J ≤ 2 * d.w * J := by
      have := Nat.mul_le_mul_right J (show 12 ≤ 2 * d.w by omega_using [hw.1]); omega_using [this]
    rw [hbits]; change _ + 2 * w' + _ ≤ 8192; rw [e3]; omega_using [h7, hz, hN, hNJ, hw'.2, hi, h12]
  · have hl : ∀ i ∈ [RX, RY, RZ, TX, TY, TZ, PT, T0, T1, T2, T3, T4, T5, DX, DY, DZ, TMP], i < 45 := by decide
    change w ∈ combW (c.scombCfg d J w').toComb at hw
    rw [scombW_eq] at hw
    obtain ⟨i', hi', rfl⟩ := List.mem_map.mp hw
    exact .inr (by rw [hbits]; have := sl_below_bits c (hl i' hi') 3 0; omega_using [this])
  · show 16 * c.n * 2 ^ (w' - 1) < 2 ^ 31
    have : 2 ^ (w' - 1) ≤ 2 ^ 7 := Nat.pow_le_pow_right (by decide) (by omega_using [hw'.2])
    have : 16 * c.n * 2 ^ (w' - 1) ≤ 16 * 9 * 2 ^ 7 := Nat.mul_le_mul (by omega_using [h7]) this
    omega_using [this]

/-! ## What it reads -/

/-- What the comb reads, after `Cfg.sPrep`: the comb's facts for `k`, with
the bits of `B` where its full combs read them (`TCombFixed` takes their
`12 J`). -/
theorem sFixed (hc : CfgOk c) {d : CombData} {J w' : Nat} {base : Addr}
    {s₁ s₂ : State} {k B : Nat} {T : Addr} {ws : List (BitVec 64)} (hs : Scr s₁ base size c.dep)
    (hF : TCombFixed (c.combCfg d) c.C base size s₁ k T ws) (U : Unch base (hPrepW c) s₁.mem s₂.mem)
    (K : Keeps [.eax, .ebx, .ecx, .edx, .esi] s₁ s₂)
    (hB : ∀ t < Cfg.sN d.w J w' + 1, s₂.mem (off base (c.sBits (Cfg.sN d.w J w') + t)) = if B.testBit t then 1 else 0) :
    TCombFixed (c.scombCfg d J w') c.C base size s₂ (B % 2 ^ (2 * d.w * J)) T ws := by
  have h7 := hc.n10
  have hn := hs.nowrap
  have hsz : size = 8192 := rfl
  have e : ∀ i, i < 45 → wordsVal s₂.mem base (c.sl i) c.n = wordsVal s₁.mem base (c.sl i) c.n :=
    fun i hi => U.wordsVal (apart_hPrepW hc hi) (by have := sl_le c h7 (i := i) (by omega_using [hi]); omega_using [hn, this])
  have hW : ∀ w ∈ hPrepW c, w.1 + w.2 ≤ size := by
    have := wk_own c
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;> (rw [hsz]; dsimp only)
    · omega_arith
    · rw [bitsAt_eq]; omega_using [h7]
  have hNJ : 2 * d.w * J ≤ Cfg.sN d.w J w' := by unfold Cfg.sN; rw [Nat.mul_assoc]; omega_using []
  refine ⟨?_, fun y hy => ?_, ?_, fun t ht => ?_, Nat.mod_lt _ (Nat.two_pow_pos _), ?_,
    hF.tbl.of_unch (by rw [K.2.1, K.2.2]) U hW hF.out, hF.out,
    by rw [K.2.2, K.1 _ (by decide)]; exact hF.apart, by rw [K.1 _ (by decide)]; exact hF.sp_lo⟩
  · show toM c.C.p (2 ^ (64 * c.n)) (wordsVal s₂.mem base (c.sl AP) c.n) = _
    rw [e AP (by decide)]; exact hF.a
  · simp only [combRo, TCombCfg.toComb, Cfg.scombCfg, Cfg.combCfg, Cfg.rcbSlots, List.mem_cons,
      List.not_mem_nil, or_false] at hy
    have h' := hF.ro_lt
    simp only [combRo, TCombCfg.toComb, Cfg.combCfg, Cfg.rcbSlots, List.mem_cons,
      List.not_mem_nil, or_false] at h'
    rcases hy with rfl | rfl | rfl
    · rw [show (c.scombCfg d J w').M.n = c.n from rfl, e AP (by decide)]; exact h' _ (.inl rfl)
    · rw [show (c.scombCfg d J w').M.n = c.n from rfl, e EM (by decide)]; exact h' _ (.inr (.inl rfl))
    · rw [show (c.scombCfg d J w').M.n = c.n from rfl, e ZERO (by decide)]; exact h' _ (.inr (.inr rfl))
  · show wordsVal s₂.mem base (c.sl ZERO) c.n = 0
    rw [e ZERO (by decide)]; exact hF.zero
  · change t < 2 * d.w * J at ht
    change s₂.mem (off base (c.sBits (Cfg.sN d.w J w') + t)) = _
    rw [hB t (by omega_using [ht, hNJ]), Nat.testBit_mod_two_pow, decide_eq_true ht, Bool.true_and]
  · change (s₂.mem.readW (off base Cfg.combPtr) 32).setWidth 64 = T
    rw [unch_read32 U (by decide) (fun w hw => .inl (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · change 64 ≤ c.wk; rw [wk_eq]; omega_using [h7]
      · change 64 ≤ bitsAt c.n 3; rw [bitsAt_eq]; omega_using []))]
    exact hF.tsym

/-! ## The comb -/

/-- The comb's bits are apart from what it writes. -/
theorem sBw (hc : CfgOk c) {d : CombData} {J w' : Nat} (hN : Cfg.sN d.w J w' ≤ 64 * c.n)
    (hN4 : Cfg.sN d.w J w' % 4 = 0) : ∀ w ∈ combWx (c.scombCfg d J w'),
      (c.scombCfg d J w').bits + (2 * ((c.scombCfg d J w').w * J + w') + 1) ≤ w.1 ∨
        w.1 + w.2 ≤ (c.scombCfg d J w').bits := by
  have h7 := hc.n10
  have hbits : (c.scombCfg d J w').bits = bitsAt c.n 3 := sBits_eq c hN4
  have e3 := bitsAt_eq c 3
  have eMn : (c.scombCfg d J w').M.n = c.n := rfl
  have ewk : (c.scombCfg d J w').wk = c.wk := rfl
  have hl17 : ∀ i ∈ [RX, RY, RZ, TX, TY, TZ, PT, T0, T1, T2, T3, T4, T5, DX, DY, DZ, TMP], i < 45 := by decide
  intro w hw
  rw [hbits]
  rcases List.mem_append.mp hw with hw | hw
  · rw [scombW_eq] at hw
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw
    exact .inr (by have := sl_below_bits c (i := i) (hl17 i hi) 3 0; omega_using [this])
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact .inr (by have := wk_below_bits c 3; omega_using [this, ewk, eMn])
    · exact .inl (by dsimp only [Mont.outW]; rw [e3]; have hN' : 2 * (d.w * J + w') ≤ 64 * c.n := hN
                     show bitsAt c.n 3 + (2 * (d.w * J + w') + 1) ≤ _; rw [e3]; omega_using [hN', h7])

/-- The comb's bits end below the top comb's row's address. -/
theorem sBs {d : CombData} {J w' : Nat} (hN : Cfg.sN d.w J w' ≤ 64 * c.n) (hN4 : Cfg.sN d.w J w' % 4 = 0) :
    (c.scombCfg d J w').bits + (2 * ((c.scombCfg d J w').w * J + w') + 1) ≤ c.sPtr := by
  have eN : 2 * ((c.scombCfg d J w').w * J + w') = Cfg.sN d.w J w' := rfl
  have hb : (c.scombCfg d J w').bits = bitsAt c.n 3 := sBits_eq c hN4
  rw [hb]; show _ ≤ bitsAt c.n 3 + 64 * c.n + 64; omega_using [hN, eN]

/-- The top comb's row's address is apart from what the comb writes. -/
theorem spW (hc : CfgOk c) {d : CombData} {J w' : Nat} :
    ∀ w ∈ combWx (c.scombCfg d J w'), c.sPtr + 4 ≤ w.1 ∨ w.1 + w.2 ≤ c.sPtr := by
  have h7 := hc.n10
  have e3 := bitsAt_eq c 3
  have eMn : (c.scombCfg d J w').M.n = c.n := rfl
  have ewk : (c.scombCfg d J w').wk = c.wk := rfl
  have hl17 : ∀ i ∈ [RX, RY, RZ, TX, TY, TZ, PT, T0, T1, T2, T3, T4, T5, DX, DY, DZ, TMP], i < 45 := by decide
  intro w hw
  rcases List.mem_append.mp hw with hw | hw
  · rw [scombW_eq] at hw
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw
    exact .inr (by
      have := sl_below_bits c (i := i) (hl17 i hi) 3 0
      show _ ≤ bitsAt c.n 3 + 64 * c.n + 64; omega_using [this])
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact .inr (by
        have := wk_below_bits c 3; show _ ≤ bitsAt c.n 3 + 64 * c.n + 64; omega_using [this, ewk, eMn])
    · exact .inl (by dsimp only [Mont.outW]; show bitsAt c.n 3 + 64 * c.n + 64 + 4 ≤ _; rw [e3]; omega_using [h7])

/-- And from the slots the comb only reads and the modulus. -/
theorem spr (hc : CfgOk c) {d : CombData} {J w' : Nat} :
    ∀ x ∈ (c.scombCfg d J w').M.mo :: combRo (c.scombCfg d J w').toComb,
      c.sPtr + 4 ≤ x ∨ x + 8 * (c.scombCfg d J w').M.n ≤ c.sPtr := by
  have eMo : c.MP'.mo = c.sl MP := rfl
  have h7 := hc.n10
  intro x hx
  refine .inr ?_
  show x + 8 * c.n ≤ bitsAt c.n 3 + 64 * c.n + 64
  simp only [List.mem_cons, combRo, TCombCfg.toComb, Cfg.scombCfg, Cfg.combCfg, Cfg.rcbSlots,
    List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · have := sl_below_bits c (i := MP) (by decide) 3 0; omega_using [this, eMo]
  · have := sl_below_bits c (i := AP) (by decide) 3 0; omega_using [this]
  · have := sl_below_bits c (i := EM) (by decide) 3 0; omega_using [this]
  · have := sl_below_bits c (i := ZERO) (by decide) 3 0; omega_using [this]

theorem spp {d : CombData} {J w' : Nat} : (c.scombCfg d J w').ptr + 4 ≤ c.sPtr := by
  show 60 + 4 ≤ bitsAt c.n 3 + 64 * c.n + 64; rw [bitsAt_eq]; omega_using []

theorem sq (hc : CfgOk c) : c.sPtr + 4 ≤ size := by
  have h7 := hc.n10
  show bitsAt c.n 3 + 64 * c.n + 64 + 4 ≤ 8192; rw [bitsAt_eq]; omega_using [h7]

/-- The woven comb's slot of the row's address, past the top comb's. -/
theorem stslot (hc : CfgOk c) {d : CombData} {J w' : Nat} (hN : Cfg.sN d.w J w' ≤ 64 * c.n)
    (hN4 : Cfg.sN d.w J w' % 4 = 0) :
    TCombSW.TSlot (c.scombCfg d J w') size (c.sPtr + 4) (Cfg.sN d.w J w' + 1) := by
  have h7 := hc.n10
  have e3 := bitsAt_eq c 3
  have eMn : (c.scombCfg d J w').M.n = c.n := rfl
  have ewk : (c.scombCfg d J w').wk = c.wk := rfl
  have hl17 : ∀ i ∈ [RX, RY, RZ, TX, TY, TZ, PT, T0, T1, T2, T3, T4, T5, DX, DY, DZ, TMP], i < 45 := by decide
  refine ⟨?_, fun w hw => ?_, fun x hx => ?_, .inl ?_, .inl ?_⟩
  · show bitsAt c.n 3 + 64 * c.n + 64 + 4 + 4 ≤ 8192; rw [e3]; omega_using [h7]
  · rcases List.mem_append.mp hw with hw | hw
    · rw [scombW_eq] at hw
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw
      exact .inr (by
        have := sl_below_bits c (i := i) (hl17 i hi) 3 0
        show _ ≤ bitsAt c.n 3 + 64 * c.n + 64 + 4; omega_using [this])
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · exact .inr (by
          have := wk_below_bits c 3; show _ ≤ bitsAt c.n 3 + 64 * c.n + 64 + 4; omega_using [this, ewk, eMn])
      · exact .inl (by dsimp only [Mont.outW]; show bitsAt c.n 3 + 64 * c.n + 64 + 4 + 4 ≤ _; rw [e3]; omega_using [h7])
  · have eMo : c.MP'.mo = c.sl MP := rfl
    refine .inr ?_
    show x + 8 * c.n ≤ bitsAt c.n 3 + 64 * c.n + 64 + 4
    simp only [List.mem_cons, combRo, TCombCfg.toComb, Cfg.scombCfg, Cfg.combCfg, Cfg.rcbSlots,
      List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have := sl_below_bits c (i := MP) (by decide) 3 0; omega_using [this, eMo]
    · have := sl_below_bits c (i := AP) (by decide) 3 0; omega_using [this]
    · have := sl_below_bits c (i := EM) (by decide) 3 0; omega_using [this]
    · have := sl_below_bits c (i := ZERO) (by decide) 3 0; omega_using [this]
  · have := spp (c := c) (d := d) (J := J) (w' := w'); omega_using [this]
  · have := sBs (c := c) (d := d) (J := J) (w' := w') hN hN4
    have eN : 2 * ((c.scombCfg d J w').w * J + w') = Cfg.sN d.w J w' := rfl
    rw [eN] at this; omega_using [this]

/-- For a top comb as wide as the others, every row is the table `HambOk` wants. -/
theorem hambOk_of_gRowsW {C : Curve} {P : Point C} {w J : Nat} {tbl : List (List (Nat × Nat))}
    (hR : GRows C P (sSpec w J w) tbl) : HambOk C P (J + 1) w 2 tbl := by
  have hl : tbl.length = J + 1 := by rw [hR.len, sSpec_length]
  have sp : ∀ c < J + 1, (sSpec w J w).getD c (0, 0) = (c * w, w) := fun c hc => by
    by_cases h : c < J
    · exact sSpec_lo h
    · rw [show c = J by omega_using [h, hc]]; exact sSpec_top w J w
  refine ⟨hl, fun c hc => ?_, fun c hc m hm => ?_, fun c hc m hm => ?_, hR.onP, hR.dbl, hR.ord⟩
  · have := hR.lenR c (by rw [sSpec_length]; exact hc)
    rwa [sp c hc] at this
  · exact hR.lt c (by rw [sSpec_length]; exact hc) m (by rw [sp c hc]; exact hm)
  · have := hR.entry c (by rw [sSpec_length]; exact hc) m (by rw [sp c hc]; exact hm)
    rw [sp c hc] at this
    rw [← this, hVal, hValQ, Nat.mul_assoc]

/-- What the comb of `J + 1` combs of `w` teeth needs of its table's values. -/
theorem sValsW (hc : CfgOk c) {d : CombData} {J : Nat} {P : Point c.C} (hR : GRows c.C P (sSpec d.w J d.w) d.tbl) :
    HVals (c.scombCfg d (J + 1) 0) c.C P 2 (J + 1) d.tbl :=
  { hamb := hambOk_of_gRowsW (w := d.w) hR
    unit := unitMod_pow_two hc.p_odd _
    one_lt := mont_lt hc 1
    one := by
      show toM c.C.p (2 ^ (64 * c.n)) (c.mont 1) = 1
      rw [toM_cmont hc]; rfl
    fn := hc.fp }

/-- What the comb needs of its table's values. -/
theorem sVals (hc : CfgOk c) {d : CombData} {J w' : Nat} {P : Point c.C} (hR : GRows c.C P (sSpec d.w J w') d.tbl) :
    HVals (c.scombCfg d J w') c.C P 2 J (d.tbl.take J) :=
  { hamb := hambOk_of_gRowsS (w := d.w) hR
    unit := unitMod_pow_two hc.p_odd _
    one_lt := mont_lt hc 1
    one := by
      show toM c.C.p (2 ^ (64 * c.n)) (c.mont 1) = 1
      rw [toM_cmont hc]; rfl
    fn := hc.fp }

/-- The words of a table, row by row: `2 n` words an entry. -/
theorem tcombWords_length_sum (n R p : Nat) : ∀ tbl : List (List (Nat × Nat)),
    (tcombWords n R p tbl).length = (tbl.map fun t => t.length * (2 * n)).sum
  | [] => rfl
  | t :: tbl => by
    have ih := tcombWords_length_sum n R p tbl
    unfold tcombWords at ih ⊢
    rw [List.flatMap_cons, List.length_append, ih, List.map_cons, List.sum_cons,
      length_flatMap_uniform _ (2 * n) _ fun xy _ => tcombWords_entry_len n R p xy]

theorem sWords {d : CombData} {J w' : Nat} {P : Point c.C} (hR : GRows c.C P (sSpec d.w J w') d.tbl) :
    c.combWords d = tcombWords (c.scombCfg d J w').M.n (2 ^ (64 * (c.scombCfg d J w').M.n)) c.C.p
      (d.tbl.take J) ++ tcombWords (c.scombCfg d J w').M.n (2 ^ (64 * (c.scombCfg d J w').M.n)) c.C.p
      [d.tbl.getD J []] := TCombS.tcombWords_split (by rw [hR.len, sSpec_length])

/-- The comb of `TCombCfg.combS` (`Cfg.scomb`), from the bits of `B` past
`Cfg.sPrep`: `R = [k]G` for any `k` congruent to a `k' < n` with
`B = k' + c₀`, but the scalars of `Cfg.fix`. -/
theorem scomb_ok (hc : CfgOk c) (hC : Law c.C) {d : CombData} {J w' : Nat} (hSF : SFacts c d J w')
    (hN4 : Cfg.sN d.w J w' % 4 = 0) (hev : c.rowR = true ∨ c.n % 2 = 0) {base : Addr} {s : State} (hs : Scr s base size c.dep)
    (hM : ModOkW c.MP' size c.C.p s.mem base) {B : Nat} {T : Addr}
    (hF : TCombFixed (c.scombCfg d J w') c.C base size s (B % 2 ^ (2 * d.w * J)) T (c.combWords d))
    (hB : ∀ t < Cfg.sN d.w J w' + 1, s.mem (off base (c.sBits (Cfg.sN d.w J w') + t)) = if B.testBit t then 1 else 0)
    (hsp : SpOk (c.scomb d J w') (20 + c.dep)) :
    WP isa (c.scomb d J w') s fun s' => KeepRegs (powClob) s s' ∧
      Unch base (combWx (c.scombCfg d J w') ++ [(c.sPtr, 8)]) s.mem s'.mem ∧
      ModOkW c.MP' size c.C.p s'.mem base ∧
      (∀ x ∈ [c.sl RX, c.sl RY, c.sl RZ], wordsVal s'.mem base x c.n < c.C.p) ∧
      ∀ k k', k' < c.C.n → k' % c.C.n = k % c.C.n → B = k' + c.hC0 (Cfg.sN d.w J w') →
        (∀ e x y, c.fix = some (e, x, y) → k' ≠ e ∧ k' ≠ c.C.n - e) →
        Rep c.C (tmv c.C c.n base s' (c.sl RX)) (tmv c.C c.n base s' (c.sl RY))
          (tmv c.C c.n base s' (c.sl RZ)) (mul k (G c.C)) := by
  have h7 := hc.n10
  have hn0 := hc.n0
  obtain ⟨P, hR⟩ := hSF.rows
  have hJ := hSF.jb
  have hw := hSF.ww
  have hN : Cfg.sN d.w J w' ≤ 64 * c.n := hSF.bits
  have hH := scombHLay (d := d) hc hw hJ hSF.k4 hN hN4 hev
  have hL := hH.lay
  have hV := sVals (d := d) (J := J) (w' := w') hc hR
  have hws := sWords (J := J) (w' := w') hR
  have hbits : (c.scombCfg d J w').bits = bitsAt c.n 3 := sBits_eq c hN4
  have hlast := hSF.last
  -- Either comb, its frame within the top comb's word and the row's.
  obtain main : WP isa (c.scomb d J w') s fun s' => KeepRegs (powClob) s s' ∧
      Unch base (combWx (c.scombCfg d J w') ++ [(c.sPtr, 8)]) s.mem s'.mem ∧
      ModOkW c.MP' size c.C.p s'.mem base ∧
      (∀ x ∈ [c.sl RX, c.sl RY, c.sl RZ], wordsVal s'.mem base x c.n < c.C.p) ∧
      (¬ (c.C.n : Int) ∣ (2 * gPart B (sTs (c.scombCfg d J w').w J w') 1 0 +
          gPart B (sTs (c.scombCfg d J w').w J w') 0 1 - gDig B 0 (c.scombCfg d J w').w 0) →
        Rep c.C (tmv c.C c.n base s' (c.sl RX)) (tmv c.C c.n base s' (c.sl RY)) (tmv c.C c.n base s' (c.sl RZ))
          (zmul (2 * gPart B (sTs (c.scombCfg d J w').w J w') 1 0 + gPart B (sTs (c.scombCfg d J w').w J w') 0 0)
            (P))) := by
    have cov : ∀ {m m' : Mem} {W : List (Nat × Nat)}, (∀ w ∈ W, c.sPtr ≤ w.1 ∧ w.1 + w.2 ≤ c.sPtr + 8) →
        Unch base (combWx (c.scombCfg d J w') ++ W) m m' →
        Unch base (combWx (c.scombCfg d J w') ++ [(c.sPtr, 8)]) m m' := fun hW U =>
      U.cover fun w hw => by
        rcases List.mem_append.mp hw with h | h
        · exact ⟨w, List.mem_append_left _ h, Nat.le_refl _, Nat.le_refl _⟩
        · exact ⟨(c.sPtr, 8), List.mem_append_right _ (List.mem_singleton_self _), (hW w h).1, (hW w h).2⟩
    unfold Cfg.scomb at hsp ⊢
    cases hwv : c.woven
    · simp only [hwv, Bool.false_eq_true, ↓reduceIte] at hsp ⊢
      cases hlp : c.looped
      case true =>
        simp only [hlp, ↓reduceIte] at hsp ⊢
        exact WP.mono (TCombSW.combSL_ok (B := B) (ws := c.combWords d) (ptrT := c.sPtr) hH
          (stopELay hc hw hJ hSF.k4 hN hN4 hSF.wq (by decide)) hC hR hV hSF.wq.1 hc.p_lt hSF.safe hs hM hws hF
          (fun t ht => by rw [hbits, ← sBits_eq c hN4]; exact hB t ht)
          (sBw hc hN hN4) (sBs hN hN4) (spW hc) (spr hc) spp (sq hc) (stslot hc hN hN4)
          (by show 2 * d.w * J ≤ Cfg.sN d.w J w' + 1; unfold Cfg.sN; rw [Nat.mul_assoc]; omega_using [])
          (Nat.le_refl _) (.inl (Nat.le_refl _)) hsp)
          fun s' ⟨K', U', M', L', R'⟩ => ⟨K', cov (fun w hw => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
            rcases hw with rfl | rfl <;> exact ⟨by dsimp only; omega_using [], by dsimp only; omega_using []⟩) U',
            M', L', R'⟩
      simp only [hlp, Bool.false_eq_true, ↓reduceIte] at hsp ⊢
      cases hfd : c.folded
      case true =>
        simp only [hfd, ↓reduceIte] at hsp ⊢
        obtain ⟨rfl, hJ8⟩ := hSF.folded hfd
        have eN : Cfg.sN d.w (J + 1) 0 = Cfg.sN d.w J d.w := by unfold Cfg.sN; rw [Nat.mul_succ, Nat.add_zero]
        have hH' := scombHLay (d := d) (J := J + 1) (w' := 0) hc hw ⟨by omega_using [], hJ8⟩
          (by rw [show 2 * d.w * (J + 1) = Cfg.sN d.w J d.w by unfold Cfg.sN; rw [Nat.mul_assoc, Nat.mul_succ]]
              exact hN4)
          (by rw [eN]; exact hN) (by rw [eN]; exact hN4) hev
        have hF' : TCombFixed (c.scombCfg d (J + 1) 0) c.C base size s
            (B % 2 ^ (c.scombCfg d (J + 1) 0).kbytes) T (c.combWords d) :=
          ⟨hF.a, hF.ro_lt, hF.zero, fun t ht => by
              change t < 2 * d.w * (J + 1) at ht
              change s.mem (off base (c.sBits (Cfg.sN d.w (J + 1) 0) + t)) = _
              have ht' : t < Cfg.sN d.w J d.w + 1 := by
                unfold Cfg.sN; rw [Nat.mul_assoc, Nat.mul_succ] at ht; omega_using [ht]
              rw [eN, hB t ht',
                Nat.testBit_mod_two_pow, decide_eq_true (show t < (c.scombCfg d (J + 1) 0).kbytes from ht),
                Bool.true_and],
            Nat.mod_lt _ (Nat.two_pow_pos _), hF.tsym, hF.tbl, hF.out, hF.apart, hF.sp_lo⟩
        exact WP.mono (TCombS.combSF_ok hH' hC (sValsW hc hR) hc.p_lt hSF.safe hs hM hF' hsp)
          fun s' ⟨K', U', M', L', R'⟩ => ⟨K', cov (W := []) (fun w hw => nomatch hw) (by
            rw [List.append_nil, show combWx (c.scombCfg d J d.w) = combWx (c.scombCfg d (J + 1) 0) from rfl]
            exact U'), M', L', R'⟩
      simp only [hfd, Bool.false_eq_true, ↓reduceIte] at hsp ⊢
      exact WP.mono (TCombS.combS_ok (B := B) (ws := c.combWords d) (ptrT := c.sPtr) hH
        (fun i hi => stopELay hc hw hJ hSF.k4 hN hN4 hSF.wq hi) hC hR hV hSF.wq.1 hc.p_lt hSF.safe hs hM hws hF
        (fun t ht => by rw [hbits, ← sBits_eq c hN4]; exact hB t ht)
        (sBw hc hN hN4) (sBs hN hN4) (spW hc) (spr hc) spp (sq hc) hsp)
        fun s' ⟨K', U', M', L', R'⟩ => ⟨K', cov (fun w hw => by
          rw [List.mem_singleton.mp hw]; exact ⟨Nat.le_refl _, by dsimp only; omega_using []⟩) U', M', L', R'⟩
    · simp only [hwv, ↓reduceIte] at hsp ⊢
      obtain ⟨hn6, hJ2, hops⟩ := hSF.woven hwv
      exact WP.mono (TCombSW.combSW_ok (B := B) (ws := c.combWords d) (ptrT := c.sPtr) hH
        (stopELay hc hw hJ hSF.k4 hN hN4 hSF.wq (by decide)) hC hR hV hSF.wq.1 hc.p_lt hSF.safe hs hM hws hF
        (fun t ht => by rw [hbits, ← sBits_eq c hN4]; exact hB t ht)
        (sBw hc hN hN4) (sBs hN hN4) (spW hc) (spr hc) spp (sq hc) (stslot hc hN hN4)
        (by show 2 * d.w * J ≤ Cfg.sN d.w J w' + 1; unfold Cfg.sN; rw [Nat.mul_assoc]; omega_using [])
        (Nat.le_refl _) (.inl (Nat.le_refl _)) hn6 hops hJ2 hsp)
        fun s' ⟨K', U', M', L', R'⟩ => ⟨K', cov (fun w hw => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl | rfl <;> exact ⟨by dsimp only; omega_using [], by dsimp only; omega_using []⟩) U',
          M', L', R'⟩
  refine WP.mono main fun s' ⟨K', U', M', L', R'⟩ => ⟨K', U', M', L', fun k k' hk' hkk eB hx => ?_⟩
  have hN1 : 1 ≤ Cfg.sN d.w J w' := by
    unfold Cfg.sN; have : 1 ≤ d.w * J := Nat.mul_pos (by omega_using [hw.1]) hJ.1; omega_using [this]
  have hnN : c.C.n ≤ 2 ^ Cfg.sN d.w J w' := hSF.nN
  have hB' : k' + c.hC0 (Cfg.sN d.w J w') < 2 ^ Cfg.sN d.w J w' := by
    unfold Cfg.hC0
    generalize 2 ^ Cfg.sN d.w J w' = X at hnN ⊢
    omega_using [hk', hnN]
  obtain R := R' (by rw [eB]; exact hlast k' hk' hx)
  rw [gTotal _ (.inl rfl), sTs_sum, show (c.scombCfg d J w').w * J + w' + ((c.scombCfg d J w').w * J + w') =
    Cfg.sN d.w J w' from by show d.w * J + w' + (d.w * J + w') = 2 * (d.w * J + w'); omega_using [], eB] at R
  unfold Cfg.hC0 at hB' R
  rw [hamb_final_mod hC hR.onP hR.dbl hR.ord hB' hnN hN1 hc.n_odd hkk] at R
  exact R

/-! ## The scalars the last addition cannot give -/

/-- `f 0 ||| … ||| f (k - 1)`, from the first. -/
def orFrom (f : Nat → BitVec 32) : Nat → BitVec 32
  | 0 => 0
  | k + 1 => f 0 ||| orFrom (fun j => f (j + 1)) k

theorem orFrom_eq_zero : ∀ (k : Nat) (f : Nat → BitVec 32), orFrom f k = 0 ↔ ∀ j < k, f j = 0
  | 0, f => by simp [orFrom]
  | k + 1, f => by
    rw [orFrom]
    have ih := orFrom_eq_zero k (fun j => f (j + 1))
    constructor
    · intro h'
      obtain ⟨h0, h⟩ := BitVec.or_eq_zero_iff.mp h'
      have h := ih.mp h
      intro j hj
      rcases j with _ | j
      · exact h0
      · exact h j (by omega_using [hj])
    · intro h
      exact BitVec.or_eq_zero_iff.mpr ⟨h 0 (by omega_using []), ih.mpr fun j hj => h (j + 1) (by omega_using [hj])⟩

theorem bitWord_eq (v i : Nat) : Cfg.bitWord v i = (v >>> (4 * i)) % 2 + (v >>> (4 * i + 1)) % 2 * 256 +
    (v >>> (4 * i + 2)) % 2 * 65536 + (v >>> (4 * i + 3)) % 2 * 16777216 := rfl

theorem shr_mod_two (v t : Nat) : (v >>> t) % 2 = if v.testBit t then 1 else 0 := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow]
  rcases Nat.mod_two_eq_zero_or_one (v / 2 ^ t) with h | h <;> simp only [h] <;> rfl

theorem bitWord_lt (v i : Nat) : Cfg.bitWord v i < 2 ^ 32 := by
  rw [bitWord_eq]
  have h0 := Nat.mod_lt (v >>> (4 * i)) (show 0 < 2 by decide)
  have h1 := Nat.mod_lt (v >>> (4 * i + 1)) (show 0 < 2 by decide)
  have h2 := Nat.mod_lt (v >>> (4 * i + 2)) (show 0 < 2 by decide)
  have h3 := Nat.mod_lt (v >>> (4 * i + 3)) (show 0 < 2 by decide)
  generalize (v >>> (4 * i)) % 2 = a0 at h0 ⊢
  generalize (v >>> (4 * i + 1)) % 2 = a1 at h1 ⊢
  generalize (v >>> (4 * i + 2)) % 2 = a2 at h2 ⊢
  generalize (v >>> (4 * i + 3)) % 2 = a3 at h3 ⊢
  omega_using [h0, h1, h2, h3]

theorem bit01 (b : Bool) : (if b then 1 else 0 : Nat) ≤ 1 := by cases b <;> decide

theorem bit_inj {b c : Bool} (h : (if b then 1 else 0 : Nat) = if c then 1 else 0) : b = c := by
  cases b <;> cases c <;> simp_all

/-- Two words of four bits, a byte each, are equal iff the bits are. -/
theorem bitWord_inj (B v i : Nat) : Cfg.bitWord B i = Cfg.bitWord v i ↔
    ∀ q < 4, B.testBit (4 * i + q) = v.testBit (4 * i + q) := by
  rw [bitWord_eq, bitWord_eq]
  simp only [shr_mod_two]
  constructor
  · intro h
    have a0 := bit01 (B.testBit (4 * i)); have a1 := bit01 (B.testBit (4 * i + 1))
    have a2 := bit01 (B.testBit (4 * i + 2)); have a3 := bit01 (B.testBit (4 * i + 3))
    have b0 := bit01 (v.testBit (4 * i)); have b1 := bit01 (v.testBit (4 * i + 1))
    have b2 := bit01 (v.testBit (4 * i + 2)); have b3 := bit01 (v.testBit (4 * i + 3))
    obtain e0 := bit_inj (b := B.testBit (4 * i)) (c := v.testBit (4 * i))
      (by omega_using [h, a0, a1, a2, a3, b0, b1, b2, b3])
    obtain e1 := bit_inj (b := B.testBit (4 * i + 1)) (c := v.testBit (4 * i + 1))
      (by omega_using [h, a0, a1, a2, a3, b0, b1, b2, b3])
    obtain e2 := bit_inj (b := B.testBit (4 * i + 2)) (c := v.testBit (4 * i + 2))
      (by omega_using [h, a0, a1, a2, a3, b0, b1, b2, b3])
    obtain e3 := bit_inj (b := B.testBit (4 * i + 3)) (c := v.testBit (4 * i + 3))
      (by omega_using [h, a0, a1, a2, a3, b0, b1, b2, b3])
    intro q hq
    have : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by omega_using [hq]
    rcases this with rfl | rfl | rfl | rfl
    · exact e0
    · exact e1
    · exact e2
    · exact e3
  · intro h
    have e0 := h 0 (by decide)
    simp only [Nat.add_zero] at e0
    rw [e0, h 1 (by decide), h 2 (by decide), h 3 (by decide)]

/-- A word of the working space whose bytes are bits of `B`. -/
theorem w32_bits {m : Mem} {base : Addr} {d B i : Nat}
    (h : ∀ q < 4, m (off base (d + q)) = if B.testBit (4 * i + q) then 1 else 0) :
    (m.readW (off base d) 32).toNat = Cfg.bitWord B i := by
  have hb : ∀ q < 4, ((m.readW (off base d) 32).toNat >>> (8 * q)) % 2 ^ 8 = if B.testBit (4 * i + q) then 1 else 0 :=
    fun q hq => by
      rw [← BitVec.extractLsb'_toNat, ← Mem.readW_byte m _ hq, Offset.add_add, h q hq]
      split <;> rfl
  have h0 := hb 0 (by decide)
  have h1 := hb 1 (by decide)
  have h2 := hb 2 (by decide)
  have h3 := hb 3 (by decide)
  rw [bitWord_eq]
  simp only [shr_mod_two]
  simp only [Nat.shiftRight_eq_div_pow, Nat.mul_zero, Nat.pow_zero, Nat.div_one, Nat.add_zero] at h0 h1 h2 h3
  have hl := (m.readW (off base d) 32).isLt
  generalize (m.readW (off base d) 32).toNat = x at h0 h1 h2 h3 hl
  have a0 := bit01 (B.testBit (4 * i)); have a1 := bit01 (B.testBit (4 * i + 1))
  have a2 := bit01 (B.testBit (4 * i + 2)); have a3 := bit01 (B.testBit (4 * i + 3))
  generalize (if B.testBit (4 * i) = true then 1 else 0 : Nat) = y0 at h0 a0 ⊢
  generalize (if B.testBit (4 * i + 1) = true then 1 else 0 : Nat) = y1 at h1 a1 ⊢
  generalize (if B.testBit (4 * i + 2) = true then 1 else 0 : Nat) = y2 at h2 a2 ⊢
  generalize (if B.testBit (4 * i + 3) = true then 1 else 0 : Nat) = y3 at h3 a3 ⊢
  omega_using [hl, h0, h1, h2, h3]


/-- `eax |=` the `xor`s of the `k` words at `o` with `v`'s from word `i`. -/
theorem eqSteps_ok {dd : Nat} (v : Nat) : ∀ (k o i : Nat) {s : State} {base : Addr}, Scr s base size dd → o + 4 * k ≤ size →
    WP isa (.block (Cfg.eqSteps v k o i)) s fun t =>
      t.gpr .eax = s.gpr .eax ||| orFrom (fun j => s.mem.readW (off base (o + 4 * j)) 32 ^^^
        BitVec.ofNat 32 (Cfg.bitWord v (i + j))) k ∧ Keeps [.eax, .edx] s t ∧ t.mem = s.mem
  | 0, _, _, _, _, _, _ => WP.block_nil ⟨by simp [orFrom], Keeps.refl _ _, rfl⟩
  | k + 1, o, i, s, base, hs, ho => by
    rw [Cfg.eqSteps, List.cons_append, List.cons_append, List.cons_append, List.nil_append]
    refine wp_movS (readSrc_sc hs (d := o) (by omega_using [ho])) fun s₁ u₁ _ => ?_
    refine wp_logicS (.inr rfl) rfl fun s₂ u₂ => ?_
    refine wp_orS rfl fun s₃ u₃ => ?_
    have k₃ : Keeps [.eax, .edx] s s₃ := ((u₁.keeps.mono (by decide)).widen u₂.keeps).widen u₃.keeps
    have hs₃ := hs.of_keeps k₃ (by decide)
    have m₃ : s₃.mem = s.mem := by rw [u₃.mem, u₂.mem, u₁.mem]
    refine WP.mono (eqSteps_ok v k (o + 4) (i + 1) hs₃ (by omega_using [ho])) fun t ⟨e, kt, mt⟩ =>
      ⟨?_, k₃.trans kt, mt.trans m₃⟩
    have a3 : s₃.gpr .eax = s.gpr .eax ||| (s.mem.readW (off base o) 32 ^^^ BitVec.ofNat 32 (Cfg.bitWord v i)) := by
      rw [u₃.gpr, u₂.other _ (by decide), u₁.other _ (by decide), u₂.gpr, u₁.gpr]
      simp only [reduceCtorEq, ite_false]
    rw [e, a3, m₃, orFrom, BitVec.or_assoc]
    simp only [Nat.mul_zero, Nat.add_zero, Nat.mul_succ, Nat.add_assoc, show ∀ j, i + 1 + j = i + (j + 1) from
      fun j => by omega_using [], show ∀ j, 4 + 4 * j = 4 * j + 4 from fun j => by omega_using []]

/-- `ecx` all ones iff the `N` bytes at `sBits N` are the bits of `v`, else zero. -/
theorem sEq_ok (c : Cfg) {s : State} {base : Addr} (hs : Scr s base size c.dep) {N v : Nat}
    (hN : c.sBits N + 4 * (N / 4) ≤ size) :
    WP isa (.block (c.sEq N v)) s fun t =>
      t.gpr .ecx = (if (∀ j < N / 4, s.mem.readW (off base (c.sBits N + 4 * j)) 32 =
        BitVec.ofNat 32 (Cfg.bitWord v j)) then BitVec.allOnes 32 else 0) ∧
      Keeps [.eax, .ecx, .edx] s t ∧ t.mem = s.mem := by
  unfold Cfg.sEq
  refine wp_movS rfl fun s₁ u₁ _ => ?_
  have hs₁ := hs.of_keeps u₁.keeps (by decide)
  rw [List.append_eq, WP.block_append_iff]
  refine WP.mono (eqSteps_ok v (N / 4) (c.sBits N) 0 hs₁ hN) fun s₂ ⟨e₂, k₂, m₂⟩ => ?_
  have m₁ : s₁.mem = s.mem := u₁.mem
  rw [m₁, u₁.gpr] at e₂
  have z0 : ∀ x : BitVec 32, (0 : BitVec 32) ||| x = x := fun x => by simp
  rw [z0] at e₂
  generalize hX : orFrom (fun j => s.mem.readW (off base (c.sBits N + 4 * j)) 32 ^^^
    BitVec.ofNat 32 (Cfg.bitWord v (0 + j))) (N / 4) = X at e₂
  have hX0 : X = 0 ↔ ∀ j < N / 4, s.mem.readW (off base (c.sBits N + 4 * j)) 32 = BitVec.ofNat 32 (Cfg.bitWord v j) := by
    rw [← hX, orFrom_eq_zero]
    simp only [Nat.zero_add]
    exact forall_congr' fun j => forall_congr' fun _ => BitVec.xor_eq_zero_iff
  refine wp_movS rfl fun s₃ u₃ _ => ?_
  refine wp_subS rfl fun s₄ u₄ c₄ => ?_
  refine wp_sbbS rfl c₄ fun s₅ u₅ _ => ?_
  refine wp_logicS (.inr rfl) rfl fun s₆ u₆ => ?_
  refine WP.block_nil ⟨?_, ?_, ?_⟩
  · have a₃ : s₃.gpr .eax = X := by rw [u₃.other _ (by decide), e₂]
    rw [u₆.gpr, u₅.gpr, u₄.gpr, u₃.gpr, a₃, BitVec.sub_self]
    simp only [reduceCtorEq, ite_false]
    by_cases h0 : X = 0
    · rw [ite_eq_left (hX0.mp h0), h0]; decide
    · rw [ite_eq_right (fun h => h0 (hX0.mpr h))]
      have : BitVec.toNat (0 : BitVec 32) < X.toNat := Nat.pos_of_ne_zero fun h => h0 (BitVec.eq_of_toNat_eq h)
      rw [decide_eq_true this]
      decide
  · exact (((((u₁.keeps.mono (by decide)).widen k₂).widen u₃.keeps).widen u₄.keeps).widen u₅.keeps).widen u₆.keeps
  · rw [u₆.mem, u₅.mem, u₄.mem, u₃.mem, m₂, m₁]


/-- The words of the table of `N` bits of `B` at `sBits N` are those of `v`'s
iff `B = v`. -/
theorem eqB_iff (c : Cfg) {m : Mem} {base : Addr} {N B v : Nat} (hN4 : N % 4 = 0)
    (hB : ∀ t < N, m (off base (c.sBits N + t)) = if B.testBit t then 1 else 0) (hBN : B < 2 ^ N) (hvN : v < 2 ^ N) :
    (∀ j < N / 4, m.readW (off base (c.sBits N + 4 * j)) 32 = BitVec.ofNat 32 (Cfg.bitWord v j)) ↔ B = v := by
  have hw : ∀ j < N / 4, (m.readW (off base (c.sBits N + 4 * j)) 32).toNat = Cfg.bitWord B j := fun j hj =>
    w32_bits fun q hq => by rw [Nat.add_assoc]; exact hB _ (by omega_using [hj, hq, hN4])
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro t
    by_cases ht : t < N
    · have hj : t / 4 < N / 4 := by omega_using [ht, hN4]
      have e := hw _ hj
      rw [h _ hj, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (bitWord_lt _ _)] at e
      have := (bitWord_inj B v (t / 4)).mp e.symm (t % 4) (Nat.mod_lt _ (by decide))
      rwa [Nat.div_add_mod] at this
    · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hBN (Nat.pow_le_pow_right (by decide) (by omega_using [ht]))),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hvN (Nat.pow_le_pow_right (by decide) (by omega_using [ht])))]
  · rintro rfl j hj
    apply BitVec.eq_of_toNat_eq
    rw [hw j hj, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (bitWord_lt _ _)]

/-- `R = D` by the mask `ecx` (`b`), coordinate by coordinate. -/
theorem selRD_ok (hc : CfgOk c) {s : State} {base : Addr} (hs : Scr s base size c.dep) (b : Bool)
    (hb : s.gpr .ecx = if b then BitVec.allOnes 32 else 0) :
    WP isa (.block (selPt c.n (c.pt RX RY RZ) (c.pt RX RY RZ) (c.pt DX DY DZ))) s fun t =>
      wordsVal t.mem base (c.sl RX) c.n = (if b then wordsVal s.mem base (c.sl DX) c.n else wordsVal s.mem base (c.sl RX) c.n) ∧
      wordsVal t.mem base (c.sl RY) c.n = (if b then wordsVal s.mem base (c.sl DY) c.n else wordsVal s.mem base (c.sl RY) c.n) ∧
      wordsVal t.mem base (c.sl RZ) c.n = (if b then wordsVal s.mem base (c.sl DZ) c.n else wordsVal s.mem base (c.sl RZ) c.n) ∧
      Keeps [.eax, .edx] s t ∧ Unch base (slW c [RX, RY, RZ]) s.mem t.mem := by
  have h7 := hc.n10
  have hn := hs.nowrap
  have hsz : size = 8192 := rfl
  obtain eX : c.sl RX = 64 + 8 * c.n * 14 := sl_eq c RX
  obtain eY : c.sl RY = 64 + 8 * c.n * 15 := sl_eq c RY
  obtain eZ : c.sl RZ = 64 + 8 * c.n * 16 := sl_eq c RZ
  obtain dX : c.sl DX = 64 + 8 * c.n * 17 := sl_eq c DX
  obtain dY : c.sl DY = 64 + 8 * c.n * 18 := sl_eq c DY
  obtain dZ : c.sl DZ = 64 + 8 * c.n * 19 := sl_eq c DZ
  simp only [wordsVal_eq_val32]
  rw [selPt, List.append_assoc, WP.block_append_iff]
  refine WP.mono (sel_ok b (2 * c.n) hs hb (o := c.sl RX) (a := c.sl RX) (b := c.sl DX) (by omega_arith) (by omega_arith)
    (by omega_arith) (.inl (Nat.le_refl _)) (.inl (by omega_arith))) fun s₁ ⟨v₁, k₁, O₁⟩ => ?_
  have hs₁ := hs.of_keeps k₁ (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (sel_ok b (2 * c.n) hs₁ (by rw [k₁.1 _ (by decide)]; exact hb) (o := c.sl RY) (a := c.sl RY)
    (b := c.sl DY) (by omega_arith) (by omega_arith) (by omega_arith) (.inl (Nat.le_refl _)) (.inl (by omega_arith)))
    fun s₂ ⟨v₂, k₂, O₂⟩ => ?_
  have hs₂ := hs₁.of_keeps k₂ (by decide)
  refine WP.mono (sel_ok b (2 * c.n) hs₂ (by rw [k₂.1 _ (by decide), k₁.1 _ (by decide)]; exact hb) (o := c.sl RZ)
    (a := c.sl RZ) (b := c.sl DZ) (by omega_arith) (by omega_arith) (by omega_arith) (.inl (Nat.le_refl _))
    (.inl (by omega_arith))) fun s₃ ⟨v₃, k₃, O₃⟩ => ⟨?_, ?_, ?_, k₁.trans (k₂.trans k₃), ?_⟩
  · rw [O₃.val32 (by omega_arith) (by omega_arith), O₂.val32 (by omega_arith) (by omega_arith), v₁]
  · rw [O₃.val32 (by omega_arith) (by omega_arith), v₂, O₁.val32 (by omega_arith) (by omega_arith),
      O₁.val32 (by omega_arith) (by omega_arith)]
  · rw [v₃, O₂.val32 (by omega_arith) (by omega_arith), O₂.val32 (by omega_arith) (by omega_arith),
      O₁.val32 (by omega_arith) (by omega_arith), O₁.val32 (by omega_arith) (by omega_arith)]
  · refine ((O₁.unch.trans O₂.unch).trans O₃.unch).cover fun w hw => ?_
    simp only [List.mem_append, List.mem_singleton] at hw
    rcases hw with (rfl | rfl) | rfl
    · exact ⟨(c.sl RX, 8 * c.n), by simp [slW], Nat.le_refl _, by dsimp only; omega_using []⟩
    · exact ⟨(c.sl RY, 8 * c.n), by simp [slW], Nat.le_refl _, by dsimp only; omega_using []⟩
    · exact ⟨(c.sl RZ, 8 * c.n), by simp [slW], Nat.le_refl _, by dsimp only; omega_using []⟩


/-- `ecx` as a mask, from `sEq_ok`, for the bits of `B`. -/
theorem eqMask_of (c : Cfg) {m : Mem} {base : Addr} {N B v : Nat} {r : BitVec 32} (hN4 : N % 4 = 0)
    (hB : ∀ t < N, m (off base (c.sBits N + t)) = if B.testBit t then 1 else 0) (hBN : B < 2 ^ N) (hvN : v < 2 ^ N)
    (h : r = if (∀ j < N / 4, m.readW (off base (c.sBits N + 4 * j)) 32 = BitVec.ofNat 32 (Cfg.bitWord v j))
      then BitVec.allOnes 32 else 0) :
    r = if decide (B = v) then BitVec.allOnes 32 else 0 := by
  rw [h]
  by_cases hb : B = v
  · rw [ite_eq_left ((eqB_iff c hN4 hB hBN hvN).mpr hb), decide_eq_true hb]; rfl
  · rw [ite_eq_right (fun h' => hb ((eqB_iff c hN4 hB hBN hvN).mp h')), decide_eq_false hb]; rfl

/-- `Cfg.sFix`: `R` unchanged for `B` but `e + c₀` and `n - e + c₀`, `(x : y : 1)`
for the first and `(x : -y : 1)` for the second, in Montgomery's form. -/
theorem sFix_ok (hc : CfgOk c) {s : State} {base : Addr} (hs : Scr s base size c.dep) {N e x y B : Nat}
    (hN4 : N % 4 = 0) (hNn : N ≤ 64 * c.n)
    (hB : ∀ t < N, s.mem (off base (c.sBits N + t)) = if B.testBit t then 1 else 0) (hBN : B < 2 ^ N)
    (he : e + c.hC0 N < 2 ^ N) (hne : c.C.n - e + c.hC0 N < 2 ^ N) (hd : e ≠ c.C.n - e) :
    WP isa (.block (c.sFix N e x y)) s fun t =>
      Keeps [.eax, .ecx, .edx] s t ∧ Unch base (slW c [RX, RY, RZ, DX, DY, DZ]) s.mem t.mem ∧
      (B ≠ e + c.hC0 N → B ≠ c.C.n - e + c.hC0 N →
        ∀ i ∈ [RX, RY, RZ], wordsVal t.mem base (c.sl i) c.n = wordsVal s.mem base (c.sl i) c.n) ∧
      (B = e + c.hC0 N ∨ B = c.C.n - e + c.hC0 N →
        wordsVal t.mem base (c.sl RX) c.n = c.mont x ∧ wordsVal t.mem base (c.sl RZ) c.n = c.mont 1) ∧
      (B = e + c.hC0 N → wordsVal t.mem base (c.sl RY) c.n = c.mont y) ∧
      (B = c.C.n - e + c.hC0 N → wordsVal t.mem base (c.sl RY) c.n = c.mont (c.C.p - y)) := by
  have h7 := hc.n10
  have hn := hs.nowrap
  have hsz : size = 8192 := rfl
  have hp := hc.p_lt
  have hp3 := hc.p_ge
  have hm : ∀ z, c.mont z < 2 ^ (64 * c.n) := fun z =>
    Nat.lt_trans (Nat.mod_lt _ (by omega_using [hp3])) hp
  obtain eX : c.sl RX = 64 + 8 * c.n * 14 := sl_eq c RX
  obtain eY : c.sl RY = 64 + 8 * c.n * 15 := sl_eq c RY
  obtain eZ : c.sl RZ = 64 + 8 * c.n * 16 := sl_eq c RZ
  obtain dX : c.sl DX = 64 + 8 * c.n * 17 := sl_eq c DX
  obtain dY : c.sl DY = 64 + 8 * c.n * 18 := sl_eq c DY
  obtain dZ : c.sl DZ = 64 + 8 * c.n * 19 := sl_eq c DZ
  obtain eB : c.sBits N = 4096 + (64 * c.n + 4) * 3 := by rw [sBits_eq c hN4, bitsAt_eq]
  have hNs : c.sBits N + 4 * (N / 4) ≤ size := by omega_using [eB, hNn, h7, hsz]
  -- The bytes of `B` are apart from the slots.
  have hBy : ∀ {m : Mem}, Unch base (slW c [RX, RY, RZ, DX, DY, DZ]) s.mem m →
      ∀ t < N, m (off base (c.sBits N + t)) = if B.testBit t then 1 else 0 := fun U t ht => by
    rw [U.byte (fun w hw => by
      simp only [slW, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> omega_arith) (by omega_arith)]
    exact hB t ht
  unfold Cfg.sFix
  simp only [List.append_assoc]
  -- `k = e`.
  rw [WP.block_append_iff]
  refine WP.mono (sEq_ok c hs (v := e + c.hC0 N) hNs) fun s₁ ⟨c₁, k₁, m₁⟩ => ?_
  obtain c₁ := eqMask_of c hN4 hB hBN he c₁
  have hs₁ := hs.of_keeps k₁ (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (setConst_ok hs₁ (n := c.n) (o := c.sl DX) (x := c.mont x) (by omega_arith) (hm x))
    fun s₂ ⟨v₂, k₂, O₂⟩ => ?_
  have hs₂ := hs₁.of_keeps k₂ (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (setConst_ok hs₂ (n := c.n) (o := c.sl DY) (x := c.mont y) (by omega_arith) (hm y))
    fun s₃ ⟨v₃, k₃, O₃⟩ => ?_
  have hs₃ := hs₂.of_keeps k₃ (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (setConst_ok hs₃ (n := c.n) (o := c.sl DZ) (x := c.mont 1) (by omega_arith) (hm 1))
    fun s₄ ⟨v₄, k₄, O₄⟩ => ?_
  have hs₄ := hs₃.of_keeps k₄ (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (selRD_ok hc hs₄ (decide (B = e + c.hC0 N))
    (by rw [k₄.1 _ (by decide), k₃.1 _ (by decide), k₂.1 _ (by decide)]; exact c₁)) fun s₅ ⟨x₅, y₅, z₅, k₅, U₅⟩ => ?_
  have hs₅ := hs₄.of_keeps k₅ (by decide)
  obtain U₁₅ : Unch base (slW c [RX, RY, RZ, DX, DY, DZ]) s.mem s₅.mem := by
    rw [← m₁]
    refine (((O₂.unch.trans O₃.unch).trans O₄.unch).trans U₅).cover fun w hw => ?_
    simp only [slW, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at hw
    refine ⟨w, ?_, Nat.le_refl _, Nat.le_refl _⟩
    simp only [slW, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false]
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  -- `k = n - e`.
  rw [WP.block_append_iff]
  refine WP.mono (sEq_ok c hs₅ (v := c.C.n - e + c.hC0 N) hNs) fun s₆ ⟨c₆, k₆, m₆⟩ => ?_
  obtain c₆ := eqMask_of c hN4 (hBy U₁₅) hBN hne c₆
  have hs₆ := hs₅.of_keeps k₆ (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (setConst_ok hs₆ (n := c.n) (o := c.sl DY) (x := c.mont (c.C.p - y)) (by omega_arith) (hm _))
    fun s₇ ⟨v₇, k₇, O₇⟩ => ?_
  have hs₇ := hs₆.of_keeps k₇ (by decide)
  refine WP.mono (selRD_ok hc hs₇ (decide (B = c.C.n - e + c.hC0 N))
    (by rw [k₇.1 _ (by decide)]; exact c₆)) fun s₈ ⟨x₈, y₈, z₈, k₈, U₈⟩ => ?_
  -- The values.
  have hw : ∀ {m m' : Mem} {o : Nat}, Outside base o (8 * c.n) m m' → ∀ d, d + 8 * c.n ≤ 4096 →
      (d + 8 * c.n ≤ o ∨ o + 8 * c.n ≤ d) → wordsVal m' base d c.n = wordsVal m base d c.n :=
    fun O d hd1 hd2 => O.wordsVal hd2 (by omega_arith)
  -- `D` after the constants, and `R` before the selections.
  have dx₄ : wordsVal s₄.mem base (c.sl DX) c.n = c.mont x := by
    rw [hw O₄ _ (by omega_arith) (by omega_arith), hw O₃ _ (by omega_arith) (by omega_arith), v₂]
  have dy₄ : wordsVal s₄.mem base (c.sl DY) c.n = c.mont y := by
    rw [hw O₄ _ (by omega_arith) (by omega_arith), v₃]
  have r₄ : ∀ d, d + 8 * c.n ≤ c.sl DX → wordsVal s₄.mem base d c.n = wordsVal s.mem base d c.n := fun d hd => by
    rw [hw O₄ _ (by omega_arith) (by omega_arith), hw O₃ _ (by omega_arith) (by omega_arith),
      hw O₂ _ (by omega_arith) (by omega_arith), m₁]
  have m₆' : s₆.mem = s₅.mem := m₆
  -- `D` and `R` before the second selection.
  have dx₇ : wordsVal s₇.mem base (c.sl DX) c.n = c.mont x := by
    rw [hw O₇ _ (by omega_arith) (by omega_arith), m₆',
      U₅.wordsVal (fun w hw' => by
        simp only [slW, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hw'
        rcases hw' with rfl | rfl | rfl <;> dsimp only <;> omega_arith) (by omega_arith), dx₄]
  have dz₇ : wordsVal s₇.mem base (c.sl DZ) c.n = c.mont 1 := by
    rw [hw O₇ _ (by omega_arith) (by omega_arith), m₆',
      U₅.wordsVal (fun w hw' => by
        simp only [slW, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hw'
        rcases hw' with rfl | rfl | rfl <;> dsimp only <;> omega_arith) (by omega_arith), v₄]
  have r₇ : ∀ d, d + 8 * c.n ≤ c.sl DX → wordsVal s₇.mem base d c.n = wordsVal s₅.mem base d c.n := fun d hd => by
    rw [hw O₇ _ (by omega_arith) (by omega_arith), m₆']
  have bne : B = e + c.hC0 N → B ≠ c.C.n - e + c.hC0 N := fun h1 h2 => hd (by omega_using [h1, h2])
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (((((((k₁.mono (by decide)).widen k₂).widen k₃).widen k₄).widen k₅).widen k₆).widen k₇).widen k₈
  · refine ((U₁₅.trans (m₆' ▸ O₇.unch)).trans U₈).cover fun w hw' => ?_
    have sub : ∀ i ∈ [RX, RY, RZ], i ∈ [RX, RY, RZ, DX, DY, DZ] := by decide
    rcases List.mem_append.mp hw' with hw' | hw'
    · rcases List.mem_append.mp hw' with hw' | hw'
      · exact ⟨w, hw', Nat.le_refl _, Nat.le_refl _⟩
      · rw [List.mem_singleton.mp hw']
        exact ⟨_, List.mem_map_of_mem (f := fun i => (c.sl i, 8 * c.n)) (show DY ∈ [RX, RY, RZ, DX, DY, DZ] by decide),
          Nat.le_refl _, Nat.le_refl _⟩
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw'
      exact ⟨_, List.mem_map_of_mem (f := fun i => (c.sl i, 8 * c.n)) (sub i hi), Nat.le_refl _, Nat.le_refl _⟩
  · intro h1 h2 i hi
    rw [show decide (B = e + c.hC0 N) = false from decide_eq_false h1] at x₅ y₅ z₅
    rw [show decide (B = c.C.n - e + c.hC0 N) = false from decide_eq_false h2] at x₈ y₈ z₈
    simp only [Bool.false_eq_true, ite_false] at x₅ y₅ z₅ x₈ y₈ z₈
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl
    · rw [x₈, r₇ _ (by omega_arith), x₅, r₄ _ (by omega_arith)]
    · rw [y₈, r₇ _ (by omega_arith), y₅, r₄ _ (by omega_arith)]
    · rw [z₈, r₇ _ (by omega_arith), z₅, r₄ _ (by omega_arith)]
  · rintro (h1 | h2)
    · rw [show decide (B = e + c.hC0 N) = true from decide_eq_true h1] at x₅ z₅
      rw [show decide (B = c.C.n - e + c.hC0 N) = false from decide_eq_false (bne h1)] at x₈ z₈
      simp only [Bool.false_eq_true, ite_false, ite_true] at x₅ z₅ x₈ z₈
      refine ⟨?_, ?_⟩
      · rw [x₈, r₇ _ (by omega_arith), x₅, dx₄]
      · rw [z₈, r₇ _ (by omega_arith), z₅, v₄]
    · rw [show decide (B = c.C.n - e + c.hC0 N) = true from decide_eq_true h2] at x₈ z₈
      simp only [ite_true] at x₈ z₈
      exact ⟨by rw [x₈, dx₇], by rw [z₈, dz₇]⟩
  · intro h1
    rw [show decide (B = e + c.hC0 N) = true from decide_eq_true h1] at y₅
    rw [show decide (B = c.C.n - e + c.hC0 N) = false from decide_eq_false (bne h1)] at y₈
    simp only [Bool.false_eq_true, ite_false, ite_true] at y₅ y₈
    rw [y₈, r₇ _ (by omega_arith), y₅, dy₄]
  · intro h2
    rw [show decide (B = c.C.n - e + c.hC0 N) = true from decide_eq_true h2] at y₈
    simp only [ite_true] at y₈
    rw [y₈, v₇]


/-- `[k]G = [k']G` for `k' ≡ k (mod n)`, from the comb's `P` (`hamb_final_mod`). -/
theorem mul_mod_eq {C : Curve} (hC : Law C) {P : Point C} (hP : onCurve C P = true)
    (h2 : Spec.Weierstrass.add P P = G C) (hn : mul C.n P = .infinity) {k k' N : Nat}
    (hB : k' + (2 ^ N - 1 - C.n) / 2 < 2 ^ N) (hN : C.n ≤ 2 ^ N) (hN1 : 1 ≤ N) (hodd : C.n % 2 = 1)
    (hkk : k' % C.n = k % C.n) : mul k (G C) = mul k' (G C) := by
  rw [← hamb_final_mod hC hP h2 hn hB hN hN1 hodd hkk, hamb_final_mod hC hP h2 hn hB hN hN1 hodd rfl]


/-! ## The last addition, but for `k = e` and `k = n - e` -/

/-- For each pattern `b` of `L` bits, the `k` in `[0, n)` with `a k ≡ f b`
modulo `n` (`ai` the inverse of `a`) has other low bits in `k + c₀`, or is `e`
or `n - e`. -/
def evCheckX (n c0 L : Nat) (f : Nat → Int) (ai : Int) (e : Nat) : Bool :=
  (List.range (2 ^ L)).all fun b =>
    evBits L (((f b * ai) % (n : Int)).toNat + c0) != b || ((f b * ai) % (n : Int)).toNat == e ||
      ((f b * ai) % (n : Int)).toNat == n - e

/-- Only `k = e` and `k = n - e` below `n` have `n ∣ a k - f b` for `b` the
low bits of `k + c₀`. -/
theorem of_evCheckX {n c0 L e : Nat} {f : Nat → Int} {a ai : Int} (hchk : evCheckX n c0 L f ai e = true)
    (hinv : (n : Int) ∣ a * ai - 1) {k : Nat} (hk : k < n) (hd : (n : Int) ∣ a * k - f (evBits L (k + c0))) :
    k = e ∨ k = n - e := by
  generalize he : evBits L (k + c0) = b at hd
  have hlt : b < 2 ^ L := he ▸ evBits_lt L (k + c0)
  have h1 : (n : Int) ∣ (k : Int) - f b * ai := by
    have e1 : (k : Int) - f b * ai = ai * (a * k - f b) - (a * ai - 1) * k := by grind
    rw [e1]
    exact Int.dvd_sub (Int.dvd_mul_of_dvd_right hd) (Int.dvd_mul_of_dvd_left hinv)
  have h2 : ((k : Int) % n) = (f b * ai) % n := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd h1)
  rw [Int.emod_eq_of_lt (Int.natCast_nonneg k) (by omega_using [hk])] at h2
  unfold evCheckX at hchk
  rw [List.all_eq_true] at hchk
  have := hchk b (List.mem_range.mpr hlt)
  rw [← h2, Int.toNat_natCast, he] at this
  simp only [bne_self_eq_false, Bool.false_or, Bool.or_eq_true, beq_iff_eq] at this
  exact this

/-- `lastSafe_of_evCheck`, for the scalars but `e` and `n - e`. -/
theorem lastSafeX_of_evCheck {n w J w' e : Nat} (hw : 1 ≤ w) (hJ : 1 ≤ J) (hodd : n % 2 = 1)
    (hnN : n ≤ 2 ^ (2 * (w * J + w')))
    (hchk : evCheckX n ((2 ^ (2 * (w * J + w')) - 1 - n) / 2) w (fun b => 2 * evDig w 0 b) ((n + 1) / 2 : Nat) e = true)
    {k : Nat} (hk : k < n) (he : k ≠ e) (hne : k ≠ n - e) :
    ¬ (n : Int) ∣ (2 * gPart (k + (2 ^ (2 * (w * J + w')) - 1 - n) / 2) (sTs w J w') 1 0 +
      gPart (k + (2 ^ (2 * (w * J + w')) - 1 - n) / 2) (sTs w J w') 0 1 -
      gDig (k + (2 ^ (2 * (w * J + w')) - 1 - n) / 2) 0 w 0) := by
  intro hd
  generalize hX : 2 ^ (2 * (w * J + w')) = X at hnN hchk hd
  generalize hB : k + (X - 1 - n) / 2 = B at hd
  have hBX : B < X := by omega_using [hB, hk, hnN]
  have el := gamb_last (B := B) (ts0 := sTs w J w') (ts1 := sTs w J w') (by rw [sTs_length]; omega_using [])
  rw [sTs_lo (by omega_using [hJ])] at el
  have hXi : (2 : Int) ^ (2 * (w * J + w')) = (X : Int) := by rw [← hX]; push_cast; rfl
  rw [el, gTotal B (.inl rfl), sTs_sum,
    show w * J + w' + (w * J + w') = 2 * (w * J + w') by omega_using [], hX, Nat.mod_eq_of_lt hBX, hXi] at hd
  have hwJ : 1 * 1 ≤ w * J := Nat.mul_le_mul hw hJ
  have hX2 : X % 2 = 0 := by
    rw [← hX, show 2 * (w * J + w') = (2 * (w * J + w') - 1) + 1 by omega_using [hwJ], Nat.pow_succ,
      Nat.mul_mod_left]
  have e0 : 2 * B + 1 + n = 2 * k + X := by omega_using [hB, hk, hnN, hodd, hX2]
  have e1 := congrArg (fun x : Nat => (x : Int)) e0
  push_cast at e1
  have hinv : (n : Int) ∣ 2 * (((n + 1) / 2 : Nat) : Int) - 1 :=
    ⟨1, by have : 2 * ((n + 1) / 2) = n + 1 := by omega_using [hodd]
           have e2 := congrArg (fun x : Nat => (x : Int)) this
           push_cast at e2; omega_using [e2]⟩
  refine (of_evCheckX (a := 2) hchk hinv hk ?_).elim he hne
  rw [hB, ← hDig_evBits (c := 0) (L := w) B (by omega_using []), hDig_g, Nat.zero_mul]
  have e3 : (2 : Int) * k - 2 * gDig B 0 w 0 =
      (2 * (B : Int) + 1 - X - 2 * gDig B 0 w 0) + n := by omega_using [e1]
  rw [e3]
  exact Int.dvd_add hd (Int.dvd_refl _)

end VG.Proof.Ecdsa.X86
