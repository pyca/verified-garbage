module

public import VerifiedGarbage.Proof.Ecdsa.X86.HComb
public import VerifiedGarbage.Proof.Weierstrass.X86.TCombS
import VerifiedGarbage.Proof.Weierstrass.X86.Loop
import VerifiedGarbage.Proof.Mont.X86.Instr
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Ecdsa.X86.Lays
import VerifiedGarbage.Proof.Ecdsa.X86.Stages
import VerifiedGarbage.Proof.Weierstrass.HambFinal
import VerifiedGarbage.Proof.Weierstrass.TCombWords

/-!
# ECDSA on x86 (32-bit): the comb of `TCombCfg.combS`

The comb with one XYZZ accumulator and a narrower top comb (`Cfg.scomb`,
`Cfg.short = some (J, w')`), on the curve's layout: its configurations'
layouts (`scombHLay`, `stopELay`), what it reads after `Cfg.sPrep` (`sFixed`),
and `scomb_ok`: `R = [k]G` from the bits of `B = k' + c₀`, `k' ≡ k (mod n)`,
`k' < n`, as `hcomb_ok` gives it for Hamburg's comb.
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
theorem scombLay {d : CombData} (hc : CfgOk c) {J w' : Nat} (hJ : 1 ≤ J ∧ J < 256)
    (hN : Cfg.sN J w' ≤ 64 * c.n) (hN4 : Cfg.sN J w' % 4 = 0) : TCombLay (c.scombCfg d J w') size := by
  have hn := hc.n0
  have h7 := hc.n10
  have hz : (c.scombCfg d J w').zw = 0 := by
    show (6 * (2 * J) - 12 * J + 3) / 4 = 0
    omega_using []
  have hbits : (c.scombCfg d J w').bits = bitsAt c.n 3 := sBits_eq c hN4
  have hk : (c.scombCfg d J w').kbytes = 12 * J := rfl
  have e3 := bitsAt_eq c 3
  have hNJ : 12 * J ≤ Cfg.sN J w' := by unfold Cfg.sN; omega_using []
  have hl : ∀ i ∈ [RX, RY, RZ, TX, TY, TZ, PT, T0, T1, T2, T3, T4, T5, DX, DY, DZ, TMP], i < 45 := by decide
  have hl' : ∀ i ∈ [AP, EM, ZERO, RX, RY, RZ, TX, TY, TZ, PT, T0, T1, T2, T3, T4, T5, DX, DY, DZ], i < 45 := by
    decide
  refine ⟨scombCombLay hc hJ, rfl, ?_, sl_below_wk c (i := MP) (by decide),
    sl_below_wk c (i := TMP) (by decide), .inr ?_, (by change 64 ≤ 8192; decide),
    ?_, ?_, ?_, ⟨by show 1 ≤ 6; decide, by show 6 < 9; decide⟩, by rw [hk]; show 12 * J ≤ 6 * (2 * J); omega_using [], ?_, ?_, ?_, ?_,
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
  · rw [hbits, hk, e3]; omega_using []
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
  · show 16 * c.n * 2 ^ (6 - 1) < 2 ^ 31
    omega_using [h7]

/-- The comb's configuration, for `HLay`: two rounds of `J` combs, the rows a
multiple of `2^10` bytes apart. -/
theorem scombHLay {d : CombData} (hc : CfgOk c) {J w' : Nat} (hJ : 1 ≤ J ∧ J < 256)
    (hN : Cfg.sN J w' ≤ 64 * c.n) (hN4 : Cfg.sN J w' % 4 = 0) (hev : c.n % 2 = 0) :
    HLay (c.scombCfg d J w') size 2 J := by
  refine ⟨scombLay hc hJ hN hN4, rfl, by show 12 * J = 6 * 2 * J; omega_using [], by show 2 ≤ 6; decide, by decide,
    by decide, hJ.1, hJ.2, ?_⟩
  show 16 * c.n * 2 ^ (6 - 1) * 4194304 % 4294967296 = 0
  obtain ⟨u, hu⟩ : ∃ u, c.n = 2 * u := ⟨c.n / 2, by omega_using [hev]⟩
  rw [hu, show 16 * (2 * u) * 2 ^ (6 - 1) * 4194304 = u * 4294967296 by
    rw [show (4294967296 : Nat) = 16 * 2 * 2 ^ (6 - 1) * 4194304 by decide]; ac_rfl]
  exact Nat.mul_mod_left _ _

/-- Its top comb's configuration in round `i`, for `ELay`: its `2 w'` bits
from bit `12 J + i`, its row's address at `sPtr`. -/
theorem stopELay {d : CombData} (hc : CfgOk c) {J w' : Nat} (hJ : 1 ≤ J ∧ J < 256)
    (hN : Cfg.sN J w' ≤ 64 * c.n) (hN4 : Cfg.sN J w' % 4 = 0) (hw' : 2 ≤ w' ∧ w' ≤ 8) {i : Nat} (hi : i < 2) :
    ELay ((c.scombCfg d J w').topK J w' i c.sPtr) size := by
  have hn := hc.n0
  have h7 := hc.n10
  have hL := scombLay (d := d) hc hJ hN hN4
  have hbits : ((c.scombCfg d J w').topK J w' i c.sPtr).bits = bitsAt c.n 3 + 12 * J + i := by
    show c.sBits (Cfg.sN J w') + 2 * 6 * J + i = _
    rw [sBits_eq c hN4]
  have hz : ((c.scombCfg d J w').topK J w' i c.sPtr).zw ≤ 4 * J := by
    show (w' * (2 * J) - 2 * w' + 3) / 4 ≤ 4 * J
    have : w' * (2 * J) ≤ 16 * J := by
      rw [show 16 * J = 8 * (2 * J) by omega_using []]; exact Nat.mul_le_mul_right _ hw'.2
    omega_using [this]
  have e3 := bitsAt_eq c 3
  have hNJ : 12 * J + 2 * w' ≤ Cfg.sN J w' := by unfold Cfg.sN; omega_using []
  have eMn : ((c.scombCfg d J w').topK J w' i c.sPtr).M.n = c.n := rfl
  have ewk : ((c.scombCfg d J w').topK J w' i c.sPtr).wk = c.wk := rfl
  refine ⟨hL.comb, hL.sz, hL.wsl, hL.wmo, hL.wtmp, .inr ?_, ?_,
    ⟨by show 1 ≤ w'; omega_using [hw'.1], by show w' < 9; omega_using [hw'.2]⟩,
    ?_, fun w hw => ?_, hL.n, hL.exy, ?_⟩
  · rw [hbits, ewk, eMn]; have := wk_below_bits c 3; omega_using [this]
  · show bitsAt c.n 3 + 64 * c.n + 64 + 4 ≤ 8192; rw [e3]; omega_using [h7]
  · have hN' : 2 * (6 * J + w') ≤ 64 * c.n := hN
    rw [hbits]; change _ + 2 * w' + _ ≤ 8192; rw [e3]; omega_using [h7, hz, hN', hw'.2, hi]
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
    {s₁ s₂ : State} {k B : Nat} {T : Addr} {ws : List (BitVec 64)} (hs : Scr s₁ base size)
    (hF : TCombFixed (c.combCfg d) c.C base size s₁ k T ws) (U : Unch base (hPrepW c) s₁.mem s₂.mem)
    (K : Keeps [.eax, .ebx, .ecx, .edx, .esi] s₁ s₂)
    (hB : ∀ t < Cfg.sN J w' + 1, s₂.mem (off base (c.sBits (Cfg.sN J w') + t)) = if B.testBit t then 1 else 0) :
    TCombFixed (c.scombCfg d J w') c.C base size s₂ (B % 2 ^ (12 * J)) T ws := by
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
  have hNJ : 12 * J ≤ Cfg.sN J w' := by unfold Cfg.sN; omega_using []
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
  · change t < 12 * J at ht
    change s₂.mem (off base (c.sBits (Cfg.sN J w') + t)) = _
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
theorem sBw (hc : CfgOk c) {d : CombData} {J w' : Nat} (hN : Cfg.sN J w' ≤ 64 * c.n)
    (hN4 : Cfg.sN J w' % 4 = 0) : ∀ w ∈ combWx (c.scombCfg d J w'),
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
    · exact .inl (by dsimp only [Mont.outW]; rw [e3]; have hN' : 2 * (6 * J + w') ≤ 64 * c.n := hN
                     show bitsAt c.n 3 + (2 * (6 * J + w') + 1) ≤ _; rw [e3]; omega_using [hN', h7])

/-- The comb's bits end below the top comb's row's address. -/
theorem sBs {d : CombData} {J w' : Nat} (hN : Cfg.sN J w' ≤ 64 * c.n) (hN4 : Cfg.sN J w' % 4 = 0) :
    (c.scombCfg d J w').bits + (2 * ((c.scombCfg d J w').w * J + w') + 1) ≤ c.sPtr := by
  have eN : 2 * ((c.scombCfg d J w').w * J + w') = Cfg.sN J w' := rfl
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

/-- What the comb needs of its table's values. -/
theorem sVals (hc : CfgOk c) {d : CombData} {J w' : Nat} {P : Point c.C} (hR : GRows c.C P (sSpec 6 J w') d.tbl) :
    HVals (c.scombCfg d J w') c.C P 2 J (d.tbl.take J) :=
  { hamb := hambOk_of_gRowsS (w := 6) hR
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

theorem sWords {d : CombData} {J w' : Nat} {P : Point c.C} (hR : GRows c.C P (sSpec 6 J w') d.tbl) :
    c.combWords d = tcombWords (c.scombCfg d J w').M.n (2 ^ (64 * (c.scombCfg d J w').M.n)) c.C.p
      (d.tbl.take J) ++ tcombWords (c.scombCfg d J w').M.n (2 ^ (64 * (c.scombCfg d J w').M.n)) c.C.p
      [d.tbl.getD J []] := TCombS.tcombWords_split (by rw [hR.len, sSpec_length])

/-- The comb of `TCombCfg.combS` (`Cfg.scomb`), from the bits of `B` past
`Cfg.sPrep`: `R = [k]G` for any `k` congruent to a `k' < n` with
`B = k' + c₀`. -/
theorem scomb_ok (hc : CfgOk c) (hC : Law c.C) {d : CombData} {J w' : Nat} (hSF : SFacts c d J w')
    (hN4 : Cfg.sN J w' % 4 = 0) (hev : c.n % 2 = 0) {base : Addr} {s : State} (hs : Scr s base size)
    (hM : ModOkW c.MP' size c.C.p s.mem base) {B : Nat} {T : Addr}
    (hF : TCombFixed (c.scombCfg d J w') c.C base size s (B % 2 ^ (12 * J)) T (c.combWords d))
    (hB : ∀ t < Cfg.sN J w' + 1, s.mem (off base (c.sBits (Cfg.sN J w') + t)) = if B.testBit t then 1 else 0)
    (hsp : SpOk (c.scomb d J w') 20) :
    WP isa (c.scomb d J w') s fun s' => KeepRegs (powClob) s s' ∧
      Unch base (combWx (c.scombCfg d J w') ++ [(c.sPtr, 4)]) s.mem s'.mem ∧
      ModOkW c.MP' size c.C.p s'.mem base ∧
      (∀ x ∈ [c.sl RX, c.sl RY, c.sl RZ], wordsVal s'.mem base x c.n < c.C.p) ∧
      ∀ k k', k' < c.C.n → k' % c.C.n = k % c.C.n → B = k' + c.hC0 (Cfg.sN J w') →
        Rep c.C (tmv c.C c.n base s' (c.sl RX)) (tmv c.C c.n base s' (c.sl RY))
          (tmv c.C c.n base s' (c.sl RZ)) (mul k (G c.C)) := by
  have h7 := hc.n10
  have hn0 := hc.n0
  obtain ⟨P, hR⟩ := hSF.rows
  have hJ := hSF.jb
  have hN : Cfg.sN J w' ≤ 64 * c.n := hSF.bits
  have hH := scombHLay (d := d) hc hJ hN hN4 hev
  have hL := hH.lay
  have hV := sVals (d := d) (J := J) (w' := w') hc hR
  have hws := sWords (J := J) (w' := w') hR
  have hbits : (c.scombCfg d J w').bits = bitsAt c.n 3 := sBits_eq c hN4
  have hlast := hSF.last
  refine WP.mono (TCombS.combS_ok (B := B) (ws := c.combWords d) (ptrT := c.sPtr) hH
    (fun i hi => stopELay hc hJ hN hN4 hSF.wq hi) hC hR hV hSF.wq.1 hc.p_lt hSF.safe hs hM hws hF
    (fun t ht => by rw [hbits, ← sBits_eq c hN4]; exact hB t ht)
    (sBw hc hN hN4) (sBs hN hN4) (spW hc) (spr hc) spp (sq hc) hsp)
    fun s' ⟨K', U', M', L', R'⟩ => ⟨K', U', M', L', fun k k' hk' hkk eB => ?_⟩
  have hN1 : 1 ≤ Cfg.sN J w' := by unfold Cfg.sN; omega_using [hJ.1]
  have hnN : c.C.n ≤ 2 ^ Cfg.sN J w' := hSF.nN
  have hB' : k' + c.hC0 (Cfg.sN J w') < 2 ^ Cfg.sN J w' := by
    unfold Cfg.hC0
    generalize 2 ^ Cfg.sN J w' = X at hnN ⊢
    omega_using [hk', hnN]
  obtain R := R' (by rw [eB]; exact hlast k' hk')
  rw [gTotal _ (.inl rfl), sTs_sum, show (c.scombCfg d J w').w * J + w' + ((c.scombCfg d J w').w * J + w') =
    Cfg.sN J w' from by show 6 * J + w' + (6 * J + w') = 2 * (6 * J + w'); omega_using [], eB] at R
  unfold Cfg.hC0 at hB' R
  rw [hamb_final_mod hC hR.onP hR.dbl hR.ord hB' hnN hN1 hc.n_odd hkk] at R
  exact R

end VG.Proof.Ecdsa.X86
