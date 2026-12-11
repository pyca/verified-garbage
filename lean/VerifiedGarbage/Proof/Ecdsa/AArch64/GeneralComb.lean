module

public import VerifiedGarbage.Impl.Ecdsa.Verify.AArch64.Sum
public import VerifiedGarbage.Proof.Ecdsa.AArch64.CombLays
public import VerifiedGarbage.Proof.Ecdsa.AArch64.Main
public import VerifiedGarbage.Proof.Weierstrass.AArch64.TCombGeneral
import VerifiedGarbage.Proof.Ecdsa.AArch64.Lays
import VerifiedGarbage.Proof.Ecdsa.Verify.AArch64.SumAll
import VerifiedGarbage.Proof.Weierstrass.AArch64.AddConst
import VerifiedGarbage.Proof.Weierstrass.AArch64.Bits

/-!
# ECDSA on AArch64: the fixed-base comb with the general complete addition

`GeneralSum.hcomb`, Hamburg's signed comb, computes `[k]G` from the bits of
`k + c₀` (`hcombCorrect`): its additions are `GeneralSum.sum`, the
verification's (`hsumOk`).
-/

@[expose] public section

namespace VG.Proof.Ecdsa.AArch64

open VG VG.AArch64 VG.Impl.Mont.AArch64 VG.Impl.Mont VG.Impl.Weierstrass.AArch64 VG.Impl.Weierstrass
open VG.Impl.Ecdsa.AArch64 VG.Impl.Ecdsa.Verify.AArch64
open VG.Proof.Mont.AArch64 VG.Proof.Mont VG.Proof.Weierstrass.AArch64 VG.Proof.Weierstrass Spec.Weierstrass

variable {c : VG.Impl.Ecdsa.AArch64.Cfg}

/-! ## Hamburg's signed comb -/

/-- The verification's addition is the signed comb's. -/
theorem hsumOk (hc : BaseCfgOk c) (ha : c.C.a ≠ 0) (nc : Nat) :
    GeneralSumOk (GeneralSum.hcombCfg c nc).toComb c.C size (GeneralSum.sum c) := by
  intro base s hs hM hlt
  have hlt : ∀ i ∈ Verify.AArch64.JointKit.sumR, sv c base s i < c.C.p := fun i hi =>
    hlt (c.sl i) (List.mem_map_of_mem (f := c.sl) hi)
  refine WP.mono (Verify.AArch64.JointKit.sum_keep_ok hc hs (fun h => (ha h).elim) hM hlt)
    fun s' ⟨K, S, _, _, U, _, ⟨lz, lx, ly⟩, v⟩ => ⟨S, K, U.mono fun w hw => ?_, ?_, v.trans (Verify.AArch64.JointKit.rcbAdd_swap ..)⟩
  · rw [show combW (GeneralSum.hcombCfg c nc).toComb = combW (combNegAt c EXPP).toComb from rfl, combAtW_eq]
    exact List.map_subset _ (by decide) hw
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact lx
    · exact ly
    · exact lz

theorem hzw_eq (nc : Nat) : (GeneralSum.hcombCfg c nc).zw = 0 := by
  show (7 * (2 * nc) - 14 * nc + 7) / 8 = 0; omega_arith

/-- The signed comb's slots and table of bits (`14 nc` bytes at `bitsAt n 0`). -/
theorem hcombLay (hc : BaseCfgOk c) {nc : Nat} (h1 : 1 ≤ nc) (hN : 14 * nc ≤ 64 * c.n + 64) :
    TCombLay (GeneralSum.hcombCfg c nc) size := by
  have h7 := hc.n10
  have hb4 := bitsAt0_le c h7
  have hT : TCombLay (combNegAt c EXPP) size := tcombLayAt hc (.inr rfl)
  have hC := hT.comb
  have hz := hzw_eq (c := c) nc
  have hJ : (GeneralSum.hcombCfg c nc).toComb.J = 2 * nc := by rw [TCombCfg.toComb_J]; rfl
  have hl : ∀ x ∈ [RX, RY, RZ, TX, TY, TZ, EXPP, T0, T1, T2, T3, T4, T5, DX, DY, DZ, TMP], x < 45 := by decide
  have hW : combW (GeneralSum.hcombCfg c nc).toComb = slW c [RX, RY, RZ, TX, TY, TZ, EXPP, T0, T1, T2,
    T3, T4, T5, DX, DY, DZ, TMP] := rfl
  refine ⟨⟨hC.lay, hC.add, hC.ro, hC.nodup, ⟨by rw [hJ]; omega_arith, by rw [hJ]; omega_arith⟩, ?_, hC.bits4, ?_⟩,
    hT.w, by show 14 * nc ≤ 7 * (2 * nc); omega_arith, ?_, fun h => absurd h (by rw [hz]; decide), ?_, ?_, ?_,
    hT.n8, hT.n2, hT.e16, hT.tbl⟩
  · rw [hJ]; show bitsAt c.n 0 + 4 * (2 * nc) ≤ 8192; omega_arith
  · intro w hw
    rw [hW] at hw
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hw
    rw [hJ]
    exact sl_bits0 c (hl x hx) (by omega_arith)
  · rw [hz]; show bitsAt c.n 0 + 14 * nc + 8 * 0 ≤ 8192; omega_arith
  · show bitsAt c.n 0 + 7 * (2 * nc) ≤ 4096; omega_arith
  · intro w hw
    rw [hW] at hw
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hw
    rw [hz]
    exact sl_bits0 c (hl x hx) (L := 14 * nc + 8 * 0) (by omega_arith)
  · intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact Or.inr (sl_below_bits c (i := MP) (by decide) 0 _)
    · rw [show combSlots (GeneralSum.hcombCfg c nc).toComb = combSlots (combNegAt c EXPP).toComb from rfl,
        combAtSlots_eq] at hx
      obtain ⟨x, hx', rfl⟩ := List.mem_map.mp hx
      have : ∀ x ∈ [AP, BM, ZERO, RX, RY, RZ, TX, TY, TZ, EXPP, T0, T1, T2, T3, T4, T5, DX, DY, DZ],
        x < 45 ∧ x ≠ TMP := by decide
      exact Or.inr (sl_below_bits c (this x hx').1 0 _ (this x hx').2)

theorem hcombA (hc : BaseCfgOk c) (nc : Nat) : CombA (GeneralSum.hcombCfg c nc).toComb where
  sl := (combAAt hc (.inr rfl)).sl
  mod := (combAAt hc (.inr rfl)).mod
  call f m' h := (combAAt hc (.inr rfl)).call f m' h

/-- The signed comb's constants, from its tables' facts. -/
theorem hValsH (hc : BaseCfgOk c) {nc : Nat} {P : Point c.C} (hT : HambOk c.C P nc 7 2 c.tbl) :
    HVals (GeneralSum.hcombCfg c nc) c.C P nc 2 c.tbl where
  hamb := hT
  unit := unitMod_pow_two hc.p_odd _
  one_lt := mont_lt hc 1
  one := by
    show toM c.C.p (2 ^ (64 * c.n)) (c.mont 1) = 1
    rw [toM_cmont hc]; rfl

/-- What `k + c₀` and its bits write: `T0`'s and `T1`'s slots, and the first
table of bits with the word after it. -/
abbrev hPrepW (c : Cfg) : List (Nat × Nat) := slW c [T0, T1] ++ [(bitsAt c.n 0, 64 * (c.n + 1))]

theorem apart_hPrepW {i : Nat} (hi : i < 45) (hl : i ∉ [T0, T1]) (hT : i ≠ TMP) :
    ∀ w ∈ hPrepW c, c.sl i + 8 * c.n ≤ w.1 ∨ w.1 + w.2 ≤ c.sl i :=
  apart_append (apart_slW hl) fun w hw => by
    rw [List.mem_singleton.mp hw]; exact .inl (sl_below_bits c hi 0 _ hT)

/-- `GeneralSum.hcomb` computes `[k]G`, for tables of `nc` combs of the
signed comb over `P`, `2 P = G`. -/
theorem hcombCorrect (hc : BaseCfgOk c) (hC : Law c.C) (hn8 : c.n ≤ 8) (ha : c.C.a ≠ 0) {nc : Nat}
    {P : Point c.C} (hT : HambOk c.C P nc 7 2 c.tbl) (hnc : 2 ≤ nc) (hN : 14 * nc ≤ 64 * c.n + 64)
    (hnN : c.C.n ≤ 2 ^ (14 * nc)) : CombCorrect c (GeneralSum.hcomb c nc) := by
  intro base k T s hs hm hf ⟨hk, _⟩
  replace hk : wordsVal s.mem base (c.sl K) c.n = k := hk
  have h0 := hc.n0
  have h7 := hc.n10
  have hn := hs.nowrap
  have hb4 := bitsAt0_le c h7
  have hb0 := bitsAt_eq c 0
  have hsz : size = 8192 := rfl
  obtain eT0 : c.sl T0 = 64 + 8 * c.n * 23 := sl_eq c T0
  obtain eT1 : c.sl T1 = 64 + 8 * c.n * 24 := sl_eq c T1
  obtain eK : c.sl K = 64 + 8 * c.n * 31 := sl_eq c K
  obtain hkl : k < 2 ^ (64 * c.n) := hk ▸ wordsVal_lt s.mem base (c.sl K) c.n
  obtain hQ : 2 ^ (14 * nc) ≤ 2 ^ (64 * (c.n + 1)) := Nat.pow_le_pow_right (by decide) (by omega_arith)
  obtain hRQ : 2 ^ (64 * c.n) * 2 ≤ 2 ^ (64 * (c.n + 1)) := by
    rw [← Nat.pow_succ]; exact Nat.pow_le_pow_right (by decide) (by omega_arith)
  have hc0 : GeneralSum.hcombC0 c nc = (2 ^ (14 * nc) - 1 - c.C.n) / 2 := rfl
  unfold GeneralSum.hcomb
  -- `k + c₀` in `T0`'s and `T1`'s slots.
  refine WP.seq (WP.mono_syms (addConst_ok hs (n := c.n) (src := c.sl K) (dst := c.sl T0)
    (c := GeneralSum.hcombC0 c nc) h0 h7 (by omega_arith) (by omega_arith) (sl_mod8 c _) (sl_mod8 c _)
    (Or.inr (by omega_arith)) (by rw [hc0]; omega_arith) (by rw [hk, hc0]; omega_arith))
    fun s₁ ⟨e₁, k₁, O₁⟩ sy₁ => ?_)
  obtain hs₁ := hs.of_keepRegs k₁ (x0_not_clob _)
  -- Its bits at `bitsAt n 0`.
  refine WP.seq (WP.mono_syms (bits_ok hs₁ (n := c.n + 1) (src := c.sl T0) (dst := bitsAt c.n 0) (by omega_arith)
    (by omega_arith) (by omega_arith) (by omega_arith) (by omega_arith) (by omega_arith) (Or.inl (by omega_arith)))
    fun s₂ ⟨b₂, k₂, O₂⟩ sy₂ => ?_)
  obtain hs₂ := hs₁.of_keepRegs k₂ (by decide)
  rw [e₁, hk] at b₂
  obtain U₂ : Unch base (hPrepW c) s.mem s₂.mem := by
    refine (show Unch base (slW c [T0, T1]) s.mem s₁.mem from fun x hx => O₁ x ?_).trans O₂.unch
    have h1 := hx _ (List.mem_cons_self ..)
    have h2 := hx _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))
    dsimp only at h1 h2
    omega_arith
  obtain hro : ∀ i ∈ [AP, BM, ZERO], wordsVal s₂.mem base (c.sl i) c.n = wordsVal s.mem base (c.sl i) c.n := by
    intro i hi
    have : i < 45 ∧ i ∉ [T0, T1] ∧ i ≠ TMP := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl <;> decide
    exact sv_unch U₂ h7 hn this.1 (apart_hPrepW this.1 this.2.1 this.2.2)
  obtain hW₂ : ∀ w ∈ hPrepW c, w.1 + w.2 ≤ size := by
    intro w hw
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.map_cons,
      List.map_nil] at hw
    rcases hw with (rfl | rfl) | rfl <;> dsimp only <;> omega_arith
  obtain hM₂ : ModOkA c.combCfg.M size c.C.p s₂.mem base := hm.unch U₂ (fun w hw => by
    rcases apart_hPrepW (c := c) (i := MP) (by decide) (by decide) (by decide) w hw with h | h
    · exact .inl h
    · exact .inr h) hn
  -- The comb, from the bits of `B = (k + c₀) mod 2^N`.
  obtain hF : TCombFixed (GeneralSum.hcombCfg c nc) c.C base size s₂ ((k + GeneralSum.hcombC0 c nc) % 2 ^ (14 * nc))
      T (tcombWords (GeneralSum.hcombCfg c nc).M.n (2 ^ (64 * (GeneralSum.hcombCfg c nc).M.n)) c.C.p c.tbl) := by
    refine ⟨?_, ?_, fun x hx => ?_, ?_, fun t ht => ?_, Nat.mod_lt _ (Nat.two_pow_pos _),
      by rw [sy₂, sy₁]; exact hf.tsym, hf.tbl.of_unch (by rw [k₂.rd, k₂.wr, k₁.rd, k₁.wr]) U₂ hW₂ hf.out, hf.out⟩
    · show toM c.C.p (2 ^ (64 * c.n)) (wordsVal s₂.mem base (c.sl AP) c.n) = _
      rw [hro AP (by decide)]; exact hf.a
    · show toM c.C.p (2 ^ (64 * c.n)) (wordsVal s₂.mem base (c.sl BM) c.n) = _
      rw [hro BM (by decide)]; exact hf.b
    · simp only [combRo, TCombCfg.toComb, GeneralSum.hcombCfg, GeneralSum.combCfg, Cfg.combCfg, Cfg.rcbSlots,
        List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact lt_of_eq_of_lt (hro AP (by decide)) (hf.ro_lt _ (by simp [combRo, TCombCfg.toComb, Cfg.combCfg, Cfg.rcbSlots]))
      · exact lt_of_eq_of_lt (hro BM (by decide)) (hf.ro_lt _ (by simp [combRo, TCombCfg.toComb, Cfg.combCfg, Cfg.rcbSlots]))
      · exact lt_of_eq_of_lt (hro ZERO (by decide)) (hf.ro_lt _ (by simp [combRo, TCombCfg.toComb, Cfg.combCfg, Cfg.rcbSlots]))
    · show wordsVal s₂.mem base (c.sl ZERO) c.n = 0
      rw [hro ZERO (by decide)]; exact hf.zero
    · change t < 14 * nc at ht
      change s₂.mem (off base (bitsAt c.n 0 + t)) = _
      rw [Nat.testBit_mod_two_pow, decide_eq_true ht, Bool.true_and]
      exact b₂ t (by omega_arith)
  refine WP.mono (combH_ok (K := GeneralSum.hcombCfg c nc) ⟨hcombLay hc (by omega_arith) hN, hcombA hc nc, hC,
      mont_lt hc _, by show toM c.C.p (2 ^ (64 * c.n)) (c.mont (3 * c.C.b)) = _; rw [toM_cmont hc], hc.p_lt, rfl,
      by show 7 * 2 < 65536; decide, hn8, combCfg_exy c, hsumOk hc ha nc⟩ (hValsH hc hT) hs₂ hM₂ hF
      (by show 14 * nc = 7 * (2 * nc); omega_arith) (by decide) hnc)
    fun s' ⟨K', U', M', L', R'⟩ => ⟨?_, ?_, M', L', fun hk0 hlt => ?_⟩
  · have hcl : ∀ n < 10, ∀ r ∈ clob n ++ [.x1, .x2, .x5, .x16, .x17, .x19], r ∈ tcombClob n := by
      unfold tcombClob entryRegs selRegs combClob maskRegs clob acc; decide
    exact ((k₁.mono fun r hr => hcl c.n h7 r (List.mem_append_left _ hr)).trans
      (k₂.mono fun r hr => hcl c.n h7 r (List.mem_append_right _ hr))).trans K'
  · rw [show tcombW (GeneralSum.hcombCfg c nc) = slW c [RX, RY, RZ, TX, TY, TZ, EXPP, T0, T1, T2,
      T3, T4, T5, DX, DY, DZ, TMP] ++ [(bitsAt c.n 0 + 14 * nc, 8 * (GeneralSum.hcombCfg c nc).zw)] from rfl,
      hzw_eq] at U'
    refine Unch.cover (U₂.trans U') fun w hw => ?_
    rw [combPW, tcombW_eq]
    obtain hsl : ∀ i ∈ [RX, RY, RZ, TX, TY, TZ, EXPP, T0, T1, T2, T3, T4, T5, DX, DY, DZ, TMP],
        ∃ w' ∈ slW c [RX, RY, RZ, TX, TY, TZ, PT, T0, T1, T2, T3, T4, T5, DX, DY, DZ, TMP] ++
          [(bitsAt c.n 0 + 64 * c.n, 8 * c.combCfg.zw)] ++ slW c [EM, EXPP] ++
          [(4096, 4096), (bitsAt c.n 0, 64 * c.n + 64)],
        w'.1 ≤ c.sl i ∧ c.sl i + 8 * c.n ≤ w'.1 + w'.2 := by
      intro i hi
      refine ⟨(c.sl i, 8 * c.n), ?_, Nat.le_refl _, Nat.le_refl _⟩
      by_cases hE : i = EXPP
      · subst hE
        exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem (f := fun i => (c.sl i, 8 * c.n))
          (show EXPP ∈ [EM, EXPP] by decide)))
      · refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_map_of_mem (f := fun i => (c.sl i, 8 * c.n)) ?_)))
        exact (by decide : ∀ j ∈ [RX, RY, RZ, TX, TY, TZ, EXPP, T0, T1, T2, T3, T4, T5, DX, DY, DZ, TMP],
          j ≠ EXPP → j ∈ [RX, RY, RZ, TX, TY, TZ, PT, T0, T1, T2, T3, T4, T5, DX, DY, DZ, TMP]) i hi hE
    obtain hbt : ∀ o l, bitsAt c.n 0 ≤ o → o + l ≤ bitsAt c.n 0 + (64 * c.n + 64) →
        ∃ w' ∈ slW c [RX, RY, RZ, TX, TY, TZ, PT, T0, T1, T2, T3, T4, T5, DX, DY, DZ, TMP] ++
          [(bitsAt c.n 0 + 64 * c.n, 8 * c.combCfg.zw)] ++ slW c [EM, EXPP] ++
          [(4096, 4096), (bitsAt c.n 0, 64 * c.n + 64)],
        w'.1 ≤ o ∧ o + l ≤ w'.1 + w'.2 := fun o l h1 h2 =>
      ⟨(bitsAt c.n 0, 64 * c.n + 64), List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_singleton_self _)),
        h1, h2⟩
    rcases List.mem_append.mp hw with hw | hw <;> rcases List.mem_append.mp hw with hw | hw
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw
      exact hsl i ((by decide : ∀ j ∈ [T0, T1],
        j ∈ [RX, RY, RZ, TX, TY, TZ, EXPP, T0, T1, T2, T3, T4, T5, DX, DY, DZ, TMP]) i hi)
    · rw [List.mem_singleton.mp hw]; exact hbt _ _ (Nat.le_refl _) (by omega_arith)
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw
      exact hsl i hi
    · rw [List.mem_singleton.mp hw]; exact hbt _ _ (by omega_arith) (by omega_arith)
  · obtain hN1 : 1 ≤ 14 * nc := by omega_arith
    obtain eN : nc * (GeneralSum.hcombCfg c nc).w * 2 = 14 * nc := by
      show nc * 7 * 2 = 14 * nc; omega_arith
    rw [hHi_zero, eN, Nat.mod_mod, hc0, hamb_final hC hT.onP hT.dbl hT.ord hlt hnN hN1 hc.n_odd] at R'
    exact R'

end VG.Proof.Ecdsa.AArch64
