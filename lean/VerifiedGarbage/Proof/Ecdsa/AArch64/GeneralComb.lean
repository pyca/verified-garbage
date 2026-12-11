module

public import VerifiedGarbage.Impl.Ecdsa.Verify.AArch64.Sum
public import VerifiedGarbage.Proof.Ecdsa.AArch64.CombLays
public import VerifiedGarbage.Proof.Ecdsa.AArch64.Main
public import VerifiedGarbage.Proof.Weierstrass.AArch64.TCombGeneral
public import VerifiedGarbage.Proof.Ecdsa.Verify.AArch64.Points
public import VerifiedGarbage.Proof.Ecdsa.Verify.AArch64.JacPrefix
import VerifiedGarbage.Proof.Ecdsa.AArch64.Lays
import VerifiedGarbage.Proof.Ecdsa.Verify.AArch64.SumAll
import VerifiedGarbage.Proof.Weierstrass.AArch64.AddConst
import VerifiedGarbage.Proof.Weierstrass.AArch64.Bits
import VerifiedGarbage.Proof.Weierstrass.AArch64.AddCall
import VerifiedGarbage.Proof.Weierstrass.AArch64.Comb
import VerifiedGarbage.Proof.Weierstrass.Law3
import VerifiedGarbage.Proof.Weierstrass.AArch64.Copy
import VerifiedGarbage.Proof.Ecdsa.AArch64.Fixed
import VerifiedGarbage.Proof.Ecdsa.AArch64.Padd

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

open VG.Proof.Ecdsa.Verify.AArch64 (HFixed GMulOk GMulCT GW)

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

/-- The comb's selections select. -/
theorem hselOk (hc : BaseCfgOk c) (hn8 : c.n ≤ 8) (nc : Nat) (pub : Bool) :
    TSelOk (GeneralSum.hcombCfg c nc) (GeneralSum.hsel c nc pub) := by
  have hT : TCombLay (combNegAt c EXPP) size := tcombLayAt hc (.inr rfl)
  unfold GeneralSum.hsel
  cases pub
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact @selectL_ok (GeneralSum.hcombCfg c nc) hn8 (combCfg_exy c)
  · exact @tselOk_block true (GeneralSum.hcombCfg c nc) hT.n8 hT.n2

/-- `k + c₀` and its bits (`hcombWith` before the comb): what the comb needs
(`TCombFixed`) for `B = (k + c₀) mod 2^N`. -/
theorem hprep_ok (hc : BaseCfgOk c) {nc : Nat} (hN : 14 * nc ≤ 64 * c.n + 64)
    {src : Nat} (hsrc : src = K ∨ src = XM) {base : Addr} {k : Nat} {T : Addr} {s : State}
    (hs : Scr s base size) (hm : ModOkA c.combCfg.M size c.C.p s.mem base)
    (hf : HFixed c base s T) (hk : sv c base s src = k) :
    WP isa (.block (WinCfg.addConst c.n (c.sl src) (c.sl T0) (GeneralSum.hcombC0 c nc))) s fun s₁ =>
      Scr s₁ base size ∧ s₁.sp = s.sp ∧ WP isa (bits (c.sl T0) (bitsAt c.n 0) (8 * (c.n + 1))) s₁ fun s₂ =>
        Scr s₂ base size ∧ KeepRegs (tcombClob c.combCfg.M.n) s s₂ ∧ Unch base (hPrepW c) s.mem s₂.mem ∧
        ModOkA c.combCfg.M size c.C.p s₂.mem base ∧
        TCombFixed (GeneralSum.hcombCfg c nc) c.C base size s₂ ((k + GeneralSum.hcombC0 c nc) % 2 ^ (14 * nc))
          T (tcombWords (GeneralSum.hcombCfg c nc).M.n (2 ^ (64 * (GeneralSum.hcombCfg c nc).M.n)) c.C.p c.tbl) := by
  replace hk : wordsVal s.mem base (c.sl src) c.n = k := hk
  have h0 := hc.n0
  have h7 := hc.n10
  have hn := hs.nowrap
  have hb4 := bitsAt0_le c h7
  have hb0 := bitsAt_eq c 0
  have hsz : size = 8192 := rfl
  obtain eT0 : c.sl T0 = 64 + 8 * c.n * 23 := sl_eq c T0
  obtain eT1 : c.sl T1 = 64 + 8 * c.n * 24 := sl_eq c T1
  obtain ⟨eK₁, eK₂⟩ : 64 + 8 * c.n * 31 ≤ c.sl src ∧ c.sl src ≤ 64 + 8 * c.n * 34 := by
    rcases hsrc with rfl | rfl
    · rw [sl_eq c K, show K = 31 from rfl]; constructor <;> omega_arith
    · rw [sl_eq c XM, show XM = 34 from rfl]; constructor <;> omega_arith
  obtain hkl : k < 2 ^ (64 * c.n) := hk ▸ wordsVal_lt s.mem base (c.sl src) c.n
  obtain hQ : 2 ^ (14 * nc) ≤ 2 ^ (64 * (c.n + 1)) := Nat.pow_le_pow_right (by decide) (by omega_arith)
  obtain hRQ : 2 ^ (64 * c.n) * 2 ≤ 2 ^ (64 * (c.n + 1)) := by
    rw [← Nat.pow_succ]; exact Nat.pow_le_pow_right (by decide) (by omega_arith)
  have hc0 : GeneralSum.hcombC0 c nc = (2 ^ (14 * nc) - 1 - c.C.n) / 2 := rfl
  -- `k + c₀` in `T0`'s and `T1`'s slots.
  refine WP.mono_syms (addConst_ok hs (n := c.n) (src := c.sl src) (dst := c.sl T0)
    (c := GeneralSum.hcombC0 c nc) h0 h7 (by omega_arith) (by omega_arith) (sl_mod8 c _) (sl_mod8 c _)
    (Or.inr (by omega_arith)) (by rw [hc0]; omega_arith) (by rw [hk, hc0]; omega_arith))
    fun s₁ ⟨e₁, k₁, O₁⟩ sy₁ => ?_
  obtain hs₁ := hs.of_keepRegs k₁ (x0_not_clob _)
  refine ⟨hs₁, k₁.sp, ?_⟩
  -- Its bits at `bitsAt n 0`.
  refine WP.mono_syms (bits_ok hs₁ (n := c.n + 1) (src := c.sl T0) (dst := bitsAt c.n 0) (by omega_arith)
    (by omega_arith) (by omega_arith) (by omega_arith) (by omega_arith) (by omega_arith) (Or.inl (by omega_arith)))
    fun s₂ ⟨b₂, k₂, O₂⟩ sy₂ => ?_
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
  refine ⟨hs₂, ?_, U₂, hM₂, ?_⟩
  · have hcl : ∀ n < 10, ∀ r ∈ clob n ++ [.x1, .x2, .x5, .x16, .x17, .x19], r ∈ tcombClob n := by
      unfold tcombClob entryRegs selRegs combClob maskRegs clob acc; decide
    exact (k₁.mono fun r hr => hcl c.n h7 r (List.mem_append_left _ hr)).trans
      (k₂.mono fun r hr => hcl c.n h7 r (List.mem_append_right _ hr))
  · refine ⟨?_, ?_, fun x hx => ?_, ?_, fun t ht => ?_, Nat.mod_lt _ (Nat.two_pow_pos _),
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

/-- `GeneralSum.hcombWith` computes `[k]G`, for tables of `nc` combs of the
signed comb over `P`, `2 P = G`, from a state where `R` holds, given that
`add` and `dbl` add (`HAddAt`) where the comb runs them: from its start, only
what it writes changed (`TCombFixed`, `Unch`), and `R`, which what `k + c₀`
and the comb write keep (`hRu`). -/
theorem hcombWith_ok (hc : BaseCfgOk c) (hC : Law c.C) (hn8 : c.n ≤ 8) {nc : Nat}
    {P : Point c.C} (hT : HambOk c.C P nc 7 2 c.tbl) (hnc : 2 ≤ nc) (hN : 14 * nc ≤ 64 * c.n + 64)
    (hnN : c.C.n ≤ 2 ^ (14 * nc)) {src : Nat} (hsrc : src = K ∨ src = XM) (pub : Bool)
    {add dbl : Prog isa} {R : Addr → State → Prop}
    (hRu : ∀ {base : Addr} {s t : State}, R base s →
      Unch base (hPrepW c ++ tcombW (GeneralSum.hcombCfg c nc)) s.mem t.mem → R base t)
    (hadd : ∀ {base : Addr} {s₀ : State} {B : Nat} {T : Addr} {ws : List (BitVec 64)} {t : State},
      TCombFixed (GeneralSum.hcombCfg c nc) c.C base size s₀ B T ws →
      Unch base (tcombW (GeneralSum.hcombCfg c nc)) s₀.mem t.mem → R base t →
      HAddAt (GeneralSum.hcombCfg c nc) c.C base size true add t)
    (hdbl : ∀ {base : Addr} {s₀ : State} {B : Nat} {T : Addr} {ws : List (BitVec 64)} {t : State},
      TCombFixed (GeneralSum.hcombCfg c nc) c.C base size s₀ B T ws →
      Unch base (tcombW (GeneralSum.hcombCfg c nc)) s₀.mem t.mem → R base t →
      HAddAt (GeneralSum.hcombCfg c nc) c.C base size false dbl t)
    {base : Addr} {k : Nat} {T : Addr} {s : State}
    (hs : Scr s base size) (hm : ModOkA c.combCfg.M size c.C.p s.mem base)
    (hf : HFixed c base s T)
    (hk : sv c base s src = k) (hR : R base s) :
    WP isa (GeneralSum.hcombWith c nc src pub add dbl) s fun s' =>
      KeepRegs (tcombClob c.combCfg.M.n) s s' ∧
      Unch base (hPrepW c ++ tcombW (GeneralSum.hcombCfg c nc)) s.mem s'.mem ∧
      ModOkA c.combCfg.M size c.C.p s'.mem base ∧
      (∀ x ∈ [c.combCfg.A.x,c.combCfg.A.y,c.combCfg.A.z],
        wordsVal s'.mem base x c.combCfg.M.n < c.C.p) ∧
      (k < c.C.n → Rep c.C (tmv c.C c.combCfg.M.n base s' c.combCfg.A.x)
        (tmv c.C c.combCfg.M.n base s' c.combCfg.A.y)
        (tmv c.C c.combCfg.M.n base s' c.combCfg.A.z) (mul k (G c.C))) ∧ R base s' := by
  unfold GeneralSum.hcombWith
  have h7 := hc.n10
  have hn := hs.nowrap
  have hc0 : GeneralSum.hcombC0 c nc = (2 ^ (14 * nc) - 1 - c.C.n) / 2 := rfl
  refine WP.seq (WP.mono (hprep_ok hc hN hsrc hs hm hf hk) fun s₁ h₁ =>
    WP.seq (WP.mono_syms h₁.2.2 fun s₂ ⟨hs₂, K₂, U₂, hM₂, hF⟩ _ => ?_))
  refine WP.mono (combH_ok (K := GeneralSum.hcombCfg c nc) ⟨hcombLay hc (by omega_arith) hN, hcombA hc nc, hC,
      hc.p_lt, rfl, by show 7 * 2 < 65536; decide, hn8, combCfg_exy c⟩ (hselOk hc hn8 nc pub) (hValsH hc hT) hs₂ hM₂ hF
      (fun t hU => hadd hF hU (hRu hR (U₂.trans hU))) (fun t hU => hdbl hF hU (hRu hR (U₂.trans hU)))
      (by show 14 * nc = 7 * (2 * nc); omega_arith) (by decide) hnc)
    fun s' ⟨K', U', M', L', R'⟩ => ⟨K₂.trans K', U₂.trans U', M', L', fun hlt => ?_, hRu hR (U₂.trans U')⟩
  · obtain hN1 : 1 ≤ 14 * nc := by omega_arith
    obtain eN : nc * (GeneralSum.hcombCfg c nc).w * 2 = 14 * nc := by
      show nc * 7 * 2 = 14 * nc; omega_arith
    rw [hHi_zero, eN, Nat.mod_mod, hc0, hamb_final hC hT.onP hT.dbl hT.ord hlt hnN hN1 hc.n_odd] at R'
    exact R'

/-- What `hcombWith` writes is among what a comb for the signature may write. -/
theorem hcombW_cover {nc : Nat} (hnc : 14 * nc ≤ 64 * c.n + 64) {base : Addr} {m m' : Mem}
    (U : Unch base (hPrepW c ++ tcombW (GeneralSum.hcombCfg c nc)) m m') : Unch base (combPW c) m m' := by
  rw [show tcombW (GeneralSum.hcombCfg c nc) = slW c [RX, RY, RZ, TX, TY, TZ, EXPP, T0, T1, T2,
    T3, T4, T5, DX, DY, DZ, TMP] ++ [(bitsAt c.n 0 + 14 * nc, 8 * (GeneralSum.hcombCfg c nc).zw)] from rfl,
    hzw_eq] at U
  refine Unch.cover U fun w hw => ?_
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

/-- The general addition adds where the comb runs it. -/
theorem hgenAt (hc : BaseCfgOk c) (hC : Law c.C) (ha : c.C.a ≠ 0) {nc : Nat} (h1 : 1 ≤ nc)
    (hN : 14 * nc ≤ 64 * c.n + 64) {base : Addr} {s₀ : State} {B : Nat} {T : Addr} {ws : List (BitVec 64)}
    (hF : TCombFixed (GeneralSum.hcombCfg c nc) c.C base size s₀ B T ws) {aff : Bool} {t : State}
    (hU : Unch base (tcombW (GeneralSum.hcombCfg c nc)) s₀.mem t.mem) :
    HAddAt (GeneralSum.hcombCfg c nc) c.C base size aff (GeneralSum.hgen c nc) t := by
  intro P Q hs hM hlt hP hQ hRA hRE _
  have hL := hcombLay hc h1 hN
  have hn := hs.nowrap
  obtain hro : ∀ x ∈ combRo (GeneralSum.hcombCfg c nc).toComb,
      wordsVal t.mem base x (GeneralSum.hcombCfg c nc).M.n =
        wordsVal s₀.mem base x (GeneralSum.hcombCfg c nc).M.n := fun x hx =>
    hU.wordsVal (tcombW_ro hL hx) (by
      have := hL.comb.lay.le x (combRo_slots x hx)
      have e : (GeneralSum.hcombCfg c nc).toComb.M.n = c.n := rfl
      have e' : (GeneralSum.hcombCfg c nc).M.n = c.n := rfl
      omega_using [hn, this, e, e'])
  obtain hlt' : ∀ x ∈ rcbR (GeneralSum.hcombCfg c nc).toComb.S (GeneralSum.hcombCfg c nc).toComb.A
      (GeneralSum.hcombCfg c nc).toComb.E, wordsVal t.mem base x (GeneralSum.hcombCfg c nc).M.n < c.C.p := by
    intro x hx
    simp only [rcbR, List.mem_cons, List.not_mem_nil, or_false, TCombCfg.toComb] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hro _ (by simp [combRo, TCombCfg.toComb])]; exact hF.ro_lt _ (by simp [combRo, TCombCfg.toComb])
    · rw [hro _ (by simp [combRo, TCombCfg.toComb])]; exact hF.ro_lt _ (by simp [combRo, TCombCfg.toComb])
    all_goals exact hlt _ (by simp)
  refine WP.mono (generalSum_ok hL.comb (hcombA hc nc) hc.p_lt (mont_lt hc _) (hsumOk hc ha nc) hs hM hlt')
    fun s' S' => ?_
  obtain ta : tmv c.C (GeneralSum.hcombCfg c nc).M.n base t (GeneralSum.hcombCfg c nc).S.a =
      Fin.ofNat c.C.p c.C.a := by
    show toM _ _ _ = _; rw [hro _ (by simp [combRo, TCombCfg.toComb])]; exact hF.a
  have hS := S'.val
  dsimp only [TCombCfg.toComb] at hS
  rw [ta, show toM c.C.p (2 ^ (64 * (GeneralSum.hcombCfg c nc).M.n)) (c.mont (3 * c.C.b)) = _
    from toM_cmont hc _] at hS
  exact ⟨S'.scr, S'.keep, S'.unch, S'.lt, hC.add hP hQ hRA hRE hS.symm⟩

/-- `GeneralSum.hcomb` computes `[k]G`, for tables of `nc` combs of the
signed comb over `P`, `2 P = G`. -/
theorem hcombCorrect (hc : BaseCfgOk c) (hC : Law c.C) (hn8 : c.n ≤ 8) (ha : c.C.a ≠ 0) {nc : Nat}
    {P : Point c.C} (hT : HambOk c.C P nc 7 2 c.tbl) (hnc : 2 ≤ nc) (hN : 14 * nc ≤ 64 * c.n + 64)
    (hnN : c.C.n ≤ 2 ^ (14 * nc)) : CombCorrect c (GeneralSum.hcomb c nc) := fun hs hm hf hk =>
  WP.mono (hcombWith_ok hc hC hn8 hT hnc hN hnN (.inl rfl) false (R := fun _ _ => True) (fun _ _ => trivial)
    (fun hF hU _ => hgenAt hc hC ha (by omega_arith) hN hF hU) (fun hF hU _ => hgenAt hc hC ha (by omega_arith) hN hF hU)
    hs hm hf.hfixed hk.1 trivial) fun _ ⟨K', U', M', L', R', _⟩ => ⟨K', hcombW_cover hN U', M', L', fun _ => R'⟩

/-! ## For `a = -3`: mixed additions by calls -/

/-- The comb's additions by calls of `f`, its slots laid out with `b`'s (`EM`). -/
theorem hAddOk (hc : BaseCfgOk c) (nc : Nat) {f : AddFn} (hpf : c.padd = some f) :
    AddOk (GeneralSum.hcombCfg c nc).M size (· ∈ combSlots (GeneralSum.hcombCfg c nc).toComb)
      (GeneralSum.hcombCfg c nc).S (GeneralSum.hcombCfg c nc).A (GeneralSum.hcombCfg c nc).E
      (GeneralSum.hcombCfg c nc).D (some f) := by
  rw [← hpf]
  exact addOk_of hc (by
    rw [show combSlots (GeneralSum.hcombCfg c nc).toComb = combSlots (combNegAt c EXPP).toComb from rfl,
      combAtSlots_eq]
    exact lay_map_em hc rfl rfl rfl (l := [AP, BM, ZERO, RX, RY, RZ, TX, TY, TZ, EXPP, T0, T1, T2, T3,
      T4, T5, DX, DY, DZ]) (by decide))

/-- What the comb's additions read and write is among its slots. -/
theorem hSlots {nc : Nat} : ∀ x ∈ rcbW (GeneralSum.hcombCfg c nc).S (GeneralSum.hcombCfg c nc).D ++
    rcbR (GeneralSum.hcombCfg c nc).S (GeneralSum.hcombCfg c nc).A (GeneralSum.hcombCfg c nc).E,
    x ∈ combSlots (GeneralSum.hcombCfg c nc).toComb := by
  intro x hx
  simp only [rcbW, rcbR, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
    or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl <;> comb_mem

/-- Where the comb runs its additions, from `TCombFixed` at its start and
only what it writes changed: what they read, `a` and `b`, is below `p`, and
`b` is `b`. -/
theorem hRo {nc : Nat} (hL : TCombLay (GeneralSum.hcombCfg c nc) size) {base : Addr} {s₀ : State} {B : Nat}
    {T : Addr} {ws : List (BitVec 64)} (hF : TCombFixed (GeneralSum.hcombCfg c nc) c.C base size s₀ B T ws)
    {t : State} (hU : Unch base (tcombW (GeneralSum.hcombCfg c nc)) s₀.mem t.mem) (hn : base.toNat + size ≤ 2 ^ 64) :
    (∀ x ∈ [(GeneralSum.hcombCfg c nc).S.a, (GeneralSum.hcombCfg c nc).S.b3],
      wordsVal t.mem base x (GeneralSum.hcombCfg c nc).M.n < c.C.p) ∧
    tmv c.C (GeneralSum.hcombCfg c nc).M.n base t (GeneralSum.hcombCfg c nc).S.b3 = Fin.ofNat c.C.p c.C.b := by
  obtain hro : ∀ x ∈ combRo (GeneralSum.hcombCfg c nc).toComb,
      wordsVal t.mem base x (GeneralSum.hcombCfg c nc).M.n =
        wordsVal s₀.mem base x (GeneralSum.hcombCfg c nc).M.n := fun x hx =>
    hU.wordsVal (tcombW_ro hL hx) (by
      have := hL.comb.lay.le x (combRo_slots x hx)
      have e : (GeneralSum.hcombCfg c nc).toComb.M.n = (GeneralSum.hcombCfg c nc).M.n := rfl
      omega_using [hn, this, e])
  refine ⟨fun x hx => ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · rw [hro _ (by simp [combRo, TCombCfg.toComb])]; exact hF.ro_lt _ (by simp [combRo, TCombCfg.toComb])
    · rw [hro _ (by simp [combRo, TCombCfg.toComb])]; exact hF.ro_lt _ (by simp [combRo, TCombCfg.toComb])
  · show toM _ _ _ = _; rw [hro _ (by simp [combRo, TCombCfg.toComb])]; exact hF.b

/-- `A + E` by `f`'s mixed addition (`hm3Add`, Algorithm 5) adds an entry
whose `Z` is one, where `b` is where `f` reads it. -/
theorem hm3AddAt (hc : BaseCfgOk c) (hC : Law c.C) (h3 : AM3 c.C) {nc : Nat} (h1 : 1 ≤ nc)
    (hN : 14 * nc ≤ 64 * c.n + 64) {f : AddFn}
    (hf : AddCallOkM (GeneralSum.hcombCfg c nc).M size (· ∈ combSlots (GeneralSum.hcombCfg c nc).toComb)
      (GeneralSum.hcombCfg c nc).S (GeneralSum.hcombCfg c nc).A (GeneralSum.hcombCfg c nc).E
      (GeneralSum.hcombCfg c nc).D f)
    {base : Addr} {s₀ : State} {B : Nat} {T : Addr} {ws : List (BitVec 64)}
    (hF : TCombFixed (GeneralSum.hcombCfg c nc) c.C base size s₀ B T ws) {t : State}
    (hU : Unch base (tcombW (GeneralSum.hcombCfg c nc)) s₀.mem t.mem)
    (hr : AddReady base (GeneralSum.hcombCfg c nc).M t.mem (GeneralSum.hcombCfg c nc).S (some f)) :
    HAddAt (GeneralSum.hcombCfg c nc) c.C base size true (GeneralSum.hm3Add c nc f) t := by
  intro P Q hs hM hlt hP hQ hRA hRE hz
  have hL := hcombLay hc h1 hN
  have hA := hcombA hc nc
  obtain ⟨hro, hb⟩ := hRo hL hF hU hs.nowrap
  obtain hlt' : ∀ x ∈ rcbR (GeneralSum.hcombCfg c nc).S (GeneralSum.hcombCfg c nc).A
      (GeneralSum.hcombCfg c nc).E, wordsVal t.mem base x (GeneralSum.hcombCfg c nc).M.n < c.C.p := by
    intro x hx
    simp only [rcbR, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hro _ (by simp)
    · exact hro _ (by simp)
    all_goals exact hlt _ (by simp)
  obtain hR : ∀ x ∈ rcbR (GeneralSum.hcombCfg c nc).S (GeneralSum.hcombCfg c nc).A (GeneralSum.hcombCfg c nc).E,
      x ∈ combSlots (GeneralSum.hcombCfg c nc).toComb := combSlots_rcbR (K := (GeneralSum.hcombCfg c nc).toComb)
  refine WP.mono (combCopyV_ok hL.comb hA hs (addPM_ok ⟨hA.sl, hA.mod, fun f m' h => (hA.call f m' h).1⟩
    (unitMod_pow_two hc.p_odd _) hL.comb.add hSlots hf
    (E := tmv c.C (GeneralSum.hcombCfg c nc).M.n base t) ⟨hs, hM, hR, hlt', fun _ _ => rfl⟩
    (fun x hx => hx) hr)) fun s' S' => ?_
  have hv := S'.val
  dsimp only [TCombCfg.toComb] at hv
  rw [hb] at hv
  rw [hz rfl] at hRE
  exact ⟨S'.scr, S'.keep.mono fun r hr => List.mem_cons_of_mem _ hr, S'.unch, S'.lt,
    hC.add3m h3 hP hQ hRA hRE hv.symm⟩

/-- `A + E` by `f` (`hm3Dbl`, Algorithm 4) adds, where `b` is where `f` reads it. -/
theorem hm3DblAt (hc : BaseCfgOk c) (hC : Law c.C) (h3 : AM3 c.C) {nc : Nat} (h1 : 1 ≤ nc)
    (hN : 14 * nc ≤ 64 * c.n + 64) {f : AddFn} (hpf : c.padd = some f)
    {base : Addr} {s₀ : State} {B : Nat} {T : Addr} {ws : List (BitVec 64)}
    (hF : TCombFixed (GeneralSum.hcombCfg c nc) c.C base size s₀ B T ws) {aff : Bool} {t : State}
    (hU : Unch base (tcombW (GeneralSum.hcombCfg c nc)) s₀.mem t.mem)
    (hr : AddReady base (GeneralSum.hcombCfg c nc).M t.mem (GeneralSum.hcombCfg c nc).S (some f)) :
    HAddAt (GeneralSum.hcombCfg c nc) c.C base size aff (GeneralSum.hm3Dbl c nc f) t := by
  intro P Q hs hM hlt hP hQ hRA hRE _
  have hL := hcombLay hc h1 hN
  have hA := hcombA hc nc
  obtain ⟨hro, hb⟩ := hRo hL hF hU hs.nowrap
  obtain hlt' : ∀ x ∈ rcbR (GeneralSum.hcombCfg c nc).toComb.S (GeneralSum.hcombCfg c nc).toComb.A
      (GeneralSum.hcombCfg c nc).toComb.E, wordsVal t.mem base x (GeneralSum.hcombCfg c nc).M.n < c.C.p := by
    intro x hx
    simp only [rcbR, List.mem_cons, List.not_mem_nil, or_false, TCombCfg.toComb] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hro _ (by simp)
    · exact hro _ (by simp)
    all_goals exact hlt _ (by simp)
  refine WP.mono (combSumWith_ok hL.comb hA hs hM hlt' (combSlots_rcbR (K := (GeneralSum.hcombCfg c nc).toComb))
    (combAdd_at hL.comb hA (unitMod_pow_two hc.p_odd _) (hAddOk hc nc hpf) hr)) fun s' S' => ?_
  have hv := S'.val
  dsimp only [TCombCfg.toComb] at hv
  rw [hb] at hv
  exact ⟨S'.scr, S'.keep.mono fun r hr => List.mem_cons_of_mem _ hr, S'.unch, S'.lt,
    hC.add3 h3 hP hQ hRA hRE hv.symm⟩

/-- `GeneralSum.hcombM3` computes `[k]G` for a curve with `a = -3` whose
complete additions are calls of `f`, given what a call of `f`'s mixed
addition needs of its code. -/
theorem hcombM3Correct (hc : BaseCfgOk c) (hC : Law c.C) (h3 : AM3 c.C) (hn8 : c.n ≤ 8) {nc : Nat}
    {P : Point c.C} (hT : HambOk c.C P nc 7 2 c.tbl) (hnc : 2 ≤ nc) (hN : 14 * nc ≤ 64 * c.n + 64)
    (hnN : c.C.n ≤ 2 ^ (14 * nc)) {f : AddFn} (hpf : c.padd = some f)
    (hvec : ∀ i ∈ instrs (f.codeM (GeneralSum.hcombCfg c nc).M (GeneralSum.hcombCfg c nc).S
      (GeneralSum.hcombCfg c nc).A (GeneralSum.hcombCfg c nc).E (GeneralSum.hcombCfg c nc).D),
      vclobbers i .v29 = false)
    (hpresV : (f.codeM (GeneralSum.hcombCfg c nc).M (GeneralSum.hcombCfg c nc).S
      (GeneralSum.hcombCfg c nc).A (GeneralSum.hcombCfg c nc).E (GeneralSum.hcombCfg c nc).D).allInstrs keepsV = true)
    (hnf : (f.codeM (GeneralSum.hcombCfg c nc).M (GeneralSum.hcombCfg c nc).S
      (GeneralSum.hcombCfg c nc).A (GeneralSum.hcombCfg c nc).E (GeneralSum.hcombCfg c nc).D).noFrames = true) :
    CombCorrect c (GeneralSum.hcombM3 c nc K false f) := by
  intro base k T s hs hm hf ⟨hk, _⟩
  have hpa := hAddOk hc nc hpf
  obtain hfm : AddCallOkM (GeneralSum.hcombCfg c nc).M size (· ∈ combSlots (GeneralSum.hcombCfg c nc).toComb)
      (GeneralSum.hcombCfg c nc).S (GeneralSum.hcombCfg c nc).A (GeneralSum.hcombCfg c nc).E
      (GeneralSum.hcombCfg c nc).D (GeneralSum.affFn f) :=
    ⟨hpa.lay, hpa.al, hpa.apart, hpa.n4, hpa.pres, hvec, hpresV, hnf⟩
  obtain hbAt : f.bAt = c.sl EM := padd_bAt hpf
  have h7 := hc.n10
  have hn := hs.nowrap
  unfold GeneralSum.hcombM3
  rw [hbAt]
  refine WP.seq (WP.mono_syms (copy_ok c.n hs (o := c.sl EM) (a := c.sl BM) (sl_le c h7 (by decide))
    (sl_le c h7 (by decide)) (sl_mod8 c EM) (sl_mod8 c BM)
    ((sl_apart c (i := EM) (j := BM) (by decide)).imp (fun h => by omega_using [h]) id))
    fun s₁ ⟨e₁, k₁, O₁⟩ sy₁ => ?_)
  obtain U₁ : Unch base (slW c [EM]) s.mem s₁.mem := fun x hx => O₁ x (hx _ (List.mem_singleton_self _))
  obtain hs₁ := hs.of_keepRegs k₁ (by decide)
  obtain svu : ∀ i, i < 45 → i ≠ EM → wordsVal s₁.mem base (c.sl i) c.n = wordsVal s.mem base (c.sl i) c.n :=
    fun i hi hne => sv_unch U₁ h7 hn hi (apart_slW (l := [EM]) (by simpa using hne))
  obtain tv : ∀ i, i < 45 → i ≠ EM → tmv c.C c.n base s₁ (c.sl i) = tmv c.C c.n base s (c.sl i) :=
    fun i hi hne => by show toM _ _ _ = toM _ _ _; rw [svu i hi hne]
  obtain hW₁ : ∀ w ∈ slW c [EM], w.1 + w.2 ≤ size := fun w hw => by
    rw [List.mem_singleton.mp hw]; exact sl_le c h7 (i := EM) (by decide)
  obtain hb := bitsAt0_le c h7
  obtain hf₁ : TCombFixed c.combCfg c.C base size s₁ k T c.combWords := by
    refine ⟨(tv AP (by decide) (by decide)).trans hf.a, (tv BM (by decide) (by decide)).trans hf.b,
      fun x hx => ?_, (svu ZERO (by decide) (by decide)).trans hf.zero, fun t ht => ?_, hf.k_lt,
      by rw [sy₁]; exact hf.tsym, TblMem.of_unch hf.tbl (by rw [k₁.rd, k₁.wr]) U₁ hW₁ hf.out, hf.out⟩
    · have := hf.ro_lt x hx
      simp only [combRo, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · show wordsVal s₁.mem base (c.sl AP) c.n < _; rw [svu AP (by decide) (by decide)]; exact this
      · show wordsVal s₁.mem base (c.sl BM) c.n < _; rw [svu BM (by decide) (by decide)]; exact this
      · show wordsVal s₁.mem base (c.sl ZERO) c.n < _; rw [svu ZERO (by decide) (by decide)]; exact this
    · have hk : c.combCfg.kbytes = 64 * c.n := rfl
      have hbits : c.combCfg.bits = bitsAt c.n 0 := rfl
      rw [hbits, U₁.byte (fun w hw => by
        rw [List.mem_singleton.mp hw]
        exact Or.inr (sl_below_bits c (i := EM) (by decide) 0 t)) (by omega_using [hb, ht, hk])]
      rw [← hbits]; exact hf.bits t ht
  obtain hm₁ : ModOkA c.combCfg.M size c.C.p s₁.mem base :=
    hm.unch U₁ (apart_slW (c := c) (i := MP) (l := [EM]) (by decide)) hn
  obtain hr₁ : AddReady base (GeneralSum.hcombCfg c nc).M s₁.mem (GeneralSum.hcombCfg c nc).S (some f) := by
    show wordsVal s₁.mem base f.bAt c.n = wordsVal s₁.mem base (c.sl BM) c.n
    rw [hbAt, e₁, svu BM (by decide) (by decide)]
  obtain hfar : ∀ {nc' : Nat}, AddFar (GeneralSum.hcombCfg c nc).M (GeneralSum.hcombCfg c nc).S
      (hPrepW c ++ tcombW (GeneralSum.hcombCfg c nc')) (some f) := by
    intro nc' w hw
    rw [hbAt]
    rw [show tcombW (GeneralSum.hcombCfg c nc') = slW c [RX, RY, RZ, TX, TY, TZ, EXPP, T0, T1, T2,
      T3, T4, T5, DX, DY, DZ, TMP] ++ [(bitsAt c.n 0 + 14 * nc', 8 * (GeneralSum.hcombCfg c nc').zw)] from rfl] at hw
    obtain hbits : ∀ i, i < 45 → i ≠ TMP → ∀ w ∈ [(bitsAt c.n 0 + 14 * nc', 8 * (GeneralSum.hcombCfg c nc').zw)],
        c.sl i + 8 * c.n ≤ w.1 ∨ w.1 + w.2 ≤ c.sl i := fun i hi hT w hw => by
      rw [List.mem_singleton.mp hw]; exact .inl (sl_below_bits c hi 0 _ hT)
    exact ⟨apart_append (apart_hPrepW (i := EM) (by decide) (by decide) (by decide))
        (apart_append (apart_slW (i := EM) (by decide)) (hbits EM (by decide) (by decide))) w hw,
      apart_append (apart_hPrepW (i := BM) (by decide) (by decide) (by decide))
        (apart_append (apart_slW (i := BM) (by decide)) (hbits BM (by decide) (by decide))) w hw⟩
  obtain hbS : (GeneralSum.hcombCfg c nc).S.b3 ∈ combSlots (GeneralSum.hcombCfg c nc).toComb := by comb_mem
  refine WP.mono (hcombWith_ok hc hC hn8 hT hnc hN hnN (.inl rfl) false
    (R := fun base t => AddReady base (GeneralSum.hcombCfg c nc).M t.mem (GeneralSum.hcombCfg c nc).S (some f))
    (fun hr hU => hr.unch hpa hbS (by decide) hU hfar)
    (fun hF hU hr => hm3AddAt hc hC h3 (by omega_arith) hN hfm hF hU hr)
    (fun hF hU hr => hm3DblAt hc hC h3 (by omega_arith) hN hpf hF hU hr)
    hs₁ hm₁ hf₁.hfixed (by rw [← hk]; exact svu K (by decide) (by decide)) hr₁)
    fun s' ⟨K', U', M', L', R', _⟩ => ⟨(k₁.mono fun r hr => ?_).trans K',
      (U₁.trans (hcombW_cover hN U')).mono fun w hw => ?_, M', L', fun _ => R'⟩
  · simp only [List.mem_singleton] at hr; subst hr; simp [tcombClob, combClob, maskRegs]
  · rcases List.mem_append.mp hw with hw | hw
    · rw [List.mem_singleton.mp hw, combPW]
      exact List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_self ..))
    · exact hw

/-- What `hcombWith` writes is among what the verification's `[u]G` may write. -/
theorem hcombW_GW {nc : Nat} (hnc : 14 * nc ≤ 64 * c.n + 64) {base : Addr} {m m' : Mem}
    (U : Unch base (hPrepW c ++ tcombW (GeneralSum.hcombCfg c nc)) m m') : Unch base (GW c) m m' := by
  rw [show tcombW (GeneralSum.hcombCfg c nc) = slW c [RX, RY, RZ, TX, TY, TZ, EXPP, T0, T1, T2,
    T3, T4, T5, DX, DY, DZ, TMP] ++ [(bitsAt c.n 0 + 14 * nc, 8 * (GeneralSum.hcombCfg c nc).zw)] from rfl,
    hzw_eq] at U
  refine Unch.cover U fun w hw => ?_
  obtain hbt : ∀ o l, bitsAt c.n 0 ≤ o → o + l ≤ bitsAt c.n 0 + (64 * c.n + 64) →
      ∃ w' ∈ GW c, w'.1 ≤ o ∧ o + l ≤ w'.1 + w'.2 := fun o l h1 h2 =>
    ⟨(bitsAt c.n 0, 64 * c.n + 64), List.mem_append_right _ (List.mem_singleton_self _), h1, h2⟩
  obtain hsl : ∀ i ∈ [RX, RY, RZ, TX, TY, TZ, EXPP, T0, T1, T2, T3, T4, T5, DX, DY, DZ, TMP],
      ∃ w' ∈ GW c, w'.1 ≤ c.sl i ∧ c.sl i + 8 * c.n ≤ w'.1 + w'.2 := fun i hi =>
    ⟨(c.sl i, 8 * c.n), List.mem_append_left _ (List.mem_map_of_mem (f := fun i => (c.sl i, 8 * c.n)) hi),
      Nat.le_refl _, Nat.le_refl _⟩
  rcases List.mem_append.mp hw with hw | hw <;> rcases List.mem_append.mp hw with hw | hw
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw
    exact hsl i ((by decide : ∀ j ∈ [T0, T1],
      j ∈ [RX, RY, RZ, TX, TY, TZ, EXPP, T0, T1, T2, T3, T4, T5, DX, DY, DZ, TMP]) i hi)
  · rw [List.mem_singleton.mp hw]; exact hbt _ _ (Nat.le_refl _) (by omega_arith)
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw
    exact hsl i hi
  · rw [List.mem_singleton.mp hw]; exact hbt _ _ (by omega_arith) (by omega_arith)

/-- The verification's `[u]G` for `a = -3`: Hamburg's comb of `u` in `XM`, its
entries read directly, its additions calls of `f` (`hcombWith`). -/
theorem hcombM3V_ok (hc : BaseCfgOk c) (hC : Law c.C) (h3 : AM3 c.C) (hn8 : c.n ≤ 8) {nc : Nat}
    {P : Point c.C} (hT : HambOk c.C P nc 7 2 c.tbl) (hnc : 2 ≤ nc) (hN : 14 * nc ≤ 64 * c.n + 64)
    (hnN : c.C.n ≤ 2 ^ (14 * nc)) {f : AddFn} (hpf : c.padd = some f)
    (hvec : ∀ i ∈ instrs (f.codeM (GeneralSum.hcombCfg c nc).M (GeneralSum.hcombCfg c nc).S
      (GeneralSum.hcombCfg c nc).A (GeneralSum.hcombCfg c nc).E (GeneralSum.hcombCfg c nc).D),
      vclobbers i .v29 = false)
    (hpresV : (f.codeM (GeneralSum.hcombCfg c nc).M (GeneralSum.hcombCfg c nc).S
      (GeneralSum.hcombCfg c nc).A (GeneralSum.hcombCfg c nc).E (GeneralSum.hcombCfg c nc).D).allInstrs keepsV = true)
    (hnf : (f.codeM (GeneralSum.hcombCfg c nc).M (GeneralSum.hcombCfg c nc).S
      (GeneralSum.hcombCfg c nc).A (GeneralSum.hcombCfg c nc).E (GeneralSum.hcombCfg c nc).D).noFrames = true) :
    GMulOk c (GeneralSum.hcombWith c nc XM true (GeneralSum.hm3Add c nc (GeneralSum.affFn f))
      (GeneralSum.hm3Dbl c nc f)) := by
  intro base T s hs hm hf hr
  have hpa := hAddOk hc nc hpf
  obtain hfm : AddCallOkM (GeneralSum.hcombCfg c nc).M size (· ∈ combSlots (GeneralSum.hcombCfg c nc).toComb)
      (GeneralSum.hcombCfg c nc).S (GeneralSum.hcombCfg c nc).A (GeneralSum.hcombCfg c nc).E
      (GeneralSum.hcombCfg c nc).D (GeneralSum.affFn f) :=
    ⟨hpa.lay, hpa.al, hpa.apart, hpa.n4, hpa.pres, hvec, hpresV, hnf⟩
  obtain hbAt : f.bAt = c.sl EM := padd_bAt hpf
  obtain hbS : (GeneralSum.hcombCfg c nc).S.b3 ∈ combSlots (GeneralSum.hcombCfg c nc).toComb := by comb_mem
  obtain hfar : AddFar (GeneralSum.hcombCfg c nc).M (GeneralSum.hcombCfg c nc).S
      (hPrepW c ++ tcombW (GeneralSum.hcombCfg c nc)) (some f) := by
    intro w hw
    rw [hbAt]
    rw [show tcombW (GeneralSum.hcombCfg c nc) = slW c [RX, RY, RZ, TX, TY, TZ, EXPP, T0, T1, T2,
      T3, T4, T5, DX, DY, DZ, TMP] ++ [(bitsAt c.n 0 + 14 * nc, 8 * (GeneralSum.hcombCfg c nc).zw)] from rfl] at hw
    obtain hbits : ∀ i, i < 45 → i ≠ TMP → ∀ w ∈ [(bitsAt c.n 0 + 14 * nc, 8 * (GeneralSum.hcombCfg c nc).zw)],
        c.sl i + 8 * c.n ≤ w.1 ∨ w.1 + w.2 ≤ c.sl i := fun i hi hT w hw => by
      rw [List.mem_singleton.mp hw]; exact .inl (sl_below_bits c hi 0 _ hT)
    exact ⟨apart_append (apart_hPrepW (i := EM) (by decide) (by decide) (by decide))
        (apart_append (apart_slW (i := EM) (by decide)) (hbits EM (by decide) (by decide))) w hw,
      apart_append (apart_hPrepW (i := BM) (by decide) (by decide) (by decide))
        (apart_append (apart_slW (i := BM) (by decide)) (hbits BM (by decide) (by decide))) w hw⟩
  rw [hpf] at hr ⊢
  exact WP.mono (hcombWith_ok hc hC hn8 hT hnc hN hnN (.inr rfl) true
    (R := fun base t => AddReady base (GeneralSum.hcombCfg c nc).M t.mem (GeneralSum.hcombCfg c nc).S (some f))
    (fun hr hU => hr.unch hpa hbS (by decide) hU hfar)
    (fun hF hU hr => hm3AddAt hc hC h3 (by omega_arith) hN hfm hF hU hr)
    (fun hF hU hr => hm3DblAt hc hC h3 (by omega_arith) hN hpf hF hU hr)
    hs hm hf rfl hr)
    fun s' ⟨K', U', M', L', R', r'⟩ => ⟨K', hcombW_GW hN U', M', L', R', r'⟩

/-- The verification's `[u]G` for `a = -3` (`hcombM3V_ok`'s) takes as long
from two states with the same `u` (`GMulCT`), given the taint checks of its
parts. -/
theorem hcombM3V_ct (hc : BaseCfgOk c) (hC : Law c.C) (h3 : AM3 c.C) (hn8 : c.n ≤ 8) {nc : Nat}
    {P : Point c.C} (hT : HambOk c.C P nc 7 2 c.tbl) (hnc : 2 ≤ nc) (hN : 14 * nc ≤ 64 * c.n + 64)
    {f : AddFn} (hpf : c.padd = some f)
    (hvec : ∀ i ∈ instrs (f.codeM (GeneralSum.hcombCfg c nc).M (GeneralSum.hcombCfg c nc).S
      (GeneralSum.hcombCfg c nc).A (GeneralSum.hcombCfg c nc).E (GeneralSum.hcombCfg c nc).D),
      vclobbers i .v29 = false)
    (hpresV : (f.codeM (GeneralSum.hcombCfg c nc).M (GeneralSum.hcombCfg c nc).S
      (GeneralSum.hcombCfg c nc).A (GeneralSum.hcombCfg c nc).E (GeneralSum.hcombCfg c nc).D).allInstrs keepsV = true)
    (hnf : (f.codeM (GeneralSum.hcombCfg c nc).M (GeneralSum.hcombCfg c nc).S
      (GeneralSum.hcombCfg c nc).A (GeneralSum.hcombCfg c nc).E (GeneralSum.hcombCfg c nc).D).noFrames = true)
    (hcA : ConstantTime isa (fun _ => True) (AArch64.Taint.Agree (Taint.ofRegs [.x0]))
      (.block (WinCfg.addConst c.n (c.sl XM) (c.sl T0) (GeneralSum.hcombC0 c nc))))
    (hcB : ConstantTime isa (fun _ => True) (AArch64.Taint.Agree (Taint.ofRegs [.x0]))
      (bits (c.sl T0) (bitsAt c.n 0) (8 * (c.n + 1))))
    (hcH : HPubChecks (GeneralSum.hcombCfg c nc) 2 (GeneralSum.hm3Add c nc (GeneralSum.affFn f))
      (GeneralSum.hm3Dbl c nc f)) :
    GMulCT c (GeneralSum.hcombWith c nc XM true (GeneralSum.hm3Add c nc (GeneralSum.affFn f))
      (GeneralSum.hm3Dbl c nc f)) := by
  intro base T s₁ s₂ t₁ t₂ s₁' s₂' ⟨hs₁, hs₂, hsp, hm₁, hm₂, hf₁, hf₂, hr₁, hr₂, hu⟩ e₁ e₂
  have hpa := hAddOk hc nc hpf
  obtain hfm : AddCallOkM (GeneralSum.hcombCfg c nc).M size (· ∈ combSlots (GeneralSum.hcombCfg c nc).toComb)
      (GeneralSum.hcombCfg c nc).S (GeneralSum.hcombCfg c nc).A (GeneralSum.hcombCfg c nc).E
      (GeneralSum.hcombCfg c nc).D (GeneralSum.affFn f) :=
    ⟨hpa.lay, hpa.al, hpa.apart, hpa.n4, hpa.pres, hvec, hpresV, hnf⟩
  obtain hbAt : f.bAt = c.sl EM := padd_bAt hpf
  obtain hbS : (GeneralSum.hcombCfg c nc).S.b3 ∈ combSlots (GeneralSum.hcombCfg c nc).toComb := by comb_mem
  obtain hfar : AddFar (GeneralSum.hcombCfg c nc).M (GeneralSum.hcombCfg c nc).S
      (hPrepW c ++ tcombW (GeneralSum.hcombCfg c nc)) (some f) := by
    intro w hw
    rw [hbAt]
    rw [show tcombW (GeneralSum.hcombCfg c nc) = slW c [RX, RY, RZ, TX, TY, TZ, EXPP, T0, T1, T2,
      T3, T4, T5, DX, DY, DZ, TMP] ++ [(bitsAt c.n 0 + 14 * nc, 8 * (GeneralSum.hcombCfg c nc).zw)] from rfl] at hw
    obtain hbits : ∀ i, i < 45 → i ≠ TMP → ∀ w ∈ [(bitsAt c.n 0 + 14 * nc, 8 * (GeneralSum.hcombCfg c nc).zw)],
        c.sl i + 8 * c.n ≤ w.1 ∨ w.1 + w.2 ≤ c.sl i := fun i hi hT w hw => by
      rw [List.mem_singleton.mp hw]; exact .inl (sl_below_bits c hi 0 _ hT)
    exact ⟨apart_append (apart_hPrepW (i := EM) (by decide) (by decide) (by decide))
        (apart_append (apart_slW (i := EM) (by decide)) (hbits EM (by decide) (by decide))) w hw,
      apart_append (apart_hPrepW (i := BM) (by decide) (by decide) (by decide))
        (apart_append (apart_slW (i := BM) (by decide)) (hbits BM (by decide) (by decide))) w hw⟩
  rw [hpf] at hr₁ hr₂
  have hu' : sv c base s₁ XM = sv c base s₂ XM := hu
  have hsel : TSelOk (GeneralSum.hcombCfg c nc) (.block (GeneralSum.hcombCfg c nc).selectPublic) := by
    have hT' : TCombLay (combNegAt c EXPP) size := tcombLayAt hc (.inr rfl)
    exact @tselOk_block true (GeneralSum.hcombCfg c nc) hT'.n8 hT'.n2
  let Fp : State → State → Prop := fun σ u => Scr u base size ∧ KeepRegs (tcombClob c.combCfg.M.n) σ u ∧
    Unch base (hPrepW c) σ.mem u.mem ∧ ModOkA c.combCfg.M size c.C.p u.mem base ∧
    TCombFixed (GeneralSum.hcombCfg c nc) c.C base size u ((sv c base s₂ XM + GeneralSum.hcombC0 c nc) % 2 ^ (14 * nc))
      T (tcombWords (GeneralSum.hcombCfg c nc).M.n (2 ^ (64 * (GeneralSum.hcombCfg c nc).M.n)) c.C.p c.tbl)
  have hct : RelCT isa (fun a b => a = s₁ ∧ b = s₂) (GeneralSum.hcombWith c nc XM true
      (GeneralSum.hm3Add c nc (GeneralSum.affFn f)) (GeneralSum.hm3Dbl c nc f)) fun _ _ => True := by
    unfold GeneralSum.hcombWith
    rw [show GeneralSum.hsel c nc true = .block (GeneralSum.hcombCfg c nc).selectPublic from rfl]
    refine RelCT.seq ((ct_rel hcA fun a b ⟨ea, eb⟩ => ⟨by rw [ea, eb]; exact hsp, fun r hr => by
        rw [List.mem_singleton.mp hr, ea, eb, hs₁.x0, hs₂.x0]⟩).wp
      (F₁ := fun (u : State) => Scr u base size ∧ u.sp = s₁.sp ∧ WP isa (bits (c.sl T0) (bitsAt c.n 0) (8 * (c.n + 1))) u (Fp s₁))
      (F₂ := fun (u : State) => Scr u base size ∧ u.sp = s₂.sp ∧ WP isa (bits (c.sl T0) (bitsAt c.n 0) (8 * (c.n + 1))) u (Fp s₂))
      fun a b ⟨ea, eb⟩ => by
        subst ea eb
        exact ⟨WP.mono (hprep_ok hc hN (.inr rfl) hs₁ hm₁ hf₁ hu') fun _ h => h,
          WP.mono (hprep_ok hc hN (.inr rfl) hs₂ hm₂ hf₂ rfl) fun _ h => h⟩) ?_
    refine RelCT.seq ((ct_rel hcB fun a b ⟨_, ⟨sa, pa, _⟩, ⟨sb, pb, _⟩⟩ =>
        ⟨pa.trans (hsp.trans pb.symm), fun r hr => by rw [List.mem_singleton.mp hr, sa.x0, sb.x0]⟩).wp
      (F₁ := Fp s₁) (F₂ := Fp s₂) fun a b ⟨_, ⟨_, _, wa⟩, ⟨_, _, wb⟩⟩ => ⟨wa, wb⟩) ?_
    intro a b ta tb a' b' ⟨_, fa, fb⟩ ea eb
    exact hcombPub_ct ⟨hcombLay hc (by omega_arith) hN, hcombA hc nc, hC, hc.p_lt, rfl,
        by show 7 * 2 < 65536; decide, hn8, combCfg_exy c⟩ hsel hcH (hValsH hc hT) fa.1 fb.1 fa.2.2.2.1 fb.2.2.2.1
      fa.2.2.2.2 fb.2.2.2.2 (fa.2.1.sp.trans (hsp.trans fb.2.1.sp.symm))
      (fun t hU => hm3AddAt hc hC h3 (by omega_arith) hN hfm fa.2.2.2.2 hU
        (hr₁.unch hpa hbS (by decide) (fa.2.2.1.trans hU) hfar))
      (fun t hU => hm3AddAt hc hC h3 (by omega_arith) hN hfm fb.2.2.2.2 hU
        (hr₂.unch hpa hbS (by decide) (fb.2.2.1.trans hU) hfar))
      (fun t hU => hm3DblAt hc hC h3 (by omega_arith) hN hpf fa.2.2.2.2 hU
        (hr₁.unch hpa hbS (by decide) (fa.2.2.1.trans hU) hfar))
      (fun t hU => hm3DblAt hc hC h3 (by omega_arith) hN hpf fb.2.2.2.2 hU
        (hr₂.unch hpa hbS (by decide) (fb.2.2.1.trans hU) hfar))
      (by show 14 * nc = 7 * (2 * nc); omega_arith) (by decide) hnc _ _ _ _ _ _ ⟨rfl, rfl⟩ ea eb
  exact hct _ _ _ _ _ _ ⟨rfl, rfl⟩ e₁ e₂

end VG.Proof.Ecdsa.AArch64
