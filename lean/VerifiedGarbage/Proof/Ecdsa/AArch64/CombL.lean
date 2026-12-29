module

public import VerifiedGarbage.Impl.Ecdsa.AArch64.CombL
public import VerifiedGarbage.Proof.Ecdsa.AArch64.Main
public import VerifiedGarbage.Proof.Weierstrass.AArch64.TCombLoop
public import VerifiedGarbage.Proof.Weierstrass.HambTopBits
public import VerifiedGarbage.Proof.Ecdsa.Verify.AArch64.Points
import VerifiedGarbage.Proof.Weierstrass.HambFinal
import VerifiedGarbage.Proof.Ecdsa.AArch64.CombLays
public import VerifiedGarbage.Proof.Ecdsa.AArch64.GeneralComb
import VerifiedGarbage.Proof.Ecdsa.AArch64.Lays
import VerifiedGarbage.Proof.Ecdsa.AArch64.Layout
import VerifiedGarbage.Proof.Ecdsa.AArch64.SlotOps
import VerifiedGarbage.Proof.Ecdsa.AArch64.Stages
import VerifiedGarbage.Proof.Ecdsa.AArch64.Fixed
import VerifiedGarbage.Proof.Weierstrass.AArch64.AddConst
import VerifiedGarbage.Proof.Weierstrass.AArch64.Bits
import VerifiedGarbage.Proof.Weierstrass.TCombWords
import VerifiedGarbage.Proof.Weierstrass.WinJacMath
import VerifiedGarbage.Proof.Framework.Omega

/-!
# ECDSA on AArch64: the fixed-base comb of many rounds

`CombL.comb c w nc st r` computes `[k]G` (`combL_ok`): `k + c₀` and its bits, then `TCombCfg.combL_ok`'s
comb over the curve's table `c.tbl`. Its additions are exact for `k < n` by the curve's
`topDownOk` (`CombLOk.safe`).
-/

-- separate module: the brainpool curves' combs on AArch64, which import it, change far less often
-- than the generic comb's proof.

@[expose] public section

namespace VG.Proof.Ecdsa.AArch64

open VG VG.AArch64 VG.Impl.Mont.AArch64 VG.Impl.Mont VG.Impl.Weierstrass.AArch64 VG.Impl.Weierstrass
open VG.Impl.Ecdsa.AArch64 VG.Impl.Ecdsa.Verify.AArch64
open VG.Proof.Mont.AArch64 VG.Proof.Mont VG.Proof.Weierstrass.AArch64 VG.Proof.Weierstrass Spec.Weierstrass
open VG.Proof.Ecdsa.Verify.AArch64 (HFixed)

variable {c : VG.Impl.Ecdsa.AArch64.Cfg}

/-! ## The comb's configuration -/

theorem zwL (w nc st : Nat) : (CombL.cfgL c w nc st).zw = 0 := by
  show (w * (st * nc) - w * (st * nc) + 7) / 8 = 0; rw [Nat.sub_self]

/-- The comb's slots and table of bits (`w st nc` bytes at `bitsAt n 0`). -/
theorem layL (hc : BaseCfgOk c) {w nc st : Nat} (hw : 4 ≤ w ∧ w < 9) (hJ1 : 1 ≤ st * nc)
    (hN : w * (st * nc) ≤ 64 * c.n + 64) : TCombLay (CombL.cfgL c w nc st) (size c) := by
  have h7 := hc.n10
  have hb4 := bitsAt0_le c h7
  have hT : TCombLay (combNegAt c EXPP) (size c) := tcombLayAt hc (.inr rfl)
  have hC := hT.comb
  have hz := zwL (c := c) w nc st
  have hJ : (CombL.cfgL c w nc st).toComb.J = st * nc := by rw [TCombCfg.toComb_J]; rfl
  have hl : ∀ x ∈ [RX, RY, RZ, TX, TY, TZ, EXPP, T0, T1, T2, T3, T4, T5, DX, DY, DZ, TMP], x < 45 := by decide
  have hW : combW (CombL.cfgL c w nc st).toComb = slW c [RX, RY, RZ, TX, TY, TZ, EXPP, T0, T1, T2,
    T3, T4, T5, DX, DY, DZ, TMP] := rfl
  have h4 : 4 * (st * nc) ≤ w * (st * nc) := Nat.mul_le_mul_right _ hw.1
  obtain hH : 2 ^ (w - 1) ≤ 128 :=
    Nat.le_trans (Nat.pow_le_pow_right (by decide) (show w - 1 ≤ 7 by omega_arith)) (by decide)
  obtain hH' : 16 * c.n * 2 ^ (w - 1) ≤ 16 * 9 * 128 := Nat.mul_le_mul (by omega_arith) hH
  generalize hJJ : st * nc = J at *
  generalize hNN : w * J = N at *
  refine ⟨⟨hC.lay, hC.add, hC.ro, hC.nodup, ⟨by rw [hJ]; exact hJ1, by rw [hJ]; omega_arith⟩, ?_, hC.bits4, ?_⟩,
    hw, by show w * (st * nc) ≤ w * (st * nc); exact Nat.le_refl _, ?_,
    fun h => absurd h (by rw [hz]; decide), ?_, ?_, ?_, hT.n8, hT.n2, hT.e16, ?_⟩
  · rw [hJ]; show bitsAt c.n 0 + 4 * J ≤ size c; have := size_cases c; omega_arith
  · intro w hw
    rw [hW] at hw
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hw
    rw [hJ]
    exact sl_bits0 c (hl x hx) (by omega_arith)
  · rw [hz]; show bitsAt c.n 0 + w * (st * nc) + 8 * 0 ≤ size c; rw [hJJ, hNN]; have := size_cases c; omega_arith
  · show bitsAt c.n 0 + w * (st * nc) ≤ 4096; rw [hJJ, hNN]; omega_arith
  · intro w' hw'
    rw [hW] at hw'
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hw'
    rw [hz]
    show bitsAt c.n 0 + w * (st * nc) + 8 * 0 ≤ _ ∨ _
    rw [hJJ, hNN]
    exact sl_bits0 c (hl x hx) (L := N + 8 * 0) (by omega_arith)
  · intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact Or.inr (sl_below_bits c (i := MP) (by decide) 0 _)
    · rw [show combSlots (CombL.cfgL c w nc st).toComb = combSlots (combNegAt c EXPP).toComb from rfl,
        combAtSlots_eq] at hx
      obtain ⟨x, hx', rfl⟩ := List.mem_map.mp hx
      have : ∀ x ∈ [AP, BM, ZERO, RX, RY, RZ, TX, TY, TZ, EXPP, T0, T1, T2, T3, T4, T5, DX, DY, DZ],
        x < 45 ∧ x ≠ TMP := by decide
      exact Or.inr (sl_below_bits c (this x hx').1 0 _ (this x hx').2)
  · show 16 * c.n * 2 ^ (w - 1) ≤ 32768 ∧ 16 * c.n * 2 ^ (w - 1) < 65536
    constructor <;> omega_arith

theorem combAL (hc : BaseCfgOk c) (w nc st : Nat) : CombA (CombL.cfgL c w nc st).toComb where
  sl := (combAAt hc (.inr rfl)).sl
  mod := (combAAt hc (.inr rfl)).mod
  call f m' h := (combAAt hc (.inr rfl)).call f m' h

/-! ## What the curve gives the comb -/

/-- The comb of `st` rounds of `nc` combs of `w` teeth over `P` (`2 P = G`), its table `c.tbl`: what
`CombL.comb` needs of the curve. -/
structure CombLOk (c : Cfg) (w nc st r q : Nat) (P : Point c.C) : Prop where
  hamb : HambOk c.C P nc w st c.tbl
  w49 : 4 ≤ w ∧ w < 9
  nc1 : 1 ≤ nc
  st1 : 1 ≤ st
  sum : nc + st ≤ 4096
  ws : w * st < 65536
  /-- The bits within the `n + 1` words of `k + c₀`. -/
  N : nc * w * st < 64 * c.n + 64
  /-- `k + c₀` within the bits the comb reads. -/
  fit : CombL.c0 c w nc st r + c.C.n ≤ 2 ^ (nc * w * st)
  nle : c.C.n ≤ 2 ^ (nc * w * st)
  n8 : c.n ≤ 8
  /-- An entry's selection and negation leave `x21` alone. -/
  quiet : Quiet (CombL.cfgL c w nc st) .x21
  npr : IsPrime c.C.n
  /-- Every addition but the first, a load, is exact for `k < n`. -/
  safe : topDownOk c.C.n nc w st r q = true
  /-- The table in memory is `tcombWords`'s. -/
  words : c.words = none := by rfl

/-- The words of a table of `nc` rows of `H` entries. -/
theorem combWords_length_rows {nc H : Nat} (hl : c.tbl.length = nc)
    (hH : ∀ j < nc, (c.tbl.getD j []).length = H) (hw : c.words = none := by rfl) :
    c.combWords.length = nc * (H * (2 * c.n)) := by
  rw [Cfg.combWords, hw, Option.getD_none, tcombWords_length hl hH]

/-- What `CombL.comb` writes is among what a comb for the signature may write. -/
theorem combLW_cover {w nc st : Nat} (hN : w * (st * nc) ≤ 64 * c.n + 64) {base : Addr} {m m' : Mem}
    (U : Unch base (hPrepW c ++ tcombW (CombL.cfgL c w nc st)) m m') : Unch base (combPW c) m m' := by
  rw [show tcombW (CombL.cfgL c w nc st) = slW c [RX, RY, RZ, TX, TY, TZ, EXPP, T0, T1, T2,
    T3, T4, T5, DX, DY, DZ, TMP] ++ [(bitsAt c.n 0 + w * (st * nc), 8 * (CombL.cfgL c w nc st).zw)] from rfl,
    zwL] at U
  refine Unch.cover U fun w hw => ?_
  rw [combPW, tcombW_eq]
  obtain hsl : ∀ i ∈ [RX, RY, RZ, TX, TY, TZ, EXPP, T0, T1, T2, T3, T4, T5, DX, DY, DZ, TMP],
      ∃ w' ∈ slW c [RX, RY, RZ, TX, TY, TZ, PT, T0, T1, T2, T3, T4, T5, DX, DY, DZ, TMP] ++
        [(bitsAt c.n 0 + 64 * c.n, 8 * c.combCfg.zw)] ++ slW c [EM, EXPP, XM] ++
        [(bitsAt c.n 0, size c - bitsAt c.n 0), (bitsAt c.n 0, 64 * c.n + 64)],
      w'.1 ≤ c.sl i ∧ c.sl i + 8 * c.n ≤ w'.1 + w'.2 := by
    intro i hi
    refine ⟨(c.sl i, 8 * c.n), ?_, Nat.le_refl _, Nat.le_refl _⟩
    by_cases hE : i = EXPP
    · subst hE
      exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem (f := fun i => (c.sl i, 8 * c.n))
        (show EXPP ∈ [EM, EXPP, XM] by decide)))
    · refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_map_of_mem (f := fun i => (c.sl i, 8 * c.n)) ?_)))
      exact (by decide : ∀ j ∈ [RX, RY, RZ, TX, TY, TZ, EXPP, T0, T1, T2, T3, T4, T5, DX, DY, DZ, TMP],
        j ≠ EXPP → j ∈ [RX, RY, RZ, TX, TY, TZ, PT, T0, T1, T2, T3, T4, T5, DX, DY, DZ, TMP]) i hi hE
  obtain hbt : ∀ o l, bitsAt c.n 0 ≤ o → o + l ≤ bitsAt c.n 0 + (64 * c.n + 64) →
      ∃ w' ∈ slW c [RX, RY, RZ, TX, TY, TZ, PT, T0, T1, T2, T3, T4, T5, DX, DY, DZ, TMP] ++
        [(bitsAt c.n 0 + 64 * c.n, 8 * c.combCfg.zw)] ++ slW c [EM, EXPP, XM] ++
        [(bitsAt c.n 0, size c - bitsAt c.n 0), (bitsAt c.n 0, 64 * c.n + 64)],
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

/-! ## The comb computes `[k]G` -/

/-- What the comb's facts give the comb of `TCombLoop.lean`. -/
theorem CombLOk.hcomb (hc : BaseCfgOk c) (hC : Law c.C) {w nc st r q : Nat} {P : Point c.C}
    (h : CombLOk c w nc st r q P) : HCombL (CombL.cfgL c w nc st) c.C (size c) nc st P c.tbl := by
  have hN := h.N
  have hNN : w * (st * nc) = nc * w * st := by rw [← Nat.mul_assoc, Nat.mul_comm (w * st), Nat.mul_assoc]
  have hJ1 : 1 ≤ st * nc := Nat.mul_pos h.st1 h.nc1
  exact ⟨⟨layL hc h.w49 hJ1 (by omega_using [hNN, hN]), combAL hc w nc st, hC, hc.p_lt, rfl, h.ws, h.n8, combCfg_exy c⟩,
    ⟨h.hamb, unitMod_pow_two hc.p_odd _, mont_lt hc 1, (toM_cmont hc 1).trans rfl⟩,
    zDvd_of_ord hC h.hamb.onP h.hamb.ord (Window5.ne_inf_of_dbl h.hamb.dbl) h.npr, rfl, h.nc1, h.st1, h.sum, h.quiet⟩

/-- `k + c₀` and its bits, for `k` at slot `src`, then `loop`, which from what they leave computes the comb's sum
over the bits where its additions are exact: from any state with what it reads, writing only `k + c₀`'s slots, its
bits and the comb's slots (`hPrepW`, `tcombW`), which `combLW_cover` puts among what a signature's comb may write. -/
theorem combWithG_ok (hc : BaseCfgOk c) (hC : Law c.C) {w nc st r q : Nat} {P : Point c.C}
    (h : CombLOk c w nc st r q P) {loop : Prog isa}
    (hloop : ∀ {base : Addr} {T : Addr} {s : State} {B : Nat} {g : Prop}, Scr s base (size c) →
      ModOkA (CombL.cfgL c w nc st).M (size c) c.C.p s.mem base →
      HFixedL (CombL.cfgL c w nc st) c.C base (size c) s B T
        (tcombWords (CombL.cfgL c w nc st).M.n (2 ^ (64 * (CombL.cfgL c w nc st).M.n)) c.C.p c.tbl) →
      (g → SafeDown c.C B (CombL.cfgL c w nc st).w nc st) →
      WP isa loop s fun s' => KeepRegs (tcombClob (CombL.cfgL c w nc st).M.n) s s' ∧
        Unch base (tcombW (CombL.cfgL c w nc st)) s.mem s'.mem ∧
        ModOkA (CombL.cfgL c w nc st).M (size c) c.C.p s'.mem base ∧
        (∀ x ∈ [(CombL.cfgL c w nc st).A.x, (CombL.cfgL c w nc st).A.y, (CombL.cfgL c w nc st).A.z],
          wordsVal s'.mem base x (CombL.cfgL c w nc st).M.n < c.C.p) ∧
        (g → Rep c.C (tmv c.C (CombL.cfgL c w nc st).M.n base s' (CombL.cfgL c w nc st).A.x)
          (tmv c.C (CombL.cfgL c w nc st).M.n base s' (CombL.cfgL c w nc st).A.y)
          (tmv c.C (CombL.cfgL c w nc st).M.n base s' (CombL.cfgL c w nc st).A.z)
          (zmul (hHi B (CombL.cfgL c w nc st).w st nc 0) P)))
    {src : Nat} (hsrc : src < 45) (hsrcT : src ≠ TMP) (hsrc01 : src ∉ [T0, T1])
    {base : Addr} {k : Nat} {T : Addr} {s : State} (hs : Scr s base (size c))
    (hm : ModOkA c.combCfg.M (size c) c.C.p s.mem base) (hf : HFixed c base s T)
    (hkK : wordsVal s.mem base (c.sl src) c.n = k) :
    WP isa (CombL.combWith c src w nc st r loop) s fun s' =>
      KeepRegs (tcombClob c.combCfg.M.n) s s' ∧
      Unch base (hPrepW c ++ tcombW (CombL.cfgL c w nc st)) s.mem s'.mem ∧
      ModOkA c.combCfg.M (size c) c.C.p s'.mem base ∧
      (∀ x ∈ [c.combCfg.A.x, c.combCfg.A.y, c.combCfg.A.z], wordsVal s'.mem base x c.combCfg.M.n < c.C.p) ∧
      (k < c.C.n → Rep c.C (tmv c.C c.combCfg.M.n base s' c.combCfg.A.x)
        (tmv c.C c.combCfg.M.n base s' c.combCfg.A.y) (tmv c.C c.combCfg.M.n base s' c.combCfg.A.z)
        (mul k (G c.C))) := by
  have h0 := hc.n0
  have h7 := hc.n10
  have hn := hs.nowrap
  have hb4 := bitsAt0_le c h7
  have hb0 := bitsAt_eq c 0
  have hsz := size_cases c
  have hN := h.N
  have hws := h.w49
  obtain hp0 : 0 < c.C.p := by have := hc.p_ge; omega_arith
  obtain hNZ : NeZero c.C.p := ⟨by omega_arith⟩
  obtain eT0 : c.sl T0 = 64 + 8 * c.n * 23 := sl_eq c T0
  obtain eT1 : c.sl T1 = 64 + 8 * c.n * 24 := sl_eq c T1
  obtain hsrcA : c.sl src + 8 * c.n ≤ c.sl T0 ∨ c.sl T1 + 8 * c.n ≤ c.sl src := by
    rcases apart_hPrepW (c := c) hsrc hsrc01 hsrcT (c.sl T0, 8 * c.n) (by simp [hPrepW]) with h | h
    · exact .inl h
    · rcases apart_hPrepW (c := c) hsrc hsrc01 hsrcT (c.sl T1, 8 * c.n) (by simp [hPrepW]) with h' | h'
      · rw [eT0, eT1] at *; omega_arith
      · exact .inr h'
  obtain hkl : k < 2 ^ (64 * c.n) := hkK ▸ wordsVal_lt s.mem base (c.sl src) c.n
  obtain hQ : 2 ^ (nc * w * st) * 2 ≤ 2 ^ (64 * (c.n + 1)) := by
    rw [← Nat.pow_succ]; exact Nat.pow_le_pow_right (by decide) (by omega_arith)
  obtain hRQ : 2 ^ (64 * c.n) * 2 ≤ 2 ^ (64 * (c.n + 1)) := by
    rw [← Nat.pow_succ]; exact Nat.pow_le_pow_right (by decide) (by omega_arith)
  obtain hn1 : 0 < c.C.n := by have := hc.n_odd; omega_using [this]
  have hfit := h.fit
  unfold CombL.combWith
  -- `k + c₀` in `T0`'s and `T1`'s slots.
  refine WP.seq (WP.mono_syms (addConst_ok hs (n := c.n) (src := c.sl src) (dst := c.sl T0)
    (c := CombL.c0 c w nc st r) h0 h7 (sl_le c h7 hsrc) (by omega_arith) (sl_mod8 c _) (sl_mod8 c _)
    (by rcases hsrcA with h | h
        · exact .inl h
        · right; rw [eT0]; rw [eT1] at h; omega_arith) (by omega_using [hfit, hQ, hn1])
    (by rw [hkK]; omega_using [hfit, hQ, hRQ, hkl, hn1]))
    fun s₁ ⟨e₁, k₁, O₁⟩ sy₁ => ?_)
  obtain hs₁ := hs.of_keepRegs k₁ (x0_not_clob _)
  -- Its bits at `bitsAt n 0`.
  refine WP.seq (WP.mono_syms (bits_ok hs₁ (n := c.n + 1) (src := c.sl T0) (dst := bitsAt c.n 0) (by omega_arith)
    (by omega_arith) (by omega_arith) (by omega_arith) (by omega_arith) (by omega_arith) (Or.inl (by omega_arith)))
    fun s₂ ⟨b₂, k₂, O₂⟩ sy₂ => ?_)
  obtain hs₂ := hs₁.of_keepRegs k₂ (by decide)
  rw [e₁, hkK] at b₂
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
  obtain hW₂ : ∀ w ∈ hPrepW c, w.1 + w.2 ≤ size c := by
    intro w hw
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.map_cons,
      List.map_nil] at hw
    rcases hw with (rfl | rfl) | rfl <;> dsimp only <;> omega_arith
  obtain hM₂ : ModOkA c.combCfg.M (size c) c.C.p s₂.mem base := hm.unch U₂ (fun w hw => by
    rcases apart_hPrepW (c := c) (i := MP) (by decide) (by decide) (by decide) w hw with h | h
    · exact .inl h
    · exact .inr h) hn
  obtain K₂ : KeepRegs (tcombClob c.combCfg.M.n) s s₂ := by
    have hcl : ∀ n < 10, ∀ r ∈ clob n ++ [.x1, .x2, .x5, .x16, .x17, .x19], r ∈ tcombClob n := by
      unfold tcombClob entryRegs selRegs combClob maskRegs clob acc; decide
    exact (k₁.mono fun r hr => hcl c.n h7 r (List.mem_append_left _ hr)).trans
      (k₂.mono fun r hr => hcl c.n h7 r (List.mem_append_right _ hr))
  have hNN : w * (st * nc) = nc * w * st := by rw [← Nat.mul_assoc, Nat.mul_comm (w * st), Nat.mul_assoc]
  have hcw : c.combWords = tcombWords c.n c.R c.C.p c.tbl := by rw [Cfg.combWords, h.words, Option.getD_none]
  have hTM := hf.tbl
  have hout := hf.out
  rw [hcw] at hTM hout
  -- What the comb reads.
  obtain hF : HFixedL (CombL.cfgL c w nc st) c.C base (size c) s₂ (k + CombL.c0 c w nc st r) T
      (tcombWords (CombL.cfgL c w nc st).M.n (2 ^ (64 * (CombL.cfgL c w nc st).M.n)) c.C.p c.tbl) := by
    refine ⟨?_, fun x hx => ?_, ?_, fun q hq => ?_, by rw [sy₂, sy₁]; exact hf.tsym,
      hTM.of_unch (by rw [k₂.rd, k₂.wr, k₁.rd, k₁.wr]) U₂ hW₂ hout, hout⟩
    · show toM c.C.p (2 ^ (64 * c.n)) (wordsVal s₂.mem base (c.sl AP) c.n) = _
      rw [hro AP (by decide)]; exact hf.a
    · simp only [combRo, TCombCfg.toComb, CombL.cfgL, GeneralSum.combCfg, Cfg.combCfg, Cfg.rcbSlots,
        List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact lt_of_eq_of_lt (hro AP (by decide)) (hf.ro_lt _ (by simp [combRo, TCombCfg.toComb, Cfg.combCfg, Cfg.rcbSlots]))
      · exact lt_of_eq_of_lt (hro BM (by decide)) (hf.ro_lt _ (by simp [combRo, TCombCfg.toComb, Cfg.combCfg, Cfg.rcbSlots]))
      · exact lt_of_eq_of_lt (hro ZERO (by decide)) (hf.ro_lt _ (by simp [combRo, TCombCfg.toComb, Cfg.combCfg, Cfg.rcbSlots]))
    · show wordsVal s₂.mem base (c.sl ZERO) c.n = 0
      rw [hro ZERO (by decide)]; exact hf.zero
    · change q < w * (st * nc) at hq
      rw [hNN] at hq
      change s₂.mem (off base (bitsAt c.n 0 + q)) = _
      exact b₂ q (by omega_arith)
  -- The comb.
  refine WP.mono (hloop (g := k < c.C.n) hs₂ hM₂ hF
      (fun h2 => safeDown_of_topDownOk hn1 hc.n_odd h.nc1 (by omega_using [hws]) h.st1 h.safe hfit h.nle h2))
    fun s' ⟨K', U', M', L', R'⟩ => ⟨K₂.trans K',
      U₂.trans U', M', L', fun hlt => ?_⟩
  have R'' := R' hlt
  change Rep _ _ _ _ (zmul (hHi _ w st nc 0) P) at R''
  have hB : k + CombL.c0 c w nc st r = k + r * c.C.n + (2 ^ (nc * w * st) - 1 - c.C.n) / 2 := by
    unfold CombL.c0; omega_using []
  rw [hHi_zero, hB, hamb_final_mod hC h.hamb.onP h.hamb.dbl h.hamb.ord (k := k) (by omega_using [hB, hfit, hlt])
    h.nle (Nat.mul_pos (Nat.mul_pos h.nc1 (by omega_using [hws])) h.st1) hc.n_odd (Nat.add_mul_mod_self_right ..)] at R''
  exact R''

/-- `combWithG_ok`'s comb of `k`'s slot is a comb for a signature. -/
theorem combWith_ok (hc : BaseCfgOk c) (hC : Law c.C) {w nc st r q : Nat} {P : Point c.C}
    (h : CombLOk c w nc st r q P) {loop : Prog isa}
    (hloop : ∀ {base : Addr} {T : Addr} {s : State} {B : Nat} {g : Prop}, Scr s base (size c) →
      ModOkA (CombL.cfgL c w nc st).M (size c) c.C.p s.mem base →
      HFixedL (CombL.cfgL c w nc st) c.C base (size c) s B T
        (tcombWords (CombL.cfgL c w nc st).M.n (2 ^ (64 * (CombL.cfgL c w nc st).M.n)) c.C.p c.tbl) →
      (g → SafeDown c.C B (CombL.cfgL c w nc st).w nc st) →
      WP isa loop s fun s' => KeepRegs (tcombClob (CombL.cfgL c w nc st).M.n) s s' ∧
        Unch base (tcombW (CombL.cfgL c w nc st)) s.mem s'.mem ∧
        ModOkA (CombL.cfgL c w nc st).M (size c) c.C.p s'.mem base ∧
        (∀ x ∈ [(CombL.cfgL c w nc st).A.x, (CombL.cfgL c w nc st).A.y, (CombL.cfgL c w nc st).A.z],
          wordsVal s'.mem base x (CombL.cfgL c w nc st).M.n < c.C.p) ∧
        (g → Rep c.C (tmv c.C (CombL.cfgL c w nc st).M.n base s' (CombL.cfgL c w nc st).A.x)
          (tmv c.C (CombL.cfgL c w nc st).M.n base s' (CombL.cfgL c w nc st).A.y)
          (tmv c.C (CombL.cfgL c w nc st).M.n base s' (CombL.cfgL c w nc st).A.z)
          (zmul (hHi B (CombL.cfgL c w nc st).w st nc 0) P))) :
    CombCorrect c (CombL.combWith c K w nc st r loop) := by
  intro base k T s hs hm hf hk
  refine WP.mono (combWithG_ok hc hC h hloop (src := K) (by decide) (by decide) (by decide) hs hm hf.hfixed hk.1)
    fun s' ⟨K', U', M', L', R'⟩ => ⟨K', combLW_cover ?_ U', M', L', fun _ => R'⟩
  rw [← Nat.mul_assoc, Nat.mul_comm (w * st), ← Nat.mul_assoc]
  exact Nat.le_of_lt h.N

theorem combL_ok (hc : BaseCfgOk c) (hC : Law c.C) {w nc st r q : Nat} {P : Point c.C}
    (h : CombLOk c w nc st r q P) : CombCorrect c (CombL.comb c w nc st r) :=
  combWith_ok hc hC h fun hs hM hF hsafe =>
    VG.Proof.Weierstrass.AArch64.combL_ok (h.hcomb hc hC) hs hM hF hsafe

end VG.Proof.Ecdsa.AArch64
