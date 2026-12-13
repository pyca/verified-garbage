module

public import VerifiedGarbage.Proof.Ecdsa.X86_64.CombGeneral
public import VerifiedGarbage.Proof.Weierstrass.X86_64.TCombHJP
public import VerifiedGarbage.Proof.Weierstrass.HambTop
import VerifiedGarbage.Proof.Ecdsa.X86_64.Fixed
import VerifiedGarbage.Proof.Ecdsa.X86_64.CombLays
public import VerifiedGarbage.Proof.Ecdsa.X86_64.MulBaseH
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Weierstrass.X86_64.AddConst
import VerifiedGarbage.Proof.Weierstrass.X86_64.Bits
import VerifiedGarbage.Proof.Framework.X86_64.Exec
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
import VerifiedGarbage.Proof.Weierstrass.X86_64.Unch
import VerifiedGarbage.Proof.Weierstrass.WinJacMath

/-!
# x86-64: the signed comb with XYZZ additions and a narrower top comb, for `[k]G`

`Cfg.gMulGT`: the full combs of `gtab` (`combCfgGT`) and the top comb of
`gtop` (`topCfg`), XYZZ additions, the doubling for any `a`. Their layouts
(`tcombLayGT`, `tcombLayGTop`) are those of one configuration at an offset into the
table of bits (`cfgAt`).
-/

@[expose] public section

namespace VG.Proof.Ecdsa.X86_64

open VG VG.X86_64 VG.Impl.Mont.X86_64 VG.Impl.Mont VG.Impl.Weierstrass.X86_64 VG.Impl.Weierstrass
open VG.Impl.Ecdsa.X86_64 VG.Impl.Ecdsa.X86_64.Cfg
open VG.Proof.Mont.X86_64 VG.Proof.Mont VG.Proof.Weierstrass VG.Proof.Weierstrass.X86_64
open Spec.Weierstrass

variable {c : Cfg}

/-- `combCfgGT`'s slots, `w` teeth, `J` combs, `kb` bytes of bits at `off` into the table of bits. -/
def cfgAt (c : Cfg) (d : CombData) (s w J kb off : Nat) (ts : String) (ap : Nat := AP)
    (fn : Option String := none) : TCombCfg :=
  { c.combCfgGT d s ap fn with w := w, J := J, kbytes := kb, bits := bitsAt c.n 0 + off, tsym := ts }

theorem combCfgGT_eq (c : Cfg) (d : CombData) (s ap : Nat) (fn : Option String) :
    c.combCfgGT d s ap fn = cfgAt c d s d.w (s * d.tbl.length) (d.w * (s * d.tbl.length)) 0 d.tsym ap fn := rfl

theorem topCfg_eq (c : Cfg) (d : CombData) {s : Nat} (hs : 1 ≤ s) (t : Nat) (ts : String) (ap : Nat)
    (fn : Option String) :
    (c.combCfgGT d s ap fn).topCfg s t ts = cfgAt c d s t s (t * s) (d.tbl.length * (d.w * s)) ts ap fn := by
  simp only [TCombCfg.topCfg, cfgAt, Cfg.combCfgGT, Cfg.combCfgG, Cfg.combCfg, bitsAt]
  rw [Nat.mul_div_cancel_left _ (by omega_using [hs])]

theorem combSlotsAt_eq (c : Cfg) (d : CombData) (s w J kb off : Nat) (ts : String) (ap : Nat)
    (fn : Option String) :
    combSlots (cfgAt c d s w J kb off ts ap fn).toComb = [ap, ap, ZERO, RX, RY,
      RZ, TX, TY, TZ, PT, T0, T1, T2, T3, T4, T5, DX, DY, DZ].map c.sl := rfl

theorem combWAt_eq (c : Cfg) (d : CombData) (s w J kb off : Nat) (ts : String) (ap : Nat)
    (fn : Option String) :
    combW (cfgAt c d s w J kb off ts ap fn).toComb = combW (c.combCfg d).toComb := rfl

/-- The layout of `cfgAt`, its bits within `hPrep`'s table of `64 (n + 1)` bytes, `a R mod p`
at the setup's `AP` or at `EM`. -/
theorem tcombLayAt (hc : BaseCfgOk c) {d : CombData} {s w J kb off ap : Nat} {ts : String}
    {fn : Option String} (hap : ap = AP ∨ ap = EM) (hn8 : c.n ≤ 8) (hw : 1 ≤ w ∧ w < 9) (hkb : kb ≤ w * J) (hJ : 1 ≤ J ∧ J ≤ 4096)
    (hfit : off + 4 * J ≤ 64 * c.n + 64) (hfitk : off + kb + 8 * ((w * J - kb + 7) / 8) ≤ 64 * c.n + 64) :
    TCombLay (cfgAt c d s w J kb off ts ap fn) size := by
  have hn := hc.n0
  have h7 := hc.n10
  obtain h9 : c.n ≠ 9 := by omega_arith
  have hb0 := bitsAt_eq c 0
  have hzw : (cfgAt c d s w J kb off ts ap fn).zw = (w * J - kb + 7) / 8 := rfl
  have hbits : (cfgAt c d s w J kb off ts ap fn).bits = bitsAt c.n 0 + off := rfl
  have hkbE : (cfgAt c d s w J kb off ts ap fn).kbytes = kb := rfl
  have hl : ∀ i ∈ [RX, RY, RZ, TX, TY, TZ, PT, T0, T1, T2, T3, T4, T5, DX, DY, DZ, TMP], i < 45 := by decide
  have hTMP := tmp_apart_hbits c h9
  refine ⟨⟨?_, rcbApart_of hn (lw := [T0, T1, T2, T3, T4, T5, DX, DY, DZ])
      (lr := [ap, ap, RX, RY, RZ, TX, TY, TZ]) rfl rfl (by rcases hap with rfl | rfl <;> decide)
      (by rcases hap with rfl | rfl <;> decide), ?_,
    map_sl_nodup hn (l := [RX, RY, RZ, TX, TY, TZ, PT, T0, T1, T2, T3, T4, T5, DX, DY, DZ]) (by decide),
    by rw [TCombCfg.toComb_J]; exact hJ, ?_, ?_, ?_⟩, hw, hkb, ?_, ?_, ?_, ⟨hn, by show c.n ≤ 14; omega_arith⟩, ?_, ?_⟩
  · exact lay_map hc rfl rfl rfl (l := [ap, ap, ZERO, RX, RY, RZ, TX, TY, TZ, PT, T0, T1, T2, T3,
      T4, T5, DX, DY, DZ]) (by rcases hap with rfl | rfl <;> decide)
  · exact map_sl_disj hn (l₁ := [ap, ap, ZERO])
      (l₂ := [RX, RY, RZ, TX, TY, TZ, PT, T0, T1, T2, T3, T4, T5, DX, DY, DZ])
      (by rcases hap with rfl | rfl <;> decide)
  · rw [TCombCfg.toComb_J]; show bitsAt c.n 0 + off + 4 * J ≤ 8192; rw [hb0]; omega_arith
  · show bitsAt c.n 0 + off + 3 < 4096; rw [hb0]; omega_arith
  · intro w' hw'
    rw [combWAt_eq, combW_eq] at hw'
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw'
    rw [TCombCfg.toComb_J]
    show bitsAt c.n 0 + off + 4 * J ≤ c.sl i ∨ c.sl i + 8 * c.n ≤ bitsAt c.n 0 + off
    by_cases hT : i = TMP
    · subst hT
      rcases hTMP with h | h
      · exact Or.inr (by omega_arith)
      · exact Or.inl (by omega_arith)
    · have := sl_below_bits c (hl i hi) 0 0 (.inl hT); exact Or.inr (by omega_arith)
  · rw [hzw, hbits]; show bitsAt c.n 0 + off + kb + 8 * ((w * J - kb + 7) / 8) ≤ 8192; rw [hb0]; omega_arith
  · intro w' hw'
    rw [combWAt_eq, combW_eq] at hw'
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw'
    rw [hbits, hzw]
    by_cases hT : i = TMP
    · subst hT
      rcases hTMP with h | h
      · exact Or.inr (by dsimp only; omega_arith)
      · exact Or.inl (by dsimp only; omega_arith)
    · have := sl_below_bits c (hl i hi) 0 0 (.inl hT); exact Or.inr (by dsimp only; omega_arith)
  · intro x hx
    rw [hbits, hzw]
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · refine Or.inr ?_
      rw [Nat.add_assoc]; exact sl_below_bits c (i := MP) (by decide) 0 (off + kb)
    · rw [combSlotsAt_eq] at hx
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
      have : ∀ i ∈ [ap, ap, ZERO, RX, RY, RZ, TX, TY, TZ, PT, T0, T1, T2, T3, T4, T5, DX, DY, DZ],
        i < 45 := by rcases hap with rfl | rfl <;> decide
      refine Or.inr ?_
      rw [Nat.add_assoc]
      exact sl_below_bits c (this i hi) 0 (off + kb) (.inl fun h => by
        subst h; exact absurd hi (by rcases hap with rfl | rfl <;> decide))
  · show c.sl 21 = c.sl 20 + 8 * c.n
    simp (disch := sl_ne) only [sl_eq]; rw [Nat.mul_succ]; omega_using []
  · show 16 * c.n * 2 ^ (w - 1) < 2 ^ 31
    have : 2 ^ (w - 1) ≤ 2 ^ 7 := Nat.pow_le_pow_right (by decide) (by omega_arith)
    have : 16 * c.n * 2 ^ (w - 1) ≤ 16 * 9 * 2 ^ 7 := Nat.mul_le_mul (by omega_arith) this
    omega_arith

/-! ## The comb's facts, for the curve -/

/-- The signed comb of `d`'s full combs (over `P`, `2 P = G`) and a top comb of `t` teeth (its
row `rowT`, over `[2^(2 nf w)]P`), of `s` rounds: what `gMulGT` needs of the curve for the
scalars its last addition does not fail for. -/
structure HCombTBase (c : Cfg) (d : CombData) (s t : Nat) (rowT : List (Nat × Nat)) (P : Point c.C) : Prop where
  hamb : HambOk c.C P d.tbl.length d.w s d.tbl
  top : HRows c.C (zmul (2 ^ (2 * (d.tbl.length * d.w))) P) 1 t s [rowT]
  s2 : s = 2
  wb : 4 ≤ d.w ∧ d.w < 9
  tb : 1 ≤ t ∧ t < 9
  nc : 1 ≤ d.tbl.length ∧ d.tbl.length < 2 ^ 31
  /-- The bits, and the top comb's last digit, within the `n + 1` words of `k + c₀`. -/
  N : hcombNT d s t + 8 ≤ 64 * c.n + 64
  n2 : 2 ^ hcombNT d s t < 2 * c.C.n
  nle : c.C.n ≤ 2 ^ hcombNT d s t
  n8 : c.n ≤ 8
  npr : IsPrime c.C.n

/-- `HCombTBase`, and the last addition never fails: what `gMulGT` needs of the curve. -/
structure HCombTOk (c : Cfg) (d : CombData) (s t : Nat) (rowT : List (Nat × Nat)) (P : Point c.C) : Prop
    extends HCombTBase c d s t rowT P where
  /-- The last addition, of comb `0`'s digit `d` in round `0`, is of distinct points: `n ∤ k - d`. -/
  safe : ∀ k < c.C.n, ¬ (c.C.n : Int) ∣ ((k : Int) - hDig (k + c.hcombC0T d s t) d.w s 0 0)

theorem hcombNT_two (d : CombData) (t : Nat) : hcombNT d 2 t = 2 * (d.tbl.length * d.w + t) := by
  unfold Cfg.hcombNT
  rw [Nat.mul_add, Nat.mul_comm t 2, Nat.mul_comm d.w 2, Nat.mul_assoc, Nat.mul_comm d.w]

theorem tcombWGT_eq (c : Cfg) (d : CombData) (s ap : Nat) (fn : Option String) : tcombW (c.combCfgGT d s ap fn) = slW c [RX, RY, RZ, TX, TY,
    TZ, PT, T0, T1, T2, T3, T4, T5, DX, DY, DZ, TMP] ++
      [(bitsAt c.n 0 + d.w * (s * d.tbl.length), 8 * (c.combCfgGT d s ap fn).zw)] := rfl

theorem hzwGT_eq (c : Cfg) (d : CombData) (s ap : Nat) (fn : Option String) : (c.combCfgGT d s ap fn).zw = 0 := by
  show (d.w * (s * d.tbl.length) - d.w * (s * d.tbl.length) + 7) / 8 = 0
  rw [Nat.sub_self]

/-- `R = [k]G` by the signed comb with a top comb (`gMulGT`), from the bits of `k + c₀` at the
table of bits (the `N` it reads), `a R mod p` in `AP`, and its tables. -/
theorem gMulGT_okG (hc : BaseCfgOk c) (hC : Law c.C) {d : CombData} {st t : Nat} {tsT : String}
    {rowT : List (Nat × Nat)} {P : Point c.C} (hd : HCombTBase c d st t rowT P) {ap : Nat} {fn : Option String}
    (hapS : ap = AP ∨ ap = EM) {base : Addr} {s : State}
    (hs : Scr s base size) (hmp : wordsVal s.mem base (c.sl MP) c.n = c.C.p)
    (hz : wordsVal s.mem base (c.sl ZERO) c.n = 0) (hap : wordsVal s.mem base (c.sl ap) c.n = c.mont c.C.a)
    {k : Nat} (hb : ∀ q < hcombNT d st t, s.mem (off base (bitsAt c.n 0 + q)) =
      if (k + c.hcombC0T d st t).testBit q then 1 else 0)
    (hTM : TblMem s (s.syms d.tsym) (c.combWords d))
    (hout : ∀ i < (c.combWords d).length, ∀ b < 8,
      size ≤ ofs base (s.syms d.tsym + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 b))
    (hTMt : TblMem s (s.syms tsT) (tcombWords c.n c.R c.C.p [rowT]))
    (houtT : ∀ i < (tcombWords c.n c.R c.C.p [rowT]).length, ∀ b < 8,
      size ≤ ofs base (s.syms tsT + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 b))
    (hcw : c.colsH = false := by decide) :
    WP isa (c.gMulGT d st t tsT ap fn).inline s fun s' =>
      KeepRegs (powClob c.n) s s' ∧ Unch base (tcombW (c.combCfgGT d st ap fn)) s.mem s'.mem ∧
      ModOkW c.MP' size c.C.p s'.mem base ∧
      (∀ x ∈ [c.sl RX, c.sl RY, c.sl RZ], wordsVal s'.mem base x c.n < c.C.p) ∧
      (k < c.C.n → ¬ (c.C.n : Int) ∣ ((k : Int) - hDig (k + c.hcombC0T d st t) d.w st 0 0) →
        Rep c.C (tmv c.C c.n base s' (c.sl RX)) (tmv c.C c.n base s' (c.sl RY))
        (tmv c.C c.n base s' (c.sl RZ)) (mul k (G c.C))) := by
  rw [show c.combWords d = tcombWords c.n c.R c.C.p d.tbl by
    simp only [Cfg.combWords, hcw, Bool.false_eq_true, ↓reduceIte]] at hTM hout
  obtain rfl : st = 2 := hd.s2
  have hn := hs.nowrap
  have h7 := hc.n10
  have hp3 := hc.p_ge
  have hN := hd.N
  have hn8 := hd.n8
  have hw := hd.wb
  have ht := hd.tb
  have hnc := hd.nc
  have hb0 := bitsAt_eq c 0
  obtain hmont : ∀ x, c.mont x < c.C.p := fun x => Nat.mod_lt _ (by omega_arith)
  generalize hnf : d.tbl.length = nf at hnc hN
  have hNT := hcombNT_two d t
  rw [hnf] at hNT
  rw [hNT] at hN
  obtain hwnf : 4 * (2 * nf) ≤ d.w * (2 * nf) := Nat.mul_le_mul_right _ hw.1
  obtain e2 : d.w * (2 * nf) = 2 * (nf * d.w) := by rw [Nat.mul_left_comm, Nat.mul_comm d.w]
  obtain e3 : nf * (d.w * 2) = 2 * (nf * d.w) := by rw [Nat.mul_comm d.w 2, Nat.mul_left_comm]
  have hc0 : c.hcombC0T d 2 t = (2 ^ (2 * (nf * d.w + t)) - 1 - c.C.n) / 2 := by
    show (2 ^ hcombNT d 2 t - 1 - c.C.n) / 2 = _; rw [hNT]
  -- The layouts.
  obtain hL : TCombLay (c.combCfgGT d 2 ap fn) size := by
    rw [combCfgGT_eq, hnf]
    exact tcombLayAt hc hapS hn8 ⟨by omega_arith, hw.2⟩ (Nat.le_refl _) ⟨by omega_arith, by omega_arith⟩
      (by omega_arith) (by rw [Nat.sub_self]; omega_arith)
  obtain hLt : TCombLay ((c.combCfgGT d 2 ap fn).topCfg 2 t tsT) size := by
    rw [topCfg_eq c d (by decide) t tsT ap fn, hnf]
    exact tcombLayAt hc hapS hn8 ht (Nat.le_refl _) ⟨by decide, by decide⟩ (by omega_arith)
      (by rw [Nat.sub_self]; omega_arith)
  -- The constants.
  obtain hone : toM c.C.p (2 ^ (64 * c.n)) (c.mont 1) = 1 := by rw [toM_cmont hc]; rfl
  obtain hV : HVals (c.combCfgGT d 2 ap fn) c.C P nf 2 d.tbl :=
    ⟨hnf ▸ hd.hamb, unitMod_pow_two hc.p_odd _, mont_lt hc 1, hone⟩
  obtain hVt : HValsR ((c.combCfgGT d 2 ap fn).topCfg 2 t tsT) c.C (zmul (2 ^ (2 * (nf * d.w))) P) 1 2 [rowT] :=
    ⟨hnf ▸ hd.top, unitMod_pow_two hc.p_odd _, mont_lt hc 1, hone⟩
  obtain hDb : HDblOk (c.combCfgGT d 2 ap fn) c.C base s := ⟨fun h => Bool.noConfusion h, fun _ => by
    show toM c.C.p (2 ^ (64 * c.n)) (wordsVal s.mem _ (c.sl ap) c.n) = _
    rw [hap]; exact toM_cmont hc _⟩
  -- The fixed state.
  obtain hF : TCombFixedZ (c.combCfgGT d 2 ap fn) c.C base size s (k + c.hcombC0T d 2 t) (s.syms d.tsym)
      (tcombWords (c.combCfgGT d 2 ap fn).M.n (2 ^ (64 * (c.combCfgGT d 2 ap fn).M.n)) c.C.p d.tbl) := by
    refine ⟨fun x hx => ?_, hz, fun q hq => ?_, rfl, hTM, hout⟩
    · simp only [combRo, TCombCfg.toComb, Cfg.combCfgGT, Cfg.combCfgG, Cfg.combCfg, Cfg.rcbSlotsA,
        Cfg.rcbSlots, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact lt_of_eq_of_lt hap (hmont _)
      · exact lt_of_eq_of_lt hap (hmont _)
      · exact lt_of_eq_of_lt hz (by omega_arith)
    · change q < d.w * (2 * d.tbl.length) at hq
      rw [hnf] at hq
      exact hb q (by rw [hNT]; omega_arith)
  obtain hFT : TopFixedZ (c.combCfgGT d 2 ap fn) ((c.combCfgGT d 2 ap fn).topCfg 2 t tsT) base size s
      ((k + c.hcombC0T d 2 t) / 2 ^ (2 * (nf * d.w))) (s.syms tsT)
      (tcombWords (c.combCfgGT d 2 ap fn).M.n (2 ^ (64 * (c.combCfgGT d 2 ap fn).M.n)) c.C.p [rowT]) := by
    have hbT : ((c.combCfgGT d 2 ap fn).topCfg 2 t tsT).bits = bitsAt c.n 0 + 2 * (nf * d.w) := by
      rw [topCfg_eq c d (by decide) t tsT ap fn, hnf, ← e3]; rfl
    have hwJ : ((c.combCfgGT d 2 ap fn).topCfg 2 t tsT).w * ((c.combCfgGT d 2 ap fn).topCfg 2 t tsT).J = t * 2 := by
      rw [topCfg_eq c d (by decide) t tsT ap fn]; rfl
    refine ⟨fun q hq => ?_, fun q hq => ⟨fun w' hw' => ?_, ?_⟩, rfl, hTMt, houtT⟩
    · rw [hwJ] at hq
      rw [hbT, Nat.testBit_div_two_pow, show bitsAt c.n 0 + 2 * (nf * d.w) + q =
        bitsAt c.n 0 + (q + 2 * (nf * d.w)) by omega_arith]
      exact hb _ (by rw [hNT]; omega_arith)
    · rw [hwJ] at hq
      rw [hbT]
      rw [tcombWGT_eq, hzwGT_eq, hnf] at hw'
      simp only [List.mem_append, List.mem_singleton] at hw'
      rcases hw' with hw' | rfl
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw'
        obtain hl : ∀ i ∈ [RX, RY, RZ, TX, TY, TZ, PT, T0, T1, T2, T3, T4, T5, DX, DY, DZ, TMP], i < 45 := by
          decide
        by_cases hT : i = TMP
        · subst hT
          rcases tmp_apart_hbits c (by omega_arith) with h | h
          · exact Or.inr (by dsimp only; omega_arith)
          · exact Or.inl (by dsimp only; omega_arith)
        · have := sl_below_bits c (hl i hi) 0 0 (.inl hT); exact Or.inr (by dsimp only; omega_arith)
      · exact Or.inr (by dsimp only; omega_arith)
    · rw [hwJ] at hq; rw [hbT]; omega_arith
  -- The comb.
  refine WP.mono (combHJTV_ok (B := k + c.hcombC0T d 2 t) (nc := nf) (q := 2 * (nf * d.w))
      (g := k < c.C.n ∧ ¬ (c.C.n : Int) ∣ ((k : Int) - hDig (k + c.hcombC0T d 2 t) d.w 2 0 0))
      hL hLt hC (zDvd_of_ord hC hd.hamb.onP hd.hamb.ord (Window5.ne_inf_of_dbl hd.hamb.dbl) hd.npr) hV hVt hc.p_lt hDb hs (modP_of hc hmp) hF hFT (by rw [← hnf]; rfl) rfl
      (show d.w * 2 < 2 ^ 31 by omega_arith) (by omega_arith) (show c.n ≤ 10 by omega_arith) (by decide) hnc.1 hnc.2 ?_)
    fun s' ⟨K', U', M', L', R'⟩ => ⟨K', U', M', L', fun hlt hsf => ?_⟩
  · rintro ⟨hk, hg⟩
    rw [hc0] at hg ⊢
    exact (hsafeT_tsTop_k (by omega_arith) ht.1 hnc.1 (hNT ▸ hd.n2) (hNT ▸ hd.nle) hc.n_odd hk).1 hg
  · have R'' := R' ⟨hlt, hsf⟩
    change Rep _ _ _ _ (zmul (hHiT _ _ d.w t 2 nf _ 0) P) at R''
    rw [hc0, (hsafeT_tsTop_k (by omega_arith) ht.1 hnc.1 (hNT ▸ hd.n2) (hNT ▸ hd.nle) hc.n_odd hlt).2,
      ← total_k hlt (hNT ▸ hd.nle) hc.n_odd (by omega_arith),
      hamb_final hC hd.hamb.onP hd.hamb.dbl hd.hamb.ord hlt (hNT ▸ hd.nle) (by omega_arith) hc.n_odd] at R''
    exact R''

/-- `R = [k]G` by the signed comb with a top comb (`gMulGT`), from the bits of `k + c₀` at the
table of bits (the `N` it reads), `a R mod p` at `ap`, and its tables, for a curve whose last
addition never fails (`HCombTOk.safe`). -/
theorem gMulGT_ok (hc : BaseCfgOk c) (hC : Law c.C) {d : CombData} {st t : Nat} {tsT : String}
    {rowT : List (Nat × Nat)} {P : Point c.C} (hd : HCombTOk c d st t rowT P) {ap : Nat} {fn : Option String}
    (hapS : ap = AP ∨ ap = EM) {base : Addr} {s : State}
    (hs : Scr s base size) (hmp : wordsVal s.mem base (c.sl MP) c.n = c.C.p)
    (hz : wordsVal s.mem base (c.sl ZERO) c.n = 0) (hap : wordsVal s.mem base (c.sl ap) c.n = c.mont c.C.a)
    {k : Nat} (hb : ∀ q < hcombNT d st t, s.mem (off base (bitsAt c.n 0 + q)) =
      if (k + c.hcombC0T d st t).testBit q then 1 else 0)
    (hTM : TblMem s (s.syms d.tsym) (c.combWords d))
    (hout : ∀ i < (c.combWords d).length, ∀ b < 8,
      size ≤ ofs base (s.syms d.tsym + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 b))
    (hTMt : TblMem s (s.syms tsT) (tcombWords c.n c.R c.C.p [rowT]))
    (houtT : ∀ i < (tcombWords c.n c.R c.C.p [rowT]).length, ∀ b < 8,
      size ≤ ofs base (s.syms tsT + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 b))
    (hcw : c.colsH = false := by decide) :
    WP isa (c.gMulGT d st t tsT ap fn).inline s fun s' =>
      KeepRegs (powClob c.n) s s' ∧ Unch base (tcombW (c.combCfgGT d st ap fn)) s.mem s'.mem ∧
      ModOkW c.MP' size c.C.p s'.mem base ∧
      (∀ x ∈ [c.sl RX, c.sl RY, c.sl RZ], wordsVal s'.mem base x c.n < c.C.p) ∧
      (k < c.C.n → Rep c.C (tmv c.C c.n base s' (c.sl RX)) (tmv c.C c.n base s' (c.sl RY))
        (tmv c.C c.n base s' (c.sl RZ)) (mul k (G c.C))) :=
  WP.mono (gMulGT_okG (hcw := hcw) hc hC hd.toHCombTBase hapS hs hmp hz hap hb hTM hout hTMt houtT)
    fun _ ⟨K', U', M', L', R'⟩ => ⟨K', U', M', L', fun hlt => R' hlt (hd.safe k hlt)⟩

/-- `R = [k]G` by the signed comb with a top comb, for `k` in slot `src`: `k + c₀` and its
bits (`hPrepT`), then the comb (`gMulGT`), its tables the configuration's `gtab` and `gtop`. -/
theorem gMulHT_src (hc : BaseCfgOk c) (hC : Law c.C) {d : CombData} {st t : Nat} {tsT : String}
    {rowT : List (Nat × Nat)} {P : Point c.C} (hd : HCombTOk c d st t rowT P) (hcd : c.gtab = some d)
    (hct : c.gtop = some (tsT, rowT)) {src : Nat} (hsrc : src < 45) (hsT : src ≠ TMP)
    (hcw : c.colsH = false := by decide) :
    GMulSrc c (.seq (c.hPrepT d st t (c.sl src)) (c.gMulGT d st t tsT)) src := by
  intro s₀ base g s hs F htb hsc hrd hsy hu
  obtain ⟨hTM, hout⟩ := tbl_of_held_mem (gtab_mem_consts hcd) htb hsc hrd hu
  obtain ⟨hTMt, houtT⟩ := tbl_of_held_mem (gtop_mem_consts hct) htb hsc hrd hu
  rw [← hsy] at hTM hout hTMt houtT
  have h0 := hc.n0
  have h7 := hc.n10
  have hp3 := hc.p_ge
  have hN := hd.N
  have h8 := hd.n8
  have hn := hs.nowrap
  have hsz : size = 8192 := rfl
  obtain hWK : c.sl WK = 64 + 8 * c.n * 71 := sl_eq c WK
  obtain hsrcle := sl_le c h7 hsrc
  obtain hsrcWK := sl_lt c (show src < WK by unfold WK; omega_arith) (.inl hsT)
  have hb0 := bitsAt_eq c 0
  obtain hk := wordsVal_lt s.mem base (c.sl src) c.n
  obtain hXle : 2 ^ hcombNT d st t ≤ 2 ^ (64 * c.n) * 2 ^ 64 := by
    rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega_arith)
  obtain hP1 : 2 ^ (64 * (c.n + 1)) = 2 ^ (64 * c.n) * 2 ^ 64 := by rw [← Nat.pow_add, Nat.mul_succ]
  have hc0d : c.hcombC0T d st t = (2 ^ hcombNT d st t - 1 - c.C.n) / 2 := rfl
  obtain hsum : wordsVal s.mem base (c.sl src) c.n + c.hcombC0T d st t < 2 ^ (64 * (c.n + 1)) := by
    rw [hP1, hc0d]; omega_arith
  show WP isa (.seq (.seq (.block (WinCfg.addConst c.n (c.sl src) c.winK (c.hcombC0T d st t)))
    (bits c.winK (bitsAt c.n 0) (8 * (c.n + 1)))) (c.gMulGT d st t tsT).inline) s _
  -- `k + c₀` at `WK`.
  refine WP.seq (WP.seq (WP.mono_syms (addConst_ok hs (n := c.n) (src := c.sl src) (dst := c.sl WK)
    (c := c.hcombC0T d st t) h0 hsrcle (by omega_arith) (Or.inl hsrcWK) (by omega_arith) hsum)
    fun s₁ ⟨e₁, k₁, O₁⟩ sy₁ => ?_))
  obtain hs₁ := hs.of_keepRegs k₁ (by decide)
  -- Its bits at `bitsAt n 0`.
  refine WP.mono_syms (bits_ok hs₁ (n := c.n + 1) (src := c.sl WK) (dst := bitsAt c.n 0) (by omega_arith)
    (by omega_arith) (by omega_arith) (by omega_arith) (Or.inr (by omega_arith))) fun s₂ ⟨b₂, k₂, O₂⟩ sy₂ => ?_
  obtain hs₂ := hs₁.of_keepRegs k₂ (by decide)
  rw [e₁] at b₂
  obtain U₂ : Unch base [(c.sl WK, 8 * (c.n + 1)), (bitsAt c.n 0, 64 * (c.n + 1))] s.mem s₂.mem :=
    O₁.unch.trans O₂.unch
  obtain F₂ := F.unch h7 hn (W := [(c.sl WK, 8 * (c.n + 1)), (bitsAt c.n 0, 64 * (c.n + 1))]) (fun w hw => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact Or.inr (Nat.le_trans (Nat.le_add_right _ _) (sl_lt c (i := 12) (j := WK) (by decide)))
    · exact Or.inr (Nat.le_trans (Nat.le_add_right _ _) (sl_below_bits c (by decide) 0 _))) U₂
  obtain hsy₂ : s₂.syms = s.syms := by rw [sy₂, sy₁]
  obtain hTb : ∀ {T : Addr} {ws : List (BitVec 64)}, TblMem s T ws →
      (∀ i < ws.length, ∀ b < 8, size ≤ ofs base (T + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 b)) →
      TblMem s₂ T ws := fun hT ho =>
    hT.of_unch (by rw [k₂.rd, k₂.wr, k₁.rd, k₁.wr]) U₂ (fun w hw => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl <;> dsimp only <;> omega_arith) ho
  refine WP.mono (gMulGT_ok (hcw := hcw) hc hC hd (Or.inl rfl) hs₂ F₂.mp F₂.zero F₂.ap (k := wordsVal s.mem base (c.sl src) c.n)
      (fun q hq => b₂ q (by omega_arith)) (by rw [hsy₂]; exact hTb hTM hout) (by rw [hsy₂]; exact hout)
      (by rw [hsy₂]; exact hTb hTMt houtT) (by rw [hsy₂]; exact houtT))
    fun s' ⟨K', U', M', L', R'⟩ => ⟨?_, ?_, M', L', R'⟩
  · obtain c₁ : ∀ r ∈ [Reg.rax, .r8], r ∈ powClob c.n := by
      intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · simp [powClob, clob]
      · exact mem_powClob_of_clob (r8_mem_clob _)
    obtain c₂ : ∀ r ∈ [Reg.rax, .rdx, .rbx], r ∈ powClob c.n := by
      intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl <;> simp [powClob, clob]
    exact ((k₁.mono c₁).trans (k₂.mono c₂)).trans K'
  · rw [tcombWGT_eq, hzwGT_eq] at U'
    refine Unch.cover (U₂.trans U') fun w hw => ?_
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with (rfl | rfl) | hw | rfl
    · exact ⟨_, List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_singleton_self _)),
        Nat.le_refl _, Nat.le_refl _⟩
    · exact ⟨_, List.mem_append_right _ (List.mem_cons_self ..), Nat.le_refl _, by dsimp only; omega_arith⟩
    · have sub : ∀ i ∈ [RX, RY, RZ, TX, TY, TZ, PT, T0, T1, T2, T3, T4, T5, DX, DY, DZ, TMP],
          i ∈ [RX, RY, RZ, TX, TY, TZ, PT, T0, T1, T2, T3, T4, T5, DX, DY, DZ, TMP, EM] := by decide
      exact ⟨w, List.mem_append_left _ (List.map_subset _ sub hw), Nat.le_refl _, Nat.le_refl _⟩
    · refine ⟨_, List.mem_append_right _ (List.mem_cons_self ..), by dsimp only; omega_arith, ?_⟩
      obtain hkb : d.w * (st * d.tbl.length) ≤ hcombNT d st t := by
        unfold Cfg.hcombNT; rw [← Nat.mul_assoc]; omega_arith
      dsimp only; omega_arith

/-! ## `vg_<curve>_mul_base` with a top comb -/

/-- `vg_<curve>_mul_base`'s body with a top comb (`Cfg.mulBaseT`): `R = [k]G` for the scalar
`k < n` in `K`, the comb's last addition giving it but for the scalars of `c.hfix`, which set
it after; having written only `R`, the comb's slots, `DX`, `DY`, `EM` and the table of bits. -/
theorem mulBaseT_ok (hc : BaseCfgOk c) (hC : Law c.C) {d : CombData} {st : Nat}
    {top : String × List (Nat × Nat)} {P : Point c.C} (hd : HCombTBase c d st (topTeeth top.2) top.2 P)
    (hN64 : hcombNT d st (topTeeth top.2) ≤ 64 * c.n)
    (hfx : ∀ f ∈ c.hfix, f.1 < c.C.n ∧ f.2.1 < c.C.p ∧ f.2.2 < c.C.p ∧ mul f.1 (G c.C) = ptN c.C f.2)
    (hsafe : ∀ k < c.C.n, (∀ f ∈ c.hfix, f.1 ≠ k) →
      ¬ (c.C.n : Int) ∣ ((k : Int) - hDig (k + c.hcombC0T d st (topTeeth top.2)) d.w st 0 0))
    {base : Addr} {s : State} (hs : Scr s base size)
    (hmp : wordsVal s.mem base (c.sl MP) c.n = c.C.p) (hz : wordsVal s.mem base (c.sl ZERO) c.n = 0)
    (hTM : TblMem s (s.syms d.tsym) (c.combWords d))
    (hout : ∀ i < (c.combWords d).length, ∀ b < 8,
      size ≤ ofs base (s.syms d.tsym + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 b))
    (hTMt : TblMem s (s.syms top.1) (tcombWords c.n c.R c.C.p [top.2]))
    (houtT : ∀ i < (tcombWords c.n c.R c.C.p [top.2]).length, ∀ b < 8,
      size ≤ ofs base (s.syms top.1 + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 b))
    (hcw : c.colsH = false := by decide) :
    WP isa (c.mulBaseT d st top).inline s fun s' => KeepRegs (powClob c.n) s s' ∧
      Unch base (slW c [RX, RY, RZ, TX, TY, TZ, PT, T0, T1, T2, T3, T4, T5, DX, DY, DZ, TMP, EM] ++
        [(bitsAt c.n 0, 64 * c.n + 8)]) s.mem s'.mem ∧
      ModOkW c.MP' size c.C.p s'.mem base ∧
      (∀ x ∈ [c.sl RX, c.sl RY, c.sl RZ], wordsVal s'.mem base x c.n < c.C.p) ∧
      (wordsVal s.mem base (c.sl K) c.n < c.C.n → Rep c.C (tmv c.C c.n base s' (c.sl RX))
        (tmv c.C c.n base s' (c.sl RY)) (tmv c.C c.n base s' (c.sl RZ))
        (mul (wordsVal s.mem base (c.sl K) c.n) (G c.C))) := by
  have h0 := hc.n0
  have h7 := hc.n10
  have hp3 := hc.p_ge
  have hn := hs.nowrap
  generalize ht : topTeeth top.2 = t at hd hN64 hsafe
  obtain ⟨k, hk0⟩ : ∃ k, wordsVal s.mem base (c.sl K) c.n = k := ⟨_, rfl⟩
  rw [hk0]
  obtain hk : k < 2 ^ (64 * c.n) := hk0 ▸ wordsVal_lt s.mem base (c.sl K) c.n
  obtain hP1 : 2 ^ (64 * (c.n + 1)) = 2 ^ (64 * c.n) * 2 ^ 64 := by rw [← Nat.pow_add, Nat.mul_succ]
  have hc0d : c.hcombC0T d st t = (2 ^ hcombNT d st t - 1 - c.C.n) / 2 := rfl
  obtain hpN : 2 ^ hcombNT d st t ≤ 2 ^ (64 * c.n) := Nat.pow_le_pow_right (by decide) hN64
  obtain hc0 : c.hcombC0T d st t < 2 ^ (64 * c.n) := by rw [hc0d]; omega_arith
  obtain hDX : c.sl DX + 8 * (c.n + 1) ≤ c.sl DZ := by
    simp (disch := sl_ne) only [sl_eq]; simp only [DX, DZ]; omega_arith
  obtain hDZ := sl_lt c (i := DZ) (j := K) (by decide)
  obtain hKle := sl_le c h7 (i := K) (by decide)
  obtain hbl := bitsAt_le c h7 (j := 0) (by decide)
  show WP isa (.seq (.block (WinCfg.addConst c.n (c.sl K) (c.sl DX) (c.hcombC0T d st (topTeeth top.2))))
    (.seq (bits (c.sl DX) (bitsAt c.n 0) (8 * c.n)) (.seq (.block (setConst c.n (c.sl EM) (c.mont c.C.a)))
    (.seq (c.gMulGT d st (topTeeth top.2) top.1 EM (some c.mulBaseCurve)).inline
      (.block (c.hfix.flatMap c.hfixOne)))))) s _
  rw [ht]
  -- `k + c₀` into `DX`.
  refine WP.seq (WP.mono_syms (addConst_ok hs (n := c.n) (src := c.sl K) (dst := c.sl DX)
    (c := c.hcombC0T d st t) h0 hKle (by omega_arith) (Or.inr (by omega_arith)) (by omega_arith)
    (by rw [hk0]; omega_arith)) fun s₁ ⟨e₁, k₁, O₁⟩ sy₁ => ?_)
  obtain hs₁ := hs.of_keepRegs k₁ (by decide)
  rw [hk0] at e₁
  -- Its low words' bits.
  refine WP.seq (WP.mono_syms (bits_ok hs₁ (n := c.n) (src := c.sl DX) (dst := bitsAt c.n 0) h0 (by omega_arith)
    (sl_le c h7 (by decide)) hbl (Or.inl (sl_below_bits c (i := DX) (by decide) 0 0 (.inl (by decide)))))
    fun s₂ ⟨b₂, k₂, O₂⟩ sy₂ => ?_)
  obtain hs₂ := hs₁.of_keepRegs k₂ (by decide)
  rw [wordsVal_low, e₁] at b₂
  -- `a R mod p` in `EM`.
  refine WP.seq (WP.mono_syms (setConst_ok hs₂ (n := c.n) (o := c.sl EM) (x := c.mont c.C.a)
    (sl_le c h7 (by decide)) (Nat.lt_trans (mont_lt hc _) hc.p_lt)) fun s₃ ⟨e₃, k₃, O₃⟩ sy₃ => ?_)
  obtain hs₃ := hs₂.of_keepRegs k₃ (by decide)
  obtain U₃ : Unch base ((slW c [DX, DY] ++ [(bitsAt c.n 0, 64 * c.n)]) ++ slW c [EM]) s.mem s₃.mem :=
    ((unch_DX h0 O₁.unch).trans O₂.unch).trans O₃.unch
  obtain ap₃ : ∀ {i}, i < 45 → i ∉ [DX, DY, EM, TMP] →
      ∀ w ∈ (slW c [DX, DY] ++ [(bitsAt c.n 0, 64 * c.n)]) ++ slW c [EM],
        c.sl i + 8 * c.n ≤ w.1 ∨ w.1 + w.2 ≤ c.sl i := by
    intro i hi hl
    refine apart_append (apart_append (apart_slW fun h' => hl ?_) fun w hw => ?_) (apart_slW fun h' => hl ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h' ⊢; omega_using [h']
    · rw [List.mem_singleton.mp hw]
      exact Or.inl (sl_below_bits c hi 0 0 (.inl fun e => hl (by rw [e]; decide)))
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h' ⊢; omega_using [h']
  obtain hmp₃ : wordsVal s₃.mem base (c.sl MP) c.n = c.C.p :=
    (sv_unch U₃ h7 hn (i := MP) (by decide) (ap₃ (by decide) (by decide))).trans hmp
  obtain hz₃ : wordsVal s₃.mem base (c.sl ZERO) c.n = 0 :=
    (sv_unch U₃ h7 hn (i := ZERO) (by decide) (ap₃ (by decide) (by decide))).trans hz
  obtain hk₃ : wordsVal s₃.mem base (c.sl K) c.n = k :=
    (sv_unch U₃ h7 hn (i := K) (by decide) (ap₃ (by decide) (by decide))).trans hk0
  obtain hU₃ : ∀ w ∈ (slW c [DX, DY] ++ [(bitsAt c.n 0, 64 * c.n)]) ++ slW c [EM], w.1 + w.2 ≤ size := by
    intro w hw
    rcases List.mem_append.mp hw with hw | hw
    · rcases List.mem_append.mp hw with hw | hw
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl <;> exact sl_le c h7 (by decide)
      · rw [List.mem_singleton.mp hw]; exact hbl
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw
      rw [List.mem_singleton.mp hi]; exact sl_le c h7 (by decide)
  obtain hrd₃ : s₃.rd = s.rd ∧ s₃.wr = s.wr := ⟨by rw [k₃.rd, k₂.rd, k₁.rd], by rw [k₃.wr, k₂.wr, k₁.wr]⟩
  obtain hsy₃ : s₃.syms = s.syms := by rw [sy₃, sy₂, sy₁]
  obtain hTM₃ : TblMem s₃ (s₃.syms d.tsym) (c.combWords d) := by
    rw [hsy₃]; exact hTM.of_unch (by rw [hrd₃.1, hrd₃.2]) U₃ hU₃ hout
  obtain hTMt₃ : TblMem s₃ (s₃.syms top.1) (tcombWords c.n c.R c.C.p [top.2]) := by
    rw [hsy₃]; exact hTMt.of_unch (by rw [hrd₃.1, hrd₃.2]) U₃ hU₃ houtT
  -- The comb, from the bits of `k + c₀` below `N ≤ 64 n`.
  refine WP.seq (WP.mono_syms (gMulGT_okG (hcw := hcw) hc hC hd (Or.inr rfl) (fn := some c.mulBaseCurve) hs₃ hmp₃ hz₃ e₃
    (k := k) (fun q hq => ?_) hTM₃ (by rw [hsy₃]; exact hout) hTMt₃ (by rw [hsy₃]; exact houtT))
    fun s₄ ⟨K₄, U₄, M₄, L₄, R₄⟩ sy₄ => ?_)
  · have hq' : q < 64 * c.n := Nat.lt_of_lt_of_le hq hN64
    rw [O₃.unch.byte (fun w hw => by
      rw [List.mem_singleton.mp hw]
      have := sl_below_bits c (i := EM) (by decide) 0 0 (.inl (by decide)); dsimp only; omega_arith)
      (by omega_arith), b₂ q hq', Nat.testBit_mod_two_pow, decide_eq_true hq', Bool.true_and]
  obtain hs₄ := hs₃.of_keepRegs K₄ (rdi_not_powClob _)
  rw [tcombWGT_eq, hzwGT_eq] at U₄
  obtain ap₄ : ∀ {i}, i < 45 → i ∉ [RX, RY, RZ, TX, TY, TZ, PT, T0, T1, T2, T3, T4, T5, DX, DY, DZ, TMP] →
      ∀ w ∈ slW c [RX, RY, RZ, TX, TY, TZ, PT, T0, T1, T2, T3, T4, T5, DX, DY, DZ, TMP] ++
        [(bitsAt c.n 0 + d.w * (st * d.tbl.length), 8 * 0)], c.sl i + 8 * c.n ≤ w.1 ∨ w.1 + w.2 ≤ c.sl i := by
    intro i hi hl
    refine apart_append (apart_slW hl) fun w hw => ?_
    rw [List.mem_singleton.mp hw]
    exact Or.inl (sl_below_bits c hi 0 _ (.inl fun e => hl (by rw [e]; decide)))
  obtain hk₄ : wordsVal s₄.mem base (c.sl K) c.n = k :=
    (sv_unch U₄ h7 hn (i := K) (by decide) (ap₄ (by decide) (by decide))).trans hk₃
  obtain hmp₄ : wordsVal s₄.mem base (c.sl MP) c.n = c.C.p :=
    (sv_unch U₄ h7 hn (i := MP) (by decide) (ap₄ (by decide) (by decide))).trans hmp₃
  refine WP.mono (hfixes_ok hc hC c.hfix hfx hs₄ hk₄ L₄
    (Q := ¬ (c.C.n : Int) ∣ ((k : Int) - hDig (k + c.hcombC0T d st t) d.w st 0 0)) R₄)
    fun s' ⟨k', U', L', R'⟩ => ⟨?_, ?_, ?_, L', ?_⟩
  · obtain c₁ : ∀ r ∈ [Reg.rax, .r8], r ∈ powClob c.n := by
      intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · simp [powClob, clob]
      · exact mem_powClob_of_clob (r8_mem_clob _)
    obtain c₂ : ∀ r ∈ [Reg.rax, .rdx, .rbx], r ∈ powClob c.n := by
      intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl <;> simp [powClob, clob]
    obtain c₅ : ∀ r ∈ [Reg.rax, .r8, .rcx, .rdx], r ∈ powClob c.n := by
      intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · simp [powClob, clob]
      · exact mem_powClob_of_clob (r8_mem_clob _)
      · simp [powClob, clob]
      · simp [powClob, clob]
    exact ((((k₁.mono c₁).trans (k₂.mono c₂)).trans
      (k₃.mono fun r hr => by rw [List.mem_singleton.mp hr]; simp [powClob, clob])).trans K₄).trans (k'.mono c₅)
  · refine Unch.cover (U₃.trans (U₄.trans U')) fun w hw' => ?_
    obtain sub : ∀ l : List Nat, (∀ i ∈ l, i ∈ [RX, RY, RZ, TX, TY, TZ, PT, T0, T1, T2, T3, T4, T5, DX, DY, DZ,
        TMP, EM]) → ∀ w ∈ slW c l, ∃ w' ∈ slW c [RX, RY, RZ, TX, TY, TZ, PT, T0, T1, T2, T3, T4, T5, DX, DY, DZ,
          TMP, EM] ++ [(bitsAt c.n 0, 64 * c.n + 8)], w'.1 ≤ w.1 ∧ w.1 + w.2 ≤ w'.1 + w'.2 :=
      fun l hl w hw => ⟨w, List.mem_append_left _ (List.map_subset _ hl hw), Nat.le_refl _, Nat.le_refl _⟩
    obtain hwN : d.w * (st * d.tbl.length) ≤ 64 * c.n := by
      have : hcombNT d st t = d.w * st * d.tbl.length + t * st := rfl
      rw [Nat.mul_assoc] at this; omega_arith
    rcases List.mem_append.mp hw' with h3 | h4
    · rcases List.mem_append.mp h3 with h3 | h3
      · rcases List.mem_append.mp h3 with h3 | h3
        · exact sub _ (by decide) w h3
        · rw [List.mem_singleton.mp h3]
          exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), Nat.le_refl _, by dsimp only; omega_arith⟩
      · exact sub _ (by decide) w h3
    · rcases List.mem_append.mp h4 with h4 | h4
      · rcases List.mem_append.mp h4 with h4 | h4
        · exact sub _ (by decide) w h4
        · rw [List.mem_singleton.mp h4]
          exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), by dsimp only; omega_arith,
            by dsimp only; omega_arith⟩
      · exact sub _ (by decide) w h4
  · exact modP_of hc ((sv_unch U' h7 hn (i := MP) (by decide) (apart_slW (by decide))).trans hmp₄)
  · intro hlt
    refine R' hlt ?_
    by_cases hx : ∃ f ∈ c.hfix, f.1 = k
    · exact .inr hx
    · exact .inl (hsafe k hlt fun f hf' e => hx ⟨f, hf', e⟩)

end VG.Proof.Ecdsa.X86_64
