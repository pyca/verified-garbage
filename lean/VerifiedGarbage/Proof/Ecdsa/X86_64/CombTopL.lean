module

public import VerifiedGarbage.Proof.Ecdsa.X86_64.CombTop
public import VerifiedGarbage.Proof.Weierstrass.X86_64.TCombHJL
public import VerifiedGarbage.Proof.Weierstrass.HambTopComb
public import VerifiedGarbage.Impl.Ecdsa.X86_64.CombGeneral
import VerifiedGarbage.Proof.Ecdsa.X86_64.Fixed
import VerifiedGarbage.Proof.Ecdsa.X86_64.CombLays
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Weierstrass.X86_64.AddConst
import VerifiedGarbage.Proof.Weierstrass.X86_64.Bits
import VerifiedGarbage.Proof.Framework.X86_64.Exec
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
import VerifiedGarbage.Proof.Weierstrass.X86_64.Unch
import VerifiedGarbage.Proof.Weierstrass.WinJacMath

/-!
# x86-64: the signed comb with a top comb, its rounds one loop, for `[k]G`

`Cfg.gMulGTL` (`Impl/Ecdsa/X86_64/CombGeneral.lean`, `TCombCfg.combHJTL`) gives `[k]G` (`gMulGTL_ok`,
`gMulHTL_src`) for a comb of any number of rounds whose tables and additions the curve's certificate
checks (`HCombLOk`, `Proof/Weierstrass/HambTopComb.lean`), and whose rounds write no `xmm8`, where they
count, but where they count it down (`hx8`, which each curve's proof decides).
-/

-- separate module: only the curves whose `vg_<curve>_comb_g` is `gMulGTC` use it.

@[expose] public section

namespace VG.Proof.Ecdsa.X86_64

open VG VG.X86_64 VG.Impl.Mont.X86_64 VG.Impl.Mont VG.Impl.Weierstrass.X86_64 VG.Impl.Weierstrass
open VG.Impl.Ecdsa.X86_64 VG.Impl.Ecdsa.X86_64.Cfg
open VG.Proof.Mont.X86_64 VG.Proof.Mont VG.Proof.Weierstrass VG.Proof.Weierstrass.X86_64
open Spec.Weierstrass

variable {c : Cfg}

/-- The signed comb of `d`'s full combs (over `P`, `2 P = G`) and a top comb of `t` teeth (its
row `rowT`, over `[2^(nf w s)]P`), of `s` rounds, on the bits of `k + c₀` with its `r n`: what
`gMulGTL` needs of the curve. -/
structure HCombLOk (c : Cfg) (d : CombData) (s t r : Nat) (rowT : List (Nat × Nat)) (P : Point c.C) : Prop where
  hamb : HambOk c.C P d.tbl.length d.w s d.tbl
  top : HRows c.C (zmul (2 ^ (d.tbl.length * d.w * s)) P) 1 t s [rowT]
  s1 : 1 ≤ s
  wb : 4 ≤ d.w ∧ d.w < 9
  tb : 4 ≤ t ∧ t < 9
  nc : 1 ≤ d.tbl.length
  /-- The bits within the `n + 1` words of `k + c₀`. -/
  N : hcombNT d s t ≤ 64 * c.n + 63
  /-- `k + c₀`'s bits are those the comb reads. -/
  fit : topC0 c.C.n (hcombNT d s t) r + c.C.n ≤ 2 ^ hcombNT d s t
  nle : c.C.n ≤ 2 ^ hcombNT d s t
  n8 : c.n ≤ 8
  npr : IsPrime c.C.n
  /-- Every addition is of distinct points. -/
  safe : ∃ q, topCombOk c.C.n d.tbl.length d.w t s r q = true

theorem hcombNT_eq (d : CombData) (s t : Nat) : hcombNT d s t = d.tbl.length * d.w * s + t * s := by
  unfold Cfg.hcombNT
  rw [Nat.mul_comm (d.w * s), Nat.mul_assoc]

/-- `R = [k]G` by the signed comb with a top comb (`gMulGTL`), from the bits of `k + c₀` at the
table of bits (the `N` it reads), `a R mod p` at `ap`, and its tables. -/
theorem gMulGTL_ok (hc : BaseCfgOk c) (hC : Law c.C) {d : CombData} {st t r : Nat} {tsT : String}
    {rowT : List (Nat × Nat)} {P : Point c.C} (hd : HCombLOk c d st t r rowT P) {ap : Nat} {fn : Option String}
    (hapS : ap = AP ∨ ap = EM)
    (hx8 : roundsKeep8 (c.combCfgGT d st ap fn) ((c.combCfgGT d st ap fn).topCfg st t tsT) st = true)
    {base : Addr} {s : State}
    (hs : Scr s base size) (hmp : wordsVal s.mem base (c.sl MP) c.n = c.C.p)
    (hz : wordsVal s.mem base (c.sl ZERO) c.n = 0) (hap : wordsVal s.mem base (c.sl ap) c.n = c.mont c.C.a)
    {k : Nat} (hb : ∀ q < hcombNT d st t, s.mem (off base (bitsAt c.n 0 + q)) =
      if (k + c.hcombC0R d st t r).testBit q then 1 else 0)
    (hTM : TblMem s (s.syms d.tsym) (c.combWords d))
    (hout : ∀ i < (c.combWords d).length, ∀ b < 8,
      size ≤ ofs base (s.syms d.tsym + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 b))
    (hTMt : TblMem s (s.syms tsT) (tcombWords c.n c.R c.C.p [rowT]))
    (houtT : ∀ i < (tcombWords c.n c.R c.C.p [rowT]).length, ∀ b < 8,
      size ≤ ofs base (s.syms tsT + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 b))
    (hcw : c.colsH = false := by decide) :
    WP isa (c.gMulGTL d st t tsT ap fn).inline s fun s' =>
      KeepRegs (powClob c.n) s s' ∧ Unch base (tcombW (c.combCfgGT d st ap fn)) s.mem s'.mem ∧
      ModOkW c.MP' size c.C.p s'.mem base ∧
      (∀ x ∈ [c.sl RX, c.sl RY, c.sl RZ], wordsVal s'.mem base x c.n < c.C.p) ∧
      (k < c.C.n →
        Rep c.C (tmv c.C c.n base s' (c.sl RX)) (tmv c.C c.n base s' (c.sl RY))
        (tmv c.C c.n base s' (c.sl RZ)) (mul k (G c.C))) := by
  rw [show c.combWords d = tcombWords c.n c.R c.C.p d.tbl by
    simp only [Cfg.combWords, hcw, Bool.false_eq_true, ↓reduceIte]] at hTM hout
  have hn := hs.nowrap
  have h7 := hc.n10
  have hp3 := hc.p_ge
  have hN := hd.N
  have hn8 := hd.n8
  have hw := hd.wb
  have ht := hd.tb
  have hnc := hd.nc
  have hs1 := hd.s1
  have hb0 := bitsAt_eq c 0
  obtain hmont : ∀ x, c.mont x < c.C.p := fun x => Nat.mod_lt _ (by omega_arith)
  generalize hnf : d.tbl.length = nf at hnc
  have hNT := hcombNT_eq d st t
  rw [hnf] at hNT
  obtain ⟨b, hb'⟩ : ∃ b, nf * d.w * st = b := ⟨_, rfl⟩
  rw [hb'] at hNT
  rw [hNT] at hN
  obtain hsnf : 1 ≤ st * nf := Nat.mul_pos hs1 hnc
  obtain e2 : d.w * (st * nf) = b := by rw [← hb']; ac_rfl
  obtain e3 : nf * (d.w * st) = b := by rw [← hb']; ac_rfl
  obtain hwnf : 4 * (st * nf) ≤ b := e2 ▸ Nat.mul_le_mul_right _ hw.1
  obtain hwts : 4 * st ≤ t * st := Nat.mul_le_mul_right _ ht.1
  obtain hnfs : nf ≤ st * nf := Nat.le_mul_of_pos_left _ hs1
  obtain hwst : d.w * st ≤ b := by rw [← e3]; exact Nat.le_mul_of_pos_left _ hnc
  have hc0 : c.hcombC0R d st t r = topC0 c.C.n (b + t * st) r := by
    show (2 ^ hcombNT d st t - 1 - c.C.n) / 2 + r * c.C.n = _; rw [hNT]; rfl
  have hfit := hd.fit
  have hnle := hd.nle
  rw [hNT] at hfit hnle
  -- The layouts.
  obtain hL : TCombLay (c.combCfgGT d st ap fn) size := by
    rw [combCfgGT_eq, hnf]
    exact tcombLayAt hc hapS hn8 ⟨by omega_arith, hw.2⟩ (Nat.le_refl _) ⟨by omega_arith, by omega_arith⟩
      (by omega_arith) (by rw [Nat.sub_self, e2]; omega_arith)
  obtain hLt : TCombLay ((c.combCfgGT d st ap fn).topCfg st t tsT) size := by
    rw [topCfg_eq c d hs1 t tsT ap fn, hnf]
    exact tcombLayAt hc hapS hn8 ⟨by omega_arith, ht.2⟩ (Nat.le_refl _) ⟨hs1, by omega_arith⟩ (by rw [e3]; omega_arith)
      (by rw [Nat.sub_self, e3]; omega_arith)
  -- The constants.
  obtain hone : toM c.C.p (2 ^ (64 * c.n)) (c.mont 1) = 1 := by rw [toM_cmont hc]; rfl
  obtain hV : HVals (c.combCfgGT d st ap fn) c.C P nf st d.tbl :=
    ⟨hnf ▸ hd.hamb, unitMod_pow_two hc.p_odd _, mont_lt hc 1, hone⟩
  obtain hVt : HValsR ((c.combCfgGT d st ap fn).topCfg st t tsT) c.C (zmul (2 ^ (b)) P) 1 st [rowT] :=
    ⟨by have := hd.top; rwa [hnf, hb'] at this, unitMod_pow_two hc.p_odd _, mont_lt hc 1, hone⟩
  obtain hDb : HDblOk (c.combCfgGT d st ap fn) c.C base s := ⟨fun h => Bool.noConfusion h, fun _ => by
    show toM c.C.p (2 ^ (64 * c.n)) (wordsVal s.mem _ (c.sl ap) c.n) = _
    rw [hap]; exact toM_cmont hc _⟩
  -- The fixed state.
  obtain hF : TCombFixedZ (c.combCfgGT d st ap fn) c.C base size s (k + c.hcombC0R d st t r) (s.syms d.tsym)
      (tcombWords (c.combCfgGT d st ap fn).M.n (2 ^ (64 * (c.combCfgGT d st ap fn).M.n)) c.C.p d.tbl) := by
    refine ⟨fun x hx => ?_, hz, fun q hq => ?_, rfl, hTM, hout⟩
    · simp only [combRo, TCombCfg.toComb, Cfg.combCfgGT, Cfg.combCfgG, Cfg.combCfg, Cfg.rcbSlotsA,
        Cfg.rcbSlots, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact lt_of_eq_of_lt hap (hmont _)
      · exact lt_of_eq_of_lt hap (hmont _)
      · exact lt_of_eq_of_lt hz (by omega_arith)
    · change q < d.w * (st * d.tbl.length) at hq
      rw [hnf, e2] at hq
      exact hb q (by rw [hNT]; omega_arith)
  obtain hFT : TopFixedZ (c.combCfgGT d st ap fn) ((c.combCfgGT d st ap fn).topCfg st t tsT) base size s
      ((k + c.hcombC0R d st t r) / 2 ^ (b)) (s.syms tsT)
      (tcombWords (c.combCfgGT d st ap fn).M.n (2 ^ (64 * (c.combCfgGT d st ap fn).M.n)) c.C.p [rowT]) := by
    have hbT : ((c.combCfgGT d st ap fn).topCfg st t tsT).bits = bitsAt c.n 0 + b := by
      rw [topCfg_eq c d hs1 t tsT ap fn, hnf, ← e3]; rfl
    have hwJ : ((c.combCfgGT d st ap fn).topCfg st t tsT).w * ((c.combCfgGT d st ap fn).topCfg st t tsT).J = t * st := by
      rw [topCfg_eq c d hs1 t tsT ap fn]; rfl
    refine ⟨fun q hq => ?_, fun q hq => ⟨fun w' hw' => ?_, ?_⟩, rfl, hTMt, houtT⟩
    · rw [hwJ] at hq
      rw [hbT, Nat.testBit_div_two_pow, show bitsAt c.n 0 + b + q =
        bitsAt c.n 0 + (q + b) by omega_arith]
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
  refine WP.mono (combHJTL_ok (B := k + c.hcombC0R d st t r) (nc := nf) (q := b) (g := k < c.C.n)
      hL hLt hC (zDvd_of_ord hC hd.hamb.onP hd.hamb.ord (Window5.ne_inf_of_dbl hd.hamb.dbl) hd.npr) hV hVt hc.p_lt hDb hs (modP_of hc hmp) hF hFT (by rw [← hnf]; rfl) rfl
      (show d.w * st < 2 ^ 31 by omega_arith) (by omega_arith) (show c.n ≤ 10 by omega_arith) hs1 hnc (by omega_arith) ?_ hx8)
    fun s' ⟨K', U', M', L', R'⟩ => ⟨K', U', M', L', fun hlt => ?_⟩
  · intro hk
    obtain ⟨q, hq⟩ := hd.safe
    rw [hnf] at hq
    rw [hc0]
    exact hsafeT_of_topCombOk (by omega_arith) hc.n_odd hnc (by omega_arith) hs1 hb'.symm hq hfit hnle hk (k < c.C.n) hk
  · have R'' := R' hlt
    change Rep _ _ _ _ (zmul (hHiT _ _ d.w t st nf _ 0) P) at R''
    rw [hc0, zmul_topC0 hC hd.hamb.onP hd.hamb.dbl hd.hamb.ord hc.n_odd (by omega_arith) hb'.symm hfit hnle hlt] at R''
    exact R''

/-- `R = [k]G` by the signed comb with a top comb, for `k` in slot `src`: `k + c₀` and its
bits (`hPrepT`), then the comb (`gMulGTL`), its tables the configuration's `gtab` and `gtop`. -/
theorem gMulHTL_src (hc : BaseCfgOk c) (hC : Law c.C) {d : CombData} {st t r : Nat} {tsT : String}
    {rowT : List (Nat × Nat)} {P : Point c.C} (hd : HCombLOk c d st t r rowT P) (hcd : c.gtab = some d)
    (hct : c.gtop = some (tsT, rowT))
    (hx8 : roundsKeep8 (c.combCfgGT d st AP none) ((c.combCfgGT d st AP none).topCfg st t tsT) st = true)
    {src : Nat} (hsrc : src < 45) (hsT : src ≠ TMP) (hcw : c.colsH = false := by decide) :
    GMulSrc c (.seq (c.hPrepT d st t (c.sl src) r) (c.gMulGTL d st t tsT)) src := by
  intro s₀ base g s hs F htb hsc hrd hsy hu
  obtain ⟨hTM, hout⟩ := tbl_of_held_mem (gtab_mem_consts hcd) htb hsc hrd hu
  obtain ⟨hTMt, houtT⟩ := tbl_of_held_mem (gtop_mem_consts hct) htb hsc hrd hu
  replace hout := fun i hi b hb => Nat.le_trans (show size ≤ wide by decide) (hout i hi b hb)
  replace houtT := fun i hi b hb => Nat.le_trans (show size ≤ wide by decide) (houtT i hi b hb)
  rw [← hsy] at hTM hout hTMt houtT
  have h0 := hc.n0
  have h7 := hc.n10
  have hp3 := hc.p_ge
  have hN := hd.N
  have h8 := hd.n8
  have hn := hs.nowrap
  have hsz : size = 6784 := rfl
  obtain hWK : c.sl WK = 64 + 8 * c.n * 71 := sl_eq c WK
  obtain hsrcle := sl_le c h7 hsrc
  obtain hsrcWK := sl_lt c (show src < WK by unfold WK; omega_arith) (.inl hsT)
  have hb0 := bitsAt_eq c 0
  obtain hk := wordsVal_lt s.mem base (c.sl src) c.n
  obtain hXle : 2 ^ hcombNT d st t ≤ 2 ^ (64 * c.n) * 2 ^ 63 := by
    rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega_arith)
  obtain hP1 : 2 ^ (64 * (c.n + 1)) = 2 ^ (64 * c.n) * 2 ^ 64 := by rw [← Nat.pow_add, Nat.mul_succ]
  have hc0d : c.hcombC0R d st t r = topC0 c.C.n (hcombNT d st t) r := rfl
  have hfit := hd.fit
  obtain hsum : wordsVal s.mem base (c.sl src) c.n + c.hcombC0R d st t r < 2 ^ (64 * (c.n + 1)) := by
    rw [hP1, hc0d]; omega_arith
  show WP isa (.seq (.seq (.block (WinCfg.addConst c.n (c.sl src) c.winK (c.hcombC0R d st t r)))
    (bits c.winK (bitsAt c.n 0) (8 * (c.n + 1)))) (c.gMulGTL d st t tsT).inline) s _
  -- `k + c₀` at `WK`.
  refine WP.seq (WP.seq (WP.mono_syms (addConst_ok hs (n := c.n) (src := c.sl src) (dst := c.sl WK)
    (c := c.hcombC0R d st t r) h0 hsrcle (by omega_arith) (Or.inl hsrcWK) (by omega_arith) hsum)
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
  refine WP.mono (gMulGTL_ok (hcw := hcw) hc hC hd (Or.inl rfl) hx8 hs₂ F₂.mp F₂.zero F₂.ap (k := wordsVal s.mem base (c.sl src) c.n)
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


end VG.Proof.Ecdsa.X86_64
