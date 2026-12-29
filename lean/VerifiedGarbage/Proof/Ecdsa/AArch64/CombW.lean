module

public import VerifiedGarbage.Impl.Ecdsa.AArch64.CombW
public import VerifiedGarbage.Proof.Ecdsa.AArch64.CombZ
public import VerifiedGarbage.Proof.Weierstrass.AArch64.TCombHW
import VerifiedGarbage.Proof.Ecdsa.AArch64.GeneralComb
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
# ECDSA on AArch64: the fixed-base comb with woven XYZZ additions

`CombW.comb c K 6 nf t madd ar` computes `[k]G` (`combW_ok`), as `CombZ.comb c nf t` does
(`combZ_ok`): `k + c₀` and its bits, then the comb over the curve's one table `c.tbl`, here
`combHW_ok`'s, every mixed addition the call `madd` of the addition `mc` woven with a selection,
the doubling and the conversion `ar`'s. The comb's configuration and `c₀` are `CombZ`'s.
-/

-- separate module: P-256's comb on AArch64, which imports it, changes far less often than the
-- woven comb's proof.

@[expose] public section

namespace VG.Proof.Ecdsa.AArch64

open VG VG.AArch64 VG.Impl.Mont.AArch64 VG.Impl.Mont VG.Impl.Weierstrass.AArch64 VG.Impl.Weierstrass
open VG.Impl.Ecdsa.AArch64 VG.Impl.Ecdsa.Verify.AArch64
open VG.Proof.Mont.AArch64 VG.Proof.Mont VG.Proof.Weierstrass.AArch64 VG.Proof.Weierstrass Spec.Weierstrass
open VG.Proof.Ecdsa.Verify.AArch64 (HFixed)

variable {c : VG.Impl.Ecdsa.AArch64.Cfg}

theorem cfgW_eq (nf : Nat) : CombW.cfg c 6 nf = CombZ.cfgZ c nf := rfl

theorem c0W_eq (nf t : Nat) : CombW.c0 c 6 nf t = CombZ.c0 c nf t := rfl

/-- What `CombW.comb` writes is among what a comb for the signature may write. -/
private theorem combWW_cover {nf : Nat} (hnc : 12 * nf ≤ 64 * c.n + 64) {base : Addr} {m m' : Mem}
    (U : Unch base (hPrepW c ++ tcombW (CombZ.cfgZ c nf)) m m') : Unch base (combPW c) m m' := by
  rw [show tcombW (CombZ.cfgZ c nf) = slW c [RX, RY, RZ, TX, TY, TZ, EXPP, T0, T1, T2,
    T3, T4, T5, DX, DY, DZ, TMP] ++ [(bitsAt c.n 0 + 12 * nf, 8 * (CombZ.cfgZ c nf).zw)] from rfl,
    zwZ] at U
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

theorem combW_ok (hc : BaseCfgOk c) (hC : Law c.C) {nf t : Nat} {P : Point c.C} (h : CombZOk c nf t P)
    (hnf2 : 2 ≤ nf) {arM ar : Mod → List FOp → Prog isa} {mc : List Instr} {name : String} {X : List Reg}
    (har : FieldCompilerCorrect arM (size c))
    (hblk : arM (CombZ.cfgZ c nf).M (maddZIP (CombZ.cfgZ c nf).S (CombZ.cfgZ c nf).A (CombZ.cfgZ c nf).E
      (CombZ.cfgZ c nf).zzz) = .block mc)
    (hck : HWChecks (CombZ.cfgZ c nf) (size c) mc)
    (hnegv : ∀ i < 2, ((CombZ.cfgZ c nf).hnegY 2 i).all (fun x => (vdstOf x).isNone) = true)
    (hon : FieldCompilerOn (CombZ.cfgZ c nf).M c.C X ar (size c))
    (hX : ∀ r ∈ X, r ∈ tcombClob (CombZ.cfgZ c nf).M.n ∧ r ≠ .x19) :
    CombCorrect c (CombW.comb c K 6 nf t ((CombW.cfg c 6 nf).maddCallW name mc) ar) := by
  intro base k T s hs hm hf' hk
  have hf : HFixed c base s T := hf'.hfixed
  obtain ⟨hkK, -⟩ := hk
  replace hkK : wordsVal s.mem base (c.sl K) c.n = k := hkK
  have h0 := hc.n0
  have h7 := hc.n10
  have hn := hs.nowrap
  have hb4 := bitsAt0_le c h7
  have hb0 := bitsAt_eq c 0
  have hsz := size_cases c
  have hN := h.N
  have ht := h.tb
  have hnf := h.nfb
  obtain hp0 : 0 < c.C.p := by have := hc.p_ge; omega_arith
  obtain hNZ : NeZero c.C.p := ⟨by omega_arith⟩
  obtain eT0 : c.sl T0 = 64 + 8 * c.n * 23 := sl_eq c T0
  obtain eT1 : c.sl T1 = 64 + 8 * c.n * 24 := sl_eq c T1
  obtain eK : c.sl K = 64 + 8 * c.n * 31 := sl_eq c K
  obtain hkl : k < 2 ^ (64 * c.n) := hkK ▸ wordsVal_lt s.mem base (c.sl K) c.n
  obtain hQ : 2 ^ (2 * (nf * 6 + t)) ≤ 2 ^ (64 * (c.n + 1)) := Nat.pow_le_pow_right (by decide) (by omega_arith)
  obtain hRQ : 2 ^ (64 * c.n) * 2 ≤ 2 ^ (64 * (c.n + 1)) := by
    rw [← Nat.pow_succ]; exact Nat.pow_le_pow_right (by decide) (by omega_arith)
  have hc0 : CombZ.c0 c nf t = (2 ^ (2 * (nf * 6 + t)) - 1 - c.C.n) / 2 := rfl
  unfold CombW.comb
  rw [cfgW_eq, c0W_eq]
  -- `k + c₀` in `T0`'s and `T1`'s slots.
  refine WP.seq (WP.mono_syms (addConst_ok hs (n := c.n) (src := c.sl K) (dst := c.sl T0)
    (c := CombZ.c0 c nf t) h0 h7 (by omega_arith) (by omega_arith) (sl_mod8 c _) (sl_mod8 c _)
    (Or.inr (by omega_arith)) (by rw [hc0]; omega_arith) (by rw [hkK, hc0]; omega_arith))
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
  -- The table, in the full combs' rows and the top comb's.
  obtain hlenF := tcombWords_length (n := c.n) (R := c.R) (p := c.C.p) h.hamb.len h.hamb.lenH
  obtain hsplit : c.combWords = tcombWords c.n c.R c.C.p (c.tbl.take nf) ++
      tcombWords c.n c.R c.C.p [c.tbl.getD nf []] := by
    rw [Cfg.combWords, h.words, Option.getD_none, ← tcombWords_append, ← take_append_getD h.len]
  obtain hrT : (CombZ.cfgZ c nf).topRow 2 t * ((CombZ.cfgZ c nf).topCfg 2 t).tblBytes =
      8 * (tcombWords c.n c.R c.C.p (c.tbl.take nf)).length := by
    rw [hlenF]
    show 2 * nf / 2 * 2 ^ (6 - t) * (16 * c.n * 2 ^ (t - 1)) = 8 * (nf * (2 ^ (6 - 1) * (2 * c.n)))
    rw [Nat.mul_div_cancel_left nf (by decide)]
    obtain e : 2 ^ (6 - t) * 2 ^ (t - 1) = 2 ^ (6 - 1) := by rw [← Nat.pow_add]; congr 1; omega_arith
    generalize 2 ^ (6 - t) = X at e
    generalize 2 ^ (t - 1) = Y at e
    rw [← e]; grind
  have hTM := hf.tbl
  rw [hsplit] at hTM
  obtain ⟨hTF, hTT⟩ := tblMem_append hTM
  rw [← hrT] at hTT
  obtain houtF : ∀ i < (tcombWords c.n c.R c.C.p (c.tbl.take nf)).length, ∀ b < 8,
      (size c) ≤ ofs base (T + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 b) := fun i hi b hb =>
    hf.out i (by rw [hsplit, List.length_append]; omega_using [hi]) b hb
  obtain houtT : ∀ i < (tcombWords c.n c.R c.C.p [c.tbl.getD nf []]).length, ∀ b < 8,
      (size c) ≤ ofs base (T + BitVec.ofNat 64 ((CombZ.cfgZ c nf).topRow 2 t * ((CombZ.cfgZ c nf).topCfg 2 t).tblBytes) +
        BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 b) := fun i hi b hb => by
    rw [hrT, BitVec.add_assoc T, BitVec.ofNat_add_ofNat, ← Nat.mul_add]
    exact hf.out _ (by rw [hsplit, List.length_append]; omega_using [hi]) b hb
  -- What the comb reads.
  obtain hone : toM c.C.p (2 ^ (64 * c.n)) (c.mont 1) = 1 := by rw [toM_cmont hc]; rfl
  obtain hF : HFixedZ (CombZ.cfgZ c nf) c.C base (size c) 2 t s₂ (k + CombZ.c0 c nf t)
      ((k + CombZ.c0 c nf t) / 2 ^ (2 * (nf * 6))) T
      (tcombWords (CombZ.cfgZ c nf).M.n (2 ^ (64 * (CombZ.cfgZ c nf).M.n)) c.C.p (c.tbl.take nf))
      (tcombWords (CombZ.cfgZ c nf).M.n (2 ^ (64 * (CombZ.cfgZ c nf).M.n)) c.C.p [c.tbl.getD nf []])
      ((CombZ.cfgZ c nf).topRow 2 t * ((CombZ.cfgZ c nf).topCfg 2 t).tblBytes) := by
    refine ⟨?_, fun x hx => ?_, ?_, fun q hq => ?_, fun q hq => ?_, by rw [sy₂, sy₁]; exact hf.tsym,
      hTF.of_unch (by rw [k₂.rd, k₂.wr, k₁.rd, k₁.wr]) U₂ hW₂ houtF,
      hTT.of_unch (by rw [k₂.rd, k₂.wr, k₁.rd, k₁.wr]) U₂ hW₂ houtT, houtF, houtT⟩
    · show toM c.C.p (2 ^ (64 * c.n)) (wordsVal s₂.mem base (c.sl AP) c.n) = _
      rw [hro AP (by decide)]; exact hf.a
    · simp only [combRo, TCombCfg.toComb, CombZ.cfgZ, GeneralSum.combCfg, Cfg.combCfg, Cfg.rcbSlots,
        List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact lt_of_eq_of_lt (hro AP (by decide)) (hf.ro_lt _ (by simp [combRo, TCombCfg.toComb, Cfg.combCfg, Cfg.rcbSlots]))
      · exact lt_of_eq_of_lt (hro BM (by decide)) (hf.ro_lt _ (by simp [combRo, TCombCfg.toComb, Cfg.combCfg, Cfg.rcbSlots]))
      · exact lt_of_eq_of_lt (hro ZERO (by decide)) (hf.ro_lt _ (by simp [combRo, TCombCfg.toComb, Cfg.combCfg, Cfg.rcbSlots]))
    · show wordsVal s₂.mem base (c.sl ZERO) c.n = 0
      rw [hro ZERO (by decide)]; exact hf.zero
    · change q < 6 * (2 * nf) at hq
      change s₂.mem (off base (bitsAt c.n 0 + q)) = _
      exact b₂ q (by omega_arith)
    · change q < t * 2 at hq
      change s₂.mem (off base (bitsAt c.n 0 + 2 * nf / 2 * (6 * 2) + q)) = _
      rw [Nat.mul_div_cancel_left nf (by decide), Nat.testBit_div_two_pow,
        show bitsAt c.n 0 + nf * (6 * 2) + q = bitsAt c.n 0 + (q + 2 * (nf * 6)) by omega_arith]
      exact b₂ _ (by omega_arith)
  -- The comb.
  obtain hZ : HCombZ (CombZ.cfgZ c nf) c.C base (size c) nf 2 t (2 * (nf * 6)) P (c.tbl.take nf) (c.tbl.getD nf []) :=
    ⟨⟨layZ hc hnf.1 (by omega_arith), combAZ hc nf, hC, hc.p_lt, rfl, by show 6 * 2 < 65536; decide, h.n8, combCfg_exy c⟩,
      ⟨layZT hc (by omega_arith) ⟨ht.1, by omega_arith⟩, combAZT hc nf t, hC, hc.p_lt, rfl,
        by show t * 2 < 65536; omega_arith, h.n8, combCfg_exy c⟩,
      ⟨h.hamb, unitMod_pow_two hc.p_odd _, mont_lt hc 1, hone⟩, h.top,
      zDvd_of_ord hC h.hamb.onP h.hamb.ord (Window5.ne_inf_of_dbl h.hamb.dbl) h.npr,
      by show 12 * nf = 6 * (2 * nf); omega_arith,
      by show 2 * nf / 2 * 2 ^ (6 - t) < 2 ^ 16
         rw [Nat.mul_div_cancel_left nf (by decide)]
         have : 2 ^ (6 - t) ≤ 2 ^ 4 := Nat.pow_le_pow_right (by decide) (by omega_arith)
         have : nf * 2 ^ (6 - t) ≤ nf * 2 ^ 4 := Nat.mul_le_mul_left _ this
         omega_arith,
      hnf.1⟩
  obtain hW : HWComb (CombZ.cfgZ c nf) c.C (size c) nf 2 t (2 * (nf * 6)) P (c.tbl.take nf) (c.tbl.getD nf []) arM mc :=
    ⟨⟨hZ.O, hZ.V, hZ.ord, hZ.kb, har, hblk, hck, hnegv⟩, hZ.Ot, hZ.R, hZ.r, hnf2⟩
  refine WP.mono (combHW_ok (name := name)
      (g := k < c.C.n ∧ ¬ (c.C.n : Int) ∣ ((k : Int) - hDig (k + CombZ.c0 c nf t) 6 2 0 0))
      hon hX hW hs₂ hM₂ hF (by decide) ?_)
    fun s' ⟨K', U', M', L', R'⟩ => ⟨K₂.trans K', combWW_cover (by omega_arith) (U₂.trans U'), M', L', fun _ hlt => ?_⟩
  · rintro ⟨hk, hg⟩
    rw [hc0] at hg ⊢
    exact (hsafeT_tsTop_k (by decide) (by omega_arith) hnf.1 h.n2 h.nle hc.n_odd hk).1 hg
  · have R'' := R' ⟨hlt, h.safe k hlt⟩
    change Rep _ _ _ _ (zmul (hHiT _ _ 6 t 2 nf _ 0) P) at R''
    rw [hc0, (hsafeT_tsTop_k (by decide) (by omega_arith) hnf.1 h.n2 h.nle hc.n_odd hlt).2,
      ← total_k hlt h.nle hc.n_odd (by omega_arith),
      hamb_final hC h.hamb.onP h.hamb.dbl h.hamb.ord hlt h.nle (by omega_arith) hc.n_odd] at R''
    exact R''

end VG.Proof.Ecdsa.AArch64
