module

public import VerifiedGarbage.Impl.Ecdsa.AArch64.CombZ
public import VerifiedGarbage.Proof.Ecdsa.AArch64.Main
public import VerifiedGarbage.Proof.Weierstrass.AArch64.TCombHJ
public import VerifiedGarbage.Proof.Ecdsa.Verify.AArch64.Points
public import VerifiedGarbage.Proof.Ecdsa.AArch64.CombLays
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
# ECDSA on AArch64: the fixed-base comb with XYZZ additions and a narrower top comb

`CombZ.comb c nf t` computes `[k]G` (`combZ_ok`): `k + c₀` and its bits, then `combHJT_ok`'s
comb over the curve's one table `c.tbl`, its `nf` full combs' rows and then the top comb's row,
which `tblMem_append` splits where the comb reads them. The comb's additions are exact where
`HSafeT` holds: for two rounds of `tsTop nf 6 t` and `2^N < 2 n`, for every `k < n` but where
its last addition is of equal points (`hsafeT_tsTop_k`), which the curve rules out (`safe`).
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

/-! ## The table, in two parts -/

/-- The words at `T` of two lists: the first at `T`, the second after it. -/
theorem tblMem_append {s : State} {T : Addr} {ws₁ ws₂ : List (BitVec 64)} (h : TblMem s T (ws₁ ++ ws₂)) :
    TblMem s T ws₁ ∧ TblMem s (T + BitVec.ofNat 64 (8 * ws₁.length)) ws₂ := by
  obtain ⟨r, hr, hc⟩ := h.rd
  rw [List.length_append] at hc
  refine ⟨⟨⟨r, hr, by unfold Region.Contains at hc ⊢; omega_using [hc]⟩, fun i hi => ?_⟩,
    ⟨⟨r, hr, Region.contains_off hc (by omega_using [])⟩, fun i hi => ?_⟩⟩
  · rw [h.val i (by rw [List.length_append]; omega_using [hi]), List.getD_eq_getElem?_getD,
      List.getElem?_append_left hi, ← List.getD_eq_getElem?_getD]
  · rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat, ← Nat.mul_add,
      h.val _ (by rw [List.length_append]; omega_using [hi]), List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by omega_using []), Nat.add_sub_cancel_left, ← List.getD_eq_getElem?_getD]

theorem tcombWords_append (n R p : Nat) (l₁ l₂ : List (List (Nat × Nat))) :
    tcombWords n R p (l₁ ++ l₂) = tcombWords n R p l₁ ++ tcombWords n R p l₂ := by
  unfold tcombWords; rw [List.flatMap_append]

theorem take_append_getD {α : Type} {l : List α} {n : Nat} (hl : l.length = n + 1) (d : α) :
    l = l.take n ++ [l.getD n d] := by
  conv => lhs; rw [← List.take_append_drop n l]
  congr 1
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega_using [hl]), Option.getD_some]
  apply List.ext_getElem (by simp [hl])
  intro i h1 h2
  rw [List.length_drop, hl] at h1
  obtain rfl : i = 0 := by omega_using [h1]
  simp

/-- The words of a table of `nf` rows of `H` entries and a last row of `H'`. -/
theorem combWords_length_of {nf H H' : Nat} (hl : c.tbl.length = nf + 1)
    (hH : ∀ j < nf, (c.tbl.getD j []).length = H) (hH' : (c.tbl.getD nf []).length = H') (hw : c.words = none := by rfl) :
    c.combWords.length = (nf * H + H') * (2 * c.n) := by
  rw [Cfg.combWords, hw, Option.getD_none, take_append_getD hl [], tcombWords_append, List.length_append,
    tcombWords_length (J := nf) (H := H) (by rw [List.length_take, hl]; omega_using [])
      (fun j hj => by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_take, hj, ↓reduceIte]
        rw [← List.getD_eq_getElem?_getD]; exact hH j hj),
    tcombWords_length (J := 1) (H := H') rfl (fun j hj => by obtain rfl : j = 0 := (by omega_using [hj]); exact hH'),
    Nat.add_mul, Nat.mul_assoc, Nat.one_mul]

/-! ## The comb's configurations -/

theorem zwZ (nf : Nat) : (CombZ.cfgZ c nf).zw = 0 := by
  show (6 * (2 * nf) - 12 * nf + 7) / 8 = 0; omega_arith

/-- The full combs' slots and table of bits (`12 nf` bytes at `bitsAt n 0`). -/
theorem layZ (hc : BaseCfgOk c) {nf : Nat} (h1 : 1 ≤ nf) (hN : 12 * nf ≤ 64 * c.n + 64) :
    TCombLay (CombZ.cfgZ c nf) (size c) := by
  have h7 := hc.n10
  have hb4 := bitsAt0_le c h7
  have hT : TCombLay (combNegAt c EXPP) (size c) := tcombLayAt hc (.inr rfl)
  have hC := hT.comb
  have hz := zwZ (c := c) nf
  have hJ : (CombZ.cfgZ c nf).toComb.J = 2 * nf := by rw [TCombCfg.toComb_J]; rfl
  have hl : ∀ x ∈ [RX, RY, RZ, TX, TY, TZ, EXPP, T0, T1, T2, T3, T4, T5, DX, DY, DZ, TMP], x < 45 := by decide
  have hW : combW (CombZ.cfgZ c nf).toComb = slW c [RX, RY, RZ, TX, TY, TZ, EXPP, T0, T1, T2,
    T3, T4, T5, DX, DY, DZ, TMP] := rfl
  refine ⟨⟨hC.lay, hC.add, hC.ro, hC.nodup, ⟨by rw [hJ]; omega_arith, by rw [hJ]; omega_arith⟩, ?_, hC.bits4, ?_⟩,
    by show 4 ≤ 6 ∧ 6 < 9; decide, by show 12 * nf ≤ 6 * (2 * nf); omega_arith, ?_,
    fun h => absurd h (by rw [hz]; decide), ?_, ?_, ?_, hT.n8, hT.n2, hT.e16, ?_⟩
  · rw [hJ]; show bitsAt c.n 0 + 4 * (2 * nf) ≤ size c; have := size_cases c; omega_arith
  · intro w hw
    rw [hW] at hw
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hw
    rw [hJ]
    exact sl_bits0 c (hl x hx) (by omega_arith)
  · rw [hz]; show bitsAt c.n 0 + 12 * nf + 8 * 0 ≤ size c; have := size_cases c; omega_arith
  · show bitsAt c.n 0 + 6 * (2 * nf) ≤ 4096; omega_arith
  · intro w hw
    rw [hW] at hw
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hw
    rw [hz]
    exact sl_bits0 c (hl x hx) (L := 12 * nf + 8 * 0) (by omega_arith)
  · intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact Or.inr (sl_below_bits c (i := MP) (by decide) 0 _)
    · rw [show combSlots (CombZ.cfgZ c nf).toComb = combSlots (combNegAt c EXPP).toComb from rfl,
        combAtSlots_eq] at hx
      obtain ⟨x, hx', rfl⟩ := List.mem_map.mp hx
      have : ∀ x ∈ [AP, BM, ZERO, RX, RY, RZ, TX, TY, TZ, EXPP, T0, T1, T2, T3, T4, T5, DX, DY, DZ],
        x < 45 ∧ x ≠ TMP := by decide
      exact Or.inr (sl_below_bits c (this x hx').1 0 _ (this x hx').2)
  · show 16 * c.n * 2 ^ (6 - 1) ≤ 32768 ∧ 16 * c.n * 2 ^ (6 - 1) < 65536
    constructor <;> omega_arith

theorem topCfgZ_eq (nf t : Nat) : (CombZ.cfgZ c nf).topCfg 2 t =
    { GeneralSum.combCfg c with w := t, J := 2, kbytes := t * 2, bits := bitsAt c.n 0 + nf * (6 * 2) } := by
  unfold TCombCfg.topCfg CombZ.cfgZ
  dsimp only
  rw [Nat.mul_div_cancel_left nf (by decide)]
  rfl

/-- The top comb's: `t` teeth, its `2 t` bits past the full combs'. -/
theorem layZT (hc : BaseCfgOk c) {nf t : Nat} (hN : 12 * nf + 2 * t + 8 ≤ 64 * c.n + 64) (ht : 2 ≤ t ∧ t < 9) :
    TCombLayR ((CombZ.cfgZ c nf).topCfg 2 t) (size c) := by
  have h7 := hc.n10
  have hb4 := bitsAt0_le c h7
  have hT : TCombLay (combNegAt c EXPP) (size c) := tcombLayAt hc (.inr rfl)
  have hC := hT.comb
  have hW : combW ((CombZ.cfgZ c nf).topCfg 2 t).toComb = slW c [RX, RY, RZ, TX, TY, TZ, EXPP, T0, T1, T2,
    T3, T4, T5, DX, DY, DZ, TMP] := rfl
  rw [topCfgZ_eq] at hW ⊢
  have hl : ∀ x ∈ [RX, RY, RZ, TX, TY, TZ, EXPP, T0, T1, T2, T3, T4, T5, DX, DY, DZ, TMP], x < 45 := by decide
  obtain hH : 2 ^ (t - 1) ≤ 128 :=
    Nat.le_trans (Nat.pow_le_pow_right (by decide) (show t - 1 ≤ 7 by omega_arith)) (by decide)
  obtain hH' : 16 * c.n * 2 ^ (t - 1) ≤ 16 * 9 * 128 := Nat.mul_le_mul (by omega_arith) hH
  refine ⟨⟨hC.lay, hC.add, hC.ro, hC.nodup, ⟨by rw [TCombCfg.toComb_J]; show 1 ≤ 2; decide,
      by rw [TCombCfg.toComb_J]; show 2 ≤ 4096; decide⟩, ?_, ?_, ?_⟩,
    ⟨ht.1, ht.2⟩, Nat.le_refl _, ?_, ?_, ?_, hT.n8, hT.e16, ?_⟩
  · show bitsAt c.n 0 + nf * (6 * 2) + 4 * 2 ≤ size c; have := size_cases c; omega_arith
  · show bitsAt c.n 0 + nf * (6 * 2) + 3 < 4096; omega_arith
  · intro w hw
    rw [hW] at hw
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hw
    have := sl_bits0 c (hl x hx) (L := nf * (6 * 2) + 4 * 2) (by omega_arith)
    show bitsAt c.n 0 + nf * (6 * 2) + 4 * 2 ≤ c.sl x ∨ c.sl x + 8 * c.n ≤ bitsAt c.n 0 + nf * (6 * 2)
    omega_arith
  · show bitsAt c.n 0 + nf * (6 * 2) + t * 2 + 8 * ((t * 2 - t * 2 + 7) / 8) ≤ size c
    have := size_cases c; rw [Nat.sub_self]; omega_arith
  · show bitsAt c.n 0 + nf * (6 * 2) + t * 2 ≤ 4096; omega_arith
  · intro w hw
    rw [hW] at hw
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hw
    have := sl_bits0 c (hl x hx) (L := nf * (6 * 2) + t * 2 + 8 * 0) (by omega_arith)
    show bitsAt c.n 0 + nf * (6 * 2) + t * 2 + 8 * ((t * 2 - t * 2 + 7) / 8) ≤ c.sl x ∨
      c.sl x + 8 * c.n ≤ bitsAt c.n 0 + nf * (6 * 2)
    rw [Nat.sub_self]; omega_arith
  · show 16 * c.n * 2 ^ (t - 1) ≤ 32768 ∧ 16 * c.n * 2 ^ (t - 1) < 65536
    constructor <;> omega_arith

theorem combAZ (hc : BaseCfgOk c) (nf : Nat) : CombA (CombZ.cfgZ c nf).toComb where
  sl := (combAAt hc (.inr rfl)).sl
  mod := (combAAt hc (.inr rfl)).mod
  call f m' h := (combAAt hc (.inr rfl)).call f m' h

theorem combAZT (hc : BaseCfgOk c) (nf t : Nat) : CombA ((CombZ.cfgZ c nf).topCfg 2 t).toComb where
  sl := (combAAt hc (.inr rfl)).sl
  mod := (combAAt hc (.inr rfl)).mod
  call f m' h := (combAAt hc (.inr rfl)).call f m' h

/-! ## What the curve gives the comb -/

/-- The comb of `nf` full combs of 6 teeth over `P` (`2 P = G`) and a top comb of `t` teeth, in
two rounds, its table `c.tbl`: what `CombZ.comb` needs of the curve. -/
structure CombZOk (c : Cfg) (nf t : Nat) (P : Point c.C) : Prop where
  len : c.tbl.length = nf + 1
  hamb : HambOk c.C P nf 6 2 (c.tbl.take nf)
  top : HRows c.C (zmul (2 ^ (2 * (nf * 6))) P) 1 t 2 [c.tbl.getD nf []]
  tb : 2 ≤ t ∧ t ≤ 6
  nfb : 1 ≤ nf ∧ nf < 2048
  /-- The bits within the `n + 1` words of `k + c₀`. -/
  N : 2 * (nf * 6 + t) + 8 ≤ 64 * c.n + 64
  n2 : 2 ^ (2 * (nf * 6 + t)) < 2 * c.C.n
  nle : c.C.n ≤ 2 ^ (2 * (nf * 6 + t))
  n8 : c.n ≤ 8
  npr : IsPrime c.C.n
  /-- The last addition, of comb `0`'s digit `d` in round `0`, is of distinct points: `n ∤ k - d`. -/
  safe : ∀ k < c.C.n, ¬ (c.C.n : Int) ∣ ((k : Int) - hDig (k + CombZ.c0 c nf t) 6 2 0 0)
  /-- The table in memory is `tcombWords`'s. -/
  words : c.words = none := by rfl

/-- What `CombZ.comb` writes is among what a comb for the signature may write. -/
private theorem combZW_cover {nf : Nat} (hnc : 12 * nf ≤ 64 * c.n + 64) {base : Addr} {m m' : Mem}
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

theorem combZ_ok (hc : BaseCfgOk c) (hC : Law c.C) {nf t : Nat} {P : Point c.C} (h : CombZOk c nf t P) :
    CombCorrect c (CombZ.comb c nf t) := by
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
  unfold CombZ.comb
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
  refine WP.mono (combHJT_ok (g := k < c.C.n ∧ ¬ (c.C.n : Int) ∣ ((k : Int) - hDig (k + CombZ.c0 c nf t) 6 2 0 0))
      hZ hs₂ hM₂ hF (by decide) ?_)
    fun s' ⟨K', U', M', L', R'⟩ => ⟨K₂.trans K', combZW_cover (by omega_arith) (U₂.trans U'), M', L', fun _ hlt => ?_⟩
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
