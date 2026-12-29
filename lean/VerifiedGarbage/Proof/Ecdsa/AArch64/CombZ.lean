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

What a comb of `CombZ.cfgZ` computes `[k]G` from: the curve's one table `c.tbl`, its `nf` full
combs' rows and then the top comb's row, which `tblMem_append` splits where the comb reads them,
and the layout of its slots (`layZ`, `layZT`). The comb's additions are exact where
`HSafeT` holds: for two rounds of `tsTop nf 6 t` and `2^N < 2 n`, for every `k < n` but where
its last addition is of equal points (`hsafeT_tsTop_k`), which the curve rules out (`safe`).
-/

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

end VG.Proof.Ecdsa.AArch64
