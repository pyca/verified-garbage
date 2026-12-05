module

public import VerifiedGarbage.Impl.Ecdsa.Verify.AArch64.Sum
public import VerifiedGarbage.Proof.Ecdsa.AArch64.CombLays
public import VerifiedGarbage.Proof.Ecdsa.AArch64.Main
public import VerifiedGarbage.Proof.Weierstrass.AArch64.TCombGeneral
import VerifiedGarbage.Proof.Ecdsa.AArch64.Lays
import VerifiedGarbage.Proof.Ecdsa.Verify.AArch64.SumAll

/-!
# ECDSA on AArch64: the fixed-base comb with the general complete addition

`GeneralSum.comb` computes `[k]G` (`generalCombCorrect`): its additions are
`GeneralSum.sum`, the verification's (`sumOk`).
-/

@[expose] public section

namespace VG.Proof.Ecdsa.AArch64

open VG VG.AArch64 VG.Impl.Mont.AArch64 VG.Impl.Mont VG.Impl.Weierstrass.AArch64 VG.Impl.Weierstrass
open VG.Impl.Ecdsa.AArch64 VG.Impl.Ecdsa.Verify.AArch64
open VG.Proof.Mont.AArch64 VG.Proof.Mont VG.Proof.Weierstrass.AArch64 VG.Proof.Weierstrass Spec.Weierstrass

variable {c : VG.Impl.Ecdsa.AArch64.Cfg}

/-- The verification's addition is the comb's. -/
theorem sumOk (hc : BaseCfgOk c) (ha : c.C.a ≠ 0) :
    GeneralSumOk (combNegAt c EXPP).toComb c.C size (GeneralSum.sum c) := by
  intro base s hs hM hlt
  have hlt : ∀ i ∈ Verify.AArch64.JointKit.sumR, sv c base s i < c.C.p := fun i hi =>
    hlt (c.sl i) (List.mem_map_of_mem (f := c.sl) hi)
  refine WP.mono (Verify.AArch64.JointKit.sum_keep_ok hc hs (fun h => (ha h).elim) hM hlt)
    fun s' ⟨K, S, _, _, U, _, ⟨lz, lx, ly⟩, v⟩ => ⟨S, K, U.mono fun w hw => ?_, ?_, v.trans (Verify.AArch64.JointKit.rcbAdd_swap ..)⟩
  · rw [combAtW_eq]
    exact List.map_subset _ (by decide) hw
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact lx
    · exact ly
    · exact lz

/-- `GeneralSum.comb` computes `[k]G`. -/
theorem generalCombCorrect (hc : BaseCfgOk c) (hC : Law c.C) (hn8 : c.n ≤ 8) (ha : c.C.a ≠ 0)
    (hT : CombOkW c.C Cfg.combW (Cfg.combJ c.n) c.tbl c.start) : CombCorrect c (GeneralSum.comb c) := by
  intro base k T s hs hm hf _
  have hV := tcombVals hc hC hT
  refine WP.mono (generalComb_ok (K := combNegAt c EXPP) (tcombLayAt hc (.inr rfl)) (combAAt hc (.inr rfl)) hC
    (c.mont (3 * c.C.b)) (mont_lt hc _)
    (by
      show toM c.C.p (2 ^ (64 * c.n)) (c.mont (3 * c.C.b)) = _
      rw [toM_cmont hc]) hc.onG
    ⟨hV.len, hV.lenH, hV.tbl_lt, hV.unit, hV.one_lt, hV.one, hV.entry, hV.start_lt, hV.start⟩ hc.p_lt hs hm
    ⟨hf.a, hf.b, hf.ro_lt, hf.zero, hf.bits, hf.k_lt, hf.tsym, hf.tbl, hf.out⟩ hn8 (combCfg_exy c) (sumOk hc ha))
    fun s' ⟨K, U, M, L, R⟩ => ⟨K, U.mono fun w hw => List.mem_append_left _ ?_, M, L, fun _ _ => R⟩
  rw [tcombW_eq]
  have hw : w ∈ slW c [RX, RY, RZ, TX, TY, TZ, EXPP, T0, T1, T2, T3, T4, T5, DX, DY, DZ, TMP] ++
    [(bitsAt c.n 0 + 64 * c.n, 8 * c.combCfg.zw)] := hw
  simp only [List.map_cons, List.map_nil, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw ⊢
  grind

end VG.Proof.Ecdsa.AArch64
