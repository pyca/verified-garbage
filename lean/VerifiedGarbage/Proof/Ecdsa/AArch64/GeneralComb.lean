module

public import VerifiedGarbage.Impl.Ecdsa.Verify.AArch64.Sum
public import VerifiedGarbage.Proof.Ecdsa.AArch64.CombLays
public import VerifiedGarbage.Proof.Ecdsa.AArch64.Main
public import VerifiedGarbage.Proof.Weierstrass.AArch64.TCombGeneral
import VerifiedGarbage.Proof.Ecdsa.AArch64.Lays
import VerifiedGarbage.Proof.Framework.AArch64.Call

/-!
# ECDSA on AArch64: the fixed-base comb with the general complete addition

`GeneralSum.comb` computes `[k]G` (`generalCombCorrect`), for a curve whose
field has a shared product: its additions are `GeneralSum.sum`, the
verification's function (`sumOk`).
-/

@[expose] public section

namespace VG.Proof.Ecdsa.AArch64

open VG VG.AArch64 VG.Impl.Mont.AArch64 VG.Impl.Mont VG.Impl.Weierstrass.AArch64 VG.Impl.Weierstrass
open VG.Impl.Ecdsa.AArch64 VG.Impl.Ecdsa.Verify.AArch64
open VG.Proof.Mont.AArch64 VG.Proof.Mont VG.Proof.Weierstrass.AArch64 VG.Proof.Weierstrass Spec.Weierstrass

variable {c : VG.Impl.Ecdsa.AArch64.Cfg}

theorem inlineSum_eq (hP : (prodField? c.MP').isSome = true) (ha : c.C.a ≠ 0) :
    GeneralSum.inlineSum c = TCombCfg.generalAdd (combNegAt c EXPP) := by
  obtain ⟨P, hP⟩ := Option.isSome_iff_exists.mp hP
  unfold GeneralSum.inlineSum GeneralSum.formula TCombCfg.generalAdd
  rw [ite_eq_right_of_eq_false _ _ (eq_false ha)]
  have hc : copy c.n (c.sl RX) (c.sl DX) ++ (copy c.n (c.sl RY) (c.sl DY) ++ copy c.n (c.sl RZ) (c.sl DZ)) =
      copyPt c.n (c.pt RX RY RZ) (c.pt DX DY DZ) := (List.append_assoc ..).symm
  rw [hc]
  cases Mont.regsName c.n c.C.p with
  | none => rfl
  | some f => simp only [fprogL, hP]; rfl

/-- The verification's addition is the comb's. -/
theorem sumOk (hc : BaseCfgOk c) (hP : (prodField? c.MP').isSome = true) (ha : c.C.a ≠ 0) :
    GeneralSumOk (combNegAt c EXPP).toComb c.C size (GeneralSum.sum c) := by
  intro base s hs hM hlt
  have hL := combLayAt hc (.inr rfl)
  have body : ∀ {u : State}, Scr u base size → u.mem = s.mem → WP isa (GeneralSum.inlineSum c) u fun s' =>
      s'.gpr .x30 = u.gpr .x30 ∧ GeneralSumPost (combNegAt c EXPP).toComb c.C
        (tmv c.C c.n base u ((combNegAt c EXPP).toComb.neg)) base size u s' := fun hu hm => by
    rw [inlineSum_eq hP ha]
    exact generalSumCore_ok hL (combAAt hc (.inr rfl)) (unitMod_pow_two hc.p_odd (64 * c.n)) hu
      (by rw [hm]; exact hM) (by rw [hm]; exact hlt) (generalApart hL)
  rw [GeneralSum.sum]
  split
  · obtain ⟨tr, t, exec, link, post⟩ := body (u := s.callEntry)
      ⟨(State.callEntry_gpr s (by decide)).trans hs.x0, hs.wr, hs.nowrap, hs.enc⟩ rfl
    refine ⟨_, t, Exec.call (call_callEntry s) exec (by simp only [isa, ret, link, ite_true]),
      post.scr, ⟨fun r hr => ?_, post.keep.rd, post.keep.wr, post.keep.sp⟩, post.unch, post.lt, post.val⟩
    rw [post.keep.gpr r hr, State.callEntry_gpr s (fun hl => hr ?_)]
    simp only [linkRegs, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl <;> simp [clob]
  · exact WP.mono (body hs rfl) fun _ h => h.2

/-- `GeneralSum.comb` computes `[k]G`. -/
theorem generalCombCorrect (hc : BaseCfgOk c) (hC : Law c.C) (hn8 : c.n ≤ 8)
    (hP : (prodField? c.MP').isSome = true) (ha : c.C.a ≠ 0)
    (hT : CombOkW c.C Cfg.combW (Cfg.combJ c.n) c.tbl c.start) : CombCorrect c (GeneralSum.comb c) := by
  intro base k T s hs hm hf
  have hV := tcombVals hc hC hT
  refine WP.mono (generalComb_ok (K := combNegAt c EXPP) (tcombLayAt hc (.inr rfl)) (combAAt hc (.inr rfl)) hC
    (c.mont (3 * c.C.b)) (mont_lt hc _)
    (by
      show toM c.C.p (2 ^ (64 * c.n)) (c.mont (3 * c.C.b)) = _
      rw [toM_cmont hc]) hc.onG
    ⟨hV.len, hV.lenH, hV.tbl_lt, hV.unit, hV.one_lt, hV.one, hV.entry, hV.start_lt, hV.start⟩ hc.p_lt hs hm
    ⟨hf.a, hf.b, hf.ro_lt, hf.zero, hf.bits, hf.k_lt, hf.tsym, hf.tbl, hf.out⟩ hn8 (combCfg_exy c) (sumOk hc hP ha))
    fun s' ⟨K, U, M, L, R⟩ => ⟨K, U.mono fun w hw => ?_, M, L, R⟩
  rw [combPW, tcombW_eq]
  have hw : w ∈ slW c [RX, RY, RZ, TX, TY, TZ, EXPP, T0, T1, T2, T3, T4, T5, DX, DY, DZ, TMP] ++
    [(bitsAt c.n 0 + 64 * c.n, 8 * c.combCfg.zw)] := hw
  simp only [List.map_cons, List.map_nil, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw ⊢
  grind

end VG.Proof.Ecdsa.AArch64
