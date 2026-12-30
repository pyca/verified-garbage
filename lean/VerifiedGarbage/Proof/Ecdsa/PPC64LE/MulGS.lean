module

public import VerifiedGarbage.Impl.Ecdsa.PPC64LE.MulGS
public import VerifiedGarbage.Proof.Ecdsa.PPC64LE.MulG
public import VerifiedGarbage.Proof.Weierstrass.PPC64LE.TCombS
public import VerifiedGarbage.Proof.Ecdsa.PPC64LE.HCombZ
public import VerifiedGarbage.Proof.Weierstrass.PPC64LE.TCombSI
public import VerifiedGarbage.Proof.Ecdsa.PPC64LE.HCombW
import VerifiedGarbage.Proof.Weierstrass.PPC64LE.Copy
import VerifiedGarbage.Proof.Mont.PPC64LE.Csub
import VerifiedGarbage.Proof.Weierstrass.HambFinal
import VerifiedGarbage.Proof.Framework.PPC64LE.Exec
import VerifiedGarbage.Proof.Framework.PPC64LE.Syms
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Mont.PPC64LE.Step
import VerifiedGarbage.Proof.Mont.PPC64LE.Row

/-!
# `vg_<curve>_mul_g` by the comb of one accumulator and a narrower top comb, on PPC64LE

`Cfg.hGenSG` (`Impl/Ecdsa/PPC64LE/MulGS.lean`) meets `GeneratorPost`
(`hGenSG_ok`): `k mod n` (`k < 2n`) plus `c₀` to the
comb's bits, then `combS_ok` on the state after the saves, and
`hamb_final_mod` from the comb's sum (`gTotal`).
-/

-- separate module: only the generators of the curves on this comb use it.

@[expose] public section

namespace VG.Proof.Ecdsa.PPC64LE

open VG VG.PPC64LE VG.Impl.Mont VG.Impl.Weierstrass VG.Impl.Weierstrass.PPC64LE
open VG.Impl.Weierstrass.PPC64LE.Mont VG.Impl.Ecdsa.PPC64LE
open VG.Proof.Mont VG.Proof.Mont.PPC64LE VG.Proof.Weierstrass VG.Proof.Weierstrass.PPC64LE

variable {c : Cfg}

open VG.Proof.Weierstrass.PPC64LE.Mont VG.Proof.Weierstrass.PPC64LE.TComb VG.Proof.Weierstrass.PPC64LE.TCombH
  VG.Proof.Weierstrass.PPC64LE.TCombS VG.Proof.Weierstrass.PPC64LE.Point VG.Spec.Weierstrass in
/-- `[k]G` by `Cfg.hGenSG`, for `k < 2n`, on a curve where the comb's last
addition is exact for every scalar below `n` (`hnx`). -/
theorem hGenSG_ok (hc : CfgOk c) (hn4 : 4 ≤ c.n) {K : TCombCfg} {P : Spec.Weierstrass.Point c.C}
    {tbl : List (List (Nat × Nat))} {w' : Nat} (h : STop K c.C P tbl (c.sl DX) w') (hC : Law c.C)
    (hS : SSafe c.C (2 * (K.w * K.J + w')))
    (hnx : ∀ k' < c.C.n, ¬ (c.C.n : Int) ∣
      (2 * gPart (k' + c.hC0 (2 * (K.w * K.J + w'))) (sTs K.w K.J w') 1 0 +
        gPart (k' + c.hC0 (2 * (K.w * K.J + w'))) (sTs K.w K.J w') 0 1 -
        gDig (k' + c.hC0 (2 * (K.w * K.J + w'))) 0 K.w 0))
    (hKn : K.L.M.n = c.n) (hRx : K.L.R.x = c.sl RX) (hRy : K.L.R.y = c.sl RY) (hRz : K.L.R.z = c.sl RZ)
    (hapart : ∀ x ∈ [K.zero, K.L.S.a, K.L.S.b3], x + 8 * c.n ≤ 8192 ∧
      ∀ w ∈ hPrepW c, x + 8 * c.n ≤ w.1 ∨ w.1 + w.2 ≤ x)
    (hcover : ∀ w ∈ hPrepWf c ++ (c.gAt, 16) :: writes K, ∃ v ∈ ladWp (ladderAt c GX GY) ++ genX c,
      v.1 ≤ w.1 ∧ w.1 + w.2 ≤ v.1 + v.2)
    (hWg : ∀ w ∈ writes K, c.gAt + 16 ≤ w.1 ∨ w.1 + w.2 ≤ c.gAt)
    (hgA : ∀ x ∈ [K.zero, K.L.S.a, K.L.S.b3], x + 8 * c.n ≤ c.gAt)
    (hbG : c.sl DX + 2 * (K.w * K.J + w') ≤ c.gAt)
    (hNn : 2 * (K.w * K.J + w') ≤ 64 * (c.n + 1)) (hlenN : 8 * c.C.len ≤ 2 * (K.w * K.J + w'))
    {s : State} {base T : Addr} (hw : WsReg s base) (ht : TableMem s T (tableWords K c.C tbl))
    (sym : s.syms K.tsym = T) (hd : Region.Disjoint ⟨T, 8 * (tableWords K c.C tbl).length⟩ ⟨base, 8192⟩)
    (zero : wordsVal s.mem base K.zero K.L.M.n = 0)
    (coeffA : wordsVal s.mem base K.L.S.a K.L.M.n = c.C.a * 2 ^ (64 * K.L.M.n) % c.C.p)
    (coeffB : wordsVal s.mem base K.L.S.b3 K.L.M.n = (3 * c.C.b) * 2 ^ (64 * K.L.M.n) % c.C.p)
    {src k : Nat} (hsrc1 : ACC < src) (hsrc2 : src < 45) (hk : sv c base s src = k)
    (hmn : sv c base s MN = c.C.n) (hk2 : k < 2 * c.C.n) :
    WP isa (c.hGenSG K w' src) s (GeneratorPost c base k (G c.C) s) := by
  have h7 := hc.n10
  have hN1 : 1 ≤ 2 * (K.w * K.J + w') := by have := h.w1; omega_using [this]
  have hpw : 2 ^ (2 * (K.w * K.J + w')) ≤ 2 ^ (64 * (c.n + 1)) := Nat.pow_le_pow_right (by decide) hNn
  have hNC : c.C.n ≤ 2 ^ (2 * (K.w * K.J + w')) :=
    Nat.le_of_lt (Nat.lt_of_lt_of_le hc.n_enc (Nat.pow_le_pow_right (by decide) hlenN))
  have hkn : k % c.C.n < c.C.n := Nat.mod_lt _ hS.n0
  have hB : k % c.C.n + c.hC0 (2 * (K.w * K.J + w')) < 2 ^ (2 * (K.w * K.J + w')) := by
    have hpow : 2 ^ (2 * (K.w * K.J + w')) = 2 * 2 ^ (2 * (K.w * K.J + w') - 1) := by
      rw [← Nat.pow_succ']; congr 1; omega_using [hN1]
    unfold Cfg.hC0
    generalize k % c.C.n = k' at hkn ⊢
    omega_using [hkn, hNC, hpow]
  unfold Cfg.hGenSG
  refine WP.seq (WP.mono_syms (hPrep_ok (red := true) hc (by omega_using [hn4]) hw.ws hw.at3 hsrc1 hsrc2 hk hmn
    (fun _ => hk2) (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) (Nat.lt_of_lt_of_le hB hpw))
    (Nat.lt_of_lt_of_le hB hpw)) fun u ⟨bu, ku, ou⟩ syu => ?_)
  simp only [↓reduceIte] at bu
  have hwu : WsReg u base := hw.of_kp ku
  have rku : Rk powClob s u := (⟨ku.gpr, ku.rd, ku.wr, ku.sp⟩ : Rk _ s u).mono
  have hWb : ∀ w ∈ hPrepW c, w.1 + w.2 ≤ 8192 := by
    obtain eDX : c.sl DX = 64 + 8 * c.n * 17 := sl_eq c DX
    obtain eTMP : c.sl TMP = 64 + 8 * c.n * 2 := sl_eq c TMP
    obtain eACC : c.sl ACC = 64 + 8 * c.n * 29 := sl_eq c ACC
    intro w hw'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl | rfl | rfl <;> dsimp only <;> omega_arith
  have keepW : ∀ x ∈ [K.zero, K.L.S.a, K.L.S.b3], wordsVal u.mem base x K.L.M.n = wordsVal s.mem base x K.L.M.n :=
    fun x hx => by
      obtain ⟨hx1, hx2⟩ := hapart x hx
      rw [hKn]; exact ou.wordsVal hx2 (by have := hw.nowrap; omega_using [hx1, this])
  obtain hg := gAt_eq c
  have hnw := hw.nowrap
  obtain keepG : ∀ (t : State), Unch base [(c.gAt, 16)] u.mem t.mem → ∀ x ∈ [K.zero, K.L.S.a, K.L.S.b3],
      wordsVal t.mem base x K.L.M.n = wordsVal u.mem base x K.L.M.n := fun t O x hx => by
    obtain hx1 := hgA x hx
    rw [hKn]
    exact O.wordsVal (fun w hw' => by rw [List.mem_singleton.mp hw']; exact .inl hx1) (by omega_arith)
  obtain hL : ∀ r, r ∉ powClob → r ∉ linkRegs := fun r hr h => hr (by
    simp only [linkRegs, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> decide)
  refine WP.mono (gCall_of hL (by decide) hwu hWg
    (P := fun t => (∀ x ∈ [K.L.R.x, K.L.R.y, K.L.R.z], wordsVal t.mem base x K.L.M.n < c.C.p) ∧
      Rep c.C (tmv c.C K.L.M.n base t K.L.R.x) (tmv c.C K.L.M.n base t K.L.R.y)
        (tmv c.C K.L.M.n base t K.L.R.z)
        (zmul (2 * gPart (k % c.C.n + c.hC0 (2 * (K.w * K.J + w'))) (sTs K.w K.J w') 1 0 +
          gPart (k % c.C.n + c.hC0 (2 * (K.w * K.J + w'))) (sTs K.w K.J w') 0 0) P))
    (fun t t' e h => by simpa only [tmv, e] using h)
    (fun t hwt O syt trd twr => WP.mono (combS_ok h hC hS hwt ((ht.unch (by rw [ku.rd, ku.wr]) ou hWb hd).unch
        (by rw [trd, twr]) O (fun w hw' => by rw [List.mem_singleton.mp hw']; dsimp only; omega_arith) hd)
      (by rw [syt, syu]; exact sym) hd
      (by rw [keepG t O _ (by simp), keepW _ (by simp), zero]) (fun q hq => by
        rw [O.byte (fun w hw' => by rw [List.mem_singleton.mp hw']; dsimp only; omega_arith) (by omega_arith)]
        exact bu q (Nat.lt_of_lt_of_le hq hNn))
      (by rw [keepG t O _ (by simp), keepW _ (by simp), coeffA]) (by rw [keepG t O _ (by simp), keepW _ (by simp), coeffB])
      (bm := c.mont c.C.b) (by rw [hKn]; rfl) (hnx _ hkn))
      fun t' ⟨rk, ut, lt, rep⟩ => ⟨rk, ut, lt, rep⟩))
    fun t ⟨rk, ut, lt, rep⟩ => ⟨rku.trans rk, ((unch_hPrepWf hn4 ou).trans ut).cover hcover, ?_, ?_⟩
  · rw [hKn, hRx, hRy, hRz] at lt; exact lt
  · rw [hKn, hRx, hRy, hRz, gTotal _ (.inl rfl), sTs_sum,
      show K.w * K.J + w' + (K.w * K.J + w') = 2 * (K.w * K.J + w') by omega_using []] at rep
    unfold Cfg.hC0 at rep
    rw [hamb_final_mod hC h.rows.onP h.rows.dbl h.rows.ord (by unfold Cfg.hC0 at hB; exact hB) hNC hN1
      hc.n_odd (Nat.mod_mod _ _)] at rep
    exact rep

open VG.Proof.Weierstrass.PPC64LE.Mont VG.Proof.Weierstrass.PPC64LE.TComb VG.Proof.Weierstrass.PPC64LE.TCombH
  VG.Proof.Weierstrass.PPC64LE.TCombS VG.Proof.Weierstrass.PPC64LE.Point VG.Spec.Weierstrass in
/-- `[k]G` by `Cfg.hGenSGL` (`hGenSG_ok` with `combSL`, the call keeping `r30` too), for `k < 2n`, on a curve where the comb's last
addition is exact for every scalar below `n` (`hnx`). -/
theorem hGenSGL_ok (hc : CfgOk c) (hn4 : 4 ≤ c.n) {K : TCombCfg} {P : Spec.Weierstrass.Point c.C}
    {tbl : List (List (Nat × Nat))} {w' : Nat} (h : STop K c.C P tbl (c.sl DX) w') (hC : Law c.C)
    (hS : SSafe c.C (2 * (K.w * K.J + w')))
    (hnx : ∀ k' < c.C.n, ¬ (c.C.n : Int) ∣
      (2 * gPart (k' + c.hC0 (2 * (K.w * K.J + w'))) (sTs K.w K.J w') 1 0 +
        gPart (k' + c.hC0 (2 * (K.w * K.J + w'))) (sTs K.w K.J w') 0 1 -
        gDig (k' + c.hC0 (2 * (K.w * K.J + w'))) 0 K.w 0))
    (hKn : K.L.M.n = c.n) (hRx : K.L.R.x = c.sl RX) (hRy : K.L.R.y = c.sl RY) (hRz : K.L.R.z = c.sl RZ)
    (hapart : ∀ x ∈ [K.zero, K.L.S.a, K.L.S.b3], x + 8 * c.n ≤ 8192 ∧
      ∀ w ∈ hPrepW c, x + 8 * c.n ≤ w.1 ∨ w.1 + w.2 ≤ x)
    (hcover : ∀ w ∈ hPrepWf c ++ (c.gAt, 24) :: writes K, ∃ v ∈ ladWp (ladderAt c GX GY) ++ genX c,
      v.1 ≤ w.1 ∧ w.1 + w.2 ≤ v.1 + v.2)
    (hWg : ∀ w ∈ writes K, c.gAt + 24 ≤ w.1 ∨ w.1 + w.2 ≤ c.gAt)
    (hgA : ∀ x ∈ [K.zero, K.L.S.a, K.L.S.b3], x + 8 * c.n ≤ c.gAt)
    (hbG : c.sl DX + 2 * (K.w * K.J + w') ≤ c.gAt)
    (hNn : 2 * (K.w * K.J + w') ≤ 64 * (c.n + 1)) (hlenN : 8 * c.C.len ≤ 2 * (K.w * K.J + w'))
    {s : State} {base T : Addr} (hw : WsReg s base) (ht : TableMem s T (tableWords K c.C tbl))
    (sym : s.syms K.tsym = T) (hd : Region.Disjoint ⟨T, 8 * (tableWords K c.C tbl).length⟩ ⟨base, 8192⟩)
    (zero : wordsVal s.mem base K.zero K.L.M.n = 0)
    (coeffA : wordsVal s.mem base K.L.S.a K.L.M.n = c.C.a * 2 ^ (64 * K.L.M.n) % c.C.p)
    (coeffB : wordsVal s.mem base K.L.S.b3 K.L.M.n = (3 * c.C.b) * 2 ^ (64 * K.L.M.n) % c.C.p)
    {src k : Nat} (hsrc1 : ACC < src) (hsrc2 : src < 45) (hk : sv c base s src = k)
    (hmn : sv c base s MN = c.C.n) (hk2 : k < 2 * c.C.n) :
    WP isa (c.hGenSGL K w' src) s (GeneratorPost c base k (G c.C) s) := by
  have h7 := hc.n10
  have hN1 : 1 ≤ 2 * (K.w * K.J + w') := by have := h.w1; omega_using [this]
  have hpw : 2 ^ (2 * (K.w * K.J + w')) ≤ 2 ^ (64 * (c.n + 1)) := Nat.pow_le_pow_right (by decide) hNn
  have hNC : c.C.n ≤ 2 ^ (2 * (K.w * K.J + w')) :=
    Nat.le_of_lt (Nat.lt_of_lt_of_le hc.n_enc (Nat.pow_le_pow_right (by decide) hlenN))
  have hkn : k % c.C.n < c.C.n := Nat.mod_lt _ hS.n0
  have hB : k % c.C.n + c.hC0 (2 * (K.w * K.J + w')) < 2 ^ (2 * (K.w * K.J + w')) := by
    have hpow : 2 ^ (2 * (K.w * K.J + w')) = 2 * 2 ^ (2 * (K.w * K.J + w') - 1) := by
      rw [← Nat.pow_succ']; congr 1; omega_using [hN1]
    unfold Cfg.hC0
    generalize k % c.C.n = k' at hkn ⊢
    omega_using [hkn, hNC, hpow]
  unfold Cfg.hGenSGL
  refine WP.seq (WP.mono_syms (hPrep_ok (red := true) hc (by omega_using [hn4]) hw.ws hw.at3 hsrc1 hsrc2 hk hmn
    (fun _ => hk2) (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) (Nat.lt_of_lt_of_le hB hpw))
    (Nat.lt_of_lt_of_le hB hpw)) fun u ⟨bu, ku, ou⟩ syu => ?_)
  simp only [↓reduceIte] at bu
  have hwu : WsReg u base := hw.of_kp ku
  have rku : Rk powClob s u := (⟨ku.gpr, ku.rd, ku.wr, ku.sp⟩ : Rk _ s u).mono
  have hWb : ∀ w ∈ hPrepW c, w.1 + w.2 ≤ 8192 := by
    obtain eDX : c.sl DX = 64 + 8 * c.n * 17 := sl_eq c DX
    obtain eTMP : c.sl TMP = 64 + 8 * c.n * 2 := sl_eq c TMP
    obtain eACC : c.sl ACC = 64 + 8 * c.n * 29 := sl_eq c ACC
    intro w hw'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl | rfl | rfl <;> dsimp only <;> omega_arith
  have keepW : ∀ x ∈ [K.zero, K.L.S.a, K.L.S.b3], wordsVal u.mem base x K.L.M.n = wordsVal s.mem base x K.L.M.n :=
    fun x hx => by
      obtain ⟨hx1, hx2⟩ := hapart x hx
      rw [hKn]; exact ou.wordsVal hx2 (by have := hw.nowrap; omega_using [hx1, this])
  obtain hg := gAt_eq c
  have hnw := hw.nowrap
  obtain keepG : ∀ (t : State), Unch base [(c.gAt, 24)] u.mem t.mem → ∀ x ∈ [K.zero, K.L.S.a, K.L.S.b3],
      wordsVal t.mem base x K.L.M.n = wordsVal u.mem base x K.L.M.n := fun t O x hx => by
    obtain hx1 := hgA x hx
    rw [hKn]
    exact O.wordsVal (fun w hw' => by rw [List.mem_singleton.mp hw']; exact .inl hx1) (by omega_arith)
  obtain hL : ∀ r, r ∉ powClob → r ∉ linkRegs := fun r hr h => hr (by
    simp only [linkRegs, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> decide)
  refine WP.mono (gCallR_of hL (by decide) hwu hWg
    (P := fun t => (∀ x ∈ [K.L.R.x, K.L.R.y, K.L.R.z], wordsVal t.mem base x K.L.M.n < c.C.p) ∧
      Rep c.C (tmv c.C K.L.M.n base t K.L.R.x) (tmv c.C K.L.M.n base t K.L.R.y)
        (tmv c.C K.L.M.n base t K.L.R.z)
        (zmul (2 * gPart (k % c.C.n + c.hC0 (2 * (K.w * K.J + w'))) (sTs K.w K.J w') 1 0 +
          gPart (k % c.C.n + c.hC0 (2 * (K.w * K.J + w'))) (sTs K.w K.J w') 0 0) P))
    (fun t t' e h => by simpa only [tmv, e] using h)
    (fun t hwt O syt trd twr => WP.mono (combSL_ok h hC (by rw [sl_eq c DX]; omega_arith) hS hwt ((ht.unch (by rw [ku.rd, ku.wr]) ou hWb hd).unch
        (by rw [trd, twr]) O (fun w hw' => by rw [List.mem_singleton.mp hw']; dsimp only; omega_arith) hd)
      (by rw [syt, syu]; exact sym) hd
      (by rw [keepG t O _ (by simp), keepW _ (by simp), zero]) (fun q hq => by
        rw [O.byte (fun w hw' => by rw [List.mem_singleton.mp hw']; dsimp only; omega_arith) (by omega_arith)]
        exact bu q (Nat.lt_of_lt_of_le hq hNn))
      (by rw [keepG t O _ (by simp), keepW _ (by simp), coeffA]) (by rw [keepG t O _ (by simp), keepW _ (by simp), coeffB])
      (bm := c.mont c.C.b) (by rw [hKn]; rfl) (hnx _ hkn))
      fun t' ⟨rk, ut, lt, rep⟩ => ⟨rk, ut, lt, rep⟩))
    fun t ⟨rk, ut, lt, rep⟩ => ⟨rku.trans rk, ((unch_hPrepWf hn4 ou).trans ut).cover hcover, ?_, ?_⟩
  · rw [hKn, hRx, hRy, hRz] at lt; exact lt
  · rw [hKn, hRx, hRy, hRz, gTotal _ (.inl rfl), sTs_sum,
      show K.w * K.J + w' + (K.w * K.J + w') = 2 * (K.w * K.J + w') by omega_using []] at rep
    unfold Cfg.hC0 at rep
    rw [hamb_final_mod hC h.rows.onP h.rows.dbl h.rows.ord (by unfold Cfg.hC0 at hB; exact hB) hNC hN1
      hc.n_odd (Nat.mod_mod _ _)] at rep
    exact rep

end VG.Proof.Ecdsa.PPC64LE
