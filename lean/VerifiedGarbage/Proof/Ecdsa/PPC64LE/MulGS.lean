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
(`hGenSG_ok`), as `hGenAG_ok` does: `k mod n` (`k < 2n`) plus `c₀` to the
comb's bits, then `combS_ok` on the state after the saves, and
`hamb_final_mod` from the comb's sum (`gTotal`). `Cfg.hGenSWGFrom` meets it
too (`hGenSWGFrom_ok`): `k` to `DX`, then in the call `k mod n` (`hRedT_ok`)
and the bits of `B` (`hPrepWR_ok`), and `combSI_ok`.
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

/-- What `Cfg.hRedT` writes: `DX` and the word after it, `TMP` and `PT`. -/
abbrev hRedTW (c : Cfg) : List (Nat × Nat) := [(c.sl DX, 8 * (c.n + 1)), (c.sl TMP, 8 * c.n), (c.sl PT, 8 * c.n)]

/-- `k mod n` into `PT`, for `k < 2n` in `DX`: `hRed_ok` after the copy. -/
theorem hRedT_ok (hc : CfgOk c) {s : State} {base : Addr} (hs : Ws s base size) (h3 : At s base .r3 0)
    {k : Nat} (hk : wordsVal s.mem base (c.sl DX) c.n = k)
    (hmn : sv c base s MN = c.C.n) (hk2 : k < 2 * c.C.n) :
    WP isa (.block c.hRedT) s fun t =>
      sv c base t PT = k % c.C.n ∧ Kp [.r4, .r7, .r10, .r11, .r12] s t ∧ Unch base (hRedTW c) s.mem t.mem := by
  have h7 := hc.n10
  have h0 := hc.n0
  have hn := hs.nowrap
  have hsz : size = 8192 := rfl
  obtain eDX : c.sl DX = 64 + 8 * c.n * 17 := sl_eq c DX
  obtain eTMP : c.sl TMP = 64 + 8 * c.n * 2 := sl_eq c TMP
  obtain eMN : c.sl MN = 64 + 8 * c.n * 1 := sl_eq c MN
  obtain ePT : c.sl PT = 64 + 8 * c.n * 30 := sl_eq c PT
  unfold Cfg.hRedT
  refine wp_step (exec_li (by decide)) ?_
  refine wp_step (std_ok (hs.write _ _) (h3.write _) (by decide) (d := c.sl DX + 8 * c.n)
    (by rw [eDX]; omega_arith) (by omega_arith)) ?_
  refine wp_step (exec_addi (by decide) (by omega_arith)) ?_
  refine wp_step (exec_addi (by decide) (show c.sl MN < 2 ^ 15 by omega_arith)) ?_
  simp only [List.append_eq, List.nil_append, Nat.zero_add, write_gpr, ite_true]
  generalize hm₂ : (State.write s .r11 0#64).mem.writeW (off base (c.sl DX + 8 * c.n)) 0#64 = m₂
  obtain om₂ : Outside base (c.sl DX + 8 * c.n) 8 s.mem m₂ := by
    rw [← hm₂]; exact writeW_outside _ _ _ (by omega_arith)
  obtain top : word m₂ base (c.sl DX + 8 * c.n) = 0#64 := by rw [← hm₂]; exact word_writeW_self _ _ _ _
  obtain vDX : wordsVal m₂ base (c.sl DX) (c.n + 1) = k := by
    rw [wordsVal_succ_top, top, om₂.wordsVal (.inl (by omega_arith)) (by omega_arith), hk]
    simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.mul_zero, Nat.add_zero]
  refine WP.mono (csub_ok (M := c.MN') (src := c.sl DX) (O := c.sl PT) (m := c.C.n)
    ((((hs.write _ _).store _).write _ _).write _ _) ((((h3.write _).store _).write _).write _) ?_ ?_
    ⟨?_, ?_, ?_, ?_, sl_al c _, sl_al c _, ?_, ?_, ?_, ?_⟩ h0 ?_ ?_) fun t ⟨vt, ot, kt⟩ => ?_
  · simp only [At, write_gpr, reduceCtorEq, ite_false, ite_true]
    rw [h3, off_add, Nat.zero_add]
  · simp only [At, write_gpr, reduceCtorEq, ite_false, ite_true, Cfg.MN']
    rw [h3, off_add, Nat.zero_add]
  · show c.sl DX + 8 * (c.n + 1) ≤ size; omega_arith
  · show c.sl TMP + 8 * c.n ≤ size; omega_arith
  · show c.sl MN + 8 * c.n ≤ size; omega_arith
  · show c.sl PT + 8 * c.n ≤ size; omega_arith
  · show c.sl DX + 8 * (c.n + 1) ≤ c.sl TMP ∨ c.sl TMP + 8 * c.n ≤ c.sl DX; omega_arith
  · show c.sl MN + 8 * c.n ≤ c.sl TMP ∨ c.sl TMP + 8 * c.n ≤ c.sl MN; omega_arith
  · show c.sl DX + 8 * c.n ≤ c.sl PT ∨ c.sl PT + 8 * c.n ≤ c.sl DX; omega_arith
  · show c.sl TMP + 8 * c.n ≤ c.sl PT ∨ c.sl PT + 8 * c.n ≤ c.sl TMP; omega_arith
  · show wordsVal m₂ base (c.sl MN) c.n = c.C.n
    rw [om₂.wordsVal (.inl (by omega_arith)) (by omega_arith)]
    exact hmn
  · show wordsVal m₂ base (c.sl DX) (c.n + 1) < 2 * c.C.n
    rw [vDX]; exact hk2
  · refine ⟨?_, ?_, ?_⟩
    · show wordsVal t.mem base (c.sl PT) c.n = k % c.C.n
      have vt' : wordsVal t.mem base (c.sl PT) c.n = wordsVal m₂ base (c.sl DX) (c.n + 1) % c.C.n := vt
      rw [vt', vDX]
    · exact ((((Kp.write _ _ (by decide)).trans (Kp.store _ _ _)).trans
        (Kp.write _ _ (by decide))).trans (Kp.write _ _ (by decide))).trans (kt.mono (by decide))
    · have ot' : Unch base [(c.sl TMP, 8 * c.n), (c.sl PT, 8 * c.n)] m₂ t.mem := ot
      have om' : Unch base [(c.sl DX + 8 * c.n, 8)] s.mem m₂ := om₂.unch
      refine (om'.trans ot').cover fun w hw => ?_
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl
      · exact ⟨_, List.mem_cons_self .., by dsimp only; omega_arith, by dsimp only; omega_arith⟩
      · exact ⟨_, by simp [hRedTW], Nat.le_refl _, Nat.le_refl _⟩
      · exact ⟨_, by simp [hRedTW], Nat.le_refl _, Nat.le_refl _⟩

/-- `Cfg.hPrepWR`: the bits of `B = k mod n + c₀` in the fifth table of bits,
from `k < 2n` in `DX`. -/
theorem hPrepWR_ok (hc : CfgOk c) {s : State} {base : Addr} (hs : Ws s base size) (h3 : At s base .r3 0)
    {N k : Nat} (hk : wordsVal s.mem base (c.sl DX) c.n = k) (hmn : sv c base s MN = c.C.n)
    (hk2 : k < 2 * c.C.n) (hc0 : c.hC0 N < 2 ^ (64 * (c.n + 1)))
    (hB : k % c.C.n + c.hC0 N < 2 ^ (64 * (c.n + 1))) :
    WP isa (c.hPrepWR N) s fun t =>
      (∀ q < 64 * (c.n + 1), t.mem (off base (c.hbW + q)) = if (k % c.C.n + c.hC0 N).testBit q then 1 else 0) ∧
      Kp [.r4, .r5, .r6, .r7, .r10, .r11, .r12, .r31] s t ∧ Unch base (hRedTW c ++ hPrepWW c) s.mem t.mem := by
  unfold Cfg.hPrepWR
  refine WP.seq (WP.mono (hRedT_ok hc hs h3 hk hmn hk2) fun u ⟨vu, ku, ou⟩ => ?_)
  refine WP.mono (hPrepW_ok hc (ku.ws hs) (ku.at h3) (src := PT) (by decide) (by decide) vu hc0 hB)
    fun t ⟨bt, kt, ot⟩ => ⟨bt, (ku.mono (by decide)).trans kt, ou.trans ot⟩

/-- What `Cfg.hPrepWR` writes, slot by slot (`hPrepWf`), and the fifth table
of bits. -/
theorem unch_hRedWf (hn4 : 4 ≤ c.n) {base : Addr} {m m' : Mem} (h : Unch base (hRedTW c ++ hPrepWW c) m m') :
    Unch base (hPrepWf c ++ [(c.hbW, 64 * (c.n + 1))]) m m' := by
  obtain eACC : c.sl ACC = 64 + 8 * c.n * 29 := sl_eq c ACC
  obtain ePT : c.sl PT = 64 + 8 * c.n * 30 := sl_eq c PT
  have h1 : Unch base ([] ++ (c.sl DX, 8 * c.n * 10) ::
      [(c.sl ACC, 8 * c.n * 2), (c.sl TMP, 8 * c.n), (c.hbW, 64 * (c.n + 1))]) m m' :=
    h.cover fun w hw => by
      simp only [hRedTW, hPrepWW, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with (rfl | rfl | rfl) | (rfl | rfl | rfl)
      · exact ⟨(c.sl DX, 8 * c.n * 10), by simp, Nat.le_refl _, by dsimp only; omega_using [hn4]⟩
      · exact ⟨(c.sl TMP, 8 * c.n), by simp, Nat.le_refl _, Nat.le_refl _⟩
      · exact ⟨(c.sl ACC, 8 * c.n * 2), by simp, by dsimp only; omega_using [eACC, ePT],
          by dsimp only; omega_using [eACC, ePT]⟩
      · exact ⟨(c.sl DX, 8 * c.n * 10), by simp, Nat.le_refl _, by dsimp only; omega_using [hn4]⟩
      · exact ⟨(c.sl ACC, 8 * c.n * 2), by simp, Nat.le_refl _, by dsimp only; omega_using [hn4]⟩
      · exact ⟨_, by simp, Nat.le_refl _, Nat.le_refl _⟩
  have h2 := unch_runs h1
  rw [List.nil_append] at h2
  have h3 := unch_runs (V := (List.range 10).map (fun i => (c.sl DX + 8 * c.n * i, 8 * c.n))) h2
  simpa only [hPrepWf, List.append_assoc, List.cons_append, List.nil_append] using h3

open VG.Proof.Weierstrass.PPC64LE.Mont VG.Proof.Weierstrass.PPC64LE.TComb VG.Proof.Weierstrass.PPC64LE.TCombH
  VG.Proof.Weierstrass.PPC64LE.TCombHI VG.Proof.Weierstrass.PPC64LE.TCombAI VG.Proof.Weierstrass.PPC64LE.TCombSI
  VG.Proof.Weierstrass.PPC64LE.TCombS VG.Proof.Weierstrass.PPC64LE.Point VG.Spec.Weierstrass in
/-- `[k]G` by `Cfg.hGenSWGFrom`, for `k < 2n` at `src`: `k` to `DX`, then in
the call `k mod n` and the bits of `B = k mod n + c₀` (`hPrepWR_ok`) and
`combSI_ok`, on a curve where the comb's last addition is exact for every
scalar below `n` (`hnx`). -/
theorem hGenSWGFrom_ok (hc : CfgOk c) (hn4 : 4 ≤ c.n) {K : TCombCfg} {P : Spec.Weierstrass.Point c.C}
    {tbl : List (List (Nat × Nat))} {w' bAt : Nat} (h : STopSI K c.C P tbl c.hbW w' bAt c.accW) (hC : Law c.C)
    (hS : SSafe c.C (2 * (K.w * K.J + w'))) (hf3 : CombForm.ofA c.C.p c.C.a ≠ .m3)
    (hnx : ∀ k' < c.C.n, ¬ (c.C.n : Int) ∣
      (2 * gPart (k' + c.hC0 (2 * (K.w * K.J + w'))) (sTs K.w K.J w') 1 0 +
        gPart (k' + c.hC0 (2 * (K.w * K.J + w'))) (sTs K.w K.J w') 0 1 -
        gDig (k' + c.hC0 (2 * (K.w * K.J + w'))) 0 K.w 0))
    (hKn : K.L.M.n = c.n) (hRx : K.L.R.x = c.sl RX) (hRy : K.L.R.y = c.sl RY) (hRz : K.L.R.z = c.sl RZ)
    (hapart : ∀ x ∈ [K.zero, K.L.S.a, K.L.S.b3], x + 8 * c.n ≤ c.gAt ∧
      ∀ w ∈ hRedTW c ++ hPrepWW c, x + 8 * c.n ≤ w.1 ∨ w.1 + w.2 ≤ x)
    (hcover : ∀ w ∈ [(c.sl DX, 8 * c.n)] ++ (c.gAt, 16) ::
      (hPrepWf c ++ [(c.hbW, 64 * (c.n + 1))] ++ lwA K c.accW),
      ∃ v ∈ ladWp (ladderAt c GX GY) ++ genX c, v.1 ≤ w.1 ∧ w.1 + w.2 ≤ v.1 + v.2)
    (hWg : ∀ w ∈ hPrepWf c ++ [(c.hbW, 64 * (c.n + 1))] ++ lwA K c.accW, c.gAt + 16 ≤ w.1 ∨ w.1 + w.2 ≤ c.gAt)
    (hNn : 2 * (K.w * K.J + w') ≤ 64 * (c.n + 1)) (hlenN : 8 * c.C.len ≤ 2 * (K.w * K.J + w'))
    {s : State} {base T : Addr} (hw : WsReg s base) (ht : TableMem s T (tableWords K c.C tbl))
    (sym : s.syms K.tsym = T) (hd : Region.Disjoint ⟨T, 8 * (tableWords K c.C tbl).length⟩ ⟨base, 8192⟩)
    (zero : wordsVal s.mem base K.zero K.L.M.n = 0)
    (coeffA : wordsVal s.mem base K.L.S.a K.L.M.n = c.C.a * 2 ^ (64 * K.L.M.n) % c.C.p)
    (coeffB : wordsVal s.mem base K.L.S.b3 K.L.M.n = (3 * c.C.b) * 2 ^ (64 * K.L.M.n) % c.C.p)
    {src k : Nat} (hsrc1 : ACC < src) (hsrc2 : src < 45) (hk : sv c base s src = k)
    (hmn : sv c base s MN = c.C.n) (hk2 : k < 2 * c.C.n) :
    WP isa (c.hGenSWGFrom K w' src) s (GeneratorPost c base k (G c.C) s) := by
  have h7 := hc.n10
  have h0 := hc.n0
  have hsz : size = 8192 := rfl
  have hnw := hw.nowrap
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
  obtain eDX : c.sl DX = 64 + 8 * c.n * 17 := sl_eq c DX
  obtain eTMP : c.sl TMP = 64 + 8 * c.n * 2 := sl_eq c TMP
  obtain eMN : c.sl MN = 64 + 8 * c.n * 1 := sl_eq c MN
  obtain ePT : c.sl PT = 64 + 8 * c.n * 30 := sl_eq c PT
  obtain eACC : c.sl ACC = 64 + 8 * c.n * 29 := sl_eq c ACC
  obtain eW : c.hbW = 4096 + 64 * c.n * 4 := bitsAt_eq c 4
  obtain eS : c.sl src = 64 + 8 * c.n * src := sl_eq c src
  obtain hg := gAt_eq c
  obtain hsrc' : 8 * c.n * 30 ≤ 8 * c.n * src := Nat.mul_le_mul_left _ (by have hA : ACC = 29 := rfl; omega_using [hsrc1, hA])
  obtain hsrc'' : 8 * c.n * src ≤ 8 * c.n * 44 := Nat.mul_le_mul_left _ (by omega_using [hsrc2])
  unfold Cfg.hGenSWGFrom Cfg.hGenSWG
  refine WP.seq (WP.mono_syms (copy_ok c.n (o := c.sl DX) (a := c.sl src) hw.ws hw.at3 (sl_al c _) (sl_al c _)
    (by omega_arith) (by omega_arith) (.inl (by omega_arith))) fun s₁ ⟨v₁, k₁, o₁⟩ sy₁ => ?_)
  have hw₁ : WsReg s₁ base := hw.of_kp k₁
  have rk₁ : Rk powClob s s₁ := (⟨k₁.gpr, k₁.rd, k₁.wr, k₁.sp⟩ : Rk _ s s₁).mono
  obtain O₁ : Unch base [(c.sl DX, 8 * c.n)] s.mem s₁.mem := o₁.unch
  -- What the copy, the saves and the preparation leave: `zero`, `a` and `3b`.
  obtain keep : ∀ (t u : State), Unch base [(c.gAt, 16)] s₁.mem t.mem →
      Unch base (hRedTW c ++ hPrepWW c) t.mem u.mem → ∀ x ∈ [K.zero, K.L.S.a, K.L.S.b3],
      wordsVal u.mem base x K.L.M.n = wordsVal s.mem base x K.L.M.n := fun t u O ou x hx => by
    obtain ⟨hx1, hx2⟩ := hapart x hx
    rw [hKn, ou.wordsVal hx2 (by omega_arith),
      O.wordsVal (fun w hw' => by rw [List.mem_singleton.mp hw']; exact .inl hx1) (by omega_arith),
      O₁.wordsVal (fun w hw' => by
        rw [List.mem_singleton.mp hw']
        obtain h2 := hx2 _ (List.mem_append_left _ (List.mem_cons_self ..))
        dsimp only at h2 ⊢; omega_arith) (by omega_arith)]
  obtain hL : ∀ r, r ∉ powClob → r ∉ linkRegs := fun r hr h => hr (by
    simp only [linkRegs, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> decide)
  obtain hWb : ∀ w ∈ hRedTW c ++ hPrepWW c, w.1 + w.2 ≤ 8192 := by
    intro w hw'
    simp only [hRedTW, hPrepWW, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with (rfl | rfl | rfl) | (rfl | rfl | rfl) <;> dsimp only <;> omega_arith
  refine WP.mono (gCall_of hL (by decide) hw₁ hWg
    (P := fun t => (∀ x ∈ [K.L.R.x, K.L.R.y, K.L.R.z], wordsVal t.mem base x K.L.M.n < c.C.p) ∧
      Rep c.C (tmv c.C K.L.M.n base t K.L.R.x) (tmv c.C K.L.M.n base t K.L.R.y)
        (tmv c.C K.L.M.n base t K.L.R.z)
        (zmul (2 * gPart (k % c.C.n + c.hC0 (2 * (K.w * K.J + w'))) (sTs K.w K.J w') 1 0 +
          gPart (k % c.C.n + c.hC0 (2 * (K.w * K.J + w'))) (sTs K.w K.J w') 0 0) P))
    (fun t t' e h => by simpa only [tmv, e] using h) fun t hwt O syt trd twr => ?_) fun t ⟨rk, ut, lt, rep⟩ =>
      ⟨rk₁.trans rk, (O₁.trans ut).cover hcover, ?_, ?_⟩
  rotate_left
  · rw [hKn, hRx, hRy, hRz] at lt; exact lt
  · rw [hKn, hRx, hRy, hRz, gTotal _ (.inl rfl), sTs_sum,
      show K.w * K.J + w' + (K.w * K.J + w') = 2 * (K.w * K.J + w') by omega_using []] at rep
    unfold Cfg.hC0 at rep
    rw [hamb_final_mod hC h.rows.onP h.rows.dbl h.rows.ord (by unfold Cfg.hC0 at hB; exact hB) hNC hN1
      hc.n_odd (Nat.mod_mod _ _)] at rep
    exact rep
  -- In the call.
  obtain vt : wordsVal t.mem base (c.sl DX) c.n = k := by
    rw [O.wordsVal (fun w hw' => by rw [List.mem_singleton.mp hw']; exact .inl (by omega_arith)) (by omega_arith), v₁]
    exact hk
  obtain mt : sv c base t MN = c.C.n := by
    show wordsVal t.mem base (c.sl MN) c.n = c.C.n
    rw [O.wordsVal (fun w hw' => by rw [List.mem_singleton.mp hw']; exact .inl (by omega_arith)) (by omega_arith),
      O₁.wordsVal (fun w hw' => by rw [List.mem_singleton.mp hw']; exact .inl (by omega_arith)) (by omega_arith)]
    exact hmn
  refine WP.seq (WP.mono_syms (hPrepWR_ok hc hwt.ws hwt.at3 vt mt hk2
    (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) (Nat.lt_of_lt_of_le hB hpw)) (Nat.lt_of_lt_of_le hB hpw))
    fun u ⟨bu, ku, ou⟩ syu => ?_)
  have hwu : WsReg u base := hwt.of_kp ku
  have rku : Rk powClob t u := (⟨ku.gpr, ku.rd, ku.wr, ku.sp⟩ : Rk _ t u).mono
  obtain ⟨eb3, eb⟩ := formSI_b3_ne K hf3 bAt c.C.b
  refine WP.mono (combSI_ok h hC hS hwu
    (((ht.unch (by rw [k₁.rd, k₁.wr]) O₁ (fun w hw' => by
        rw [List.mem_singleton.mp hw']; dsimp only; omega_arith) hd).unch (by rw [trd, twr]) O
      (fun w hw' => by rw [List.mem_singleton.mp hw']; dsimp only; omega_arith) hd).unch
      (by rw [ku.rd, ku.wr]) ou hWb hd)
    (by rw [syu, syt, sy₁]; exact sym) hd
    (by rw [keep t u O ou _ (by simp), zero])
    (fun q hq => bu q (Nat.lt_of_lt_of_le hq hNn))
    (by rw [keep t u O ou _ (by simp), coeffA])
    (by rw [eb3, eb, keep t u O ou _ (by simp), coeffB])
    (hnx _ hkn))
    fun t' ⟨rk, ut, lt, rep⟩ => ⟨rku.trans rk, (unch_hRedWf hn4 ou).trans ut, lt, rep⟩

end VG.Proof.Ecdsa.PPC64LE
