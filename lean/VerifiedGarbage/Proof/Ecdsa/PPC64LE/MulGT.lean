module

public import VerifiedGarbage.Impl.Ecdsa.PPC64LE.MulGT
public import VerifiedGarbage.Proof.Ecdsa.PPC64LE.MulG
public import VerifiedGarbage.Proof.Weierstrass.PPC64LE.TCombT
public import VerifiedGarbage.Proof.Weierstrass.HambTopComb
public import VerifiedGarbage.Proof.Ecdsa.PPC64LE.HCombZ
public import VerifiedGarbage.Proof.Weierstrass.PPC64LE.TCombSI
public import VerifiedGarbage.Proof.Ecdsa.PPC64LE.HCombW
import VerifiedGarbage.Proof.Weierstrass.PPC64LE.Copy
import VerifiedGarbage.Proof.Framework.PPC64LE.Exec
import VerifiedGarbage.Proof.Framework.PPC64LE.Syms
import VerifiedGarbage.Proof.Mont.PPC64LE.Step
import VerifiedGarbage.Proof.Weierstrass.HambTop
import VerifiedGarbage.Proof.Weierstrass.WinJacMath
import VerifiedGarbage.Proof.Weierstrass.HambFinal
import VerifiedGarbage.Proof.Framework.Omega

/-!
# `vg_<curve>_mul_g` by the comb of any number of rounds with a top comb, on PPC64LE

`Cfg.hGenTLFrom` (`Impl/Ecdsa/PPC64LE/MulGT.lean`) meets `GeneratorPost` (`hGenTLFrom_ok`): `k`
to `DX`, then in the call `k mod n` (`k < 2n`) plus `c₀` to the comb's bits (`hPrepT_ok`), then
`combTL_ok`, its additions safe by the kernel's check of the shape (`topCombOk`), and `zmul_topC0`
from the comb's sum. `Cfg.hGenTWFrom` meets it too (`hGenTWFrom_ok`), by `combTI_ok`.
-/

-- separate module: only the generators of the curves on this comb use it.

@[expose] public section

namespace VG.Proof.Ecdsa.PPC64LE

open VG VG.PPC64LE VG.Impl.Mont VG.Impl.Weierstrass VG.Impl.Weierstrass.PPC64LE
open VG.Impl.Weierstrass.PPC64LE.Mont VG.Impl.Ecdsa.PPC64LE
open VG.Proof.Mont VG.Proof.Mont.PPC64LE VG.Proof.Weierstrass VG.Proof.Weierstrass.PPC64LE

variable {c : Cfg}

/-- `Cfg.hPrepT`: the bits of `B = k mod n + c₀` at `DX`, from `k < 2n` in `DX`. -/
theorem hPrepT_ok (hc : CfgOk c) (hn2 : 2 ≤ c.n) {s : State} {base : Addr} (hs : Ws s base size) (h3 : At s base .r3 0)
    {c0 k : Nat} (hk : wordsVal s.mem base (c.sl DX) c.n = k) (hmn : sv c base s MN = c.C.n)
    (hk2 : k < 2 * c.C.n) (hc0 : c0 < 2 ^ (64 * (c.n + 1))) (hB : k % c.C.n + c0 < 2 ^ (64 * (c.n + 1))) :
    WP isa (c.hPrepT c0) s fun t =>
      (∀ q < 64 * (c.n + 1), t.mem (off base (c.sl DX + q)) = if (k % c.C.n + c0).testBit q then 1 else 0) ∧
      Kp [.r4, .r5, .r6, .r7, .r10, .r11, .r12, .r31] s t ∧ Unch base (hPrepW c) s.mem t.mem := by
  obtain eACC : c.sl ACC = 64 + 8 * c.n * 29 := sl_eq c ACC
  obtain ePT : c.sl PT = 64 + 8 * c.n * 30 := sl_eq c PT
  unfold Cfg.hPrepT
  refine WP.seq (WP.mono (hRedT_ok hc hs h3 hk hmn hk2) fun u ⟨vu, ku, ou⟩ => ?_)
  refine WP.mono (hPrepC_ok (red := false) hc hn2 (ku.ws hs) (ku.at h3) (src := PT) (by decide) (by decide) vu
    ((ou.wordsVal (fun w hw => ?_) ?_).trans hmn) nofun hc0 (by simpa only [Bool.false_eq_true, ↓reduceIte] using hB))
    fun t ⟨bt, kt, ot⟩ => ⟨by simpa only [Bool.false_eq_true, ↓reduceIte] using bt, (ku.mono (by decide)).trans kt,
      (ou.trans ot).cover fun w hw => ?_⟩
  · obtain eMN : c.sl MN = 64 + 8 * c.n * 1 := sl_eq c MN
    obtain eDX : c.sl DX = 64 + 8 * c.n * 17 := sl_eq c DX
    obtain eTMP : c.sl TMP = 64 + 8 * c.n * 2 := sl_eq c TMP
    simp only [hRedTW, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl <;> refine .inl ?_ <;> dsimp only
    · omega_using [eMN, eDX]
    · omega_using [eMN, eTMP]
    · omega_using [eMN, ePT]
  · have h7 := hc.n10
    have hn := hs.nowrap
    have hsz : size = 8192 := rfl
    obtain eMN : c.sl MN = 64 + 8 * c.n * 1 := sl_eq c MN
    omega_arith
  · simp only [hRedTW, hPrepW, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with (rfl | rfl | rfl) | hw
    · exact ⟨(c.sl DX, 64 * (c.n + 1)), by simp, Nat.le_refl _, by dsimp only; omega_using []⟩
    · exact ⟨(c.sl TMP, 8 * c.n), by simp, Nat.le_refl _, Nat.le_refl _⟩
    · exact ⟨(c.sl ACC, 16 * c.n), by simp, by dsimp only; omega_using [eACC, ePT], by dsimp only; omega_using [eACC, ePT]⟩
    · exact ⟨w, by simpa only [hPrepW, List.mem_cons, List.not_mem_nil, or_false] using hw, Nat.le_refl _, Nat.le_refl _⟩

open VG.Proof.Weierstrass.PPC64LE.Mont VG.Proof.Weierstrass.PPC64LE.TComb VG.Proof.Weierstrass.PPC64LE.TCombH
  VG.Proof.Weierstrass.PPC64LE.TCombHI VG.Proof.Weierstrass.PPC64LE.TCombAI VG.Proof.Weierstrass.PPC64LE.TCombSI
  VG.Proof.Weierstrass.PPC64LE.TCombT VG.Proof.Weierstrass.PPC64LE.Point VG.Spec.Weierstrass in
/-- `[k]G` by `Cfg.hGenTLFrom`, for `k < 2n` at `src`: `k` to `DX`, then in
the call `k mod n` and the bits of `B = k mod n + c₀` (`hPrepT_ok`) and
`combTL_ok`, for a shape whose additions the kernel has checked to be safe for
every scalar below `n` (`hok`). -/
theorem hGenTLFrom_ok (hc : CfgOk c) (hn4 : 4 ≤ c.n) {K : TCombCfg} {P : Spec.Weierstrass.Point c.C}
    {tbl : List (List (Nat × Nat))} {rowT : List (Nat × Nat)} {w' st r q : Nat}
    (h : STopT K c.C P tbl rowT st (c.sl DX) w') (hC : Law c.C) (hpr : IsPrime c.C.n)
    (hok : topCombOk c.C.n K.J K.w w' st r q = true)
    (hN : c.hC0R (K.J * K.w * st + w' * st) r + c.C.n ≤ 2 ^ (K.J * K.w * st + w' * st))
    (hKn : K.L.M.n = c.n) (hRx : K.L.R.x = c.sl RX) (hRy : K.L.R.y = c.sl RY) (hRz : K.L.R.z = c.sl RZ)
    (hapart : ∀ x ∈ [K.zero, K.L.S.a, K.L.S.b3], x + 8 * c.n ≤ c.gAt ∧
      ∀ w ∈ hPrepW c, x + 8 * c.n ≤ w.1 ∨ w.1 + w.2 ≤ x)
    (hcover : ∀ w ∈ [(c.sl DX, 8 * c.n)] ++ (c.gAt, 24) ::
      (hPrepWf c ++ writes K),
      ∃ v ∈ ladWp (ladderAt c GX GY) ++ genX c, v.1 ≤ w.1 ∧ w.1 + w.2 ≤ v.1 + v.2)
    (hWg : ∀ w ∈ hPrepWf c ++ writes K, c.gAt + 24 ≤ w.1 ∨ w.1 + w.2 ≤ c.gAt)
    (hNn : K.J * K.w * st + w' * st ≤ 64 * (c.n + 1))
    {s : State} {base T : Addr} (hw : WsReg s base) (ht : TableMem s T (tableWords K c.C (tbl ++ [rowT])))
    (sym : s.syms K.tsym = T) (hd : Region.Disjoint ⟨T, 8 * (tableWords K c.C (tbl ++ [rowT])).length⟩ ⟨base, 8192⟩)
    (zero : wordsVal s.mem base K.zero K.L.M.n = 0)
    (coeffA : wordsVal s.mem base K.L.S.a K.L.M.n = c.C.a * 2 ^ (64 * K.L.M.n) % c.C.p)
    (coeffB : wordsVal s.mem base K.L.S.b3 K.L.M.n = (3 * c.C.b) * 2 ^ (64 * K.L.M.n) % c.C.p)
    {src k : Nat} (hsrc1 : ACC < src) (hsrc2 : src < 45) (hk : sv c base s src = k)
    (hmn : sv c base s MN = c.C.n) (hk2 : k < 2 * c.C.n) :
    WP isa (c.hGenTLFrom K w' st r src) s (GeneratorPost c base k (G c.C) s) := by
  have h7 := hc.n10
  have h0 := hc.n0
  have hsz : size = 8192 := rfl
  have hnw := hw.nowrap
  have hn0 : 0 < c.C.n := by have := hpr.1; omega_using [this]
  have ht1 : 1 ≤ w' * st := Nat.mul_pos h.row.w1 h.cfg.st1
  have hN1 : 1 ≤ K.J * K.w * st + w' * st := by omega_using [ht1]
  have hpw : 2 ^ (K.J * K.w * st + w' * st) ≤ 2 ^ (64 * (c.n + 1)) := Nat.pow_le_pow_right (by decide) hNn
  have hNC : c.C.n ≤ 2 ^ (K.J * K.w * st + w' * st) := Nat.le_trans (Nat.le_add_left _ _) hN
  have hkn : k % c.C.n < c.C.n := Nat.mod_lt _ hn0
  have hB : k % c.C.n + c.hC0R (K.J * K.w * st + w' * st) r < 2 ^ (K.J * K.w * st + w' * st) := by
    omega_using [hkn, hN]
  obtain eDX : c.sl DX = 64 + 8 * c.n * 17 := sl_eq c DX
  obtain eTMP : c.sl TMP = 64 + 8 * c.n * 2 := sl_eq c TMP
  obtain eMN : c.sl MN = 64 + 8 * c.n * 1 := sl_eq c MN
  obtain ePT : c.sl PT = 64 + 8 * c.n * 30 := sl_eq c PT
  obtain eACC : c.sl ACC = 64 + 8 * c.n * 29 := sl_eq c ACC
  obtain eS : c.sl src = 64 + 8 * c.n * src := sl_eq c src
  obtain hg := gAt_eq c
  obtain hsrc' : 8 * c.n * 30 ≤ 8 * c.n * src := Nat.mul_le_mul_left _ (by have hA : ACC = 29 := rfl; omega_using [hsrc1, hA])
  obtain hsrc'' : 8 * c.n * src ≤ 8 * c.n * 44 := Nat.mul_le_mul_left _ (by omega_using [hsrc2])
  have eN : K.w * st * K.J + w' * st = K.J * K.w * st + w' * st := by
    rw [Nat.mul_comm K.J, Nat.mul_right_comm]
  unfold Cfg.hGenTLFrom Cfg.hGenTL
  refine WP.seq (WP.mono_syms (copy_ok c.n (o := c.sl DX) (a := c.sl src) hw.ws hw.at3 (sl_al c _) (sl_al c _)
    (by omega_arith) (by omega_arith) (.inl (by omega_arith))) fun s₁ ⟨v₁, k₁, o₁⟩ sy₁ => ?_)
  have hw₁ : WsReg s₁ base := hw.of_kp k₁
  have rk₁ : Rk powClob s s₁ := (⟨k₁.gpr, k₁.rd, k₁.wr, k₁.sp⟩ : Rk _ s s₁).mono
  obtain O₁ : Unch base [(c.sl DX, 8 * c.n)] s.mem s₁.mem := o₁.unch
  -- What the copy, the saves and the preparation leave: `zero`, `a` and `3b`.
  obtain keep : ∀ (t u : State), Unch base [(c.gAt, 24)] s₁.mem t.mem →
      Unch base (hPrepW c) t.mem u.mem → ∀ x ∈ [K.zero, K.L.S.a, K.L.S.b3],
      wordsVal u.mem base x K.L.M.n = wordsVal s.mem base x K.L.M.n := fun t u O ou x hx => by
    obtain ⟨hx1, hx2⟩ := hapart x hx
    rw [hKn, ou.wordsVal hx2 (by omega_arith),
      O.wordsVal (fun w hw' => by rw [List.mem_singleton.mp hw']; exact .inl hx1) (by omega_arith),
      O₁.wordsVal (fun w hw' => by
        rw [List.mem_singleton.mp hw']
        obtain h2 := hx2 _ (List.mem_cons_self ..)
        dsimp only at h2 ⊢; omega_arith) (by omega_arith)]
  obtain hL : ∀ r, r ∉ powClob → r ∉ linkRegs := fun r hr h => hr (by
    simp only [linkRegs, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> decide)
  obtain hWb : ∀ w ∈ hPrepW c, w.1 + w.2 ≤ 8192 := by
    intro w hw'
    simp only [hPrepW, List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl | rfl | rfl <;> dsimp only <;> omega_arith
  refine WP.mono (gCallR_of hL (by decide) hw₁ hWg
    (P := fun t => (∀ x ∈ [K.L.R.x, K.L.R.y, K.L.R.z], wordsVal t.mem base x K.L.M.n < c.C.p) ∧
      Rep c.C (tmv c.C K.L.M.n base t K.L.R.x) (tmv c.C K.L.M.n base t K.L.R.y)
        (tmv c.C K.L.M.n base t K.L.R.z)
        (zmul (hHiT (k % c.C.n + c.hC0R (K.J * K.w * st + w' * st) r)
          ((k % c.C.n + c.hC0R (K.J * K.w * st + w' * st) r) / 2 ^ (K.J * K.w * st)) K.w w' st K.J (K.J * K.w * st) 0) P))
    (fun t t' e h => by simpa only [tmv, e] using h) fun t hwt O syt trd twr => ?_) fun t ⟨rk, ut, lt, rep⟩ =>
      ⟨rk₁.trans rk, (O₁.trans ut).cover hcover, ?_, ?_⟩
  rotate_left
  · rw [hKn, hRx, hRy, hRz] at lt; exact lt
  · rw [hKn, hRx, hRy, hRz] at rep
    have hB' : k % c.C.n + (2 ^ (K.J * K.w * st + w' * st) - 1 - c.C.n) / 2 < 2 ^ (K.J * K.w * st + w' * st) :=
      Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.le_add_right _ _) _) hB
    have em : mul (k % c.C.n) (G c.C) = mul k (G c.C) :=
      (hamb_final_mod hC h.cfg.hamb.onP h.cfg.hamb.dbl h.cfg.hamb.ord hB' hNC hN1 hc.n_odd rfl).symm.trans
        (hamb_final_mod hC h.cfg.hamb.onP h.cfg.hamb.dbl h.cfg.hamb.ord hB' hNC hN1 hc.n_odd (Nat.mod_mod _ _))
    have e := zmul_topC0 hC h.cfg.hamb.onP h.cfg.hamb.dbl h.cfg.hamb.ord hc.n_odd hN1 rfl hN hNC hkn (r := r)
      (nf := K.J) (w := K.w) (t := w') (s := st)
    rw [show c.hC0R (K.J * K.w * st + w' * st) r = topC0 c.C.n (K.J * K.w * st + w' * st) r from rfl, e, em] at rep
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
  refine WP.seq (WP.mono_syms (hPrepT_ok hc (by omega_using [hn4]) hwt.ws hwt.at3 vt mt hk2
    (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) (Nat.lt_of_lt_of_le hB hpw)) (Nat.lt_of_lt_of_le hB hpw))
    fun u ⟨bu, ku, ou⟩ syu => ?_)
  have hwu : WsReg u base := hwt.of_kp ku
  have rku : Rk powClob t u := (⟨ku.gpr, ku.rd, ku.wr, ku.sp⟩ : Rk _ t u).mono
  refine WP.mono (combTL_ok h hC (by rw [eDX]; omega_arith)
    (zDvd_of_ord hC h.cfg.hamb.onP h.cfg.hamb.ord (Window5.ne_inf_of_dbl h.cfg.hamb.dbl) hpr) hwu
    (((ht.unch (by rw [k₁.rd, k₁.wr]) O₁ (fun w hw' => by
        rw [List.mem_singleton.mp hw']; dsimp only; omega_arith) hd).unch (by rw [trd, twr]) O
      (fun w hw' => by rw [List.mem_singleton.mp hw']; dsimp only; omega_arith) hd).unch
      (by rw [ku.rd, ku.wr]) ou hWb hd)
    (by rw [syu, syt, sy₁]; exact sym) hd
    (by rw [keep t u O ou _ (by simp), zero])
    (fun q hq => bu q (Nat.lt_of_lt_of_le hq (by rw [eN]; exact hNn)))
    (by rw [keep t u O ou _ (by simp), coeffA])
    (by rw [keep t u O ou _ (by simp), coeffB])
    (bm := c.mont c.C.b) (by rw [hKn]; rfl)
    (hsafeT_of_topCombOk hn0 hc.n_odd (by have := h.cfg.J2; omega_using [this]) h.row.w1 h.cfg.st1 rfl hok hN hNC hkn _))
    fun t' ⟨rk, ut, lt, rep⟩ => ⟨(⟨fun r hr => rku.gpr r (fun h => hr (List.mem_cons_of_mem _ h)), rku.rd, rku.wr, rku.sp⟩ :
      Rk (.r30 :: powClob) t u).trans rk, (unch_hPrepWf hn4 ou).trans ut, lt, rep⟩

open VG.Proof.Weierstrass.PPC64LE.Mont VG.Proof.Weierstrass.PPC64LE.TComb VG.Proof.Weierstrass.PPC64LE.TCombH
  VG.Proof.Weierstrass.PPC64LE.TCombHI VG.Proof.Weierstrass.PPC64LE.TCombAI VG.Proof.Weierstrass.PPC64LE.TCombSI
  VG.Proof.Weierstrass.PPC64LE.TCombT VG.Proof.Weierstrass.PPC64LE.Point VG.Spec.Weierstrass in
/-- `[k]G` by `Cfg.hGenTWFrom`, for `k < 2n` at `src`: `k` to `DX`, then in
the call `k mod n` and the bits of `B = k mod n + c₀` (`hPrepWR_ok`) and
`combTI_ok`, for a shape whose additions the kernel has checked to be safe for
every scalar below `n` (`hok`). -/
theorem hGenTWFrom_ok (hc : CfgOk c) (hn4 : 4 ≤ c.n) {K : TCombCfg} {P : Spec.Weierstrass.Point c.C}
    {tbl : List (List (Nat × Nat))} {rowT : List (Nat × Nat)} {w' st r q bAt : Nat}
    (h : STopTI K c.C P tbl rowT st c.hbW w' bAt c.accW) (hC : Law c.C) (hpr : IsPrime c.C.n)
    (hok : topCombOk c.C.n K.J K.w w' st r q = true)
    (hN : c.hC0R (K.J * K.w * st + w' * st) r + c.C.n ≤ 2 ^ (K.J * K.w * st + w' * st)) (hf3 : CombForm.ofA c.C.p c.C.a ≠ .m3)
    (hKn : K.L.M.n = c.n) (hRx : K.L.R.x = c.sl RX) (hRy : K.L.R.y = c.sl RY) (hRz : K.L.R.z = c.sl RZ)
    (hapart : ∀ x ∈ [K.zero, K.L.S.a, K.L.S.b3], x + 8 * c.n ≤ c.gAt ∧
      ∀ w ∈ hRedTW c ++ hPrepWW c, x + 8 * c.n ≤ w.1 ∨ w.1 + w.2 ≤ x)
    (hcover : ∀ w ∈ [(c.sl DX, 8 * c.n)] ++ (c.gAt, 24) ::
      (hPrepWf c ++ [(c.hbW, 64 * (c.n + 1))] ++ lwA K c.accW),
      ∃ v ∈ ladWp (ladderAt c GX GY) ++ genX c, v.1 ≤ w.1 ∧ w.1 + w.2 ≤ v.1 + v.2)
    (hWg : ∀ w ∈ hPrepWf c ++ [(c.hbW, 64 * (c.n + 1))] ++ lwA K c.accW, c.gAt + 24 ≤ w.1 ∨ w.1 + w.2 ≤ c.gAt)
    (hNn : K.J * K.w * st + w' * st ≤ 64 * (c.n + 1))
    {s : State} {base T : Addr} (hw : WsReg s base) (ht : TableMem s T (tableWords K c.C (tbl ++ [rowT])))
    (sym : s.syms K.tsym = T) (hd : Region.Disjoint ⟨T, 8 * (tableWords K c.C (tbl ++ [rowT])).length⟩ ⟨base, 8192⟩)
    (zero : wordsVal s.mem base K.zero K.L.M.n = 0)
    (coeffA : wordsVal s.mem base K.L.S.a K.L.M.n = c.C.a * 2 ^ (64 * K.L.M.n) % c.C.p)
    (coeffB : wordsVal s.mem base K.L.S.b3 K.L.M.n = (3 * c.C.b) * 2 ^ (64 * K.L.M.n) % c.C.p)
    {src k : Nat} (hsrc1 : ACC < src) (hsrc2 : src < 45) (hk : sv c base s src = k)
    (hmn : sv c base s MN = c.C.n) (hk2 : k < 2 * c.C.n) :
    WP isa (c.hGenTWFrom K w' st r src) s (GeneratorPost c base k (G c.C) s) := by
  have h7 := hc.n10
  have h0 := hc.n0
  have hsz : size = 8192 := rfl
  have hnw := hw.nowrap
  have hn0 : 0 < c.C.n := by have := hpr.1; omega_using [this]
  have ht1 : 1 ≤ w' * st := Nat.mul_pos h.row.w1 h.cfg.st1
  have hN1 : 1 ≤ K.J * K.w * st + w' * st := by omega_using [ht1]
  have hpw : 2 ^ (K.J * K.w * st + w' * st) ≤ 2 ^ (64 * (c.n + 1)) := Nat.pow_le_pow_right (by decide) hNn
  have hNC : c.C.n ≤ 2 ^ (K.J * K.w * st + w' * st) := Nat.le_trans (Nat.le_add_left _ _) hN
  have hkn : k % c.C.n < c.C.n := Nat.mod_lt _ hn0
  have hB : k % c.C.n + c.hC0R (K.J * K.w * st + w' * st) r < 2 ^ (K.J * K.w * st + w' * st) := by
    omega_using [hkn, hN]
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
  have eN : K.w * st * K.J + w' * st = K.J * K.w * st + w' * st := by
    rw [Nat.mul_comm K.J, Nat.mul_right_comm]
  unfold Cfg.hGenTWFrom Cfg.hGenTW
  refine WP.seq (WP.mono_syms (copy_ok c.n (o := c.sl DX) (a := c.sl src) hw.ws hw.at3 (sl_al c _) (sl_al c _)
    (by omega_arith) (by omega_arith) (.inl (by omega_arith))) fun s₁ ⟨v₁, k₁, o₁⟩ sy₁ => ?_)
  have hw₁ : WsReg s₁ base := hw.of_kp k₁
  have rk₁ : Rk powClob s s₁ := (⟨k₁.gpr, k₁.rd, k₁.wr, k₁.sp⟩ : Rk _ s s₁).mono
  obtain O₁ : Unch base [(c.sl DX, 8 * c.n)] s.mem s₁.mem := o₁.unch
  -- What the copy, the saves and the preparation leave: `zero`, `a` and `3b`.
  obtain keep : ∀ (t u : State), Unch base [(c.gAt, 24)] s₁.mem t.mem →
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
  refine WP.mono (gCallR_of hL (by decide) hw₁ hWg
    (P := fun t => (∀ x ∈ [K.L.R.x, K.L.R.y, K.L.R.z], wordsVal t.mem base x K.L.M.n < c.C.p) ∧
      Rep c.C (tmv c.C K.L.M.n base t K.L.R.x) (tmv c.C K.L.M.n base t K.L.R.y)
        (tmv c.C K.L.M.n base t K.L.R.z)
        (zmul (hHiT (k % c.C.n + c.hC0R (K.J * K.w * st + w' * st) r)
          ((k % c.C.n + c.hC0R (K.J * K.w * st + w' * st) r) / 2 ^ (K.J * K.w * st)) K.w w' st K.J (K.J * K.w * st) 0) P))
    (fun t t' e h => by simpa only [tmv, e] using h) fun t hwt O syt trd twr => ?_) fun t ⟨rk, ut, lt, rep⟩ =>
      ⟨rk₁.trans rk, (O₁.trans ut).cover hcover, ?_, ?_⟩
  rotate_left
  · rw [hKn, hRx, hRy, hRz] at lt; exact lt
  · rw [hKn, hRx, hRy, hRz] at rep
    have hB' : k % c.C.n + (2 ^ (K.J * K.w * st + w' * st) - 1 - c.C.n) / 2 < 2 ^ (K.J * K.w * st + w' * st) :=
      Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.le_add_right _ _) _) hB
    have em : mul (k % c.C.n) (G c.C) = mul k (G c.C) :=
      (hamb_final_mod hC h.cfg.hamb.onP h.cfg.hamb.dbl h.cfg.hamb.ord hB' hNC hN1 hc.n_odd rfl).symm.trans
        (hamb_final_mod hC h.cfg.hamb.onP h.cfg.hamb.dbl h.cfg.hamb.ord hB' hNC hN1 hc.n_odd (Nat.mod_mod _ _))
    have e := zmul_topC0 hC h.cfg.hamb.onP h.cfg.hamb.dbl h.cfg.hamb.ord hc.n_odd hN1 rfl hN hNC hkn (r := r)
      (nf := K.J) (w := K.w) (t := w') (s := st)
    rw [show c.hC0R (K.J * K.w * st + w' * st) r = topC0 c.C.n (K.J * K.w * st + w' * st) r from rfl, e, em] at rep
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
  refine WP.mono (combTI_ok h hC (by rw [eW]; omega_arith)
    (zDvd_of_ord hC h.cfg.hamb.onP h.cfg.hamb.ord (Window5.ne_inf_of_dbl h.cfg.hamb.dbl) hpr) hwu
    (((ht.unch (by rw [k₁.rd, k₁.wr]) O₁ (fun w hw' => by
        rw [List.mem_singleton.mp hw']; dsimp only; omega_arith) hd).unch (by rw [trd, twr]) O
      (fun w hw' => by rw [List.mem_singleton.mp hw']; dsimp only; omega_arith) hd).unch
      (by rw [ku.rd, ku.wr]) ou hWb hd)
    (by rw [syu, syt, sy₁]; exact sym) hd
    (by rw [keep t u O ou _ (by simp), zero])
    (fun q hq => bu q (Nat.lt_of_lt_of_le hq (by rw [eN]; exact hNn)))
    (by rw [keep t u O ou _ (by simp), coeffA])
    (by rw [eb3, eb, keep t u O ou _ (by simp), coeffB])
    (hsafeT_of_topCombOk hn0 hc.n_odd (by have := h.cfg.J2; omega_using [this]) h.row.w1 h.cfg.st1 rfl hok hN hNC hkn _))
    fun t' ⟨rk, ut, lt, rep⟩ => ⟨(⟨fun r hr => rku.gpr r (fun h => hr (List.mem_cons_of_mem _ h)), rku.rd, rku.wr, rku.sp⟩ :
      Rk (.r30 :: powClob) t u).trans rk, (unch_hRedWf hn4 ou).trans ut, lt, rep⟩

end VG.Proof.Ecdsa.PPC64LE
