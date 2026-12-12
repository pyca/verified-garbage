module

public import VerifiedGarbage.Impl.Ecdsa.PPC64LE.MulGS
public import VerifiedGarbage.Proof.Ecdsa.PPC64LE.MulG
public import VerifiedGarbage.Proof.Weierstrass.PPC64LE.TCombS
import VerifiedGarbage.Proof.Weierstrass.HambFinal
import VerifiedGarbage.Proof.Weierstrass.PPC64LE.TCombJ
import VerifiedGarbage.Proof.Weierstrass.PPC64LE.Copy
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
/-- `Cfg.hGenSG`, for `k < 2n`: its frame, and `[k]G` where the comb's last
addition is exact for `k mod n`. -/
theorem hGenSGc_ok (hc : CfgOk c) (hn4 : 4 ≤ c.n) {K : TCombCfg} {P : Spec.Weierstrass.Point c.C}
    {tbl : List (List (Nat × Nat))} {w' : Nat} (h : STop K c.C P tbl (c.sl DX) w') (hC : Law c.C)
    (hS : SSafe c.C (2 * (K.w * K.J + w')))
    (hKn : K.L.M.n = c.n) (hRx : K.L.R.x = c.sl RX) (hRy : K.L.R.y = c.sl RY) (hRz : K.L.R.z = c.sl RZ)
    (hapart : ∀ x ∈ [K.zero, K.L.S.a, K.L.S.b3], x + 8 * c.n ≤ 8192 ∧
      ∀ w ∈ hPrepW c, x + 8 * c.n ≤ w.1 ∨ w.1 + w.2 ≤ x)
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
    WP isa (c.hGenSG K w' src) s fun t => Rk powClob s t ∧
      Unch base (hPrepWf c ++ (c.gAt, 16) :: writes K) s.mem t.mem ∧
      (∀ x ∈ [c.sl RX, c.sl RY, c.sl RZ], wordsVal t.mem base x c.n < c.C.p) ∧
      (¬ (c.C.n : Int) ∣
      (2 * gPart (k % c.C.n + c.hC0 (2 * (K.w * K.J + w'))) (sTs K.w K.J w') 1 0 +
        gPart (k % c.C.n + c.hC0 (2 * (K.w * K.J + w'))) (sTs K.w K.J w') 0 1 -
        gDig (k % c.C.n + c.hC0 (2 * (K.w * K.J + w'))) 0 K.w 0) →
        Rep c.C (tmv c.C c.n base t (c.sl RX)) (tmv c.C c.n base t (c.sl RY)) (tmv c.C c.n base t (c.sl RZ))
          (mul k (G c.C))) := by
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
      (¬ (c.C.n : Int) ∣
      (2 * gPart (k % c.C.n + c.hC0 (2 * (K.w * K.J + w'))) (sTs K.w K.J w') 1 0 +
        gPart (k % c.C.n + c.hC0 (2 * (K.w * K.J + w'))) (sTs K.w K.J w') 0 1 -
        gDig (k % c.C.n + c.hC0 (2 * (K.w * K.J + w'))) 0 K.w 0) → Rep c.C (tmv c.C K.L.M.n base t K.L.R.x) (tmv c.C K.L.M.n base t K.L.R.y)
        (tmv c.C K.L.M.n base t K.L.R.z)
        (zmul (2 * gPart (k % c.C.n + c.hC0 (2 * (K.w * K.J + w'))) (sTs K.w K.J w') 1 0 +
          gPart (k % c.C.n + c.hC0 (2 * (K.w * K.J + w'))) (sTs K.w K.J w') 0 0) P)))
    (fun t t' e h => by simpa only [tmv, e] using h)
    (fun t hwt O syt trd twr => WP.mono (combS_ok h hC hS hwt ((ht.unch (by rw [ku.rd, ku.wr]) ou hWb hd).unch
        (by rw [trd, twr]) O (fun w hw' => by rw [List.mem_singleton.mp hw']; dsimp only; omega_arith) hd)
      (by rw [syt, syu]; exact sym) hd
      (by rw [keepG t O _ (by simp), keepW _ (by simp), zero]) (fun q hq => by
        rw [O.byte (fun w hw' => by rw [List.mem_singleton.mp hw']; dsimp only; omega_arith) (by omega_arith)]
        exact bu q (Nat.lt_of_lt_of_le hq hNn))
      (by rw [keepG t O _ (by simp), keepW _ (by simp), coeffA]) (by rw [keepG t O _ (by simp), keepW _ (by simp), coeffB])
      (bm := c.mont c.C.b) (by rw [hKn]; rfl))
      fun t' ⟨rk, ut, lt, rep⟩ => ⟨rk, ut, lt, rep⟩))
    fun t ⟨rk, ut, lt, rep⟩ => ⟨rku.trans rk, (unch_hPrepWf hn4 ou).trans ut, ?_, fun g => ?_⟩
  · rw [hKn, hRx, hRy, hRz] at lt; exact lt
  · obtain rep := rep g
    rw [hKn, hRx, hRy, hRz, gTotal _ (.inl rfl), sTs_sum,
      show K.w * K.J + w' + (K.w * K.J + w') = 2 * (K.w * K.J + w') by omega_using []] at rep
    unfold Cfg.hC0 at rep
    rw [hamb_final_mod hC h.rows.onP h.rows.dbl h.rows.ord (by unfold Cfg.hC0 at hB; exact hB) hNC hN1
      hc.n_odd (Nat.mod_mod _ _)] at rep
    exact rep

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
    WP isa (c.hGenSG K w' src) s (GeneratorPost c base k (G c.C) s) :=
  WP.mono (hGenSGc_ok hc hn4 h hC hS hKn hRx hRy hRz hapart hWg hgA hbG hNn hlenN hw ht sym hd zero coeffA coeffB
    hsrc1 hsrc2 hk hmn hk2) fun _ ⟨rk, ut, lt, rep⟩ =>
      ⟨rk, ut.cover hcover, lt, rep (hnx _ (Nat.mod_lt _ hS.n0))⟩

/-! ## The scalars the comb cannot give -/

open VG.Proof.Weierstrass.PPC64LE.Mont (WsReg)

/-- Words that read the same, as numbers, are the same. -/
private theorem word_eq_of_wordsValS {m : Mem} {base : Addr} : ∀ {d d' k : Nat},
    wordsVal m base d k = wordsVal m base d' k → ∀ j < k, word m base (d + 8 * j) = word m base (d' + 8 * j)
  | _, _, 0, _, _, hj => absurd hj (Nat.not_lt_zero _)
  | d, d', k + 1, h, j, hj => by
    simp only [wordsVal] at h
    obtain ha := (word m base d).isLt
    obtain hb := (word m base d').isLt
    obtain e1 : (word m base d).toNat = (word m base d').toNat := by omega_arith
    obtain e2 : wordsVal m base (d + 8) k = wordsVal m base (d' + 8) k := by omega_arith
    rcases j with _ | j
    · exact BitVec.eq_of_toNat_eq e1
    · have := word_eq_of_wordsValS e2 j (by omega_arith)
      rwa [show d + 8 + 8 * j = d + 8 * (j + 1) by omega_arith,
        show d' + 8 + 8 * j = d' + 8 * (j + 1) by omega_arith] at this

private theorem wordsVal_of_wordsS {m : Mem} {B : Addr} {a b : Nat} :
    ∀ n, (∀ k < n, word m B (a + 8 * k) = word m B (b + 8 * k)) → wordsVal m B a n = wordsVal m B b n
  | 0, _ => rfl
  | n + 1, h => by
    rw [wordsVal_succ_top, wordsVal_succ_top, wordsVal_of_wordsS n fun k hk => h k (by omega_arith),
      h n (by omega_arith)]

/-- The `or` of the `xor`s of words `0 … k - 1` at `a` and `b` into `r9`,
through `r5` and `r6`: `r9` stays zero exactly when it was and the words agree. -/
theorem xorWords_ok {s : State} {base : Addr} (hs : Ws s base 8192) (h3 : At s base .r3 0) {a b : Nat}
    (ha4 : a % 4 = 0) (hb4 : b % 4 = 0) : ∀ (k : Nat), a + 8 * k ≤ 8192 → b + 8 * k ≤ 8192 →
    WP isa (.block ((List.range k).flatMap (fun i => [.load .d .r5 wb (a + 8 * i), .load .d .r6 wb (b + 8 * i),
      .logic .xor .r5 .r5 .r6, .logic .or .r9 .r9 .r5]))) s fun t =>
      (t.gpr .r9 = 0 ↔ s.gpr .r9 = 0 ∧ ∀ i < k, word s.mem base (a + 8 * i) = word s.mem base (b + 8 * i)) ∧
        Kp [.r5, .r6, .r9] s t ∧ t.mem = s.mem
  | 0, _, _ => WP.block_nil ⟨by simp, Kp.refl _ _, rfl⟩
  | k + 1, hka, hkb => by
    rw [List.range_succ, List.flatMap_append, WP.block_append_iff]
    refine WP.mono (xorWords_ok hs h3 ha4 hb4 k (by omega_using [hka]) (by omega_using [hkb]))
      fun s₁ ⟨e₁, k₁, m₁⟩ => ?_
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    refine wp_step (ld0_ok (k₁.ws hs) (k₁.at h3) (by decide) (by omega_using [ha4]) (by omega_using [hka])) ?_
    refine wp_step (ld0_ok ((k₁.ws hs).write _ _) ((k₁.at h3).write _) (by decide) (by omega_using [hb4])
      (by omega_using [hkb])) ?_
    refine wp_step exec_logic (wp_step exec_logic (WP.block_nil ?_))
    refine ⟨?_, (((k₁.trans (Kp.write _ _ (by decide))).trans (Kp.write _ _ (by decide))).trans
      (Kp.write _ _ (by decide))).trans (Kp.write _ _ (by decide)), m₁⟩
    simp only [write_gpr, ite_true, reduceCtorEq, ite_false, write_mem]
    obtain ev : ∀ x y : BitVec 64, (x ||| y = 0) = (x = 0 ∧ y = 0) := fun _ _ => propext BitVec.or_eq_zero_iff
    obtain ex : ∀ x y : BitVec 64, (x ^^^ y = 0) = (x = y) := fun _ _ => propext BitVec.xor_eq_zero_iff
    rw [ev, ex, e₁, m₁]
    constructor
    · rintro ⟨⟨h0, hi⟩, hl⟩
      exact ⟨h0, fun i hi' => if e : i < k then hi i e else by rw [show i = k by omega_using [hi', e]]; exact hl⟩
    · rintro ⟨h0, hi⟩
      exact ⟨⟨h0, fun i hi' => hi i (by omega_using [hi'])⟩, hi k (by omega_using [])⟩

/-- `r10` all ones iff the scalar at `src` is not `v`, with only `TMP` written. -/
theorem neMask_ok {s : State} {base : Addr} (hw : WsReg s base) {src v : Nat} (hv : v < 2 ^ (64 * c.n))
    (hs4 : c.sl src % 4 = 0) (ht4 : c.sl TMP % 4 = 0) (hsrc : c.sl src + 8 * c.n ≤ 8192)
    (htmp : c.sl TMP + 8 * c.n ≤ 8192)
    (hap : c.sl TMP + 8 * c.n ≤ c.sl src ∨ c.sl src + 8 * c.n ≤ c.sl TMP) :
    WP isa (.block (c.neMask src v)) s fun t =>
      t.gpr .r10 = (if sv c base s src = v then 0 else BitVec.allOnes 64) ∧
        Kp [.r5, .r6, .r9, .r10, .r11] s t ∧ Outside base (c.sl TMP) (8 * c.n) s.mem t.mem := by
  have nw := hw.nowrap
  unfold Cfg.neMask
  rw [List.append_assoc, List.append_assoc, WP.block_append_iff]
  refine WP.mono (VG.Proof.Weierstrass.PPC64LE.TComb.setConstW_ok hw htmp hv) fun u ⟨O₁, V₁, K₁⟩ => ?_
  rw [List.singleton_append]
  refine wp_step (exec_li (by decide)) ?_
  rw [WP.block_append_iff]
  obtain k9 : Kp [.r9] u (u.write .r9 (BitVec.ofNat 64 0)) := Kp.write _ _ (by decide)
  obtain hwu : WsReg (u.write .r9 (BitVec.ofNat 64 0)) base := (hw.of_kp K₁).of_kp k9
  refine WP.mono (xorWords_ok hwu.ws hwu.at3 hs4 ht4 c.n hsrc htmp) fun t₁ ⟨e₂, K₂, m₂⟩ => ?_
  refine WP.mono (VG.Proof.Weierstrass.PPC64LE.TCombJ.nzOf_ok (r := .r9) (by decide)) fun t ⟨e₃, K₃, m₃⟩ => ?_
  refine ⟨?_, ?_, ?_⟩
  · rw [e₃]
    obtain es : sv c base s src = wordsVal u.mem base (c.sl src) c.n :=
      (O₁.wordsVal hap.symm (by omega_using [hsrc, nw])).symm
    obtain iff : t₁.gpr .r9 = 0 ↔ sv c base s src = v := by
      rw [e₂, es, ← V₁]
      exact ⟨fun h => wordsVal_of_wordsS _ h.2, fun h => ⟨rfl, word_eq_of_wordsValS h⟩⟩
    by_cases e : sv c base s src = v
    · simp only [iff.mpr e, e, ↓reduceIte]
    · simp only [mt iff.mp e, e, ↓reduceIte]
  · exact (((K₁.mono (by decide)).trans (k9.mono (by decide))).trans (K₂.mono (by decide))).trans
      (K₃.mono (by decide))
  · rw [m₃, m₂]; exact O₁

/-- The mask of `¬ P`, as `neMask` gives it. -/
private theorem mask_and (a b : Prop) [Decidable a] [Decidable b] :
    ((if a then (0 : BitVec 64) else BitVec.allOnes 64) &&& (if b then 0 else BitVec.allOnes 64)) =
      if a ∨ b then 0 else BitVec.allOnes 64 := by
  by_cases ha : a <;> by_cases hb : b <;> simp [ha, hb]

private theorem mask_bool (a : Prop) [Decidable a] :
    (if a then (0 : BitVec 64) else BitVec.allOnes 64) = if decide (¬ a) then BitVec.allOnes 64 else 0 := by
  by_cases ha : a <;> simp [ha]

/-- `hfixP`: `R` set to `[k₁]G = (x, y)` (`(x, -y)` for `n - k₁`) in Montgomery's
form where the scalar at `src` is `k₁`, `n + k₁` or `n - k₁`, and kept
otherwise; only `TMP`, `T` and `R` written. -/
theorem hfixP_ok (hc : CfgOk c) {s : State} {base : Addr} (hw : WsReg s base) {src k1 x y : Nat}
    (hsrc : src < 45) (hsd : src ≠ TMP ∧ src ≠ TX ∧ src ≠ TY ∧ src ≠ TZ)
    (hk2 : c.C.n + k1 < 2 ^ (64 * c.n)) :
    WP isa (.block (c.hfixP src k1 x y)) s fun t =>
      Kp [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11] s t ∧
      Outs base [(c.sl TMP, 8 * c.n), (c.sl TX, 8 * c.n), (c.sl TY, 8 * c.n), (c.sl TZ, 8 * c.n),
        (c.sl RX, 8 * c.n), (c.sl RY, 8 * c.n), (c.sl RZ, 8 * c.n)] s.mem t.mem ∧
      (sv c base s src ≠ k1 ∧ sv c base s src ≠ c.C.n + k1 ∧ sv c base s src ≠ c.C.n - k1 →
        sv c base t RX = sv c base s RX ∧ sv c base t RY = sv c base s RY ∧ sv c base t RZ = sv c base s RZ) ∧
      (¬ (sv c base s src ≠ k1 ∧ sv c base s src ≠ c.C.n + k1 ∧ sv c base s src ≠ c.C.n - k1) →
        sv c base t RX = c.mont x ∧
        sv c base t RY = (if sv c base s src = c.C.n - k1 then c.mont (c.C.p - y) else c.mont y) ∧
        sv c base t RZ = c.mont 1) := by
  have nw := hw.nowrap
  have h10 := hc.n10
  have hp := hc.p_lt
  obtain ⟨d1, d2, d3, d4⟩ := hsd
  obtain hpos : 0 < c.C.p := Nat.pos_of_ne_zero (NeZero.ne c.C.p)
  obtain hmont : ∀ v, c.mont v < 2 ^ (64 * c.n) := fun v => Nat.lt_trans (Nat.mod_lt _ hpos) hp
  obtain hb : ∀ i, i < 45 → c.sl i + 8 * c.n ≤ 8192 := fun i hi => by
    have := sl_le c h10 hi; omega_using [this]
  obtain hsrcb := hb src hsrc
  obtain apS : ∀ j, src ≠ j → c.sl j + 8 * c.n ≤ c.sl src ∨ c.sl src + 8 * c.n ≤ c.sl j := fun j h =>
    (sl_apart c (Ne.symm h))
  generalize hk : sv c base s src = k
  simp only [Cfg.hfixP, List.append_assoc, List.singleton_append]
  -- `r7 = k ≠ k₁`
  rw [WP.block_append_iff]
  refine WP.mono (neMask_ok hw (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hk2) (sl_al c _) (sl_al c _) hsrcb
    (hb _ (by decide)) (apS _ d1)) fun s1 ⟨e1, K1, O1⟩ => ?_
  refine wp_step exec_logic ?_
  simp only [hk] at e1
  generalize hs1' : s1.write .r7 (s1.gpr .r10 ||| s1.gpr .r10) = s1' at *
  obtain K1' : Kp [.r7] s1 s1' := by rw [← hs1']; exact Kp.write _ _ (by decide)
  obtain hw1 : WsReg s1' base := (hw.of_kp K1).of_kp K1'
  obtain v1 : sv c base s1' src = k := by
    rw [← hk]; show wordsVal s1'.mem base _ _ = _; rw [← hs1']
    exact O1.wordsVal (apS _ d1).symm (by omega_using [hsrcb, nw])
  obtain g7 : s1'.gpr .r7 = if k = k1 then 0 else BitVec.allOnes 64 := by
    rw [← hs1']; simp only [write_gpr, ite_true, BitVec.or_self]; exact e1
  -- `r7 = k ≠ k₁ ∧ k ≠ n + k₁`
  refine (WP.block_append_iff (M := isa) (l₁ := c.neMask src (c.C.n + k1))).mpr ?_
  refine WP.mono (neMask_ok hw1 hk2 (sl_al c _) (sl_al c _) hsrcb (hb _ (by decide)) (apS _ d1))
    fun s2 ⟨e2, K2, O2⟩ => ?_
  refine wp_step exec_logic ?_
  rw [v1] at e2
  generalize hs2' : s2.write .r7 (s2.gpr .r7 &&& s2.gpr .r10) = s2' at *
  obtain K2' : Kp [.r7] s2 s2' := by rw [← hs2']; exact Kp.write _ _ (by decide)
  obtain hw2 : WsReg s2' base := (hw1.of_kp K2).of_kp K2'
  obtain v2 : sv c base s2' src = k := by
    rw [← v1]; show wordsVal s2'.mem base _ _ = _; rw [← hs2']
    exact O2.wordsVal (apS _ d1).symm (by omega_using [hsrcb, nw])
  obtain g7' : s2'.gpr .r7 = if k = k1 ∨ k = c.C.n + k1 then 0 else BitVec.allOnes 64 := by
    rw [← hs2']; simp only [write_gpr, ite_true]
    rw [K2.g (by decide), g7, e2, mask_and]
  -- `r8 = k ≠ n - k₁`
  refine (WP.block_append_iff (M := isa) (l₁ := c.neMask src (c.C.n - k1))).mpr ?_
  refine WP.mono (neMask_ok hw2 (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hk2))
    (sl_al c _) (sl_al c _) hsrcb (hb _ (by decide)) (apS _ d1)) fun s3 ⟨e3, K3, O3⟩ => ?_
  refine wp_step exec_logic ?_
  rw [v2] at e3
  generalize hs3' : s3.write .r8 (s3.gpr .r10 ||| s3.gpr .r10) = s3' at *
  obtain K3' : Kp [.r8] s3 s3' := by rw [← hs3']; exact Kp.write _ _ (by decide)
  obtain hw3 : WsReg s3' base := (hw2.of_kp K3).of_kp K3'
  obtain g8 : s3'.gpr .r8 = if k = c.C.n - k1 then 0 else BitVec.allOnes 64 := by
    rw [← hs3']; simp only [write_gpr, ite_true, BitVec.or_self]; exact e3
  obtain g7'' : s3'.gpr .r7 = if k = k1 ∨ k = c.C.n + k1 then 0 else BitVec.allOnes 64 := by
    rw [← hs3']; simp only [write_gpr, reduceCtorEq, ite_false]; rw [K3.g (by decide), g7']
  -- `T = (x, ±y, 1)`
  refine (WP.block_append_iff (M := isa) (l₁ := VG.Impl.Mont.PPC64LE.setConst c.n (c.sl TY) (c.mont y))).mpr ?_
  refine WP.mono (VG.Proof.Weierstrass.PPC64LE.TComb.setConstW_ok hw3 (hb _ (by decide)) (hmont y))
    fun s4 ⟨O4, V4, K4⟩ => ?_
  obtain hw4 := hw3.of_kp K4
  refine (WP.block_append_iff (M := isa)
    (l₁ := VG.Impl.Mont.PPC64LE.setConst c.n (c.sl TZ) (c.mont (c.C.p - y)))).mpr ?_
  refine WP.mono (VG.Proof.Weierstrass.PPC64LE.TComb.setConstW_ok hw4 (hb _ (by decide)) (hmont _))
    fun s5 ⟨O5, V5, K5⟩ => ?_
  obtain hw5 := hw4.of_kp K5
  refine wp_step exec_logic ?_
  generalize hs5' : s5.write .r10 (s5.gpr .r8 ||| s5.gpr .r8) = s5' at *
  obtain K5' : Kp [.r10] s5 s5' := by rw [← hs5']; exact Kp.write _ _ (by decide)
  obtain hw5' := hw5.of_kp K5'
  obtain g10 : s5'.gpr .r10 = if decide (¬ k = c.C.n - k1) then BitVec.allOnes 64 else 0 := by
    rw [← hs5']; simp only [write_gpr, ite_true, BitVec.or_self]
    rw [K5.g (by decide), K4.g (by decide), g8, mask_bool]
  obtain apTYZ := sl_apart c (show TY ≠ TZ by decide)
  refine (WP.block_append_iff (M := isa) (l₁ := sel c.n (c.sl TY) (c.sl TZ) (c.sl TY))).mpr ?_
  refine WP.mono (VG.Proof.Weierstrass.PPC64LE.sel_ok _ c.n hw5'.ws hw5'.at3 g10 (sl_al c _) (sl_al c _) (sl_al c _) (hb _ (by decide))
    (hb _ (by decide)) (hb _ (by decide)) (.inl (by have := sl_lt c (show TY < TZ by decide); omega_using [this]))
    (.inl (Nat.le_refl _))) fun s6 ⟨e6, K6, O6⟩ => ?_
  obtain hw6 := hw5'.of_kp K6
  refine (WP.block_append_iff (M := isa) (l₁ := VG.Impl.Mont.PPC64LE.setConst c.n (c.sl TX) (c.mont x))).mpr ?_
  refine WP.mono (VG.Proof.Weierstrass.PPC64LE.TComb.setConstW_ok hw6 (hb _ (by decide)) (hmont x))
    fun s7 ⟨O7, V7, K7⟩ => ?_
  obtain hw7 := hw6.of_kp K7
  refine (WP.block_append_iff (M := isa) (l₁ := VG.Impl.Mont.PPC64LE.setConst c.n (c.sl TZ) (c.mont 1))).mpr ?_
  refine WP.mono (VG.Proof.Weierstrass.PPC64LE.TComb.setConstW_ok hw7 (hb _ (by decide)) (hmont 1))
    fun s8 ⟨O8, V8, K8⟩ => ?_
  obtain hw8 := hw7.of_kp K8
  refine wp_step exec_logic ?_
  generalize hs8' : s8.write .r10 (s8.gpr .r7 &&& s8.gpr .r8) = s8' at *
  obtain K8' : Kp [.r10] s8 s8' := by rw [← hs8']; exact Kp.write _ _ (by decide)
  obtain hw8' := hw8.of_kp K8'
  obtain g10' : s8'.gpr .r10 =
      if decide (¬ (k = k1 ∨ k = c.C.n + k1 ∨ k = c.C.n - k1)) then BitVec.allOnes 64 else 0 := by
    rw [← hs8']; simp only [write_gpr, ite_true]
    rw [K8.g (by decide), K7.g (by decide), K6.g (by decide), K5'.g (by decide), K5.g (by decide), K4.g (by decide),
      K8.g (by decide), K7.g (by decide), K6.g (by decide), K5'.g (by decide), K5.g (by decide), K4.g (by decide),
      g7'', g8, mask_and, mask_bool]
    simp only [or_assoc]
  -- Distances.
  have aR : ∀ i ∈ [RX, RY, RZ], ∀ j ∈ [TMP, TX, TY, TZ],
      c.sl i + 8 * c.n ≤ c.sl j ∨ c.sl j + 8 * c.n ≤ c.sl i := by
    intro i hi j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi hj
    rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl | rfl <;> exact sl_apart c (by decide)
  refine WP.mono (VG.Proof.Weierstrass.PPC64LE.TCombJ.selPt_ok' hw8'.ws hw8'.at3 _ g10' (n := c.n)
    (o := c.pt RX RY RZ) (a := c.pt TX TY TZ) (b := c.pt RX RY RZ)
    (by simp only [Cfg.pt, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨sl_al c _, sl_al c _, sl_al c _, sl_al c _, sl_al c _, sl_al c _, sl_al c _, sl_al c _, sl_al c _⟩)
    (by simp only [Cfg.pt, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨hb _ (by decide), hb _ (by decide), hb _ (by decide), hb _ (by decide), hb _ (by decide),
          hb _ (by decide), hb _ (by decide), hb _ (by decide), hb _ (by decide)⟩)
    ⟨sl_apart c (show RX ≠ RY by decide), sl_apart c (show RX ≠ RZ by decide), sl_apart c (show RY ≠ RZ by decide)⟩
    ⟨.inl (Nat.le_trans (Nat.le_add_right _ _) (sl_lt c (show RX < TX by decide))), .inl (Nat.le_refl _),
      .inl (Nat.le_trans (Nat.le_add_right _ _) (sl_lt c (show RY < TY by decide))), .inl (Nat.le_refl _),
      .inl (Nat.le_trans (Nat.le_add_right _ _) (sl_lt c (show RZ < TZ by decide))), .inl (Nat.le_refl _)⟩
    ⟨by simp only [Cfg.pt, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨sl_apart c (show RX ≠ TY by decide), sl_apart c (show RX ≠ TZ by decide),
          sl_apart c (show RX ≠ RY by decide), sl_apart c (show RX ≠ RZ by decide)⟩,
     by simp only [Cfg.pt, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨sl_apart c (show RY ≠ TZ by decide), sl_apart c (show RY ≠ RZ by decide)⟩⟩) fun t ⟨ex, ey, ez, Kt, Ot⟩ => ?_
  obtain m8 : s8'.mem = s8.mem := by rw [← hs8']; rfl
  obtain m5 : s5'.mem = s5.mem := by rw [← hs5']; rfl
  obtain m3 : s3'.mem = s3.mem := by rw [← hs3']; rfl
  obtain m2 : s2'.mem = s2.mem := by rw [← hs2']; rfl
  obtain m1 : s1'.mem = s1.mem := by rw [← hs1']; rfl
  -- `R` at `s8'` is `R` at `s`.
  obtain eR : ∀ i ∈ [RX, RY, RZ], wordsVal s8'.mem base (c.sl i) c.n = wordsVal s.mem base (c.sl i) c.n := by
    intro i hi
    obtain ⟨a0, a1, a2, a3⟩ : (c.sl i + 8 * c.n ≤ c.sl TMP ∨ c.sl TMP + 8 * c.n ≤ c.sl i) ∧
        (c.sl i + 8 * c.n ≤ c.sl TX ∨ c.sl TX + 8 * c.n ≤ c.sl i) ∧
        (c.sl i + 8 * c.n ≤ c.sl TY ∨ c.sl TY + 8 * c.n ≤ c.sl i) ∧
        (c.sl i + 8 * c.n ≤ c.sl TZ ∨ c.sl TZ + 8 * c.n ≤ c.sl i) :=
      ⟨aR i hi TMP (by simp), aR i hi TX (by simp), aR i hi TY (by simp), aR i hi TZ (by simp)⟩
    obtain hib : c.sl i + 8 * c.n ≤ 8192 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl <;> exact hb _ (by decide)
    obtain fit : c.sl i + 8 * c.n ≤ 2 ^ 64 := by omega_using [hib, nw]
    rw [m8, O8.wordsVal a3 fit, O7.wordsVal a1 fit, O6.wordsVal a2 fit, m5, O5.wordsVal a3 fit,
      O4.wordsVal a2 fit, m3, O3.wordsVal a0 fit, m2, O2.wordsVal a0 fit, m1, O1.wordsVal a0 fit]
  obtain fitb : ∀ j, j < 45 → c.sl j + 8 * c.n ≤ 2 ^ 64 := fun j hj => by have := hb j hj; omega_using [this, nw]
  obtain eTX : wordsVal s8'.mem base (c.sl TX) c.n = c.mont x := by
    rw [m8, O8.wordsVal (sl_apart c (by decide)) (fitb TX (by decide)), V7]
  obtain eTY : wordsVal s8'.mem base (c.sl TY) c.n =
      if k = c.C.n - k1 then c.mont (c.C.p - y) else c.mont y := by
    rw [m8, O8.wordsVal (sl_apart c (by decide)) (fitb TY (by decide)),
      O7.wordsVal (sl_apart c (by decide)) (fitb TY (by decide)), e6, m5,
      O5.wordsVal (sl_apart c (by decide)) (fitb TY (by decide)), V4, V5]
    by_cases h : k = c.C.n - k1 <;> simp [h]
  obtain eTZ : wordsVal s8'.mem base (c.sl TZ) c.n = c.mont 1 := by rw [m8, V8]
  refine ⟨?_, ?_, fun hn => ?_, fun hn => ?_⟩
  · exact (((((((((((((K1.mono (by decide)).trans (K1'.mono (by decide))).trans (K2.mono (by decide))).trans
      (K2'.mono (by decide))).trans (K3.mono (by decide))).trans (K3'.mono (by decide))).trans
      (K4.mono (by decide))).trans (K5.mono (by decide))).trans (K5'.mono (by decide))).trans
      (K6.mono (by decide))).trans (K7.mono (by decide))).trans (K8.mono (by decide))).trans
      (K8'.mono (by decide))).trans (Kt.mono (by decide))
  · generalize hW : [(c.sl TMP, 8 * c.n), (c.sl TX, 8 * c.n), (c.sl TY, 8 * c.n), (c.sl TZ, 8 * c.n),
        (c.sl RX, 8 * c.n), (c.sl RY, 8 * c.n), (c.sl RZ, 8 * c.n)] = W
    obtain o1 : Outs base W s.mem s1.mem := Outs.of_outside O1 (by rw [← hW]; simp)
    obtain o2 : Outs base W s1.mem s2.mem := by rw [← m1]; exact Outs.of_outside O2 (by rw [← hW]; simp)
    obtain o3 : Outs base W s2.mem s3.mem := by rw [← m2]; exact Outs.of_outside O3 (by rw [← hW]; simp)
    obtain o4 : Outs base W s3.mem s4.mem := by rw [← m3]; exact Outs.of_outside O4 (by rw [← hW]; simp)
    obtain o5 : Outs base W s4.mem s5.mem := Outs.of_outside O5 (by rw [← hW]; simp)
    obtain o6 : Outs base W s5.mem s6.mem := by rw [← m5]; exact Outs.of_outside O6 (by rw [← hW]; simp)
    obtain o7 : Outs base W s6.mem s7.mem := Outs.of_outside O7 (by rw [← hW]; simp)
    obtain o8 : Outs base W s7.mem s8.mem := Outs.of_outside O8 (by rw [← hW]; simp)
    obtain ot : Outs base W s8.mem t.mem := by
      rw [← m8]
      exact Ot.mono fun r hr => by
        rw [← hW]
        simp only [Cfg.pt, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl <;> simp
    exact (((((((o1.trans o2).trans o3).trans o4).trans o5).trans o6).trans o7).trans o8).trans ot
  · have hc' : decide (¬ (k = k1 ∨ k = c.C.n + k1 ∨ k = c.C.n - k1)) = true := by
      simp only [decide_eq_true_eq, not_or]; exact hn
    simp only [Cfg.pt, hc', ↓reduceIte] at ex ey ez
    exact ⟨ex.trans (eR RX (by simp)), ey.trans (eR RY (by simp)), ez.trans (eR RZ (by simp))⟩
  · have hc' : decide (¬ (k = k1 ∨ k = c.C.n + k1 ∨ k = c.C.n - k1)) = false := by
      simp only [decide_eq_false_iff_not]
      intro h; exact hn (by simpa only [not_or] using h)
    simp only [Cfg.pt, hc', Bool.false_eq_true, ↓reduceIte] at ex ey ez
    exact ⟨ex.trans eTX, ey.trans eTY, ez.trans eTZ⟩

open Spec.Weierstrass in
/-- `[a]G = [b]G` for `a ≡ b (mod n)`. -/
private theorem mul_eq_of_modS {C : Curve} (hC : Law C) {P : Point C} (hP : onCurve C P = true)
    (h2 : Spec.Weierstrass.add P P = G C) (hn : mul C.n P = .infinity) (hodd : C.n % 2 = 1) {N a b : Nat}
    (hN : C.n ≤ 2 ^ N) (hN1 : 1 ≤ N) (hb : b + (2 ^ N - 1 - C.n) / 2 < 2 ^ N) (hab : b % C.n = a % C.n) :
    mul a (G C) = mul b (G C) :=
  (hamb_final_mod hC hP h2 hn hb hN hN1 hodd hab).symm.trans (hamb_final_mod hC hP h2 hn hb hN hN1 hodd rfl)

open VG.Proof.Weierstrass.PPC64LE.Mont VG.Proof.Weierstrass.PPC64LE.TComb VG.Proof.Weierstrass.PPC64LE.TCombH
  VG.Proof.Weierstrass.PPC64LE.TCombS VG.Proof.Weierstrass.PPC64LE.Point VG.Spec.Weierstrass in
/-- `[k]G` by `Cfg.hGenSF`, for `k + k₁ < 2n`, on a curve where the comb's last
addition is exact but for `k mod n` one of `k₁` and `n - k₁` (`hnx`), whose
results `hfixP` sets, from `[k₁]G = (x, y)`. -/
theorem hGenSF_ok (hc : CfgOk c) (hn4 : 4 ≤ c.n) {K : TCombCfg} {P : Spec.Weierstrass.Point c.C}
    {tbl : List (List (Nat × Nat))} {w' : Nat} (h : STop K c.C P tbl (c.sl DX) w') (hC : Law c.C)
    (hS : SSafe c.C (2 * (K.w * K.J + w'))) {k1 x y : Nat} (hk1 : k1 ≤ c.C.n)
    (hk12 : c.C.n + k1 < 2 ^ (64 * c.n)) (hu : UnitMod c.C.p (2 ^ (64 * c.n))) (hp1 : 1 < c.C.p)
    (hG : mul k1 (G c.C) = ptN c.C (x, y)) (hGn : mul (c.C.n - k1) (G c.C) = ptN c.C (x, c.C.p - y))
    (hnx : ∀ k' < c.C.n, k' ≠ k1 → k' ≠ c.C.n - k1 → ¬ (c.C.n : Int) ∣
      (2 * gPart (k' + c.hC0 (2 * (K.w * K.J + w'))) (sTs K.w K.J w') 1 0 +
        gPart (k' + c.hC0 (2 * (K.w * K.J + w'))) (sTs K.w K.J w') 0 1 -
        gDig (k' + c.hC0 (2 * (K.w * K.J + w'))) 0 K.w 0))
    (hKn : K.L.M.n = c.n) (hRx : K.L.R.x = c.sl RX) (hRy : K.L.R.y = c.sl RY) (hRz : K.L.R.z = c.sl RZ)
    (hapart : ∀ x ∈ [K.zero, K.L.S.a, K.L.S.b3], x + 8 * c.n ≤ 8192 ∧
      ∀ w ∈ hPrepW c, x + 8 * c.n ≤ w.1 ∨ w.1 + w.2 ≤ x)
    (hcover : ∀ w ∈ hPrepWf c ++ (c.gAt, 16) :: writes K ++ [(c.sl TMP, 8 * c.n), (c.sl TX, 8 * c.n),
      (c.sl TY, 8 * c.n), (c.sl TZ, 8 * c.n), (c.sl RX, 8 * c.n), (c.sl RY, 8 * c.n), (c.sl RZ, 8 * c.n)],
      ∃ v ∈ ladWp (ladderAt c GX GY) ++ genX c, v.1 ≤ w.1 ∧ w.1 + w.2 ≤ v.1 + v.2)
    (hWg : ∀ w ∈ writes K, c.gAt + 16 ≤ w.1 ∨ w.1 + w.2 ≤ c.gAt)
    (hgA : ∀ x ∈ [K.zero, K.L.S.a, K.L.S.b3], x + 8 * c.n ≤ c.gAt)
    (hbG : c.sl DX + 2 * (K.w * K.J + w') ≤ c.gAt)
    (hNn : 2 * (K.w * K.J + w') ≤ 64 * (c.n + 1)) (hlenN : 8 * c.C.len ≤ 2 * (K.w * K.J + w'))
    {s : State} {base T : Addr} (hw : WsReg s base) (ht : TableMem s T (tableWords K c.C tbl))
    (sym : s.syms K.tsym = T) (hd : Region.Disjoint ⟨T, 8 * (tableWords K c.C tbl).length⟩ ⟨base, 8192⟩)
    (zero : wordsVal s.mem base K.zero K.L.M.n = 0)
    (coeffA : wordsVal s.mem base K.L.S.a K.L.M.n = c.C.a * 2 ^ (64 * K.L.M.n) % c.C.p)
    (coeffB : wordsVal s.mem base K.L.S.b3 K.L.M.n = (3 * c.C.b) * 2 ^ (64 * K.L.M.n) % c.C.p)
    {src k : Nat} (hsrc1 : ACC < src) (hsrc2 : src < 45) (hsd : src ≠ TMP ∧ src ≠ TX ∧ src ≠ TY ∧ src ≠ TZ)
    (hsrcW : ∀ w ∈ hPrepWf c ++ (c.gAt, 16) :: writes K, c.sl src + 8 * c.n ≤ w.1 ∨ w.1 + w.2 ≤ c.sl src)
    (hk : sv c base s src = k) (hmn : sv c base s MN = c.C.n) (hk2 : k + k1 < 2 * c.C.n) :
    WP isa (c.hGenSF K w' src k1 x y) s (GeneratorPost c base k (G c.C) s) := by
  unfold Cfg.hGenSF
  have h10 := hc.n10
  have hp := hc.p_lt
  obtain hpos : 0 < c.C.p := Nat.lt_trans (by decide) hp1
  refine WP.seq (WP.mono (hGenSGc_ok hc hn4 h hC hS hKn hRx hRy hRz hapart hWg hgA hbG hNn hlenN hw ht sym hd
    zero coeffA coeffB hsrc1 hsrc2 hk hmn (by omega_using [hk2])) fun u ⟨rku, uu, lu, repu⟩ => ?_)
  obtain hwu : WsReg u base := hw.of_rk rku
  obtain hku : sv c base u src = k := by
    rw [← hk]; exact uu.wordsVal hsrcW (by have a1 := sl_le c h10 hsrc2; have a2 := hw.nowrap; omega_using [a1, a2])
  refine WP.mono (hfixP_ok hc hwu hsrc2 hsd hk12) fun t ⟨Kt, Ot, keep, fix⟩ => ?_
  rw [hku] at keep fix
  obtain hmp : ∀ v, c.mont v < c.C.p := fun v => Nat.mod_lt _ hpos
  refine ⟨rku.trans (Kt.rk (by decide)), (uu.trans (show Unch base _ u.mem t.mem from Ot)).cover hcover, ?_, ?_⟩
  · by_cases hE : k ≠ k1 ∧ k ≠ c.C.n + k1 ∧ k ≠ c.C.n - k1
    · obtain ⟨ex, ey, ez⟩ := keep hE
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at lu ⊢
      refine ⟨?_, ?_, ?_⟩
      · show sv c base t RX < _; rw [ex]; exact lu.1
      · show sv c base t RY < _; rw [ey]; exact lu.2.1
      · show sv c base t RZ < _; rw [ez]; exact lu.2.2
    · obtain ⟨ex, ey, ez⟩ := fix hE
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      refine ⟨?_, ?_, ?_⟩
      · show sv c base t RX < _; rw [ex]; exact hmp _
      · show sv c base t RY < _; rw [ey]; split <;> exact hmp _
      · show sv c base t RZ < _; rw [ez]; exact hmp _
  · show Rep c.C (toM c.C.p (2 ^ (64 * c.n)) (sv c base t RX)) (toM c.C.p (2 ^ (64 * c.n)) (sv c base t RY))
      (toM c.C.p (2 ^ (64 * c.n)) (sv c base t RZ)) _
    by_cases hE : k ≠ k1 ∧ k ≠ c.C.n + k1 ∧ k ≠ c.C.n - k1
    · obtain ⟨ex, ey, ez⟩ := keep hE
      rw [ex, ey, ez]
      refine repu (hnx _ (Nat.mod_lt _ hS.n0) ?_ ?_)
      · intro e
        by_cases hkn : k < c.C.n
        · rw [Nat.mod_eq_of_lt hkn] at e; exact hE.1 e
        · rw [Nat.mod_eq_sub_mod (by omega_using [hkn]), Nat.mod_eq_of_lt (by omega_using [hkn, hk2])] at e
          exact hE.2.1 (by omega_using [e, hkn])
      · intro e
        by_cases hkn : k < c.C.n
        · rw [Nat.mod_eq_of_lt hkn] at e; exact hE.2.2 e
        · rw [Nat.mod_eq_sub_mod (by omega_using [hkn]), Nat.mod_eq_of_lt (by omega_using [hkn, hk2])] at e
          omega_using [e, hkn, hk2, hk1]
    · obtain ⟨ex, ey, ez⟩ := fix hE
      obtain tm : ∀ v, toM c.C.p (2 ^ (64 * c.n)) (c.mont v) = Fin.ofNat c.C.p v := fun v => toM_mont hu
      obtain t1 : toM c.C.p (2 ^ (64 * c.n)) (c.mont 1) = 1 := by
        unfold Cfg.mont; rw [Nat.one_mul]; exact toM_one hu
      rw [ex, ey, ez, tm, t1]
      by_cases e3 : k = c.C.n - k1
      · rw [ite_eq_left e3, tm, e3, hGn]; exact rep_affine' hC _ _
      · rw [ite_eq_right e3, tm]
        have hk' : mul k (G c.C) = ptN c.C (x, y) := by
          have hE' : k = k1 ∨ k = c.C.n + k1 := by
            by_contra hc'
            exact hE ⟨fun e => hc' (.inl e), fun e => hc' (.inr e), e3⟩
          rcases hE' with e | e
          · rw [e, hG]
          · have hNC : c.C.n ≤ 2 ^ (2 * (K.w * K.J + w')) :=
              Nat.le_of_lt (Nat.lt_of_lt_of_le hc.n_enc (Nat.pow_le_pow_right (by decide) hlenN))
            have hB : k1 + c.hC0 (2 * (K.w * K.J + w')) < 2 ^ (2 * (K.w * K.J + w')) := by
              have hpow : 2 ^ (2 * (K.w * K.J + w')) = 2 * 2 ^ (2 * (K.w * K.J + w') - 1) := by
                rw [← Nat.pow_succ']; congr 1; have := h.w1; omega_using [this]
              unfold Cfg.hC0
              omega_using [hNC, hpow, hk1, e, hk2]
            rw [e, mul_eq_of_modS hC h.rows.onP h.rows.dbl h.rows.ord hc.n_odd hNC
              (by have := h.w1; omega_using [this]) hB (by rw [Nat.add_mod_left]), hG]
        rw [hk']; exact rep_affine' hC _ _

end VG.Proof.Ecdsa.PPC64LE
