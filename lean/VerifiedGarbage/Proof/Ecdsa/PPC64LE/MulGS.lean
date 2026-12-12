module

public import VerifiedGarbage.Impl.Ecdsa.PPC64LE.MulGS
public import VerifiedGarbage.Proof.Ecdsa.PPC64LE.MulG
public import VerifiedGarbage.Proof.Weierstrass.PPC64LE.TCombS
import VerifiedGarbage.Proof.Weierstrass.HambFinal
import VerifiedGarbage.Proof.Weierstrass.PPC64LE.TCombJ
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
      (bm := c.mont c.C.b) (by rw [hKn]; rfl))
      fun t' ⟨rk, ut, lt, rep⟩ => ⟨rk, ut, lt, rep (hnx _ hkn)⟩))
    fun t ⟨rk, ut, lt, rep⟩ => ⟨rku.trans rk, ((unch_hPrepWf hn4 ou).trans ut).cover hcover, ?_, ?_⟩
  · rw [hKn, hRx, hRy, hRz] at lt; exact lt
  · rw [hKn, hRx, hRy, hRz, gTotal _ (.inl rfl), sTs_sum,
      show K.w * K.J + w' + (K.w * K.J + w') = 2 * (K.w * K.J + w') by omega_using []] at rep
    unfold Cfg.hC0 at rep
    rw [hamb_final_mod hC h.rows.onP h.rows.dbl h.rows.ord (by unfold Cfg.hC0 at hB; exact hB) hNC hN1
      hc.n_odd (Nat.mod_mod _ _)] at rep
    exact rep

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

end VG.Proof.Ecdsa.PPC64LE
