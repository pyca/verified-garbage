module

public import VerifiedGarbage.Impl.Ecdsa.PPC64LE.HCombZ
public import VerifiedGarbage.Proof.Ecdsa.PPC64LE.MulG
public import VerifiedGarbage.Proof.Weierstrass.PPC64LE.TCombZ
import VerifiedGarbage.Proof.Weierstrass.HambFinal
import VerifiedGarbage.Proof.Weierstrass.PPC64LE.Copy
import VerifiedGarbage.Proof.Ecdsa.PPC64LE.Flags
import VerifiedGarbage.Proof.Mont.PPC64LE.Const
import VerifiedGarbage.Proof.Mont.PPC64LE.Csub
import VerifiedGarbage.Proof.Framework.PPC64LE.CallOf
import VerifiedGarbage.Proof.Framework.PPC64LE.Exec
import VerifiedGarbage.Proof.Framework.PPC64LE.Syms
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Mont.PPC64LE.Step
import VerifiedGarbage.Proof.Mont.PPC64LE.Row

/-!
# `vg_<curve>_mul_g` by Hamburg's signed comb with XYZZ additions, on PPC64LE

`Cfg.hGenZG` (`Impl/Ecdsa/PPC64LE/HCombZ.lean`) meets `GeneratorPost`
(`hGenZG_ok`): `k mod n` (`hRedZ_ok`), `B = k mod n + c₀` to the fifth
table of bits (`hPrepW_ok`), the comb (`combZ_ok`) and its projective output
(`outZ_ok`) on the state after the saves (`gCall_of`), then `Y = R` where
`Z = 0` and the fix-ups (`hTailZ_ok`). The comb's incomplete additions give
`[k]G` where `g` holds (`HSafeZ`); each scalar where it does not is one of
the fix-ups'.
-/

-- separate module: only the generators of the curves on this comb use it.

@[expose] public section

namespace VG.Proof.Ecdsa.PPC64LE

open VG VG.PPC64LE VG.Impl.Mont VG.Impl.Weierstrass VG.Impl.Weierstrass.PPC64LE
open VG.Impl.Mont.PPC64LE VG.Impl.Ecdsa.PPC64LE
open VG.Proof.Mont VG.Proof.Mont.PPC64LE VG.Proof.Weierstrass VG.Proof.Weierstrass.PPC64LE

variable {c : Cfg}

/-- `Cfg.neMask`: `r5` the mask of `[src] ≠ v`, for `0 < v < 2^(64 n)`,
having written `DX` and `ACC`. -/
theorem neMask_ok (hc : CfgOk c) {s : State} {base : Addr} (hs : Ws s base size) (h3 : At s base .r3 0)
    {src v : Nat} (hsrc1 : ACC < src) (hsrc2 : src < 45) (hv0 : 0 < v) (hv : v < 2 ^ (64 * c.n)) :
    WP isa (.block (c.neMask src v)) s fun t =>
      t.gpr .r5 = mask64 (sv c base s src ≠ v) ∧ Kp [.r4, .r5, .r11, .r12] s t ∧
      Unch base [(c.sl DX, 8 * c.n), (c.sl ACC, 8 * c.n)] s.mem t.mem := by
  have h7 := hc.n10
  have h0 := hc.n0
  have hn := hs.nowrap
  have hsz : size = 8192 := rfl
  obtain eDX : c.sl DX = 64 + 8 * c.n * 17 := sl_eq c DX
  obtain eACC : c.sl ACC = 64 + 8 * c.n * 29 := sl_eq c ACC
  obtain eS : c.sl src = 64 + 8 * c.n * src := sl_eq c src
  obtain hACC : ACC = 29 := rfl
  obtain hsrc' : 8 * c.n * 30 ≤ 8 * c.n * src := Nat.mul_le_mul_left _ (by omega_using [hsrc1, hACC])
  obtain hsrc'' : 8 * c.n * src ≤ 8 * c.n * 44 := Nat.mul_le_mul_left _ (by omega_using [hsrc2])
  unfold Cfg.neMask
  rw [List.append_assoc]
  refine wp_append (WP.mono (setConst_ok hs h3 (n := c.n) (o := c.sl DX) (x := 2 ^ (64 * c.n) - v)
    (by omega_arith) (by omega_using [hv0, hv])) fun u ⟨O₁, V₁, k₁⟩ => ?_)
  rw [← wordsVal_eq_val32] at V₁
  obtain hsu : wordsVal u.mem base (c.sl src) c.n = sv c base s src :=
    O₁.wordsVal (.inr (by omega_arith)) (by omega_arith)
  refine wp_append (WP.mono (chain_ok (k₁.ws hs) (k₁.at h3) (k₁.at h3) (k₁.at h3) (sub := false)
    (da := c.sl src) (db := c.sl DX) (dd := c.sl ACC) (W := c.n) (by decide) (by decide)
    (sl_al c _) (sl_al c _) (sl_al c _) (by omega_arith) (by omega_arith) (by omega_arith)
    (.inr (by omega_arith)) (.inl (by omega_arith)) (Nat.le_refl _)) fun w ⟨O₂, V₂, k₂⟩ => ?_)
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add, Nat.add_zero, Bool.toNat_false] at V₂
  rw [hsu, V₁] at V₂
  refine WP.mono (nonzero_ok c (k₂.ws (k₁.ws hs)) (k₂.at (k₁.at h3)) (a := c.sl ACC) (sl_al c _) h0
    (by omega_arith)) fun t ⟨g₃, k₃, m₃⟩ => ⟨?_, ?_, ?_⟩
  · rw [g₃]
    obtain hlt := wordsVal_lt w.mem base (c.sl ACC) c.n
    obtain hca : cOf false c.n w.ca ≤ 1 := by
      unfold cOf; split
      · exact Nat.zero_le _
      · cases w.ca <;> decide
    obtain hk := wordsVal_lt s.mem base (c.sl src) c.n
    have hk' : sv c base s src < 2 ^ (64 * c.n) := hk
    obtain hiff : (wordsVal w.mem base (c.sl ACC) c.n ≠ 0) ↔ (sv c base s src ≠ v) := by
      constructor
      · intro hne e
        apply hne
        rw [e] at V₂
        rcases Nat.lt_or_ge (cOf false c.n w.ca) 1 with h | h
        · have : cOf false c.n w.ca = 0 := by omega_using [h]
          rw [this] at V₂; omega_using [V₂, hlt, hv0, hv]
        · have : cOf false c.n w.ca = 1 := by omega_using [h, hca]
          rw [this] at V₂; omega_using [V₂, hv0, hv]
      · intro hne e
        apply hne
        rw [e] at V₂
        rcases Nat.lt_or_ge (cOf false c.n w.ca) 1 with h | h
        · have : cOf false c.n w.ca = 0 := by omega_using [h]
          rw [this] at V₂; omega_using [V₂, hv0, hv, hk']
        · have : cOf false c.n w.ca = 1 := by omega_using [h, hca]
          rw [this] at V₂; omega_using [V₂, hv0, hv, hk']
    simp only [mask64, hiff]
  · exact ((k₁.mono (by decide)).trans (k₂.mono (by decide))).trans (k₃.mono (by decide))
  · rw [m₃]
    exact (O₁.unch.trans O₂.unch).cover fun w hw => ⟨w, by simpa using hw, Nat.le_refl _, Nat.le_refl _⟩

/-- `setConst` to a slot, as its number. -/
theorem setSlZ_ok (hc : CfgOk c) {s : State} {base : Addr} (hs : Ws s base size) (h3 : At s base .r3 0)
    {o x : Nat} (ho : o < 45) (hx : x < 2 ^ (64 * c.n)) :
    WP isa (.block (setConst c.n (c.sl o) x)) s fun t =>
      sv c base t o = x ∧ Kp [.r11] s t ∧ Unch base (slW c [o]) s.mem t.mem := by
  have := sl_le c hc.n10 ho
  have hsz : size = 8192 := rfl
  refine WP.mono (setConst_ok hs h3 (o := c.sl o) (by omega_arith) hx) fun t ⟨O, e, k⟩ =>
    ⟨by show wordsVal _ _ _ _ = _; rw [wordsVal_eq_val32]; exact e, k, O.unch⟩

/-- `[o] = [o]` or `[a]` by the mask `r10` (all ones keeps `[o]`). -/
theorem selSlZ_ok (hc : CfgOk c) {s : State} {base : Addr} (hs : Ws s base size) (h3 : At s base .r3 0)
    (b : Bool) (hb : s.gpr .r10 = if b then BitVec.allOnes 64 else 0) {o a : Nat} (ho : o < 45) (ha : a < 45)
    (hoa : o ≠ a) :
    WP isa (.block (sel c.n (c.sl o) (c.sl a) (c.sl o))) s fun t =>
      sv c base t o = (if b then sv c base s o else sv c base s a) ∧ Kp [.r4, .r5] s t ∧
      Unch base (slW c [o]) s.mem t.mem := by
  have h1 := sl_le c hc.n10 ho
  have h2 := sl_le c hc.n10 ha
  have hsz : size = 8192 := rfl
  refine WP.mono (sel_ok b c.n hs h3 hb (sl_al c _) (sl_al c _) (sl_al c _) (by omega_arith) (by omega_arith)
    (by omega_arith) ((sl_apart c hoa).elim (fun h => .inl (by omega_arith)) .inr) (.inl (Nat.le_refl _)))
    fun t ⟨e, k, O⟩ => ⟨e, k, O.unch⟩

/-- A `Kp` step that writes only `r10` with `r5 | r5`. -/
theorem movR10_ok {s : State} :
    WP isa (.block [mov .r10 .r5]) s fun t => t.gpr .r10 = s.gpr .r5 ∧ Kp [.r10] s t ∧ t.mem = s.mem :=
  wp_step exec_logic (WP.block_nil ⟨by simp only [write_gpr, ite_true, BitVec.or_self],
    Kp.write _ _ (by decide), rfl⟩)

open Spec.Weierstrass VG.Proof.Weierstrass.PPC64LE.Point in
/-- `Cfg.hfixZ`: `R = (x R : y R : R) mod p` where the scalar at `src` is
`k₁`, for `[k₁]G = (x, y)`; `R` kept otherwise. -/
theorem hfixZ_ok (hc : CfgOk c) (hC : Law c.C) {s : State} {base : Addr} (hs : Ws s base size)
    (h3 : At s base .r3 0) {src k : Nat} (hsrc1 : ACC < src) (hsrc2 : src < 45) (hk : sv c base s src = k)
    {f : Nat × Nat × Nat} (hf0 : 0 < f.1) (hf : f.1 < 2 ^ (64 * c.n))
    (hlt : ∀ i ∈ [RX, RY, RZ], sv c base s i < c.C.p)
    (hG : mul f.1 (G c.C) = ptN c.C (f.2.1, f.2.2)) {Q : Prop}
    (hR : Q → Rep c.C (tmv c.C c.n base s (c.sl RX)) (tmv c.C c.n base s (c.sl RY))
      (tmv c.C c.n base s (c.sl RZ)) (mul k (G c.C))) :
    WP isa (.block (c.hfixZ src f)) s fun t =>
      Kp [.r4, .r5, .r10, .r11, .r12] s t ∧ Unch base (slW c [DX, ACC, TX, TY, TZ, RX, RY, RZ]) s.mem t.mem ∧
      sv c base t src = k ∧ (∀ i ∈ [RX, RY, RZ], sv c base t i < c.C.p) ∧
      ((Q ∨ k = f.1) → Rep c.C (tmv c.C c.n base t (c.sl RX)) (tmv c.C c.n base t (c.sl RY))
        (tmv c.C c.n base t (c.sl RZ)) (mul k (G c.C))) := by
  have h7 := hc.n10
  have hn := hs.nowrap
  obtain hpl := hc.p_lt
  obtain hp0 : 0 < c.C.p := by have := hc.p_ge; omega_using [this]
  obtain hm : ∀ x, c.mont x < 2 ^ (64 * c.n) := fun x => Nat.lt_trans (Nat.mod_lt _ hp0) hpl
  obtain hmp : ∀ x, c.mont x < c.C.p := fun x => Nat.mod_lt _ hp0
  obtain rd : ∀ {A B : State} {l : List Nat}, Unch base (slW c l) A.mem B.mem → ∀ {i : Nat}, i < 45 → i ∉ l →
      sv c base B i = sv c base A i := fun {_ _ _} U {_} hi hl => sv_unch U h7 hn hi (apart_slW hl)
  unfold Cfg.hfixZ
  simp only [List.append_assoc]
  rw [WP.block_append_iff]
  refine WP.mono (neMask_ok hc hs h3 hsrc1 hsrc2 hf0 hf) fun s₁ ⟨m₁, k₁, U₁⟩ => ?_
  change Unch base (slW c [DX, ACC]) s.mem s₁.mem at U₁
  rw [hk] at m₁
  rw [WP.block_append_iff]
  refine WP.mono movR10_ok fun s₂ ⟨g₂, k₂, mem₂⟩ => ?_
  obtain k₁₂ : Kp [.r4, .r5, .r10, .r11, .r12] s s₂ := (k₁.mono (by decide)).trans (k₂.mono (by decide))
  rw [WP.block_append_iff]
  refine WP.mono (setSlZ_ok hc (k₁₂.ws hs) (k₁₂.at h3) (o := TX) (by decide) (hm f.2.1)) fun s₃ ⟨v₃, k₃, U₃⟩ => ?_
  obtain k₁₃ : Kp [.r4, .r5, .r10, .r11, .r12] s s₃ := k₁₂.trans (k₃.mono (by decide))
  rw [WP.block_append_iff]
  refine WP.mono (setSlZ_ok hc (k₁₃.ws hs) (k₁₃.at h3) (o := TY) (by decide) (hm f.2.2)) fun s₄ ⟨v₄, k₄, U₄⟩ => ?_
  obtain k₁₄ : Kp [.r4, .r5, .r10, .r11, .r12] s s₄ := k₁₃.trans (k₄.mono (by decide))
  rw [WP.block_append_iff]
  refine WP.mono (setSlZ_ok hc (k₁₄.ws hs) (k₁₄.at h3) (o := TZ) (by decide) (hm 1)) fun s₅ ⟨v₅, k₅, U₅⟩ => ?_
  obtain k₁₅ : Kp [.r4, .r5, .r10, .r11, .r12] s s₅ := k₁₄.trans (k₅.mono (by decide))
  obtain r10 : s₅.gpr .r10 = if decide (k ≠ f.1) then BitVec.allOnes 64 else 0 := by
    rw [k₅.gpr .r10 (by decide), k₄.gpr .r10 (by decide), k₃.gpr .r10 (by decide), g₂, m₁]; simp only [mask64, decide_eq_true_eq]
  unfold selPt
  simp only [List.append_assoc]
  rw [WP.block_append_iff]
  refine WP.mono (selSlZ_ok hc (k₁₅.ws hs) (k₁₅.at h3) _ r10 (o := RX) (a := TX) (by decide) (by decide)
    (by decide)) fun s₆ ⟨w₆, k₆, U₆⟩ => ?_
  obtain k₁₆ : Kp [.r4, .r5, .r10, .r11, .r12] s s₆ := k₁₅.trans (k₆.mono (by decide))
  rw [WP.block_append_iff]
  refine WP.mono (selSlZ_ok hc (k₁₆.ws hs) (k₁₆.at h3) (decide (k ≠ f.1)) (by rw [k₆.gpr .r10 (by decide)]; exact r10)
    (o := RY) (a := TY) (by decide) (by decide) (by decide)) fun s₇ ⟨w₇, k₇, U₇⟩ => ?_
  obtain k₁₇ : Kp [.r4, .r5, .r10, .r11, .r12] s s₇ := k₁₆.trans (k₇.mono (by decide))
  refine WP.mono (selSlZ_ok hc (k₁₇.ws hs) (k₁₇.at h3) (decide (k ≠ f.1))
    (by rw [k₇.gpr .r10 (by decide), k₆.gpr .r10 (by decide)]; exact r10)
    (o := RZ) (a := TZ) (by decide) (by decide) (by decide)) fun t ⟨wt, kt, Ut⟩ => ?_
  obtain e2 : ∀ i, sv c base s₂ i = sv c base s₁ i := fun i => by
    show wordsVal _ _ _ _ = wordsVal _ _ _ _; rw [mem₂]
  obtain V₅ : Unch base (slW c [DX, ACC, TX, TY, TZ]) s.mem s₅.mem :=
    ((Unch.trans U₁ (by rw [← mem₂]; exact U₃)).trans U₄).trans U₅
  obtain Vt : Unch base (slW c [DX, ACC, TX, TY, TZ, RX, RY, RZ]) s.mem t.mem :=
    ((V₅.trans U₆).trans U₇).trans Ut
  obtain sR : ∀ i ∈ [RX, RY, RZ], sv c base s₅ i = sv c base s i := by
    intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl <;> exact rd V₅ (by decide) (by decide)
  obtain tx : sv c base s₅ TX = c.mont f.2.1 := by
    rw [rd U₅ (by decide) (by decide), rd U₄ (by decide) (by decide)]; exact v₃
  obtain ty : sv c base s₅ TY = c.mont f.2.2 := by rw [rd U₅ (by decide) (by decide)]; exact v₄
  obtain fX : sv c base t RX = if decide (k ≠ f.1) then sv c base s RX else c.mont f.2.1 := by
    rw [rd Ut (by decide) (by decide), rd U₇ (by decide) (by decide), w₆, tx, sR RX (by decide)]
  obtain fY : sv c base t RY = if decide (k ≠ f.1) then sv c base s RY else c.mont f.2.2 := by
    rw [rd Ut (by decide) (by decide), w₇, rd U₆ (by decide) (by decide), rd U₆ (by decide) (by decide), ty,
      sR RY (by decide)]
  obtain fZ : sv c base t RZ = if decide (k ≠ f.1) then sv c base s RZ else c.mont 1 := by
    rw [wt, rd U₇ (by decide) (by decide), rd U₇ (by decide) (by decide), rd U₆ (by decide) (by decide),
      rd U₆ (by decide) (by decide), v₅, sR RZ (by decide)]
  refine ⟨k₁₇.trans (kt.mono (by decide)), Vt, ?_, ?_, ?_⟩
  · rw [rd Vt hsrc2 (by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      have a1 : ACC = 29 := rfl
      have a2 : TX = 20 := rfl; have a3 : TY = 21 := rfl; have a4 : TZ = 22 := rfl; have a5 : DX = 17 := rfl
      have a6 : RX = 14 := rfl; have a7 : RY = 15 := rfl; have a8 : RZ = 16 := rfl
      omega_using [hsrc1, a1, a2, a3, a4, a5, a6, a7, a8])]
    exact hk
  · intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl
    · rw [fX]; split
      · exact hlt _ (by simp)
      · exact hmp _
    · rw [fY]; split
      · exact hlt _ (by simp)
      · exact hmp _
    · rw [fZ]; split
      · exact hlt _ (by simp)
      · exact hmp _
  · intro hq
    show Rep c.C (toM c.C.p (2 ^ (64 * c.n)) (sv c base t RX)) (toM c.C.p (2 ^ (64 * c.n)) (sv c base t RY))
      (toM c.C.p (2 ^ (64 * c.n)) (sv c base t RZ)) _
    by_cases e : k = f.1
    · have hb : decide (k ≠ f.1) = false := by simp [e]
      rw [fX, fY, fZ, hb]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [toM_cmont hc, toM_cmont hc, toM_cmont hc, e, hG]
      exact rep_affine' hC _ _
    · have hb : decide (k ≠ f.1) = true := by simp [e]
      rw [fX, fY, fZ, hb]
      simp only [↓reduceIte]
      exact hR (hq.resolve_right e)

open Spec.Weierstrass VG.Proof.Weierstrass.PPC64LE.Point in
/-- `Y = R mod p` where `Z = 0`: from XYZZ's output `(X ZZZ, Y ZZ, ZZ ZZZ)`
(`InvZ.out`), a representative of `P` where `Q` holds. -/
theorem yfixZ_ok (hc : CfgOk c) (hC : Law c.C) {s : State} {base : Addr} (hs : Ws s base size)
    (h3 : At s base .r3 0) (hone : sv c base s ONEP = c.mont 1)
    (hlt : ∀ i ∈ [RX, RY, RZ], sv c base s i < c.C.p) {Q : Prop} {P : Point c.C}
    (hR : Q → ∃ X Y ZZ ZZZ : Fe c.C, InvZ c.C X Y ZZ ZZZ P ∧ tmv c.C c.n base s (c.sl RX) = X * ZZZ ∧
      tmv c.C c.n base s (c.sl RY) = Y * ZZ ∧ tmv c.C c.n base s (c.sl RZ) = ZZ * ZZZ) :
    WP isa (.block (c.nonzero (c.sl RZ) ++ [mov .r10 .r5] ++ sel c.n (c.sl RY) (c.sl ONEP) (c.sl RY))) s
      fun t => Kp [.r4, .r5, .r10] s t ∧ Unch base (slW c [RY]) s.mem t.mem ∧
        (∀ i ∈ [RX, RY, RZ], sv c base t i < c.C.p) ∧
        (Q → Rep c.C (tmv c.C c.n base t (c.sl RX)) (tmv c.C c.n base t (c.sl RY))
          (tmv c.C c.n base t (c.sl RZ)) P) := by
  have h7 := hc.n10
  have hn := hs.nowrap
  have hsz : size = 8192 := rfl
  obtain hp0 : 0 < c.C.p := by have := hc.p_ge; omega_using [this]
  obtain hpR := unitMod_pow_two hc.p_odd (64 * c.n)
  obtain rd : ∀ {A B : State} {l : List Nat}, Unch base (slW c l) A.mem B.mem → ∀ {i : Nat}, i < 45 → i ∉ l →
      sv c base B i = sv c base A i := fun {_ _ _} U {_} hi hl => sv_unch U h7 hn hi (apart_slW hl)
  rw [List.append_assoc]
  refine wp_append (WP.mono (nonzero_ok c hs h3 (a := c.sl RZ) (sl_al c _) hc.n0
    (by have := sl_le c h7 (i := RZ) (by decide); omega_arith)) fun s₁ ⟨g₁, k₁, m₁⟩ => ?_)
  refine wp_append (WP.mono movR10_ok fun s₂ ⟨g₂, k₂, m₂⟩ => ?_)
  obtain k₁₂ : Kp [.r4, .r5, .r10] s s₂ := (k₁.mono (by decide)).trans (k₂.mono (by decide))
  obtain e : ∀ i, sv c base s₂ i = sv c base s i := fun i => by
    show wordsVal _ _ _ _ = wordsVal _ _ _ _; rw [m₂, m₁]
  refine WP.mono (selSlZ_ok hc (k₁₂.ws hs) (k₁₂.at h3) (decide (sv c base s RZ ≠ 0))
    (by rw [g₂, g₁]; simp only [mask64, decide_eq_true_eq]) (o := RY) (a := ONEP) (by decide) (by decide)
    (by decide)) fun t ⟨w, kt, U⟩ => ?_
  obtain fY : sv c base t RY = if sv c base s RZ ≠ 0 then sv c base s RY else c.mont 1 := by
    rw [w, e, e, hone]; simp only [decide_eq_true_eq]
  obtain fX : sv c base t RX = sv c base s RX := by rw [rd U (by decide) (by decide), e]
  obtain fZ : sv c base t RZ = sv c base s RZ := by rw [rd U (by decide) (by decide), e]
  refine ⟨k₁₂.trans (kt.mono (by decide)), (by rw [← m₁, ← m₂]; exact U), ?_, ?_⟩
  · intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl
    · rw [fX]; exact hlt _ (by simp)
    · rw [fY]; split
      · exact hlt _ (by simp)
      · exact Nat.mod_lt _ hp0
    · rw [fZ]; exact hlt _ (by simp)
  · intro hq
    obtain ⟨X, Y, ZZ, ZZZ, hI, hx, hy, hz⟩ := hR hq
    show Rep c.C (toM c.C.p (2 ^ (64 * c.n)) (sv c base t RX)) (toM c.C.p (2 ^ (64 * c.n)) (sv c base t RY))
      (toM c.C.p (2 ^ (64 * c.n)) (sv c base t RZ)) _
    have zlt : sv c base s RZ < c.C.p := hlt _ (by simp)
    have hx' : toM c.C.p (2 ^ (64 * c.n)) (sv c base s RX) = X * ZZZ := hx
    have hy' : toM c.C.p (2 ^ (64 * c.n)) (sv c base s RY) = Y * ZZ := hy
    have hz' : toM c.C.p (2 ^ (64 * c.n)) (sv c base s RZ) = ZZ * ZZZ := hz
    obtain hout := InvZ.out hC hI
    rw [fX, fY, fZ, hx', hz']
    by_cases h0 : sv c base s RZ = 0
    · have : ZZ * ZZZ = 0 := by rw [← hz']; exact (toM_eq_zero_iff hpR zlt).mpr h0
      rw [ite_eq_left this] at hout
      rw [ite_eq_right (fun h => h h0), toM_cmont hc]
      exact hout
    · have : ZZ * ZZZ ≠ 0 := fun e' => h0 ((toM_eq_zero_iff hpR zlt).mp (by rw [hz']; exact e'))
      rw [ite_eq_right this] at hout
      rw [ite_eq_left h0, hy']
      exact hout

open Spec.Weierstrass VG.Proof.Weierstrass.PPC64LE.Point in
/-- The fix-ups of `l`, one after the other (`hfixZ_ok`). -/
theorem fixesZ_ok (hc : CfgOk c) (hC : Law c.C) {base : Addr} {src k : Nat} (hsrc1 : ACC < src)
    (hsrc2 : src < 45) :
    ∀ (l : List (Nat × Nat × Nat)), (∀ f ∈ l, 0 < f.1 ∧ f.1 < 2 ^ (64 * c.n) ∧
        mul f.1 (G c.C) = ptN c.C (f.2.1, f.2.2)) →
      ∀ {s : State} {Q : Prop}, Ws s base size → At s base .r3 0 → sv c base s src = k →
      (∀ i ∈ [RX, RY, RZ], sv c base s i < c.C.p) →
      (Q → Rep c.C (tmv c.C c.n base s (c.sl RX)) (tmv c.C c.n base s (c.sl RY))
        (tmv c.C c.n base s (c.sl RZ)) (mul k (G c.C))) →
      WP isa (.block (l.flatMap (c.hfixZ src))) s fun t =>
        Kp [.r4, .r5, .r10, .r11, .r12] s t ∧
        Unch base (slW c [DX, ACC, TX, TY, TZ, RX, RY, RZ]) s.mem t.mem ∧
        (∀ i ∈ [RX, RY, RZ], sv c base t i < c.C.p) ∧
        ((Q ∨ ∃ f ∈ l, k = f.1) → Rep c.C (tmv c.C c.n base t (c.sl RX)) (tmv c.C c.n base t (c.sl RY))
          (tmv c.C c.n base t (c.sl RZ)) (mul k (G c.C)))
  | [], _, s, _, _, _, _, hlt, hR => WP.block_nil ⟨Kp.refl _ _, Unch.refl _ _ _, hlt,
      fun hq => hR (hq.resolve_right fun ⟨_, hf, _⟩ => absurd hf List.not_mem_nil)⟩
  | f :: l, hl, s, Q, hs, h3, hk, hlt, hR => by
    rw [List.flatMap_cons, WP.block_append_iff]
    obtain ⟨hf0, hf, hG⟩ := hl f List.mem_cons_self
    refine WP.mono (hfixZ_ok hc hC hs h3 hsrc1 hsrc2 hk hf0 hf hlt hG hR) fun s₁ ⟨k₁, U₁, sk₁, lt₁, R₁⟩ => ?_
    refine WP.mono (fixesZ_ok hc hC hsrc1 hsrc2 l (fun f' h => hl f' (List.mem_cons_of_mem _ h))
      (k₁.ws hs) (k₁.at h3) sk₁ lt₁ R₁) fun t ⟨kt, Ut, ltt, Rt⟩ => ⟨k₁.trans kt, ?_, ltt, fun hq => Rt ?_⟩
    · exact (U₁.trans Ut).cover fun w hw => ⟨w, (List.mem_append.mp hw).elim id id, Nat.le_refl _, Nat.le_refl _⟩
    · rcases hq with hq | ⟨f', hf', e⟩
      · exact .inl (.inl hq)
      · rcases List.mem_cons.mp hf' with rfl | h
        · exact .inl (.inr e)
        · exact .inr ⟨f', h, e⟩

/-- `Cfg.redAt`: `[src] mod [mo]` into `PT`, for `[src] < 2 [mo]`, the
modulus at `MN` or `TX`. -/
theorem redAt_ok (hc : CfgOk c) {s : State} {base : Addr} (hs : Ws s base size) (h3 : At s base .r3 0)
    {mo src x m : Nat} (hmo : mo = MN ∨ mo = TX) (hsrc1 : ACC < src) (hsrc2 : src < 45)
    (hx : sv c base s src = x) (hm : sv c base s mo = m) (hx2 : x < 2 * m) :
    WP isa (.block (c.redAt mo src)) s fun t =>
      sv c base t PT = x % m ∧ Kp [.r4, .r7, .r10, .r11, .r12] s t ∧
      Unch base [(c.sl DX, 8 * (c.n + 1)), (c.sl TMP, 8 * c.n), (c.sl PT, 8 * c.n)] s.mem t.mem := by
  have h7 := hc.n10
  have h0 := hc.n0
  have hn := hs.nowrap
  have hsz : size = 8192 := rfl
  have hx' : wordsVal s.mem base (c.sl src) c.n = x := hx
  have hm' : wordsVal s.mem base (c.sl mo) c.n = m := hm
  obtain eDX : c.sl DX = 64 + 8 * c.n * 17 := sl_eq c DX
  obtain eTMP : c.sl TMP = 64 + 8 * c.n * 2 := sl_eq c TMP
  obtain eMO : c.sl mo = 64 + 8 * c.n * mo := sl_eq c mo
  obtain ePT : c.sl PT = 64 + 8 * c.n * 30 := sl_eq c PT
  obtain eS : c.sl src = 64 + 8 * c.n * src := sl_eq c src
  obtain hACC : ACC = 29 := rfl
  obtain hmoF : 8 * c.n * mo = 8 * c.n * 1 ∨ 8 * c.n * mo = 8 * c.n * 20 := by
    rcases hmo with rfl | rfl
    · exact .inl rfl
    · exact .inr rfl
  obtain hsrc' : 8 * c.n * 30 ≤ 8 * c.n * src := Nat.mul_le_mul_left _ (by omega_using [hsrc1, hACC])
  obtain hsrc'' : 8 * c.n * src ≤ 8 * c.n * 44 := Nat.mul_le_mul_left _ (by omega_using [hsrc2])
  unfold Cfg.redAt
  rw [List.append_assoc]
  refine wp_append (WP.mono (copy_ok c.n (o := c.sl DX) (a := c.sl src) hs h3 (sl_al c _) (sl_al c _)
    (by omega_arith) (by omega_arith) (.inl (by omega_arith))) fun s₁ ⟨v₁, k₁, o₁⟩ => ?_)
  obtain hs₁ := k₁.ws hs
  obtain h3₁ := k₁.at h3
  refine wp_step (exec_li (by decide)) ?_
  refine wp_step (std_ok (hs₁.write _ _) (h3₁.write _) (by decide) (d := c.sl DX + 8 * c.n)
    (by rw [eDX]; omega_arith) (by omega_arith)) ?_
  refine wp_step (exec_addi (by decide) (by omega_arith)) ?_
  refine wp_step (exec_addi (by decide) (show c.sl mo < 2 ^ 15 by omega_arith)) ?_
  simp only [List.append_eq, List.nil_append, Nat.zero_add, write_gpr, ite_true]
  generalize hm₂ : (State.write s₁ .r11 0#64).mem.writeW (off base (c.sl DX + 8 * c.n)) 0#64 = m₂
  obtain om₂ : Outside base (c.sl DX + 8 * c.n) 8 s₁.mem m₂ := by
    rw [← hm₂]; exact writeW_outside _ _ _ (by omega_arith)
  obtain top : word m₂ base (c.sl DX + 8 * c.n) = 0#64 := by rw [← hm₂]; exact word_writeW_self _ _ _ _
  refine WP.mono (csub_ok (M := { c.MN' with mo := c.sl mo }) (src := c.sl DX) (O := c.sl PT) (m := m)
    ((((hs₁.write _ _).store _).write _ _).write _ _) ((((h3₁.write _).store _).write _).write _) ?_ ?_
    ⟨?_, ?_, ?_, ?_, sl_al c _, sl_al c _, ?_, ?_, ?_, ?_⟩ h0 ?_ ?_) fun t ⟨vt, ot, kt⟩ => ?_
  · simp only [At, write_gpr, reduceCtorEq, ite_false, ite_true]
    rw [h3₁, off_add, Nat.zero_add]
  · simp only [At, write_gpr, reduceCtorEq, ite_false, ite_true]
    rw [h3₁, off_add, Nat.zero_add]
  · show c.sl DX + 8 * (c.n + 1) ≤ size; omega_arith
  · show c.sl TMP + 8 * c.n ≤ size; omega_arith
  · show c.sl mo + 8 * c.n ≤ size; omega_arith
  · show c.sl PT + 8 * c.n ≤ size; omega_arith
  · show c.sl DX + 8 * (c.n + 1) ≤ c.sl TMP ∨ c.sl TMP + 8 * c.n ≤ c.sl DX; omega_arith
  · show c.sl mo + 8 * c.n ≤ c.sl TMP ∨ c.sl TMP + 8 * c.n ≤ c.sl mo; omega_arith
  · show c.sl DX + 8 * c.n ≤ c.sl PT ∨ c.sl PT + 8 * c.n ≤ c.sl DX; omega_arith
  · show c.sl TMP + 8 * c.n ≤ c.sl PT ∨ c.sl PT + 8 * c.n ≤ c.sl TMP; omega_arith
  · show wordsVal m₂ base (c.sl mo) c.n = m
    rw [om₂.wordsVal (by omega_arith) (by omega_arith), o₁.wordsVal (by omega_arith) (by omega_arith)]
    exact hm'
  · show wordsVal m₂ base (c.sl DX) (c.n + 1) < 2 * m
    rw [wordsVal_succ_top, top, om₂.wordsVal (.inl (by omega_arith)) (by omega_arith), v₁, hx']
    simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.mul_zero, Nat.add_zero]
    exact hx2
  · obtain vDX : wordsVal m₂ base (c.sl DX) (c.n + 1) = x := by
      rw [wordsVal_succ_top, top, om₂.wordsVal (.inl (by omega_arith)) (by omega_arith), v₁, hx']
      simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.mul_zero, Nat.add_zero]
    refine ⟨?_, ?_, ?_⟩
    · show wordsVal t.mem base (c.sl PT) c.n = x % m
      have vt' : wordsVal t.mem base (c.sl PT) c.n = wordsVal m₂ base (c.sl DX) (c.n + 1) % m := vt
      rw [vt', vDX]
    · exact (((((k₁.mono (by decide)).trans (Kp.write _ _ (by decide))).trans (Kp.store _ _ _)).trans
        (Kp.write _ _ (by decide))).trans (Kp.write _ _ (by decide))).trans (kt.mono (by decide))
    · have ot' : Unch base [(c.sl TMP, 8 * c.n), (c.sl PT, 8 * c.n)] m₂ t.mem := ot
      have om' : Unch base [(c.sl DX + 8 * c.n, 8)] s₁.mem m₂ := om₂.unch
      refine ((o₁.unch.trans om').trans ot').cover fun w hw => ?_
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with (rfl | rfl) | (rfl | rfl)
      · exact ⟨_, List.mem_cons_self .., Nat.le_refl _, by dsimp only; omega_arith⟩
      · exact ⟨_, List.mem_cons_self .., by dsimp only; omega_arith, by dsimp only; omega_arith⟩
      · exact ⟨_, by simp, Nat.le_refl _, Nat.le_refl _⟩
      · exact ⟨_, by simp, Nat.le_refl _, Nat.le_refl _⟩

/-- The bound below which `Cfg.hRedZ` reduces: twice the first modulus. -/
def redB (n : Nat) : List Nat → Nat
  | [] => 2 * n
  | m :: _ => 2 * m

/-- The moduli of `Cfg.hRedZ`: multiples of `n` below `W`, each at most twice
the next. -/
def redOk (n W : Nat) : List Nat → Bool
  | [] => true
  | m :: ms => m % n == 0 && decide (m ≤ redB n ms) && decide (m < W) && redOk n W ms

/-- `Cfg.hRedZ`: `[src] mod n` into `PT`, for `[src]` below `redB n ms`. -/
theorem hRedZ_ok (hc : CfgOk c) {base : Addr} :
    ∀ (ms : List Nat), redOk c.C.n (2 ^ (64 * c.n)) ms = true → ∀ {s : State} {src x : Nat}, Ws s base size →
      At s base .r3 0 → ACC < src → src < 45 → sv c base s src = x → sv c base s MN = c.C.n →
      x < redB c.C.n ms →
      WP isa (.block (c.hRedZ src ms)) s fun t =>
        sv c base t PT = x % c.C.n ∧ Kp [.r4, .r7, .r10, .r11, .r12] s t ∧
        Unch base [(c.sl DX, 8 * (c.n + 1)), (c.sl TMP, 8 * c.n), (c.sl PT, 8 * c.n), (c.sl TX, 8 * c.n)]
          s.mem t.mem
  | [], _, s, src, x, hs, h3, hsrc1, hsrc2, hx, hmn, hx2 =>
    WP.mono (redAt_ok hc hs h3 (.inl rfl) hsrc1 hsrc2 hx hmn hx2) fun _ ⟨v, k, o⟩ =>
      ⟨v, k, o.cover fun w hw => ⟨w, by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw ⊢
        rcases hw with rfl | rfl | rfl <;> simp, Nat.le_refl _, Nat.le_refl _⟩⟩
  | m :: ms, hR, s, src, x, hs, h3, hsrc1, hsrc2, hx, hmn, hx2 => by
    simp only [redOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hR
    obtain ⟨⟨⟨hdv', hle⟩, hmW⟩, hok⟩ := hR
    obtain hdv : c.C.n ∣ m := Nat.dvd_of_mod_eq_zero hdv'
    have h7 := hc.n10
    have hn := hs.nowrap
    obtain rd : ∀ {A B : State} {W : List (Nat × Nat)}, Unch base W A.mem B.mem → ∀ {i : Nat}, i < 45 →
        (∀ w ∈ W, c.sl i + 8 * c.n ≤ w.1 ∨ w.1 + w.2 ≤ c.sl i) → sv c base B i = sv c base A i :=
      fun {_ _ _} U {_} hi hW => sv_unch U h7 hn hi hW
    obtain slE : ∀ i, c.sl i = 64 + 8 * c.n * i := fun i => sl_eq c i
    obtain aS : 8 * c.n * 30 ≤ 8 * c.n * src :=
      Nat.mul_le_mul_left _ (by have a : ACC = 29 := rfl; omega_using [hsrc1, a])
    unfold Cfg.hRedZ
    rw [List.append_assoc]
    refine wp_append (WP.mono (setSlZ_ok hc hs h3 (o := TX) (by decide) hmW) fun s₁ ⟨v₁, k₁, o₁⟩ => ?_)
    obtain hs₁ := k₁.ws hs
    obtain h3₁ := k₁.at h3
    obtain a20 : TX = 20 := rfl
    obtain a29 : ACC = 29 := rfl
    obtain hx₁ : sv c base s₁ src = x := by
      rw [rd o₁ hsrc2 (apart_slW (by
        simp only [List.mem_cons, List.not_mem_nil, or_false]; omega_using [hsrc1, a20, a29]))]
      exact hx
    refine wp_append (WP.mono (redAt_ok hc hs₁ h3₁ (.inr rfl) hsrc1 hsrc2 hx₁ v₁
      hx2)
      fun s₂ ⟨v₂, k₂, o₂⟩ => ?_)
    obtain hs₂ := k₂.ws hs₁
    obtain h3₂ := k₂.at h3₁
    obtain hmn₂ : sv c base s₂ MN = c.C.n := by
      rw [rd o₂ (by decide) (fun w hw => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl | rfl | rfl <;> dsimp only <;> simp only [slE, DX, TMP, PT, MN] <;> omega_arith),
        rd o₁ (by decide) (apart_slW (by decide))]
      exact hmn
    refine WP.mono (hRedZ_ok hc ms hok hs₂ h3₂ (by decide) (by decide) v₂ hmn₂
      (Nat.lt_of_lt_of_le (Nat.mod_lt _ (by
        have h2 : x < 2 * m := hx2; omega_using [h2])) hle))
      fun t ⟨v, k, o⟩ => ⟨?_, ((k₁.mono (by decide)).trans k₂).trans k, ?_⟩
    · rw [v]; exact Nat.mod_mod_of_dvd _ hdv
    · refine ((o₁.trans o₂).trans o).cover fun w hw => ⟨w, ?_, Nat.le_refl _, Nat.le_refl _⟩
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.map_cons, List.map_nil] at hw
      rcases hw with (rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl) <;> simp

/-- What `Cfg.hRedZ` writes. -/
abbrev hRedW (c : Cfg) : List (Nat × Nat) :=
  [(c.sl DX, 8 * (c.n + 1)), (c.sl TMP, 8 * c.n), (c.sl PT, 8 * c.n), (c.sl TX, 8 * c.n)]

/-- What `Cfg.hRedZ` and `Cfg.hPrepW` write, as the slots they cover. -/
theorem unch_hRedW (h0 : 1 ≤ c.n) {base : Addr} {m m' : Mem} (h : Unch base (hRedW c ++ hPrepWW c) m m') :
    Unch base (hPrepWf c ++ [(c.hbW, 64 * (c.n + 1))]) m m' := by
  obtain slE : ∀ i, c.sl i = 64 + 8 * c.n * i := fun i => sl_eq c i
  have h1 : Unch base ([] ++ (c.sl DX, 8 * c.n * 10) ::
      [(c.sl ACC, 8 * c.n * 2), (c.sl TMP, 8 * c.n), (c.hbW, 64 * (c.n + 1))]) m m' :=
    h.cover fun w hw => by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with (rfl | rfl | rfl | rfl) | (rfl | rfl | rfl)
      · exact ⟨(c.sl DX, 8 * c.n * 10), by simp, Nat.le_refl _, by dsimp only; omega_using [h0]⟩
      · exact ⟨(c.sl TMP, 8 * c.n), by simp, Nat.le_refl _, Nat.le_refl _⟩
      · refine ⟨(c.sl ACC, 8 * c.n * 2), by simp, ?_, ?_⟩ <;> dsimp only <;> rw [slE, slE] <;>
          simp only [ACC, PT] <;> omega_using [h0]
      · refine ⟨(c.sl DX, 8 * c.n * 10), by simp, ?_, ?_⟩ <;> dsimp only <;> rw [slE, slE] <;>
          simp only [DX, TX] <;> omega_using [h0]
      · exact ⟨(c.sl DX, 8 * c.n * 10), by simp, Nat.le_refl _, by dsimp only; omega_using [h0]⟩
      · exact ⟨(c.sl ACC, 8 * c.n * 2), by simp, Nat.le_refl _, by dsimp only; omega_using [h0]⟩
      · exact ⟨_, by simp, Nat.le_refl _, Nat.le_refl _⟩
  have h2 := unch_runs h1
  rw [List.nil_append] at h2
  have h3 := unch_runs (V := (List.range 10).map (fun i => (c.sl DX + 8 * c.n * i, 8 * c.n))) h2
  simpa only [hPrepWf, List.append_assoc, List.cons_append, List.nil_append] using h3

open VG.Proof.Weierstrass.PPC64LE.Mont in
/-- `savesG_ok`, then `r30` saved at `gAt + 16`. -/
theorem savesGR_ok {s : State} {base : Addr} (hw : WsReg s base) :
    WP isa (.block [.store .d .r31 Impl.Weierstrass.PPC64LE.wb c.gAt, .mflr .r0, .store .d .r0 Impl.Weierstrass.PPC64LE.wb (c.gAt + 8),
      .store .d .r30 Impl.Weierstrass.PPC64LE.wb (c.gAt + 16)]) s fun s' =>
      Kp [.r0] s s' ∧ s'.mem = ((s.mem.writeW (off base c.gAt) (s.gpr .r31)).writeW (off base (c.gAt + 8)) s.lr).writeW
        (off base (c.gAt + 16)) (s.gpr .r30) := by
  obtain hg := gAt_eq c
  rw [show ∀ a b d e : Instr, [a, b, d, e] = [a, b, d] ++ [e] from fun _ _ _ _ => rfl, WP.block_append_iff]
  refine WP.mono (savesG_ok hw) fun s₂ ⟨K₂, m₂⟩ => ?_
  refine wp_step (std0_ok (K₂.ws hw.ws) (K₂.at hw.at3) (d := c.gAt + 16) (by decide) (by omega_arith)
    (by omega_arith)) (WP.block_nil ⟨K₂.trans (Kp.store _ _ _), ?_⟩)
  show s₂.mem.writeW _ (s₂.gpr .r30) = _
  rw [m₂, K₂.g]

open VG.Proof.Weierstrass.PPC64LE.Mont in
/-- `loadsG_ok`, then `r30` reloaded from `gAt + 16`. -/
theorem loadsGR_ok {s : State} {base : Addr} (hw : WsReg s base) :
    WP isa (.block [.load .d .r0 Impl.Weierstrass.PPC64LE.wb (c.gAt + 8), .mtlr .r0, .load .d .r31 Impl.Weierstrass.PPC64LE.wb c.gAt,
      .load .d .r30 Impl.Weierstrass.PPC64LE.wb (c.gAt + 16)]) s fun s' =>
      s'.mem = s.mem ∧ s'.lr = word s.mem base (c.gAt + 8) ∧ s'.gpr .r31 = word s.mem base c.gAt ∧
      s'.gpr .r30 = word s.mem base (c.gAt + 16) ∧ Rk [.r0, .r31, .r30] s s' := by
  obtain hg := gAt_eq c
  rw [show ∀ a b d e : Instr, [a, b, d, e] = [a, b, d] ++ [e] from fun _ _ _ _ => rfl, WP.block_append_iff]
  refine WP.mono (loadsG_ok hw) fun s₂ ⟨m₂, lr₂, r31₂, K₂⟩ => ?_
  obtain hw₂ := hw.of_rk K₂
  refine wp_step (ld0_ok hw₂.ws hw₂.at3 (t := .r30) (d := c.gAt + 16) (by decide) (by omega_arith) (by omega_arith))
    (WP.block_nil ⟨m₂, lr₂, ?_, ?_, fun r hr => ?_, K₂.rd, K₂.wr, K₂.sp⟩)
  · simp only [write_gpr, reduceCtorEq, ↓reduceIte]; exact r31₂
  · simp only [write_gpr, ite_true]; rw [m₂]
  · obtain e : r ≠ .r30 := fun e => hr (by rw [e]; simp)
    simp only [write_gpr, e, ↓reduceIte]
    exact K₂.gpr r fun h => hr (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
      rcases h with h | h
      · exact .inl h
      · exact .inr (.inl h))

open VG.Proof.Weierstrass.PPC64LE.Mont in
/-- Code `m` as `vg_<curve>_mul_g` (`Cfg.gCallR`), with `r31`, `lr` and `r30` kept at `gAt`
around it: `gCall_of` for a body that also changes `r30`. -/
theorem gCallR_of {L : List Reg} (hL : ∀ r, r ∉ L → r ∉ linkRegs) (h3 : .r3 ∉ L)
    {m : Prog isa} {W : List (Nat × Nat)} {base : Addr} {s : State}
    {P : State → Prop} (hs : WsReg s base)
    (hW : ∀ w ∈ W, c.gAt + 24 ≤ w.1 ∨ w.1 + w.2 ≤ c.gAt)
    (hP : ∀ t t' : State, t'.mem = t.mem → P t → P t')
    (hm : ∀ t : State, WsReg t base → Unch base [(c.gAt, 24)] s.mem t.mem → t.syms = s.syms →
      t.rd = s.rd → t.wr = s.wr →
      WP isa m t fun t' => Rk (.r30 :: L) t t' ∧ Unch base W t.mem t'.mem ∧ P t') :
    WP isa (c.gCallR m) s fun s' => Rk L s s' ∧ Unch base ((c.gAt, 24) :: W) s.mem s'.mem ∧
      P s' := by
  obtain hg := gAt_eq c
  have hn := hs.nowrap
  obtain hu : WsReg s.callEntry base :=
    ⟨by rw [State.callEntry_gpr _ (by decide)]; exact hs.r3, by rw [State.callEntry_wr]; exact hs.wr, hn⟩
  refine WP.callOf ?_
  rw [Cfg.gFnR]
  -- `r31`, `lr` and `r30` saved.
  refine WP.seq (WP.mono_syms (savesGR_ok hu) fun s₂ ⟨K₂, m₂⟩ sy₂ => ?_)
  obtain hw₂ := hu.of_kp K₂
  obtain O₂ : Unch base [(c.gAt, 24)] s.mem s₂.mem := by
    rw [m₂, State.callEntry_mem]
    refine (((writeW_outside s.mem base (s.callEntry.gpr .r31) (d := c.gAt) (by omega_arith)).unch.trans
      (writeW_outside _ base s.callEntry.lr (d := c.gAt + 8) (by omega_arith)).unch).trans
      (writeW_outside _ base (s.callEntry.gpr .r30) (d := c.gAt + 16) (by omega_arith)).unch).cover fun w hw => ?_
    refine ⟨(c.gAt, 24), List.mem_singleton_self _, ?_⟩
    simp only [List.mem_append, List.mem_singleton] at hw
    rcases hw with (rfl | rfl) | rfl <;> exact ⟨by dsimp only; omega_arith, by dsimp only; omega_arith⟩
  -- The body.
  refine WP.seq (WP.mono (hm s₂ hw₂ O₂ (by rw [sy₂]; rfl) (by rw [K₂.rd]; rfl) (by rw [K₂.wr]; rfl))
    fun s₃ ⟨K₃, U₃, R₃⟩ => ?_)
  obtain hw₃ := hw₂.of_rk K₃ (hr := fun h => by
    rcases List.mem_cons.mp h with e | e
    · exact absurd e (by decide)
    · exact h3 e)
  obtain apS : ∀ {d : Nat}, c.gAt ≤ d → d + 8 ≤ c.gAt + 24 → ∀ w ∈ W, d + 8 ≤ w.1 ∨ w.1 + w.2 ≤ d :=
    fun h1 h2 w hw => (hW w hw).imp (fun h => by omega_arith) (fun h => by omega_arith)
  obtain w31 : word s₃.mem base c.gAt = s.gpr .r31 := by
    rw [U₃.word (apS (Nat.le_refl _) (by omega_arith)) (by omega_arith), m₂,
      word_writeW_ne _ (by omega_arith) (by omega_arith) (by omega_arith),
      word_writeW_ne _ (by omega_arith) (by omega_arith) (by omega_arith), word_writeW_self,
      State.callEntry_gpr _ (by decide)]
  obtain wlr : word s₃.mem base (c.gAt + 8) = s.callEntry.lr := by
    rw [U₃.word (apS (by omega_arith) (by omega_arith)) (by omega_arith), m₂,
      word_writeW_ne _ (by omega_arith) (by omega_arith) (by omega_arith), word_writeW_self]
  obtain w30 : word s₃.mem base (c.gAt + 16) = s.gpr .r30 := by
    rw [U₃.word (apS (by omega_arith) (by omega_arith)) (by omega_arith), m₂, word_writeW_self,
      State.callEntry_gpr _ (by decide)]
  -- `lr`, `r31` and `r30` restored.
  refine WP.mono (loadsGR_ok hw₃) fun s₄ ⟨m₄, lr₄, r31₄, r30₄, K₄⟩ => ⟨by rw [lr₄, wlr], ?_, ?_, hP _ _ m₄ R₃⟩
  · refine ⟨fun r hr => ?_, by rw [K₄.rd, K₃.rd, K₂.rd]; rfl, by rw [K₄.wr, K₃.wr, K₂.wr]; rfl,
      by rw [K₄.sp, K₃.sp, K₂.sp]; rfl⟩
    have hl := hL r hr
    by_cases h31 : r = .r31
    · subst h31; rw [r31₄, w31]
    by_cases h30 : r = .r30
    · subst h30; rw [r30₄, w30]
    have h0 : r ∉ [Reg.r0, .r31, .r30] := fun h => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl
      · exact hl (by decide)
      · exact h31 rfl
      · exact h30 rfl
    rw [K₄.gpr r h0, K₃.gpr r (fun h => (List.mem_cons.mp h).elim h30 hr),
      K₂.gpr r (fun h => h0 (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢; exact .inl h)), State.callEntry_gpr _ hl]
  · rw [m₄]
    exact (O₂.trans U₃).mono fun w hw => by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw ⊢
      exact hw

open VG.Proof.Weierstrass.PPC64LE.Mont VG.Proof.Weierstrass.PPC64LE.TComb VG.Proof.Weierstrass.PPC64LE.TCombHI
  VG.Proof.Weierstrass.PPC64LE.TCombZ VG.Proof.Weierstrass.PPC64LE.Point VG.Spec.Weierstrass in
/-- `[k]G` by `Cfg.hGenZGS`, all called, for `k < 2n` at `src`, a slot the comb keeps: the
comb's incomplete additions are safe for every scalar the fix-ups `fix` do not list (`hS`), and
each of these is `[k₁]G = (x, y)` (`hfix`). -/
theorem hGenZGS_ok (hc : CfgOk c) {K : TCombCfg} {P : Spec.Weierstrass.Point c.C}
    {tbl : List (List (Nat × Nat))} {st : Nat} (h : HConfigZ K c.C P tbl st c.hbW) (hC : Law c.C)
    (hM3 : AM3 c.C) (hO : HSafe c.C 0 0 0)
    (hKn : K.L.M.n = c.n) (hRx : K.L.R.x = c.sl RX) (hRy : K.L.R.y = c.sl RY) (hRz : K.L.R.z = c.sl RZ)
    (hzero : K.zero = c.sl ZERO)
    (hcover : ∀ w ∈ (c.gAt, 24) :: (hPrepWf c ++ [(c.hbW, 64 * (c.n + 1))] ++ ladWx K.L ++ slW c [RY] ++
      slW c [DX, ACC, TX, TY, TZ, RX, RY, RZ]),
      ∃ v ∈ ladWp (ladderAt c GX GY) ++ genX c, v.1 ≤ w.1 ∧ w.1 + w.2 ≤ v.1 + v.2)
    (hWg : ∀ w ∈ ladWx K.L, c.gAt + 24 ≤ w.1 ∨ w.1 + w.2 ≤ c.gAt)
    {src : Nat} (hsrc1 : PT < src) (hsrc2 : src < 45)
    (hWs : ∀ w ∈ ladWx K.L, ∀ i ∈ [src, ONEP], c.sl i + 8 * c.n ≤ w.1 ∨ w.1 + w.2 ≤ c.sl i)
    (hNn : K.w * st * K.J ≤ 64 * (c.n + 1)) (hN1 : 1 ≤ K.w * st * K.J)
    (hlenN : 8 * c.C.len ≤ K.w * st * K.J)
    {fix : List (Nat × Nat × Nat)}
    (hfix : ∀ f ∈ fix, 0 < f.1 ∧ f.1 < 2 ^ (64 * c.n) ∧ mul f.1 (G c.C) = ptN c.C (f.2.1, f.2.2))
    {kB : Nat}
    (hS : ∀ k < kB, (∀ f ∈ fix, k ≠ f.1) →
      HSafeZ c.C (k % c.C.n + c.hC0 (K.w * st * K.J)) K.w st K.J True)
    {s : State} {base T : Addr} (hw : WsReg s base) (ht : TableMem s T (tableWords K c.C tbl))
    (sym : s.syms K.tsym = T) (hd : Region.Disjoint ⟨T, 8 * (tableWords K c.C tbl).length⟩ ⟨base, 8192⟩)
    (zero : sv c base s ZERO = 0) (hone : sv c base s ONEP = c.mont 1) (hmn : sv c base s MN = c.C.n)
    {ms : List Nat} (hms : redOk c.C.n (2 ^ (64 * c.n)) ms = true)
    {k : Nat} (hk : sv c base s src = k) (hk2 : k < redB c.C.n ms) (hkB : k < kB) :
    WP isa (c.hGenZGS K st src ms fix) s (GeneratorPost c base k (G c.C) s) := by
  have h7 := hc.n10
  have h0 := hc.n0
  have hnw := hw.nowrap
  have hsz : size = 8192 := rfl
  obtain hg := gAt_eq c
  obtain eW : c.hbW = 4096 + 64 * c.n * 4 := bitsAt_eq c 4
  obtain rd : ∀ {A B : State} {W : List (Nat × Nat)}, Unch base W A.mem B.mem → ∀ {i : Nat}, i < 45 →
      (∀ w ∈ W, c.sl i + 8 * c.n ≤ w.1 ∨ w.1 + w.2 ≤ c.sl i) → sv c base B i = sv c base A i :=
    fun {_ _ _} U {_} hi hW => sv_unch U h7 hnw hi hW
  obtain slE : ∀ i, c.sl i = 64 + 8 * c.n * i := fun i => sl_eq c i
  obtain hpw : 2 ^ (K.w * st * K.J) ≤ 2 ^ (64 * (c.n + 1)) := Nat.pow_le_pow_right (by decide) hNn
  obtain hNC : c.C.n ≤ 2 ^ (K.w * st * K.J) :=
    Nat.le_of_lt (Nat.lt_of_lt_of_le hc.n_enc (Nat.pow_le_pow_right (by decide) hlenN))
  obtain hkn : k % c.C.n < c.C.n := Nat.mod_lt _ (by have := hc.n_odd; omega_using [this])
  obtain hB : k % c.C.n + c.hC0 (K.w * st * K.J) < 2 ^ (K.w * st * K.J) := by
    have hpow : 2 ^ (K.w * st * K.J) = 2 * 2 ^ (K.w * st * K.J - 1) := by
      rw [← Nat.pow_succ']; congr 1; omega_using [hN1]
    unfold Cfg.hC0
    generalize k % c.C.n = k' at hkn ⊢
    omega_using [hkn, hNC, hpow]
  obtain a29 : ACC = 29 := rfl
  obtain a30 : PT = 30 := rfl
  obtain apG : ∀ i, i < 45 → c.sl i + 8 * c.n ≤ c.gAt := fun i hi => by
    have := sl_le c h7 hi; omega_using [this, hg]
  obtain hL : ∀ r, r ∉ powClob → r ∉ linkRegs := fun r hr h' => hr (by
    simp only [linkRegs, List.mem_cons, List.not_mem_nil, or_false] at h'
    rcases h' with rfl | rfl | rfl <;> decide)
  -- The comb's sum is `[k]G` (`hamb_final_mod`).
  obtain eP : zmul (hHi (k % c.C.n + c.hC0 (K.w * st * K.J)) K.w st K.J 0) P = mul k (G c.C) := by
    rw [hHi_zero, Nat.mul_assoc K.J, Nat.mul_comm K.J]
    unfold Cfg.hC0
    exact hamb_final_mod hC h.e.hamb.onP h.e.hamb.dbl h.e.hamb.ord (by unfold Cfg.hC0 at hB; exact hB) hNC hN1
      hc.n_odd (Nat.mod_mod _ _)
  obtain hsafe : HSafeZ c.C (k % c.C.n + c.hC0 (K.w * st * K.J)) K.w st K.J (∀ f ∈ fix, k ≠ f.1) :=
    fun hg => hS k hkB hg trivial
  -- What the body writes, apart from the saves.
  obtain hWfix : ∀ w ∈ slW c [DX, ACC, TX, TY, TZ, RX, RY, RZ], c.gAt + 24 ≤ w.1 ∨ w.1 + w.2 ≤ c.gAt := by
    intro w hw'
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw'
    exact .inr (apG i (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
                          rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide))
  unfold Cfg.hGenZGS
  refine WP.mono_syms (gCallR_of hL (by decide) hw (W := hPrepWf c ++ [(c.hbW, 64 * (c.n + 1))] ++ ladWx K.L ++
      slW c [RY] ++ slW c [DX, ACC, TX, TY, TZ, RX, RY, RZ]) ?_
    (P := fun t => (∀ x ∈ [c.sl RX, c.sl RY, c.sl RZ], wordsVal t.mem base x c.n < c.C.p) ∧
      Rep c.C (tmv c.C c.n base t (c.sl RX)) (tmv c.C c.n base t (c.sl RY)) (tmv c.C c.n base t (c.sl RZ))
        (mul k (G c.C)))
    (fun t t' e h' => by simpa only [tmv, e] using h')
    (fun t hwt O syt trd twr => ?_)) fun s₃ ⟨rk₃, U₃, lt₃, rep₃⟩ _ => ?_
  · intro w hw'
    simp only [List.mem_append] at hw'
    rcases hw' with (((h1 | h2) | h3) | h4) | h5
    · refine .inr ?_
      simp only [List.mem_map, List.mem_range, List.mem_singleton] at h1
      rcases h1 with (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | rfl
      · obtain hi' : 8 * c.n * i ≤ 8 * c.n * 9 := Nat.mul_le_mul_left _ (by omega_using [hi])
        dsimp only; simp only [slE, DX, hg]; omega_using [hi', h7]
      · obtain hi' : 8 * c.n * i ≤ 8 * c.n * 1 := Nat.mul_le_mul_left _ (by omega_using [hi])
        dsimp only; simp only [slE, ACC, hg]; omega_using [hi', h7]
      · dsimp only; simp only [slE, TMP, hg]; omega_arith
    · rw [List.mem_singleton.mp h2]; exact .inl (by dsimp only; rw [eW, hg]; omega_arith)
    · exact hWg w h3
    · refine .inr ?_
      simp only [slW, List.map_cons, List.map_nil, List.mem_singleton] at h4
      subst h4; exact apG _ (by decide)
    · exact hWfix w h5
  · -- The body, in `vg_<curve>_mul_g`.
    obtain apO : ∀ {i : Nat}, i < 45 → ∀ w ∈ [(c.gAt, 24)], c.sl i + 8 * c.n ≤ w.1 ∨ w.1 + w.2 ≤ c.sl i :=
      fun hi w hw' => by rw [List.mem_singleton.mp hw']; exact .inl (apG _ hi)
    obtain hkt : sv c base t src = k := by rw [rd O hsrc2 (apO hsrc2)]; exact hk
    -- `k mod n` into `PT`.
    refine WP.seq (WP.mono_syms (hRedZ_ok hc ms hms hwt.ws hwt.at3 (by omega_using [hsrc1, a29, a30]) hsrc2 hkt
      (by rw [rd O (by decide) (apO (by decide))]; exact hmn) hk2) fun u₁ ⟨vu₁, ku₁, ou₁⟩ syu₁ => ?_)
    -- `B` to the fifth table of bits.
    refine WP.seq (WP.mono_syms (hPrepW_ok hc (ku₁.ws hwt.ws) (ku₁.at hwt.at3) (src := PT)
      (by decide) (by decide) vu₁ (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) (Nat.lt_of_lt_of_le hB hpw))
      (Nat.lt_of_lt_of_le hB hpw)) fun u ⟨bu, ku₂, ou₂⟩ syu₂ => ?_)
    obtain ku : Kp [.r4, .r5, .r6, .r7, .r10, .r11, .r12, .r31] t u := (ku₁.mono (by decide)).trans ku₂
    obtain ou : Unch base (hRedW c ++ hPrepWW c) t.mem u.mem := ou₁.trans ou₂
    have hwu : WsReg u base := hwt.of_kp ku
    have rku : Rk powClob t u := (⟨ku.gpr, ku.rd, ku.wr, ku.sp⟩ : Rk _ t u).mono (by decide)
    obtain syu : u.syms = s.syms := (syu₂.trans syu₁).trans syt
    have hWb : ∀ w ∈ hRedW c ++ hPrepWW c, w.1 + w.2 ≤ 8192 := by
      intro w hw'
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw'
      rcases hw' with (rfl | rfl | rfl | rfl) | (rfl | rfl | rfl) <;> dsimp only <;>
        simp only [slE, eW, DX, TMP, PT, ACC, TX] <;> omega_arith
    obtain apU : ∀ i ∈ [ZERO, ONEP], ∀ w ∈ hRedW c ++ hPrepWW c,
        c.sl i + 8 * c.n ≤ w.1 ∨ w.1 + w.2 ≤ c.sl i := by
      intro i hi w hw'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw'
      rcases hi with rfl | rfl <;>
      rcases hw' with (rfl | rfl | rfl | rfl) | (rfl | rfl | rfl) <;> dsimp only <;>
        simp only [slE, eW, DX, TMP, PT, ACC, TX, ZERO, ONEP] <;> omega_arith
    obtain apS : ∀ w ∈ hRedW c ++ hPrepWW c, c.sl src + 8 * c.n ≤ w.1 ∨ w.1 + w.2 ≤ c.sl src := by
      obtain hs31 : 8 * c.n * 31 ≤ 8 * c.n * src := Nat.mul_le_mul_left _ (by omega_using [hsrc1, a30])
      obtain hsl := sl_le c h7 hsrc2
      intro w hw'
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw'
      rcases hw' with (rfl | rfl | rfl | rfl) | (rfl | rfl | rfl) <;> dsimp only <;>
        simp only [slE, eW, DX, TMP, PT, ACC, TX] at hsl ⊢ <;> omega_arith
    obtain inp : HCurveInputsE K c.C tbl base T (k % c.C.n + c.hC0 (K.w * st * K.J)) c.hbW st u := by
      refine ⟨hwu, ((ht.unch (by rw [trd, twr]) O
        (fun w hw' => by rw [List.mem_singleton.mp hw']; dsimp only; omega_arith) hd).unch
          (by rw [ku.rd, ku.wr]) ou hWb hd),
        by rw [syu]; exact sym, ?_, fun q hq => ?_⟩
      · rw [hzero, hKn]
        show sv c base u ZERO = 0
        rw [rd ou (by decide) (apU _ (by simp)), rd O (by decide) (apO (by decide))]
        exact zero
      · exact bu q (Nat.lt_of_lt_of_le hq hNn)
    -- The comb and its output.
    refine WP.seq (WP.mono (combZ_ok h hC hM3 hO inp hd (by rw [eW]; omega_arith) hsafe) fun t₁ ⟨rk₁, un₁, lt₁, rep₁⟩ => ?_)
    refine WP.seq (WP.mono (outZ_ok h (hwu.of_rk rk₁) lt₁) fun t₂ ⟨rk₂, un₂, lt₂, ex, ey, ez⟩ => ?_)
    obtain rk₃ : Rk (.r30 :: powClob) u t₂ := rk₁.trans (rk₂.mono (by decide))
    obtain U₃ : Unch base (ladWx K.L) u.mem t₂.mem := un₁.trans un₂ |>.cover fun w hw' =>
      ⟨w, (List.mem_append.mp hw').elim id id, Nat.le_refl _, Nat.le_refl _⟩
    obtain hw₃ := hwu.of_rk rk₃
    obtain hone₃ : sv c base t₂ ONEP = c.mont 1 := by
      rw [rd U₃ (by decide) (hWs · · ONEP (by simp)), rd ou (by decide) (apU _ (by simp)),
        rd O (by decide) (apO (by decide))]
      exact hone
    obtain lt₃' : ∀ i ∈ [RX, RY, RZ], sv c base t₂ i < c.C.p := by
      intro i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl
      · show wordsVal _ _ _ _ < _; rw [← hKn, ← hRx]; exact lt₂ _ (by simp)
      · show wordsVal _ _ _ _ < _; rw [← hKn, ← hRy]; exact lt₂ _ (by simp)
      · show wordsVal _ _ _ _ < _; rw [← hKn, ← hRz]; exact lt₂ _ (by simp)
    -- `Y = R` where `Z = 0`, then the fix-ups.
    unfold Cfg.hTailZ
    rw [WP.block_append_iff]
    refine WP.mono (yfixZ_ok hc hC hw₃.ws hw₃.at3 hone₃ lt₃' (Q := ∀ f ∈ fix, k ≠ f.1) (P := mul k (G c.C))
      (fun hg => by
        rw [eP] at rep₁
        rw [← hKn, ← hRx, ← hRy, ← hRz]
        exact ⟨_, _, _, _, rep₁ hg, ex, ey, ez⟩)) fun s₄ ⟨k₄, U₄, lt₄, rep₄⟩ => ?_
    obtain hk₄ : sv c base s₄ src = k := by
      rw [rd U₄ hsrc2 (apart_slW (by
          simp only [List.mem_cons, List.not_mem_nil, or_false]
          have a2 : RY = 15 := rfl; omega_using [hsrc1, a30, a2])),
        rd U₃ hsrc2 (hWs · · src (by simp)), rd ou hsrc2 apS]
      exact hkt
    refine WP.mono (fixesZ_ok hc hC (by omega_using [hsrc1, a30, a29]) hsrc2 fix hfix (k₄.ws hw₃.ws)
      (k₄.at hw₃.at3) hk₄ lt₄ rep₄)
      fun s₅ ⟨k₅, U₅, lt₅, rep₅⟩ =>
        ⟨(rku.mono (by decide)).trans (rk₃.trans (((k₄.mono (by decide)).trans k₅).rk (by decide))), ?_, ?_, ?_⟩
    · exact (((unch_hRedW h0 ou).trans U₃).trans (U₄.trans U₅)).cover fun w hw' =>
        ⟨w, by simpa only [List.append_assoc] using hw', Nat.le_refl _, Nat.le_refl _⟩
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact lt₅ RX (by simp)
      · exact lt₅ RY (by simp)
      · exact lt₅ RZ (by simp)
    · by_cases hg : ∀ f ∈ fix, k ≠ f.1
      · exact rep₅ (.inl hg)
      · exact rep₅ (.inr (Classical.byContradiction fun hn => hg fun f hf e => hn ⟨f, hf, e⟩))
  · exact ⟨rk₃, U₃.cover fun w hw' => hcover w hw', lt₃, rep₃⟩

open VG.Proof.Weierstrass.PPC64LE.Mont VG.Proof.Weierstrass.PPC64LE.TComb VG.Proof.Weierstrass.PPC64LE.TCombHI
  VG.Proof.Weierstrass.PPC64LE.TCombZ VG.Proof.Weierstrass.PPC64LE.Point VG.Spec.Weierstrass in
/-- `Cfg.hGenZGSFrom`: `k` copied from `src` to `dst`, then the call (`hGenZGS_ok`). -/
theorem hGenZGSFrom_ok (hc : CfgOk c) {K : TCombCfg} {P : Spec.Weierstrass.Point c.C}
    {tbl : List (List (Nat × Nat))} {st : Nat} (h : HConfigZ K c.C P tbl st c.hbW) (hC : Law c.C)
    (hM3 : AM3 c.C) (hO : HSafe c.C 0 0 0)
    (hKn : K.L.M.n = c.n) (hRx : K.L.R.x = c.sl RX) (hRy : K.L.R.y = c.sl RY) (hRz : K.L.R.z = c.sl RZ)
    (hzero : K.zero = c.sl ZERO) {src dst : Nat}
    (hcover : ∀ w ∈ slW c [dst] ++ (c.gAt, 24) :: (hPrepWf c ++ [(c.hbW, 64 * (c.n + 1))] ++ ladWx K.L ++
      slW c [RY] ++ slW c [DX, ACC, TX, TY, TZ, RX, RY, RZ]),
      ∃ v ∈ ladWp (ladderAt c GX GY) ++ genX c, v.1 ≤ w.1 ∧ w.1 + w.2 ≤ v.1 + v.2)
    (hWg : ∀ w ∈ ladWx K.L, c.gAt + 24 ≤ w.1 ∨ w.1 + w.2 ≤ c.gAt)
    (hsrc2 : src < 45) (hd1 : PT < dst) (hd2 : dst < 45) (hsd : dst ≠ src)
    (hWs : ∀ w ∈ ladWx K.L, ∀ i ∈ [dst, ONEP], c.sl i + 8 * c.n ≤ w.1 ∨ w.1 + w.2 ≤ c.sl i)
    (hNn : K.w * st * K.J ≤ 64 * (c.n + 1)) (hN1 : 1 ≤ K.w * st * K.J)
    (hlenN : 8 * c.C.len ≤ K.w * st * K.J)
    {fix : List (Nat × Nat × Nat)}
    (hfix : ∀ f ∈ fix, 0 < f.1 ∧ f.1 < 2 ^ (64 * c.n) ∧ mul f.1 (G c.C) = ptN c.C (f.2.1, f.2.2))
    {kB : Nat}
    (hS : ∀ k < kB, (∀ f ∈ fix, k ≠ f.1) →
      HSafeZ c.C (k % c.C.n + c.hC0 (K.w * st * K.J)) K.w st K.J True)
    {s : State} {base T : Addr} (hw : WsReg s base) (ht : TableMem s T (tableWords K c.C tbl))
    (sym : s.syms K.tsym = T) (hd : Region.Disjoint ⟨T, 8 * (tableWords K c.C tbl).length⟩ ⟨base, 8192⟩)
    (zero : sv c base s ZERO = 0) (hone : sv c base s ONEP = c.mont 1) (hmn : sv c base s MN = c.C.n)
    {ms : List Nat} (hms : redOk c.C.n (2 ^ (64 * c.n)) ms = true)
    {k : Nat} (hk : sv c base s src = k) (hk2 : k < redB c.C.n ms) (hkB : k < kB) :
    WP isa (c.hGenZGSFrom K st src dst ms fix) s (GeneratorPost c base k (G c.C) s) := by
  have h7 := hc.n10
  have hnw := hw.nowrap
  obtain slE : ∀ i, c.sl i = 64 + 8 * c.n * i := fun i => sl_eq c i
  obtain rd : ∀ {A B : State} {W : List (Nat × Nat)}, Unch base W A.mem B.mem → ∀ {i : Nat}, i < 45 →
      (∀ w ∈ W, c.sl i + 8 * c.n ≤ w.1 ∨ w.1 + w.2 ≤ c.sl i) → sv c base B i = sv c base A i :=
    fun {_ _ _} U {_} hi hW => sv_unch U h7 hnw hi hW
  obtain hsd' := sl_apart c hsd
  unfold Cfg.hGenZGSFrom
  refine WP.seq (WP.mono_syms (copy_ok c.n (o := c.sl dst) (a := c.sl src) hw.ws hw.at3 (sl_al c _) (sl_al c _)
    (Nat.le_trans (sl_le c h7 hd2) (by decide)) (Nat.le_trans (sl_le c h7 hsrc2) (by decide)) (hsd'.imp (fun h => by omega_using [h]) id)) fun s₀ ⟨v₀, k₀, o₀⟩ sy₀ => ?_)
  obtain hw₀ : WsReg s₀ base := hw.of_kp k₀
  obtain O₀ : Unch base (slW c [dst]) s.mem s₀.mem := o₀.unch
  obtain ap₀ : ∀ i ∈ [ZERO, ONEP, MN], ∀ w ∈ slW c [dst], c.sl i + 8 * c.n ≤ w.1 ∨ w.1 + w.2 ≤ c.sl i := by
    intro i hi
    have a30 : PT = 30 := rfl
    refine apart_slW ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi ⊢
    rcases hi with rfl | rfl | rfl <;> (have : ZERO < 30 ∧ ONEP < 30 ∧ MN < 30 := by decide) <;>
      omega_using [hd1, a30, this]
  obtain hWb₀ : ∀ w ∈ slW c [dst], w.1 + w.2 ≤ 8192 := by
    intro w hw'; simp only [slW, List.map_cons, List.map_nil, List.mem_singleton] at hw'
    subst hw'; exact Nat.le_trans (sl_le c h7 hd2) (by decide)
  refine WP.mono (hGenZGS_ok hc h hC hM3 hO hKn hRx hRy hRz hzero
    (fun w hw' => hcover w (List.mem_append_right _ hw')) hWg hd1 hd2 hWs hNn hN1 hlenN hfix hS hw₀
    (ht.unch (by rw [k₀.rd, k₀.wr]) O₀ hWb₀ hd) (by rw [sy₀]; exact sym) (by rw [sy₀] at *; exact hd)
    (by rw [rd O₀ (by decide) (ap₀ _ (by simp))]; exact zero)
    (by rw [rd O₀ (by decide) (ap₀ _ (by simp))]; exact hone)
    (by rw [rd O₀ (by decide) (ap₀ _ (by simp))]; exact hmn) hms (by rw [← hk]; exact v₀) hk2 hkB)
    fun t ⟨rk, U, lt, rep⟩ => ⟨(k₀.rk (by decide)).trans rk, (O₀.trans U).cover fun w hw' =>
      (List.mem_append.mp hw').elim (fun h1 => hcover w (List.mem_append_left _ h1))
        (fun h2 => ⟨w, h2, Nat.le_refl _, Nat.le_refl _⟩), lt, rep⟩

open VG.Proof.Weierstrass.PPC64LE.Mont VG.Proof.Weierstrass.PPC64LE.TComb VG.Proof.Weierstrass.PPC64LE.TCombHI
  VG.Proof.Weierstrass.PPC64LE.TCombZ VG.Proof.Weierstrass.PPC64LE.Point VG.Spec.Weierstrass in
/-- `Cfg.hGenZGFrom`: `k` copied to `PT`, then `k mod n`, `B`, the comb, its
output and `Y = R` where `Z = 0` called (`hGenZGP`), for a curve whose comb's
additions are safe for every scalar below `n` (`hS`). -/
theorem hGenZGFrom_ok (hc : CfgOk c) {K : TCombCfg} {P : Spec.Weierstrass.Point c.C}
    {tbl : List (List (Nat × Nat))} {st : Nat} (h : HConfigZ K c.C P tbl st c.hbW) (hC : Law c.C)
    (hM3 : AM3 c.C) (hO : HSafe c.C 0 0 0)
    (hKn : K.L.M.n = c.n) (hRx : K.L.R.x = c.sl RX) (hRy : K.L.R.y = c.sl RY) (hRz : K.L.R.z = c.sl RZ)
    (hzero : K.zero = c.sl ZERO)
    (hcover : ∀ w ∈ slW c [PT] ++ (c.gAt, 24) :: (hPrepWf c ++ [(c.hbW, 64 * (c.n + 1))] ++ ladWx K.L ++
      slW c [RY]),
      ∃ v ∈ ladWp (ladderAt c GX GY) ++ genX c, v.1 ≤ w.1 ∧ w.1 + w.2 ≤ v.1 + v.2)
    (hWg : ∀ w ∈ ladWx K.L, c.gAt + 24 ≤ w.1 ∨ w.1 + w.2 ≤ c.gAt)
    {src : Nat} (hsrc1 : PT < src) (hsrc2 : src < 45)
    (hWs : ∀ w ∈ ladWx K.L, ∀ i ∈ [PT, ONEP], c.sl i + 8 * c.n ≤ w.1 ∨ w.1 + w.2 ≤ c.sl i)
    (hNn : K.w * st * K.J ≤ 64 * (c.n + 1)) (hN1 : 1 ≤ K.w * st * K.J)
    (hlenN : 8 * c.C.len ≤ K.w * st * K.J)
    (hS : ∀ k < c.C.n, HSafeZ c.C (k + c.hC0 (K.w * st * K.J)) K.w st K.J True)
    {s : State} {base T : Addr} (hw : WsReg s base) (ht : TableMem s T (tableWords K c.C tbl))
    (sym : s.syms K.tsym = T) (hd : Region.Disjoint ⟨T, 8 * (tableWords K c.C tbl).length⟩ ⟨base, 8192⟩)
    (zero : sv c base s ZERO = 0) (hone : sv c base s ONEP = c.mont 1) (hmn : sv c base s MN = c.C.n)
    {ms : List Nat} (hms : redOk c.C.n (2 ^ (64 * c.n)) ms = true)
    {k : Nat} (hk : sv c base s src = k) (hk2 : k < redB c.C.n ms) :
    WP isa (c.hGenZGFrom K st src ms) s (GeneratorPost c base k (G c.C) s) := by
  have h7 := hc.n10
  have h0 := hc.n0
  have hnw := hw.nowrap
  have hsz : size = 8192 := rfl
  obtain hg := gAt_eq c
  obtain eW : c.hbW = 4096 + 64 * c.n * 4 := bitsAt_eq c 4
  obtain rd : ∀ {A B : State} {W : List (Nat × Nat)}, Unch base W A.mem B.mem → ∀ {i : Nat}, i < 45 →
      (∀ w ∈ W, c.sl i + 8 * c.n ≤ w.1 ∨ w.1 + w.2 ≤ c.sl i) → sv c base B i = sv c base A i :=
    fun {_ _ _} U {_} hi hW => sv_unch U h7 hnw hi hW
  obtain slE : ∀ i, c.sl i = 64 + 8 * c.n * i := fun i => sl_eq c i
  obtain hpw : 2 ^ (K.w * st * K.J) ≤ 2 ^ (64 * (c.n + 1)) := Nat.pow_le_pow_right (by decide) hNn
  obtain hNC : c.C.n ≤ 2 ^ (K.w * st * K.J) :=
    Nat.le_of_lt (Nat.lt_of_lt_of_le hc.n_enc (Nat.pow_le_pow_right (by decide) hlenN))
  obtain hn0 : 0 < c.C.n := by have := hc.n_odd; omega_using [this]
  obtain hkn : k % c.C.n < c.C.n := Nat.mod_lt _ hn0
  obtain hB : k % c.C.n + c.hC0 (K.w * st * K.J) < 2 ^ (K.w * st * K.J) := by
    have hpow : 2 ^ (K.w * st * K.J) = 2 * 2 ^ (K.w * st * K.J - 1) := by
      rw [← Nat.pow_succ']; congr 1; omega_using [hN1]
    unfold Cfg.hC0
    generalize k % c.C.n = k' at hkn ⊢
    omega_using [hkn, hNC, hpow]
  obtain a29 : ACC = 29 := rfl
  obtain a30 : PT = 30 := rfl
  obtain aS : 8 * c.n * 31 ≤ 8 * c.n * src := Nat.mul_le_mul_left _ (by omega_using [hsrc1, a30])
  obtain aS' : 8 * c.n * src ≤ 8 * c.n * 44 := Nat.mul_le_mul_left _ (by omega_using [hsrc2])
  obtain apG : ∀ i, i < 45 → c.sl i + 8 * c.n ≤ c.gAt := fun i hi => by
    have := sl_le c h7 hi; omega_using [this, hg]
  unfold Cfg.hGenZGFrom
  -- `k` to `PT`.
  refine WP.seq (WP.mono_syms (copy_ok c.n (o := c.sl PT) (a := c.sl src) hw.ws hw.at3 (sl_al c _) (sl_al c _)
    (by rw [slE, a30]; omega_arith) (by rw [slE]; omega_using [aS', h7, hsz]) (.inl (by rw [slE, slE, a30]; omega_using [aS])))
    fun s₀ ⟨v₀, k₀, o₀⟩ sy₀ => ?_)
  obtain hw₀ : WsReg s₀ base := hw.of_kp k₀
  obtain O₀ : Unch base (slW c [PT]) s.mem s₀.mem := o₀.unch
  obtain hk₀ : sv c base s₀ PT = k := by rw [← hk]; exact v₀
  obtain ap₀ : ∀ i ∈ [ZERO, ONEP, MN], ∀ w ∈ slW c [PT], c.sl i + 8 * c.n ≤ w.1 ∨ w.1 + w.2 ≤ c.sl i :=
    fun i hi => apart_slW (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi ⊢
      rcases hi with rfl | rfl | rfl <;> decide)
  obtain hWb₀ : ∀ w ∈ slW c [PT], w.1 + w.2 ≤ 8192 := by
    intro w hw'; simp only [slW, List.map_cons, List.map_nil, List.mem_singleton] at hw'
    subst hw'; dsimp only; rw [slE, a30]; omega_arith
  obtain hL : ∀ r, r ∉ powClob → r ∉ linkRegs := fun r hr h' => hr (by
    simp only [linkRegs, List.mem_cons, List.not_mem_nil, or_false] at h'
    rcases h' with rfl | rfl | rfl <;> decide)
  -- The comb's sum is `[k]G` (`hamb_final_mod`).
  obtain eP : zmul (hHi (k % c.C.n + c.hC0 (K.w * st * K.J)) K.w st K.J 0) P = mul k (G c.C) := by
    rw [hHi_zero, Nat.mul_assoc K.J, Nat.mul_comm K.J]
    unfold Cfg.hC0
    exact hamb_final_mod hC h.e.hamb.onP h.e.hamb.dbl h.e.hamb.ord (by unfold Cfg.hC0 at hB; exact hB) hNC hN1
      hc.n_odd (Nat.mod_mod _ _)
  obtain eP' : zmul (hHi (k % c.C.n + c.hC0 (K.w * st * K.J)) K.w st K.J 0) P = mul (k % c.C.n) (G c.C) := by
    rw [hHi_zero, Nat.mul_assoc K.J, Nat.mul_comm K.J]
    unfold Cfg.hC0
    exact hamb_final_mod hC h.e.hamb.onP h.e.hamb.dbl h.e.hamb.ord (by unfold Cfg.hC0 at hB; exact hB) hNC hN1
      hc.n_odd (by simp only [Nat.mod_mod])
  obtain emod : mul (k % c.C.n) (G c.C) = mul k (G c.C) := eP'.symm.trans eP
  obtain hsafe : HSafeZ c.C (k % c.C.n + c.hC0 (K.w * st * K.J)) K.w st K.J True :=
    hS _ hkn
  unfold Cfg.hGenZGP
  refine WP.mono_syms (gCallR_of hL (by decide) hw₀ (W := hPrepWf c ++ [(c.hbW, 64 * (c.n + 1))] ++ ladWx K.L ++
      slW c [RY]) ?_
    (P := fun t => (∀ x ∈ [c.sl RX, c.sl RY, c.sl RZ], wordsVal t.mem base x c.n < c.C.p) ∧
      Rep c.C (tmv c.C c.n base t (c.sl RX)) (tmv c.C c.n base t (c.sl RY)) (tmv c.C c.n base t (c.sl RZ))
        (mul k (G c.C)))
    (fun t t' e h' => by simpa only [tmv, e] using h')
    (fun t hwt O syt trd twr => ?_)) fun s₃ ⟨rk₃, U₃, lt₃, rep₃⟩ _ => ?_
  · intro w hw'
    simp only [List.mem_append] at hw'
    rcases hw' with ((h1 | h2) | h3) | h4
    · refine .inr ?_
      simp only [List.mem_map, List.mem_range, List.mem_singleton] at h1
      rcases h1 with (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | rfl
      · obtain hi' : 8 * c.n * i ≤ 8 * c.n * 9 := Nat.mul_le_mul_left _ (by omega_using [hi])
        dsimp only; simp only [slE, DX, hg]; omega_using [hi', h7]
      · obtain hi' : 8 * c.n * i ≤ 8 * c.n * 1 := Nat.mul_le_mul_left _ (by omega_using [hi])
        dsimp only; simp only [slE, ACC, hg]; omega_using [hi', h7]
      · dsimp only; simp only [slE, TMP, hg]; omega_arith
    · rw [List.mem_singleton.mp h2]; exact .inl (by dsimp only; rw [eW, hg]; omega_arith)
    · exact hWg w h3
    · refine .inr ?_
      simp only [slW, List.map_cons, List.map_nil, List.mem_singleton] at h4
      subst h4; exact apG _ (by decide)
  · -- The body, in `vg_<curve>_mul_g`.
    obtain hkt : sv c base t PT = k := by
      rw [rd O (by decide) (fun w hw' => by rw [List.mem_singleton.mp hw']; exact .inl (apG _ (by decide)))]
      exact hk₀
    obtain rdt : ∀ i ∈ [ZERO, ONEP, MN], sv c base t i = sv c base s i := fun i hi => by
      have hi' : i < 45 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
                              rcases hi with rfl | rfl | rfl <;> decide
      rw [rd O hi' (fun w hw' => by rw [List.mem_singleton.mp hw']; exact .inl (apG _ hi')),
        rd O₀ hi' (ap₀ i hi)]
    -- `k mod n` into `PT`.
    refine WP.seq (WP.mono_syms (hRedZ_ok hc ms hms hwt.ws hwt.at3 (by decide) (by decide) hkt
      (by rw [rdt MN (by simp)]; exact hmn) hk2) fun u₁ ⟨vu₁, ku₁, ou₁⟩ syu₁ => ?_)
    -- `B` to the fifth table of bits.
    refine WP.seq (WP.mono_syms (hPrepW_ok hc (ku₁.ws hwt.ws) (ku₁.at hwt.at3) (src := PT)
      (by decide) (by decide) vu₁ (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) (Nat.lt_of_lt_of_le hB hpw))
      (Nat.lt_of_lt_of_le hB hpw)) fun u ⟨bu, ku₂, ou₂⟩ syu₂ => ?_)
    obtain ku : Kp [.r4, .r5, .r6, .r7, .r10, .r11, .r12, .r31] t u := (ku₁.mono (by decide)).trans ku₂
    obtain ou : Unch base (hRedW c ++ hPrepWW c) t.mem u.mem := ou₁.trans ou₂
    have hwu : WsReg u base := hwt.of_kp ku
    have rku : Rk powClob t u := (⟨ku.gpr, ku.rd, ku.wr, ku.sp⟩ : Rk _ t u).mono (by decide)
    obtain syu : u.syms = s.syms := (syu₂.trans syu₁).trans (syt.trans sy₀)
    have hWb : ∀ w ∈ hRedW c ++ hPrepWW c, w.1 + w.2 ≤ 8192 := by
      intro w hw'
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw'
      rcases hw' with (rfl | rfl | rfl | rfl) | (rfl | rfl | rfl) <;> dsimp only <;>
        simp only [slE, eW, DX, TMP, PT, ACC, TX] <;> omega_arith
    obtain apU : ∀ i ∈ [ZERO, ONEP], ∀ w ∈ hRedW c ++ hPrepWW c,
        c.sl i + 8 * c.n ≤ w.1 ∨ w.1 + w.2 ≤ c.sl i := by
      intro i hi w hw'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw'
      rcases hi with rfl | rfl <;>
      rcases hw' with (rfl | rfl | rfl | rfl) | (rfl | rfl | rfl) <;> dsimp only <;>
        simp only [slE, eW, DX, TMP, PT, ACC, TX, ZERO, ONEP] <;> omega_arith
    obtain inp : HCurveInputsE K c.C tbl base T (k % c.C.n + c.hC0 (K.w * st * K.J)) c.hbW st u := by
      refine ⟨hwu, ((ht.unch (by rw [k₀.rd, k₀.wr]) O₀ hWb₀ hd).unch (by rw [trd, twr]) O
        (fun w hw' => by rw [List.mem_singleton.mp hw']; dsimp only; omega_arith) hd).unch
          (by rw [ku.rd, ku.wr]) ou hWb hd,
        by rw [syu]; exact sym, ?_, fun q hq => ?_⟩
      · rw [hzero, hKn]
        show sv c base u ZERO = 0
        rw [rd ou (by decide) (apU _ (by simp)), rdt ZERO (by simp)]
        exact zero
      · exact bu q (Nat.lt_of_lt_of_le hq hNn)
    -- The comb and its output.
    refine WP.seq (WP.mono (combZ_ok h hC hM3 hO inp hd (by rw [eW]; omega_arith) hsafe) fun t₁ ⟨rk₁, un₁, lt₁, rep₁⟩ => ?_)
    refine WP.seq (WP.mono (outZ_ok h (hwu.of_rk rk₁) lt₁) fun t₂ ⟨rk₂, un₂, lt₂, ex, ey, ez⟩ => ?_)
    obtain rk₃ : Rk (.r30 :: powClob) u t₂ := rk₁.trans (rk₂.mono (by decide))
    obtain U₃ : Unch base (ladWx K.L) u.mem t₂.mem := un₁.trans un₂ |>.cover fun w hw' =>
      ⟨w, (List.mem_append.mp hw').elim id id, Nat.le_refl _, Nat.le_refl _⟩
    obtain hw₃ := hwu.of_rk rk₃
    obtain hone₃ : sv c base t₂ ONEP = c.mont 1 := by
      rw [rd U₃ (by decide) (hWs · · ONEP (by simp)), rd ou (by decide) (apU _ (by simp)), rdt ONEP (by simp)]
      exact hone
    obtain lt₃' : ∀ i ∈ [RX, RY, RZ], sv c base t₂ i < c.C.p := by
      intro i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl
      · show wordsVal _ _ _ _ < _; rw [← hKn, ← hRx]; exact lt₂ _ (by simp)
      · show wordsVal _ _ _ _ < _; rw [← hKn, ← hRy]; exact lt₂ _ (by simp)
      · show wordsVal _ _ _ _ < _; rw [← hKn, ← hRz]; exact lt₂ _ (by simp)
    -- `Y = R` where `Z = 0`.
    unfold Cfg.hTailZ
    rw [List.flatMap_nil, List.append_nil]
    refine WP.mono (yfixZ_ok hc hC hw₃.ws hw₃.at3 hone₃ lt₃' (Q := True) (P := mul (k % c.C.n) (G c.C))
      (fun hg => by
        rw [eP'] at rep₁
        rw [← hKn, ← hRx, ← hRy, ← hRz]
        exact ⟨_, _, _, _, rep₁ hg, ex, ey, ez⟩))
      fun s₄ ⟨k₄, U₄, lt₄, rep₄⟩ => ⟨(rku.mono (by decide)).trans (rk₃.trans (k₄.rk (by decide))), ?_, ?_, ?_⟩
    · exact (((unch_hRedW h0 ou).trans U₃).trans U₄).cover fun w hw' => ⟨w, hw', Nat.le_refl _, Nat.le_refl _⟩
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact lt₄ RX (by simp)
      · exact lt₄ RY (by simp)
      · exact lt₄ RZ (by simp)
    · rw [← emod]; exact rep₄ trivial
  · refine ⟨((k₀.rk (by decide)).trans rk₃), ?_, lt₃, rep₃⟩
    refine (O₀.trans U₃).cover fun w hw' => hcover w ?_
    simp only [List.append_assoc, List.cons_append, List.mem_append, List.mem_cons] at hw' ⊢
    exact hw'

end VG.Proof.Ecdsa.PPC64LE
