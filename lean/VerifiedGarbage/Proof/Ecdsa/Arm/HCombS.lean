module

public import VerifiedGarbage.Proof.Ecdsa.Arm.HComb
public import VerifiedGarbage.Proof.Weierstrass.Arm.TCombS
import VerifiedGarbage.Proof.X25519.Arm.Instr
import VerifiedGarbage.Proof.Weierstrass.Arm.Const
import VerifiedGarbage.Proof.Weierstrass.Arm.Copy
import VerifiedGarbage.Proof.Weierstrass.HambFinal
import VerifiedGarbage.Proof.Ecdsa.Arm.Flags
import VerifiedGarbage.Proof.Ecdsa.Arm.Window
import VerifiedGarbage.Proof.Ecdsa.Arm.Fixed
import VerifiedGarbage.Proof.Framework.Arm.Syms
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Weierstrass.HambSafeTwo

/-!
# `[k]G` by the signed comb with one accumulator, from a slot, on 32-bit ARM

`Cfg.hGenS` (`Impl/Ecdsa/Arm/HComb.lean`): the bits of `B = k + c₀` (`hPrep_ok`),
the comb of two rounds with one accumulator (`combS_ok`), whose `R` is
`[k]G` but for the scalars its last addition fails for and `0` (`SGood`),
then for each of those `R` set to its `[k]G` if the scalar is it
(`hfixOne_ok`, `hfix_ok`): `GeneratorPost` for `[k]G` (`hGenS_ok`).
-/

-- separate module: the generator of every NIST curve whose Arm comb is this one,
-- which each curve's `CombGenerator` proves its own from (P-384 first).

@[expose] public section

namespace VG.Proof.Ecdsa.Arm

open VG VG.Arm VG.Impl.Ecdsa.Arm VG.Proof.Mont VG.Proof.Mont.Arm
open VG.Impl.Mont.Arm (wb setConst)
open VG.Impl.Weierstrass.Arm (sel selPt bits TCombCfg)
open VG.Proof.Weierstrass VG.Proof.Weierstrass.Arm
open VG.Proof.X25519.Arm (Rest Upd Mupd wp_ldr wp_str wp_mov wp_dp op2_reg op2_imm)

section
variable {c : Cfg}

/-- What the result of one scalar writes: `DX`, `T`, and `R`. -/
abbrev hfixW (c : Cfg) : List (Nat × Nat) :=
  [(c.sl DX, 8 * c.n), (c.sl TX, 8 * c.n), (c.sl TY, 8 * c.n), (c.sl TZ, 8 * c.n),
    (c.sl RX, 8 * c.n), (c.sl RY, 8 * c.n), (c.sl RZ, 8 * c.n)]

/-- For `f = (k', x, y, z)`: `R = (x R : y R : z R) mod p` if the scalar `k`
at `src` is `k'`, else kept. -/
theorem hfixOne_ok (hc : CfgOk c) {s : State} {base : Addr} (hs : Scr s base size) {src k : Nat}
    (hsrc1 : PT < src) (hsrc2 : src < 45) (hk : sv c base s src = k) (f : Nat × Nat × Nat × Nat)
    (hf : f.1 < 2 ^ (64 * c.n)) :
    WP isa (.block (c.hfixOne src f)) s fun t =>
      sv c base t RX = (if k = f.1 then c.mont f.2.1 else sv c base s RX) ∧
      sv c base t RY = (if k = f.1 then c.mont f.2.2.1 else sv c base s RY) ∧
      sv c base t RZ = (if k = f.1 then c.mont f.2.2.2 else sv c base s RZ) ∧
      Rest [.r4, .r5, .r6, .r10] s t ∧ Unch base (hfixW c) s.mem t.mem := by
  have h7 := hc.n10
  have h0 := hc.n0
  have hn := hs.nowrap
  obtain hpl := hc.p_lt
  obtain hp0 : 0 < c.C.p := by have := hc.p_ge; omega_using [this]
  obtain eDX : c.sl DX = 64 + 8 * c.n * 17 := sl_eq c DX
  obtain eTX : c.sl TX = 64 + 8 * c.n * 20 := sl_eq c TX
  obtain eTY : c.sl TY = 64 + 8 * c.n * 21 := sl_eq c TY
  obtain eTZ : c.sl TZ = 64 + 8 * c.n * 22 := sl_eq c TZ
  obtain eRX : c.sl RX = 64 + 8 * c.n * 14 := sl_eq c RX
  obtain eRY : c.sl RY = 64 + 8 * c.n * 15 := sl_eq c RY
  obtain eRZ : c.sl RZ = 64 + 8 * c.n * 16 := sl_eq c RZ
  obtain eS : c.sl src = 64 + 8 * c.n * src := sl_eq c src
  obtain hPT : PT = 30 := rfl
  obtain hs1 : 8 * c.n * 31 ≤ 8 * c.n * src := Nat.mul_le_mul_left _ (by omega_using [hsrc1, hPT])
  obtain hs2 : 8 * c.n * src ≤ 8 * c.n * 44 := Nat.mul_le_mul_left _ (by omega_using [hsrc2])
  obtain hsz : size = 4096 := rfl
  obtain e2n : 32 * (2 * c.n) = 64 * c.n := by omega_using []
  obtain hm : ∀ x, c.mont x < 2 ^ (64 * c.n) := fun x => Nat.lt_trans (Nat.mod_lt _ hp0) hpl
  unfold Cfg.hfixOne
  simp only [List.append_assoc]
  -- `DX = 2^(64 n) - k' mod 2^(64 n)`.
  rw [WP.block_append_iff]
  refine WP.mono (setConst_ok hs (n := c.n) (o := c.sl DX) (x := (2 ^ (64 * c.n) - f.1) % 2 ^ (64 * c.n))
    (by omega_using [eDX, hsz, h7]) (Nat.mod_lt _ (Nat.two_pow_pos _))) fun s₁ ⟨v₁, k₁, o₁⟩ => ?_
  have hs₁ := hs.of_rest k₁ (by decide)
  -- `TX = k - k' mod 2^(64 n)`.
  rw [WP.block_append_iff]
  refine WP.mono (addWords_ok (d := c.sl TX) (a := c.sl src) (b := c.sl DX) (mb := 2 * c.n) (2 * c.n) hs₁
    (by omega_using [eTX, hsz, h7]) (by omega_using [eS, hs2, hsz, h7]) (by omega_using [eDX, hsz, h7])
    (.inl (by omega_using [eTX, eS, hs1])) (.inr (by omega_using [eTX, eDX])))
    fun s₂ ⟨v₂, c₂, k₂, o₂⟩ => ?_
  have hs₂ := hs₁.of_rest k₂ (by decide)
  obtain vS₁ : val32 s₁.mem base (c.sl src) (2 * c.n) = k := by
    rw [o₁.val32 (.inr (by omega_using [eDX, eS, hs1])) (by omega_using [eS, hs2, hsz, h7, hn]),
      ← wordsVal_eq_val32]
    exact hk
  obtain vD : val32 s₁.mem base (c.sl DX) (2 * c.n) = (2 ^ (64 * c.n) - f.1) % 2 ^ (64 * c.n) := by
    rw [← wordsVal_eq_val32]; exact v₁
  obtain hkl : k < 2 ^ (64 * c.n) := by rw [← vS₁, ← e2n]; exact val32_lt _ _ _ _
  obtain zeroIff : wordsVal s₂.mem base (c.sl TX) c.n = 0 ↔ k = f.1 := by
    rw [Nat.min_self, vD, vS₁, e2n] at v₂
    obtain hT := val32_lt s₂.mem base (c.sl TX) (2 * c.n)
    rw [e2n] at hT
    rw [wordsVal_eq_val32]
    generalize val32 s₂.mem base (c.sl TX) (2 * c.n) = T at v₂ hT ⊢
    generalize (s₂.gpr .r6).toNat = r at v₂ c₂
    generalize 2 ^ (64 * c.n) = Q at v₂ hT hkl hf
    by_cases h0f : f.1 = 0
    · rw [h0f, Nat.sub_zero, Nat.mod_self] at v₂
      rw [h0f]
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp c₂ with rfl | rfl <;> omega_using [v₂, hT, hkl]
    · rw [Nat.mod_eq_of_lt (by omega_using [h0f, hf])] at v₂
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp c₂ with rfl | rfl <;> omega_using [v₂, hT, hkl, hf, h0f]
  -- The mask `r10` of `TX = 0`.
  rw [WP.block_append_iff]
  refine WP.mono (nonzero_ok c hs₂ h0 (a := c.sl TX) (by omega_using [eTX, hsz, h7])) fun s₃ ⟨m₃, k₃, mem₃⟩ => ?_
  rw [WP.block_append_iff]
  refine wp_mov (op2_imm (by decide)) fun s₄ u₄ => wp_dp (op2_reg _ _) fun s₅ u₅ =>
    wp_dp (op2_imm (by decide)) fun s₆ u₆ => WP.block_nil ?_
  obtain m₆ : s₆.gpr .r10 = if decide (k = f.1) then BitVec.allOnes 32 else 0 := by
    rw [u₆.gpr, u₅.gpr, u₄.other .r5 (by decide), u₄.gpr, m₃]
    by_cases e : k = f.1
    · simp only [zeroIff.mpr e, ne_eq, not_true_eq_false, mask32, ↓reduceIte, e, decide_true,
        VG.Proof.X25519.Arm.dpVal]
      decide
    · simp only [show wordsVal s₂.mem base (c.sl TX) c.n ≠ 0 from fun h => e (zeroIff.mp h), ne_eq,
        not_false_eq_true, mask32, ↓reduceIte, e, decide_false, Bool.false_eq_true, VG.Proof.X25519.Arm.dpVal]
      decide
  obtain k₆ : Rest [.r4, .r5, .r6, .r10] s s₆ :=
    ((k₁.mono (by simp)).trans (k₂.mono (by simp))).trans ((k₃.mono (by simp)).trans
      ((u₄.rest (by simp)).trans ((u₅.rest (by simp)).trans (u₆.rest (by simp)))))
  have hs₆ := hs.of_rest k₆ (by decide)
  obtain mem₆ : s₆.mem = s₂.mem := by rw [u₆.mem, u₅.mem, u₄.mem, mem₃]
  -- The point `T`.
  rw [WP.block_append_iff]
  refine WP.mono (setConst_ok hs₆ (n := c.n) (o := c.sl TX) (x := c.mont f.2.1)
    (by omega_using [eTX, hsz, h7]) (hm _)) fun s₇ ⟨v₇, k₇, o₇⟩ => ?_
  have hs₇ := hs₆.of_rest k₇ (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (setConst_ok hs₇ (n := c.n) (o := c.sl TY) (x := c.mont f.2.2.1)
    (by omega_using [eTY, hsz, h7]) (hm _)) fun s₈ ⟨v₈, k₈, o₈⟩ => ?_
  have hs₈ := hs₇.of_rest k₈ (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (setConst_ok hs₈ (n := c.n) (o := c.sl TZ) (x := c.mont f.2.2.2)
    (by omega_using [eTZ, hsz, h7]) (hm _)) fun s₉ ⟨v₉, k₉, o₉⟩ => ?_
  have hs₉ := hs₈.of_rest k₉ (by decide)
  obtain m₉ : s₉.gpr .r10 = if decide (k = f.1) then BitVec.allOnes 32 else 0 := by
    rw [k₉.gpr .r10 (by decide), k₈.gpr .r10 (by decide), k₇.gpr .r10 (by decide), m₆]
  -- `R = R` or `T`, coordinate by coordinate.
  unfold selPt
  simp only [List.append_assoc]
  rw [WP.block_append_iff]
  refine WP.mono (sel_ok (decide (k = f.1)) (2 * c.n) hs₉ m₉ (o := c.sl RX) (a := c.sl RX) (b := c.sl TX)
    (by omega_using [eRX, hsz, h7]) (by omega_using [eRX, hsz, h7]) (by omega_using [eTX, hsz, h7])
    (.inl (Nat.le_refl _)) (.inl (by omega_using [eRX, eTX]))) fun t₁ ⟨w₁, l₁, q₁⟩ => ?_
  have ht₁ := hs₉.of_rest l₁ (by decide)
  obtain m₁ : t₁.gpr .r10 = if decide (k = f.1) then BitVec.allOnes 32 else 0 := by
    rw [l₁.gpr .r10 (by decide), m₉]
  rw [WP.block_append_iff]
  refine WP.mono (sel_ok (decide (k = f.1)) (2 * c.n) ht₁ m₁ (o := c.sl RY) (a := c.sl RY) (b := c.sl TY)
    (by omega_using [eRY, hsz, h7]) (by omega_using [eRY, hsz, h7]) (by omega_using [eTY, hsz, h7])
    (.inl (Nat.le_refl _)) (.inl (by omega_using [eRY, eTY]))) fun t₂ ⟨w₂, l₂, q₂⟩ => ?_
  have ht₂ := ht₁.of_rest l₂ (by decide)
  obtain m₂ : t₂.gpr .r10 = if decide (k = f.1) then BitVec.allOnes 32 else 0 := by
    rw [l₂.gpr .r10 (by decide), m₁]
  refine WP.mono (sel_ok (decide (k = f.1)) (2 * c.n) ht₂ m₂ (o := c.sl RZ) (a := c.sl RZ) (b := c.sl TZ)
    (by omega_using [eRZ, hsz, h7]) (by omega_using [eRZ, hsz, h7]) (by omega_using [eTZ, hsz, h7])
    (.inl (Nat.le_refl _)) (.inl (by omega_using [eRZ, eTZ]))) fun t ⟨w₃, l₃, q₃⟩ => ?_
  -- What each step kept.
  obtain U₉ : Unch base [(c.sl DX, 8 * c.n), (c.sl TX, 8 * c.n), (c.sl TY, 8 * c.n), (c.sl TZ, 8 * c.n)]
      s.mem s₉.mem := by
    have u₂ : Unch base [(c.sl DX, 8 * c.n), (c.sl TX, 4 * (2 * c.n))] s.mem s₂.mem := o₁.unch.trans o₂.unch
    have u₆ : Unch base [(c.sl DX, 8 * c.n), (c.sl TX, 4 * (2 * c.n))] s.mem s₆.mem := by rw [mem₆]; exact u₂
    refine (((u₆.trans o₇.unch).trans o₈.unch).trans o₉.unch).cover fun w hw => ?_
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl
    · exact ⟨_, List.mem_cons_self .., Nat.le_refl _, Nat.le_refl _⟩
    · exact ⟨(c.sl TX, 8 * c.n), by simp, Nat.le_refl _, by dsimp only; omega_using []⟩
    · exact ⟨(c.sl TX, 8 * c.n), by simp, Nat.le_refl _, Nat.le_refl _⟩
    · exact ⟨(c.sl TY, 8 * c.n), by simp, Nat.le_refl _, Nat.le_refl _⟩
    · exact ⟨(c.sl TZ, 8 * c.n), by simp, Nat.le_refl _, Nat.le_refl _⟩
  obtain hO9 : ∀ x, x + 8 * c.n ≤ c.sl DX → wordsVal s₉.mem base x c.n = wordsVal s.mem base x c.n := by
    intro x hx
    refine U₉.wordsVal (fun w hw => ?_) (by omega_using [hx, eDX, hsz, h7, hn])
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl <;> exact .inl (by omega_using [hx, eDX, eTX, eTY, eTZ])
  obtain tX : wordsVal s₉.mem base (c.sl TX) c.n = c.mont f.2.1 := by
    rw [o₉.wordsVal (.inl (by omega_using [eTX, eTZ])) (by omega_using [eTX, hsz, h7, hn]),
      o₈.wordsVal (.inl (by omega_using [eTX, eTY])) (by omega_using [eTX, hsz, h7, hn])]
    exact v₇
  obtain tY : wordsVal s₉.mem base (c.sl TY) c.n = c.mont f.2.2.1 := by
    rw [o₉.wordsVal (.inl (by omega_using [eTY, eTZ])) (by omega_using [eTY, hsz, h7, hn])]
    exact v₈
  obtain e2 : ∀ (m : Mem) x, val32 m base x (2 * c.n) = wordsVal m base x c.n := fun m x => by
    rw [wordsVal_eq_val32]
  refine ⟨?_, ?_, ?_, k₆.trans ((k₇.mono (by simp)).trans ((k₈.mono (by simp)).trans ((k₉.mono (by simp)).trans
    ((l₁.mono (by simp)).trans ((l₂.mono (by simp)).trans (l₃.mono (by simp))))))), ?_⟩
  · show wordsVal t.mem base (c.sl RX) c.n = _
    rw [q₃.wordsVal (.inl (by omega_using [eRX, eRZ])) (by omega_using [eRX, hsz, h7, hn]),
      q₂.wordsVal (.inl (by omega_using [eRX, eRY])) (by omega_using [eRX, hsz, h7, hn]), ← e2, w₁, e2, e2, tX,
      hO9 _ (by omega_using [eRX, eDX])]
    by_cases e : k = f.1 <;> simp [e]
  · show wordsVal t.mem base (c.sl RY) c.n = _
    rw [q₃.wordsVal (.inl (by omega_using [eRY, eRZ])) (by omega_using [eRY, hsz, h7, hn]), ← e2, w₂, e2, e2,
      q₁.wordsVal (.inr (by omega_using [eRX, eTY])) (by omega_using [eTY, hsz, h7, hn]),
      q₁.wordsVal (.inr (by omega_using [eRX, eRY])) (by omega_using [eRY, hsz, h7, hn]), tY,
      hO9 _ (by omega_using [eRY, eDX])]
    by_cases e : k = f.1 <;> simp [e]
  · show wordsVal t.mem base (c.sl RZ) c.n = _
    rw [← e2, w₃, e2, e2,
      q₂.wordsVal (.inr (by omega_using [eRY, eTZ])) (by omega_using [eTZ, hsz, h7, hn]),
      q₁.wordsVal (.inr (by omega_using [eRX, eTZ])) (by omega_using [eTZ, hsz, h7, hn]),
      q₂.wordsVal (.inr (by omega_using [eRY, eRZ])) (by omega_using [eRZ, hsz, h7, hn]),
      q₁.wordsVal (.inr (by omega_using [eRX, eRZ])) (by omega_using [eRZ, hsz, h7, hn]), v₉,
      hO9 _ (by omega_using [eRZ, eDX])]
    by_cases e : k = f.1 <;> simp [e]
  · refine ((U₉.trans q₁.unch).trans (q₂.unch.trans q₃.unch)).cover fun w hw => ?_
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨_, List.mem_cons_self .., Nat.le_refl _, Nat.le_refl _⟩
    · exact ⟨(c.sl TX, 8 * c.n), by simp, Nat.le_refl _, Nat.le_refl _⟩
    · exact ⟨(c.sl TY, 8 * c.n), by simp, Nat.le_refl _, Nat.le_refl _⟩
    · exact ⟨(c.sl TZ, 8 * c.n), by simp, Nat.le_refl _, Nat.le_refl _⟩
    · exact ⟨(c.sl RX, 8 * c.n), by simp, Nat.le_refl _, by dsimp only; omega_using []⟩
    · exact ⟨(c.sl RY, 8 * c.n), by simp, Nat.le_refl _, by dsimp only; omega_using []⟩
    · exact ⟨(c.sl RZ, 8 * c.n), by simp, Nat.le_refl _, by dsimp only; omega_using []⟩

section
open Spec.Weierstrass

/-- The fixes of `l` (`Cfg.hfixOne` of each, each `(k', x, y, z)` with
`(x : y : z)` standing for `[k']G`): for the scalar `k` at `src`, `R` stands
for `[k]G` if it did before where `Q`, or `k` is one of the list's. -/
theorem hfix_ok (hc : CfgOk c) {base : Addr} {src k : Nat} (hsrc1 : PT < src) (hsrc2 : src < 45) {Q : Prop} :
    ∀ (l : List (Nat × Nat × Nat × Nat)),
      (∀ f ∈ l, f.1 < 2 ^ (64 * c.n) ∧ Rep c.C (Fin.ofNat c.C.p f.2.1) (Fin.ofNat c.C.p f.2.2.1)
        (Fin.ofNat c.C.p f.2.2.2) (mul f.1 (G c.C))) →
      ∀ {s : State}, Scr s base size → sv c base s src = k →
      (∀ x ∈ [c.sl RX, c.sl RY, c.sl RZ], wordsVal s.mem base x c.n < c.C.p) →
      (Q → Rep c.C (tmv c.C c.n base s (c.sl RX)) (tmv c.C c.n base s (c.sl RY))
        (tmv c.C c.n base s (c.sl RZ)) (mul k (G c.C))) →
      WP isa (.block (l.flatMap (c.hfixOne src))) s fun t => Rest [.r4, .r5, .r6, .r10] s t ∧
        Unch base (hfixW c) s.mem t.mem ∧
        (∀ x ∈ [c.sl RX, c.sl RY, c.sl RZ], wordsVal t.mem base x c.n < c.C.p) ∧
        ((Q ∨ ∃ f ∈ l, f.1 = k) → Rep c.C (tmv c.C c.n base t (c.sl RX)) (tmv c.C c.n base t (c.sl RY))
          (tmv c.C c.n base t (c.sl RZ)) (mul k (G c.C)))
  | [], _, s, _, _, hlt, hR => WP.block_nil ⟨Rest.refl _ _, Unch.refl _ _ _, hlt, fun hq =>
      hR (hq.resolve_right fun ⟨_, hf, _⟩ => absurd hf List.not_mem_nil)⟩
  | f :: l, hl, s, hs, hk, hlt, hR => by
    have h7 := hc.n10
    have hn := hs.nowrap
    obtain ⟨hf1, hfG⟩ := hl f (List.mem_cons_self ..)
    obtain hm : ∀ x, c.mont x < c.C.p := fun x => Nat.mod_lt _ (by have := hc.p_ge; omega_using [this])
    rw [List.flatMap_cons, WP.block_append_iff]
    refine WP.mono (hfixOne_ok hc hs hsrc1 hsrc2 hk f hf1) fun s₁ ⟨ex, ey, ez, k₁, U₁⟩ => ?_
    have hs₁ := hs.of_rest k₁ (by decide)
    obtain hk₁ : sv c base s₁ src = k := by
      refine (sv_unch U₁ h7 hn hsrc2 fun w hw => ?_).trans hk
      obtain eS : c.sl src = 64 + 8 * c.n * src := sl_eq c src
      obtain hPT : PT = 30 := rfl
      obtain hs1 : 8 * c.n * 31 ≤ 8 * c.n * src := Nat.mul_le_mul_left _ (by omega_using [hsrc1, hPT])
      obtain eDX : c.sl DX = 64 + 8 * c.n * 17 := sl_eq c DX
      obtain eTX : c.sl TX = 64 + 8 * c.n * 20 := sl_eq c TX
      obtain eTY : c.sl TY = 64 + 8 * c.n * 21 := sl_eq c TY
      obtain eTZ : c.sl TZ = 64 + 8 * c.n * 22 := sl_eq c TZ
      obtain eRX : c.sl RX = 64 + 8 * c.n * 14 := sl_eq c RX
      obtain eRY : c.sl RY = 64 + 8 * c.n * 15 := sl_eq c RY
      obtain eRZ : c.sl RZ = 64 + 8 * c.n * 16 := sl_eq c RZ
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact .inr (by dsimp only; omega_using [hs1, eS, eDX, eTX, eTY, eTZ, eRX, eRY, eRZ])
    obtain hlt₁ : ∀ x ∈ [c.sl RX, c.sl RY, c.sl RZ], wordsVal s₁.mem base x c.n < c.C.p := by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · show sv c base s₁ RX < _
        rw [ex]; split
        · exact hm _
        · exact hlt _ (List.mem_cons_self ..)
      · show sv c base s₁ RY < _
        rw [ey]; split
        · exact hm _
        · exact hlt _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      · show sv c base s₁ RZ < _
        rw [ez]; split
        · exact hm _
        · exact hlt _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton_self _)))
    obtain hR₁ : (Q ∨ f.1 = k) → Rep c.C (tmv c.C c.n base s₁ (c.sl RX))
        (tmv c.C c.n base s₁ (c.sl RY)) (tmv c.C c.n base s₁ (c.sl RZ)) (mul k (G c.C)) := by
      intro hq
      by_cases hkf : k = f.1
      · simp only [tmv]
        rw [show wordsVal s₁.mem base (c.sl RX) c.n = _ from ex, show wordsVal s₁.mem base (c.sl RY) c.n = _ from ey,
          show wordsVal s₁.mem base (c.sl RZ) c.n = _ from ez, ite_eq_left hkf, ite_eq_left hkf, ite_eq_left hkf,
          toM_cmont hc, toM_cmont hc, toM_cmont hc, hkf]
        exact hfG
      · simp only [tmv]
        rw [show wordsVal s₁.mem base (c.sl RX) c.n = _ from ex, show wordsVal s₁.mem base (c.sl RY) c.n = _ from ey,
          show wordsVal s₁.mem base (c.sl RZ) c.n = _ from ez, ite_eq_right hkf, ite_eq_right hkf, ite_eq_right hkf]
        exact hR (hq.resolve_right fun e => hkf e.symm)
    refine WP.mono (hfix_ok hc hsrc1 hsrc2 l (fun f hf => hl f (List.mem_cons_of_mem _ hf)) hs₁ hk₁ hlt₁ hR₁)
      fun t ⟨k', U', L', R'⟩ => ⟨k₁.trans k', ?_, L', fun hq => R' ?_⟩
    · exact Unch.cover (U₁.trans U') fun w hw =>
        ⟨w, (List.mem_append.mp hw).elim id id, Nat.le_refl _, Nat.le_refl _⟩
    · rcases hq with hq | ⟨f', hf', e⟩
      · exact .inl (.inl hq)
      · rcases List.mem_cons.mp hf' with rfl | hf'
        · exact .inl (.inr e)
        · exact .inr ⟨f', hf', e⟩

end

section
open Spec.Weierstrass VG.Proof.Weierstrass.Arm.TComb VG.Proof.Weierstrass.Arm.TCombH VG.Proof.Weierstrass.Arm.TCombS

private theorem dvd_of_dvd_two' {n : Nat} (hodd : n % 2 = 1) {x : Int} (h : (n : Int) ∣ 2 * x) : (n : Int) ∣ x := by
  have e : x = ((n + 1) / 2 : Nat) * (2 * x) - (n : Int) * x := by
    have : (((n + 1) / 2 : Nat) : Int) * 2 = (n : Int) + 1 := by omega_using [hodd]
    rw [← Int.mul_assoc, this, Int.add_mul, Int.one_mul]; omega_using []
  rw [e]
  exact Int.dvd_sub (Int.dvd_mul_of_dvd_right h) (Int.dvd_mul_right _ _)

private theorem hHi_zero_eq' {B t s nc n k : Nat} (hk : k < n) (hN : n ≤ 2 ^ (nc * t * s)) (hodd : n % 2 = 1)
    (hN1 : 1 ≤ nc * t * s) (hB : B = k + (2 ^ (nc * t * s) - 1 - n) / 2) :
    hHi B t s nc 0 = 2 * (k : Int) - n := by
  rw [hHi_zero, show (2 : Int) ^ (nc * t * s) = ((2 ^ (nc * t * s) : Nat) : Int) from
    (Int.natCast_pow 2 _).symm]
  have hev : 2 ^ (nc * t * s) = 2 ^ (nc * t * s - 1) * 2 := by
    rw [← Nat.pow_succ]; congr 1; omega_using [hN1]
  generalize 2 ^ (nc * t * s - 1) = X at hev
  generalize 2 ^ (nc * t * s) = M at hN hB hev ⊢
  have hM : B < M := by omega_using [hk, hN, hodd, hB]
  rw [Nat.mod_eq_of_lt hM, hB]
  have e0 : 2 * (k + (M - 1 - n) / 2) + 1 + n = 2 * k + M := by omega_using [hk, hN, hodd, hev]
  omega_using [e0]

/-- `[k]G` by `Cfg.hGenS`, for `k < 2 n`: the bits of `B = k mod n + c₀` at
`DX`, the comb of two rounds with one accumulator (`combS_ok`), which leaves
`[2 B + 1 - 2^N]P = [k]G` in `R` but for the scalars `fix` lists, then
those (`hfix_ok`). -/
theorem hGenS_ok (hc : CfgOk c) (hn2 : 2 ≤ c.n) {K : TCombCfg} {P : Point c.C}
    {tbl : List (List (Nat × Nat))} (h : HConfig K c.C P tbl 2 (c.sl DX)) (hC : Law c.C)
    (hS : HSafe2 c.C K.J K.w) (hL : K.L = c.ladderCfg) (hz : K.zero = c.sl ZERO)
    (hcover : ∀ w ∈ hPrepWf c ++ writes K, ∃ v ∈ genW c, v.1 ≤ w.1 ∧ w.1 + w.2 ≤ v.1 + v.2)
    (hcoverF : ∀ w ∈ hfixW c, ∃ v ∈ genW c, v.1 ≤ w.1 ∧ w.1 + w.2 ≤ v.1 + v.2)
    (hNn : K.w * 2 * K.J ≤ 64 * (c.n + 1)) (hN1 : 1 ≤ K.w * 2 * K.J) (hlenN : 8 * c.C.len ≤ K.w * 2 * K.J)
    {fix : List (Nat × Nat × Nat × Nat)}
    (hfix : ∀ f ∈ fix, f.1 < 2 ^ (64 * c.n) ∧ Rep c.C (Fin.ofNat c.C.p f.2.1) (Fin.ofNat c.C.p f.2.2.1)
        (Fin.ofNat c.C.p f.2.2.2) (mul f.1 (G c.C)))
    (hlen2 : 2 ^ (8 * c.C.len) ≤ 2 * c.C.n)
    (hsafe : ∀ k < 2 ^ (8 * c.C.len), (∀ f ∈ fix, f.1 ≠ k) → k % c.C.n ≠ 0 ∧
      ¬ (c.C.n : Int) ∣ (((k % c.C.n : Nat) : Int) - hDig (k % c.C.n + c.hC0 (K.w * 2 * K.J)) K.w 2 0 0))
    {s : State} {base T : Addr} (hs : Scr s base size) (hf : Far s base 8192) {g : Reg → BitVec 32}
    (F : Fixed c base g s.mem) (ht : TableMem s T (tableWords K c.C tbl))
    (sym : State.addr (s.syms K.tsym) = T)
    (hd : Region.Disjoint ⟨T, 8 * (tableWords K c.C tbl).length⟩ ⟨base, 4096⟩)
    {src k : Nat} (hsrc1 : PT < src) (hsrc2 : src < 45)
    (hsrcA : ∀ w ∈ genW c, c.sl src + 8 * c.n ≤ w.1 ∨ w.1 + w.2 ≤ c.sl src)
    (hk : sv c base s src = k) (hkl : k < 2 ^ (8 * c.C.len)) :
    WP isa (c.hGenS K src fix) s (GeneratorPostW c base k (genW c) s) := by
  have h7 := hc.n10
  have hnw := hs.nowrap
  have hk2 : k < 2 * c.C.n := Nat.lt_of_lt_of_le hkl hlen2
  have hpw : 2 ^ (K.w * 2 * K.J) ≤ 2 ^ (64 * (c.n + 1)) := Nat.pow_le_pow_right (by decide) hNn
  have hNC : c.C.n ≤ 2 ^ (K.w * 2 * K.J) :=
    Nat.le_of_lt (Nat.lt_of_lt_of_le hc.n_enc (Nat.pow_le_pow_right (by decide) hlenN))
  have hn0 : 0 < c.C.n := hS.n0
  have hkn : k % c.C.n < c.C.n := Nat.mod_lt _ hn0
  have hB : (if true = true then k % c.C.n else k) + c.hC0 (K.w * 2 * K.J) < 2 ^ (K.w * 2 * K.J) := by
    have hpow : 2 ^ (K.w * 2 * K.J) = 2 * 2 ^ (K.w * 2 * K.J - 1) := by
      rw [← Nat.pow_succ']; congr 1; omega_using [hN1]
    simp only [↓reduceIte]
    unfold Cfg.hC0
    omega_using [hkn, hNC, hpow]
  obtain eDX : c.sl DX = 64 + 8 * c.n * 17 := sl_eq c DX
  obtain eTX : c.sl TX = 64 + 8 * c.n * 20 := sl_eq c TX
  obtain eACC : c.sl ACC = 64 + 8 * c.n * 29 := sl_eq c ACC
  obtain e12 : c.sl 12 = 64 + 8 * c.n * 12 := sl_eq c 12
  obtain hsz : size = 4096 := rfl
  unfold Cfg.hGenS
  refine WP.seq (WP.mono_syms (hPrep_ok hc hn2 hs hf hsrc1 hsrc2 hk (fun _ => hk2)
    (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) (Nat.lt_of_lt_of_le hB hpw)) (Nat.lt_of_lt_of_le hB hpw))
    fun u ⟨bu, ku, ou⟩ syu => ?_)
  have hsu := hs.of_rest ku (by decide)
  have hfu := hf.of_rest ku
  obtain hWF : FixedOk c (hPrepW c) := fun w hw => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl <;> exact .inr (by dsimp only; omega_using [eDX, eTX, eACC, e12])
  have Fu := F.unch h7 hnw hWF ou
  obtain frame : Frame [⟨base, 4096⟩] s.mem u.mem := outside_frame
    (ou.outside (o := 0) (n := 4096) fun w hw => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl <;> exact ⟨Nat.zero_le _, by dsimp only; omega_using [eDX, eTX, eACC, h7]⟩)
    (Nat.le_refl _)
  have htu := ht.of_frame (by rw [ku.rd, ku.wr]) frame (by simpa only [List.mem_singleton, forall_eq] using hd)
  simp only [↓reduceIte] at bu hB
  refine WP.seq (WP.mono (combS_ok K h hC hS (B := k % c.C.n + c.hC0 (K.w * 2 * K.J)) hsu hfu htu
    (by rw [syu]; exact sym) hd (by rw [hz, hL]; exact Fu.zero)
    (fun q hq => bu q (Nat.lt_of_lt_of_le hq hNn)) (by rw [hL]; exact Fu.ap) (by rw [hL]; exact Fu.b3p)
    (bm := c.mont c.C.b) (by rw [hL]; rfl))
    fun t ⟨rk, ut, lt, rep⟩ => ?_)
  have UW := ((unch_hPrepWf hn2 ou).trans ut).cover hcover
  have hst := hsu.of_rest rk (by decide)
  obtain hkt : sv c base t src = k := (sv_unch UW h7 hnw hsrc2 hsrcA).trans hk
  rw [hL] at lt rep
  -- `R = [k]G` where the comb's last addition is safe.
  obtain hR : SGood c.C (k % c.C.n + c.hC0 (K.w * 2 * K.J)) K.w K.J →
      Rep c.C (tmv c.C c.n base t (c.sl RX)) (tmv c.C c.n base t (c.sl RY)) (tmv c.C c.n base t (c.sl RZ))
        (mul k (G c.C)) := fun hg => by
    have R' := rep hg
    rw [hHi_zero, Nat.mul_assoc K.J, Nat.mul_comm K.J] at R'
    unfold Cfg.hC0 at R'
    rw [hamb_final_mod hC h.hamb.onP h.hamb.dbl h.hamb.ord (by unfold Cfg.hC0 at hB; exact hB) hNC hN1
      hc.n_odd (Nat.mod_mod _ _)] at R'
    exact R'
  refine WP.mono (hfix_ok hc hsrc1 hsrc2 fix hfix hst hkt lt hR) fun t' ⟨kf, uf, lf, rf⟩ => ?_
  have UW' := (UW.trans uf).cover fun w hw => by
    rcases List.mem_append.mp hw with hw | hw
    · exact ⟨w, hw, Nat.le_refl _, Nat.le_refl _⟩
    · exact hcoverF w hw
  have Ft := F.unch h7 hnw ((fixedOk_slWkP h7 (by decide)).append (fixedOk_slW (by decide))) UW'
  refine ⟨((ku.mono (by simp [powClob, VG.Proof.Mont.Arm.clob])).trans rk).trans
    (kf.mono (by simp [powClob, VG.Proof.Mont.Arm.clob])), UW', modP_of hc Ft.mp, lf, rf ?_⟩
  by_cases hx : ∃ f ∈ fix, f.1 = k
  · exact .inr hx
  · refine .inl ?_
    obtain ⟨h0, hd'⟩ := hsafe k hkl fun f hf e => hx ⟨f, hf, e⟩
    have e2 : K.J * K.w * 2 = K.w * 2 * K.J := by rw [Nat.mul_assoc, Nat.mul_comm]
    have hHe : hHi (k % c.C.n + c.hC0 (K.w * 2 * K.J)) K.w 2 K.J 0 = 2 * ((k % c.C.n : Nat) : Int) - c.C.n :=
      hHi_zero_eq' hkn (by rw [e2]; exact hNC) hc.n_odd (by rw [e2]; exact hN1) (by rw [e2]; rfl)
    rw [SGood, hHe]
    refine ⟨fun hdv => hd' (dvd_of_dvd_two' hc.n_odd ?_), fun hdv => h0 ?_⟩
    · have : 2 * (((k % c.C.n : Nat) : Int) - hDig (k % c.C.n + c.hC0 (K.w * 2 * K.J)) K.w 2 0 0) =
          (2 * ((k % c.C.n : Nat) : Int) - c.C.n - 2 * hDig (k % c.C.n + c.hC0 (K.w * 2 * K.J)) K.w 2 0 0) + c.C.n := by
        omega_using []
      rw [this]
      exact Int.dvd_add hdv (Int.dvd_refl _)
    · have h2 : (c.C.n : Int) ∣ 2 * ((k % c.C.n : Nat) : Int) := by
        have := Int.dvd_add hdv (Int.dvd_refl (c.C.n : Int))
        rwa [Int.sub_add_cancel] at this
      obtain ⟨m, hm⟩ := dvd_of_dvd_two' hc.n_odd h2
      have : (k % c.C.n : Nat) = 0 := by
        rcases Int.lt_or_le m 1 with h1 | h1
        · have ha : m ≤ 0 := by omega_using [h1]
          have hb : 0 ≤ m := by
            by_contra hm0; have := Int.mul_lt_mul_of_pos_left (show m < 0 by omega_using [hm0]) (show (0:Int) < c.C.n by omega_using [hn0])
            omega_using [this, hm]
          have : m = 0 := by omega_using [ha, hb]
          subst this; omega_using [hm]
        · have := Int.mul_le_mul_of_nonneg_left h1 (show (0:Int) ≤ c.C.n by omega_using [])
          omega_using [this, hm, hkn]
      exact this

end

section
open VG.Proof.Weierstrass

private theorem hDig62_bound' (B : Nat) : -1365 ≤ hDig B 6 2 0 0 ∧ hDig B 6 2 0 0 ≤ 1365 := by
  have e0 := hEps_pm B ((0 * 6 + 0) * 2 + 0)
  have e1 := hEps_pm B ((0 * 6 + 1) * 2 + 0)
  have e2 := hEps_pm B ((0 * 6 + 2) * 2 + 0)
  have e3 := hEps_pm B ((0 * 6 + 3) * 2 + 0)
  have e4 := hEps_pm B ((0 * 6 + 4) * 2 + 0)
  have e5 := hEps_pm B ((0 * 6 + 5) * 2 + 0)
  simp only [hDig, isum]
  omega

/-- The comb of six teeth and two rounds gives `[k]G`, for `k < 2^L ≤ 2 n`,
but for `k mod n` one of `0`, `k₁` and `n - k₁`, where its first digit `d`
is `k` only for `k₁` (`lo`), and `k - n` only for `n - k₁` (`hi`): `n ∤ k mod n - d`. -/
theorem safe62 {n c0 k1 L : Nat} (hn : 1366 ≤ n) (hL : 2 ^ L ≤ 2 * n) (hk1 : 1 ≤ k1) (hk1' : k1 < 1366)
    (h2 : 2 ^ L ≤ 2 * n - k1)
    (lo : ∀ k < 1366, k ≠ k1 → hDig (k + c0) 6 2 0 0 ≠ (k : Int))
    (hi : ∀ j < 1366, j ≠ k1 - 1 → hDig (n - 1 - j + c0) 6 2 0 0 ≠ ((n - 1 - j : Nat) : Int) - n) :
    ∀ k < 2 ^ L, k ≠ 0 → k ≠ k1 → k ≠ n - k1 → k ≠ n → k ≠ n + k1 →
      k % n ≠ 0 ∧ ¬ (n : Int) ∣ (((k % n : Nat) : Int) - hDig (k % n + c0) 6 2 0 0) := by
  intro k hk a0 a1 a2 a3 a4
  have hk2 : k < 2 * n := Nat.lt_of_lt_of_le hk hL
  have hm : k % n = k ∨ (n ≤ k ∧ k % n = k - n) := by
    by_cases h : k < n
    · exact .inl (Nat.mod_eq_of_lt h)
    · exact .inr ⟨Nat.le_of_not_lt h,
        by rw [Nat.mod_eq_sub_mod (Nat.le_of_not_lt h), Nat.mod_eq_of_lt (show k - n < n by omega)]⟩
  have hkn : k % n < n := Nat.mod_lt _ (by omega)
  generalize k % n = r at hm hkn ⊢
  refine ⟨fun h => by rcases hm with e | e <;> omega, ?_⟩
  intro ⟨m, hmm⟩
  obtain ⟨b1, b2⟩ := hDig62_bound' (r + c0)
  generalize hdd : hDig (r + c0) 6 2 0 0 = d at b1 b2 hmm
  have hm01 : m = 0 ∨ m = 1 := by
    rcases Int.lt_or_le m 1 with h | h
    · have : 0 ≤ m := by
        by_contra hneg
        have := Int.mul_le_mul_of_nonneg_left (show m ≤ -1 by omega) (show (0 : Int) ≤ n by omega)
        omega
      omega
    · rcases Int.lt_or_le m 2 with h' | h'
      · omega
      · have := Int.mul_le_mul_of_nonneg_left h' (show (0 : Int) ≤ n by omega)
        omega
  rcases hm01 with rfl | rfl
  · have e : (r : Int) = d := by omega
    refine lo r (by omega) (fun e' => ?_) (by rw [hdd]; exact e.symm)
    rcases hm with e1 | e1 <;> omega
  · have e : (r : Int) = n + d := by omega
    refine hi (n - 1 - r) (by omega) (fun e' => ?_) ?_
    · rcases hm with e1 | e1 <;> omega
    · rw [show n - 1 - (n - 1 - r) = r by omega, hdd]; omega

end

section
open Spec.Weierstrass VG.Proof.Weierstrass.Arm.TCombS

/-- `HSafe2` of a curve of prime order whose `G` is `2 P`. -/
theorem hsafe2_of_prime {C : Curve} (hC : Law C) {P : Point C} (hP : onCurve C P = true)
    (h2 : Spec.Weierstrass.add P P = G C) (hn : mul C.n P = .infinity) (ha : AM3 C) (hp : IsPrime C.n)
    (hodd : C.n % 2 = 1) {J w : Nat} (hb : 2 ^ (J * w * 2) < 2 * C.n) : HSafe2 C J w :=
  have h := HSafe.of_prime (J := 1) (w := 0) (st := 0) hC hP h2 hn ha hp hodd
    (show 2 ^ 0 ≤ C.n from Nat.lt_of_lt_of_le (by decide) hp.1)
  ⟨h.am3, h.nG, h.n0, h.cop, h.odd, hb⟩

end

section
open Spec.Weierstrass

/-- `[a]G = [b]G` for `a ≡ b (mod n)`, by `hamb_final_mod` twice. -/
theorem mul_eq_of_mod {C : Curve} (hC : Law C) {P : Point C} (hP : onCurve C P = true)
    (h2 : Spec.Weierstrass.add P P = G C) (hn : mul C.n P = .infinity) (hodd : C.n % 2 = 1) {N a b : Nat}
    (hN : C.n ≤ 2 ^ N) (hN1 : 1 ≤ N) (hb : b + (2 ^ N - 1 - C.n) / 2 < 2 ^ N) (hab : b % C.n = a % C.n) :
    mul a (G C) = mul b (G C) :=
  (hamb_final_mod hC hP h2 hn hb hN hN1 hodd hab).symm.trans (hamb_final_mod hC hP h2 hn hb hN hN1 hodd rfl)

/-- The fixes of the comb of two rounds, for `k < 2^L ≤ 2 n`: `0` and `n`
(`O`), `k₁` and `n + k₁` (`[k₁]G`), `n - k₁` (`-[k₁]G`). -/
theorem fix5_ok {C : Curve} (hC : Law C) {P : Point C} (hP : onCurve C P = true)
    (h2 : Spec.Weierstrass.add P P = G C) (hn : mul C.n P = .infinity) (hodd : C.n % 2 = 1) {N k1 x y : Nat}
    (hN : C.n ≤ 2 ^ N) (hN1 : 1 ≤ N) (hk1 : k1 + (2 ^ N - 1 - C.n) / 2 < 2 ^ N) (h0 : 0 + (2 ^ N - 1 - C.n) / 2 < 2 ^ N)
    (hG : mul k1 (G C) = ptN C (x, y)) (hneg : mul (C.n - k1) (G C) = ptN C (x, C.p - y)) :
    ∀ f ∈ [(0, 0, 1, 0), (k1, x, y, 1), (C.n - k1, x, C.p - y, 1), (C.n, 0, 1, 0), (C.n + k1, x, y, 1)],
      Rep C (Fin.ofNat C.p f.2.1) (Fin.ofNat C.p f.2.2.1) (Fin.ofNat C.p f.2.2.2) (mul f.1 (G C)) := by
  have m0 : mul 0 (G C) = .infinity := by rw [Spec.Weierstrass.mul]; simp
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · rw [m0]; exact rep_infinity' hC
  · rw [hG]; exact rep_affine' hC _ _
  · rw [hneg]; exact rep_affine' hC _ _
  · rw [mul_eq_of_mod hC hP h2 hn hodd hN hN1 h0 (by rw [Nat.zero_mod, Nat.mod_self]), m0]
    exact rep_infinity' hC
  · rw [mul_eq_of_mod hC hP h2 hn hodd hN hN1 hk1 (by rw [Nat.add_mod_left]), hG]
    exact rep_affine' hC _ _

end

end

end VG.Proof.Ecdsa.Arm
