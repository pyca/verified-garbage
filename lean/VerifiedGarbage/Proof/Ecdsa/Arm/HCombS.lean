module

public import VerifiedGarbage.Proof.Ecdsa.Arm.HComb
public import VerifiedGarbage.Proof.Weierstrass.Arm.TCombS
import VerifiedGarbage.Proof.X25519.Arm.Instr
import VerifiedGarbage.Proof.Weierstrass.Arm.Const
import VerifiedGarbage.Proof.Weierstrass.Arm.Copy
import VerifiedGarbage.Proof.Weierstrass.HambFinal
import VerifiedGarbage.Proof.Ecdsa.Arm.Flags
import VerifiedGarbage.Proof.Framework.Arm.Syms
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.Omega

/-!
# `[k]G` by the signed comb with one accumulator, from a slot, on 32-bit ARM

`Cfg.hGenS` (`Impl/Ecdsa/Arm/HComb.lean`): the bits of `B = k + c₀` (`hPrep_ok`),
the comb of two rounds with one accumulator (`combS_ok`), whose `R` is
`[k]G` but for the scalars its last addition fails for and `0` (`SGood`),
then for each of those `R` set to its `[k]G` if the scalar is it
(`hfixOne_ok`, `hfix_ok`): `GeneratorPost` for `[k]G` (`hGenS_ok`).
-/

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

end

end VG.Proof.Ecdsa.Arm
