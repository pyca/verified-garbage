module

public import VerifiedGarbage.Impl.Ecdsa.AArch64.CombFix
public import VerifiedGarbage.Proof.Ecdsa.AArch64.Layout
public import VerifiedGarbage.Proof.Ecdsa.AArch64.Fixed
public import VerifiedGarbage.Proof.Weierstrass.AArch64.Ladder
public import VerifiedGarbage.Proof.Weierstrass.Unch
import VerifiedGarbage.Proof.Ecdsa.AArch64.Stages
import VerifiedGarbage.Proof.Weierstrass.AArch64.Copy
import VerifiedGarbage.Proof.Weierstrass.AArch64.SetConst
import VerifiedGarbage.Proof.Weierstrass.AArch64.Zero
import VerifiedGarbage.Proof.Weierstrass.Words
import VerifiedGarbage.Proof.Mont.WordsCanonical
import VerifiedGarbage.Proof.Mont.AArch64.Ops
import VerifiedGarbage.Proof.Mont.AArch64.Csub
import VerifiedGarbage.Proof.Mont.AArch64.Blocks
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
import VerifiedGarbage.Proof.Framework.AArch64.Exec
import VerifiedGarbage.Proof.Framework.Omega

/-!
# ECDSA on AArch64: the results a comb's last addition cannot give, set by masks

`Cfg.eqMask src v d` sets `d` to all ones where the scalar at `src` is `v` and to zero otherwise
(`eqMask_ok`); `Cfg.fix src e x y` sets `R = (x : y : 1)` where it is `e` and `(x : -y : 1)` where
it is `n - e`, in Montgomery's form, for `[e]G = (x, y)`, and keeps `R` otherwise (`fix_ok`).
-/

-- separate module: it is any curve's, and P-224's comb, which imports it, changes far more often.

@[expose] public section

namespace VG.Proof.Ecdsa.AArch64

open VG VG.AArch64 VG.Impl.Mont.AArch64 VG.Impl.Mont VG.Impl.Weierstrass.AArch64 VG.Impl.Weierstrass
open VG.Impl.Ecdsa.AArch64
open VG.Proof.Mont.AArch64 VG.Proof.Mont VG.Proof.Weierstrass.AArch64 VG.Proof.Weierstrass Spec.Weierstrass
open VG.Proof.Ed25519.AArch64 (Keeps Keeps.trans Keeps.mono read_x)

variable {c : Cfg}

/-! ## The words' comparison -/

/-- `x5 |= [a + 8 j] ^ v_j` for `j < k`: zero exactly where it was and each word is `v`'s. -/
theorem eqWords_ok {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) {a v : Nat} (ha8 : a % 8 = 0) :
    ∀ k, a + 8 * k ≤ size →
    WP isa (.block ((List.range k).flatMap fun j =>
        ([ld .x2 (a + 8 * j)] : List Instr) ++ const64 .x4 (wordOf v j) ++
          ([.logic .eor .x .x2 .x2 .x4, .logic .orr .x .x5 .x5 .x2] : List Instr))) s fun s' =>
      (s'.gpr .x5 = 0 ↔ s.gpr .x5 = 0 ∧ ∀ j < k, word s.mem base (a + 8 * j) = wordOf v j) ∧
      Keeps [.x2, .x4, .x5] s s'
  | 0, _ => WP.block_nil ⟨⟨fun h => ⟨h, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩, fun h => h.1⟩,
      fun _ _ => rfl, rfl, rfl, rfl, rfl⟩
  | k + 1, hk => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, WP.block_append_iff]
    refine WP.mono (eqWords_ok hs ha8 k (by omega_using [hk])) fun s₁ ⟨e₁, k₁⟩ => ?_
    have hs₁ := hs.of_keeps k₁ (by decide)
    rw [List.append_assoc, WP.block_append_iff]
    refine WP.mono (ld_ok hs₁ (d := a + 8 * k) (by omega_using [hk]) (by omega_using [ha8]) .x2)
      fun s₂ ⟨l₂, k₂, _⟩ => ?_
    rw [WP.block_append_iff]
    refine WP.mono (const64_ok s₂ .x4 (wordOf v k)) fun s₃ ⟨l₃, k₃⟩ => ?_
    apply WP.of_runBlock
    simp only [runBlock_cons, runStep_some, runBlock_nil, exec, read_x, RegUpd.gpr_write_self,
      BitVec.setWidth_eq, Option.some.injEq, exists_eq_left',
      RegUpd.gpr_write_of_ne _ _ _ (show Reg.x5 ≠ .x2 by decide)]
    rw [k₃.gpr .x2 (by decide), k₃.gpr .x5 (by decide), k₂.gpr .x5 (by decide), l₂, l₃, k₁.mem]
    refine ⟨?_, fun r hr => ?_, ?_, ?_, ?_, ?_⟩
    · have hor : ∀ x y : BitVec 64, x ||| y = 0 ↔ x = 0 ∧ y = 0 := fun _ _ => BitVec.or_eq_zero_iff
      have hxor : ∀ x y : BitVec 64, x ^^^ y = 0 ↔ x = y := fun x y =>
        ⟨fun h => by
          have := congrArg (· ^^^ y) h
          simp only [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero] at this
          exact this.trans (by simp), fun h => by rw [h]; exact BitVec.xor_self⟩
      rw [hor, hxor, e₁]
      constructor
      · rintro ⟨⟨h₀, h⟩, hw⟩
        refine ⟨h₀, fun j hj => ?_⟩
        rcases Nat.lt_or_ge j k with hj' | hj'
        · exact h j hj'
        · obtain rfl : j = k := by omega_using [hj, hj']
          exact hw
      · rintro ⟨h₀, h⟩
        exact ⟨⟨h₀, fun j hj => h j (by omega_using [hj])⟩, h k (by omega_using [])⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      rw [RegUpd.gpr_write_of_ne _ _ _ hr.2.2, RegUpd.gpr_write_of_ne _ _ _ hr.1, k₃.gpr r (by simpa using hr.2.1),
        k₂.gpr r (by simpa using hr.1), k₁.gpr r (by simpa using hr)]
    · rw [RegUpd.mem_write, RegUpd.mem_write, k₃.mem, k₂.mem, k₁.mem]
    · rw [RegUpd.rd_write, RegUpd.rd_write, k₃.rd, k₂.rd, k₁.rd]
    · rw [RegUpd.wr_write, RegUpd.wr_write, k₃.wr, k₂.wr, k₁.wr]
    · rw [RegUpd.sp_write, RegUpd.sp_write, k₃.sp, k₂.sp, k₁.sp]

/-- The words of `v < 2^(64 n)` are those at `a` exactly where `a`'s number is `v`. -/
theorem words_eq_iff (m : Mem) (base : Addr) {a n v : Nat} (hv : v < 2 ^ (64 * n)) :
    (∀ j < n, word m base (a + 8 * j) = wordOf v j) ↔ wordsVal m base a n = v := by
  constructor
  · exact wordsVal_of_shifts m base a n v hv
  · intro h j hj
    apply BitVec.eq_of_toNat_eq
    rw [← wordsVal_word (m := m) (base := base) (o := a) hj, h, wordOf, BitVec.toNat_ofNat,
      Nat.shiftRight_eq_div_pow]

private theorem sbcMask3_okF (s : State) (hz : s.gpr .x7 = 0) :
    WP isa (.block [.sbc .x .x3 .x7 .x7]) s fun t =>
      t.gpr .x3 = mask ((!s.c) = true) ∧ Keeps [.x3] s t := by
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, read_x, RegUpd.gpr_write_self,
    BitVec.setWidth_eq, hz, Option.some.injEq, exists_eq_left']
  refine ⟨by cases s.c <;> decide, fun r hr => ?_, rfl, rfl, rfl, rfl⟩
  exact RegUpd.gpr_write_of_ne _ _ _ (by simpa using hr)

private theorem notMaskTo_ok (s : State) (d : Reg) (h7 : s.gpr .x7 = 0) :
    WP isa (.block [.subImm .x .x4 .x7 1, .logic .eor .x d .x3 .x4]) s fun t =>
      t.gpr d = ~~~s.gpr .x3 ∧ Keeps [.x4, d] s t := by
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, read_x, RegUpd.gpr_write,
    BitVec.setWidth_eq, h7, show 1 < 4096 by decide, ite_true, ite_false, reduceCtorEq, Option.some.injEq,
    exists_eq_left']
  refine ⟨?_, fun r hr => ?_, rfl, rfl, rfl, rfl⟩
  · change s.gpr .x3 ^^^ BitVec.allOnes 64 = ~~~s.gpr .x3
    exact BitVec.xor_allOnes
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [RegUpd.gpr_write, hr.1, hr.2, ite_false]

/-- `d = mask (x5 = 0)`, through `x3`, `x4`, `x7` and `x16`. -/
theorem eqTail_ok (s : State) (d : Reg) :
    WP isa (.block [zero7, .subs .x .x16 .x7 .x5, .sbc .x .x3 .x7 .x7, .subImm .x .x4 .x7 1,
      .logic .eor .x d .x3 .x4]) s fun t =>
      t.gpr d = (if s.gpr .x5 = 0 then BitVec.allOnes 64 else 0) ∧ Keeps [.x3, .x4, .x7, .x16, d] s t := by
  rw [← List.singleton_append, WP.block_append_iff]
  refine WP.mono (zero7_ok s) fun a ⟨a7, ka⟩ => ?_
  rw [← List.singleton_append, WP.block_append_iff]
  refine WP.mono (subc_ok a .x16 .x7 .x5 true (c := true) rfl) fun b ⟨_, bc, kb⟩ => ?_
  rw [← List.singleton_append, WP.block_append_iff]
  refine WP.mono (sbcMask3_okF b (by rw [kb.gpr _ (by decide), a7])) fun c₃ ⟨c3, kc⟩ => ?_
  refine WP.mono (notMaskTo_ok c₃ d (by rw [kc.gpr _ (by decide), kb.gpr _ (by decide), a7]))
    fun t ⟨td, kt⟩ => ⟨?_, ?_⟩
  · rw [td, c3, bc, not_carryOut, a7, ka.gpr _ (by decide)]
    simp only [Bool.not_true, Bool.toNat_false, Nat.add_zero, decide_eq_true_eq, mask]
    by_cases hw : s.gpr .x5 = 0
    · rw [hw]; rfl
    · have hp : (0 : BitVec 64).toNat < (s.gpr .x5).toNat :=
        Nat.pos_of_ne_zero fun h0 => hw (BitVec.eq_of_toNat_eq h0)
      simp only [hp, hw, ite_true, ite_false]
      rfl
  · exact (((ka.mono (by sub_regs)).trans (kb.mono (by sub_regs))).trans (kc.mono (by sub_regs))).trans
      (kt.mono (by sub_regs))

/-- `d` all ones where the scalar at `src`'s slot is `v`, zero otherwise. -/
theorem eqMask_ok (hc : BaseCfgOk c) {s : State} {base : Addr} (hs : Scr s base (size c)) {src v : Nat}
    (hsrc : src < 45) (hsrcT : src ≠ TMP) (hv : v < 2 ^ (64 * c.n)) (d : Reg) :
    WP isa (.block (c.eqMask src v d)) s fun t =>
      t.gpr d = (if sv c base s src = v then BitVec.allOnes 64 else 0) ∧
      Keeps [.x2, .x3, .x4, .x5, .x7, .x16, d] s t := by
  have h7 := hc.n10
  have hsl : c.sl src + 8 * c.n ≤ size c := by
    rw [sl_eq c src hsrcT]
    have := Nat.mul_le_mul (Nat.mul_le_mul_left 8 (Nat.le_of_lt_succ h7)) (Nat.le_of_lt_succ hsrc)
    have hsz := size_cases c
    omega_using [this, hsz, h7]
  unfold Cfg.eqMask
  rw [List.append_assoc, WP.block_append_iff]
  refine WP.mono (movz0_ok s .x5) fun s₁ ⟨z₁, k₁⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (eqWords_ok (hs.of_keeps k₁ (by decide)) (a := c.sl src) (v := v) (sl_mod8 c src) c.n hsl)
    fun s₂ ⟨e₂, k₂⟩ => ?_
  refine WP.mono (eqTail_ok s₂ d) fun t ⟨dt, kt⟩ => ⟨?_, ?_⟩
  · rw [dt, k₁.mem, words_eq_iff s.mem base hv] at *
    simp only [e₂, z₁, true_and]
  · exact ((k₁.mono (by simp)).trans (k₂.mono (by simp))).trans (kt.mono (by simp))

/-! ## The fix -/

private theorem movX3_ok (s : State) :
    WP isa (.block [.addImm .x .x3 .x9 0]) s fun t => t.gpr .x3 = s.gpr .x9 ∧ Keeps [.x3] s t := by
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, read_x, RegUpd.gpr_write_self,
    BitVec.setWidth_eq, show 0 < 4096 by decide, ite_true, Option.some.injEq, exists_eq_left']
  refine ⟨BitVec.add_zero _, fun r hr => ?_, rfl, rfl, rfl, rfl⟩
  exact RegUpd.gpr_write_of_ne _ _ _ (by simpa using hr)

private theorem orrX3_ok (s : State) :
    WP isa (.block [.logic .orr .x .x3 .x8 .x9]) s fun t => t.gpr .x3 = s.gpr .x8 ||| s.gpr .x9 ∧ Keeps [.x3] s t := by
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, read_x, RegUpd.gpr_write_self,
    BitVec.setWidth_eq, Option.some.injEq, exists_eq_left']
  refine ⟨trivial, fun r hr => ?_, rfl, rfl, rfl, rfl⟩
  exact RegUpd.gpr_write_of_ne _ _ _ (by simpa using hr)

private theorem mask_or (A B : Prop) [Decidable A] [Decidable B] :
    ((if A then BitVec.allOnes 64 else 0) ||| (if B then BitVec.allOnes 64 else 0)) =
      (if decide (A ∨ B) = true then BitVec.allOnes 64 else 0) := by
  by_cases a : A <;> by_cases b : B <;> simp [a, b]

private theorem mask_dec (A : Prop) [Decidable A] :
    (if A then BitVec.allOnes 64 else (0 : BitVec 64)) = (if decide A = true then BitVec.allOnes 64 else 0) := by
  by_cases a : A <;> simp [a]

/-- `Cfg.fix`: `R = (x R : y R : R) mod p` where the scalar `k` at `src` is `e` and
`(x R : -y R : R) mod p` where it is `n - e`, for `[e]G = (x, y)`; `R` kept otherwise. -/
theorem fix_ok (hc : BaseCfgOk c) (hC : Law c.C) {s : State} {base : Addr} (hs : Scr s base (size c))
    {src k e x y : Nat} (hsrc : src < 45) (hsrcT : src ≠ TMP) (hk : sv c base s src = k)
    (he : e < c.C.n)
    (hlt : ∀ i ∈ [RX, RY, RZ], sv c base s i < c.C.p)
    (hG1 : mul e (G c.C) = ptN c.C (x, y)) (hG2 : mul (c.C.n - e) (G c.C) = ptN c.C (x, c.C.p - y))
    {Q : Prop} (hR : Q → Rep c.C (tmv c.C c.n base s (c.sl RX)) (tmv c.C c.n base s (c.sl RY))
      (tmv c.C c.n base s (c.sl RZ)) (mul k (G c.C))) :
    WP isa (.block (c.fix src e x y)) s fun t =>
      KeepRegs [.x1, .x2, .x3, .x4, .x5, .x7, .x8, .x9, .x16] s t ∧
      Unch base (slW c [DX, DY, DZ, TX, RX, RY, RZ]) s.mem t.mem ∧
      (∀ i ∈ [RX, RY, RZ], sv c base t i < c.C.p) ∧
      ((Q ∨ k = e ∨ k = c.C.n - e) → Rep c.C (tmv c.C c.n base t (c.sl RX)) (tmv c.C c.n base t (c.sl RY))
        (tmv c.C c.n base t (c.sl RZ)) (mul k (G c.C))) := by
  have h7 := hc.n10
  have hn := hs.nowrap
  obtain hp0 : 0 < c.C.p := by have := hc.p_ge; omega_using [this]
  obtain hm : ∀ z, c.mont z < 2 ^ (64 * c.n) := fun z => Nat.lt_trans (Nat.mod_lt _ hp0) hc.p_lt
  obtain hmp : ∀ z, c.mont z < c.C.p := fun z => Nat.mod_lt _ hp0
  obtain hen : c.C.n - e < 2 ^ (64 * c.n) := by have := hc.n_lt; omega_using [this]
  obtain he2 : e ≠ c.C.n - e := by have := hc.n_odd; omega_using [this, he]
  obtain hel : e < 2 ^ (64 * c.n) := by have := hc.n_lt; omega_using [this, he]
  obtain hsl : ∀ i < 45, c.sl i + 8 * c.n ≤ size c := fun i hi => sl_le c h7 hi
  unfold Cfg.fix
  simp only [List.append_assoc]
  -- the masks
  rw [WP.block_append_iff]
  refine WP.mono (eqMask_ok hc hs hsrc hsrcT hel .x8) fun a ⟨a8, ka⟩ => ?_
  obtain hsa := hs.of_keeps ka (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (eqMask_ok hc hsa hsrc hsrcT hen .x9) fun b ⟨b9, kb⟩ => ?_
  obtain hsb := hsa.of_keeps kb (by decide)
  obtain bm : b.mem = s.mem := kb.mem.trans ka.mem
  obtain b8 : b.gpr .x8 = (if k = e then BitVec.allOnes 64 else 0) := by
    rw [kb.gpr _ (by decide), a8, hk]
  obtain b9' : b.gpr .x9 = (if k = c.C.n - e then BitVec.allOnes 64 else 0) := by
    rw [b9, show sv c base a src = sv c base s src from by
      show wordsVal _ _ _ _ = wordsVal _ _ _ _; rw [ka.mem], hk]
  -- the constants
  rw [WP.block_append_iff]
  refine WP.mono (setConst_ok hsb (o := c.sl DX) (hsl _ (by decide)) (sl_mod8 c _) (hm x)) fun c₁ ⟨v₁, k₁, O₁⟩ => ?_
  obtain hs₁ := hsb.of_keepRegs k₁ (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (setConst_ok hs₁ (o := c.sl DY) (hsl _ (by decide)) (sl_mod8 c _) (hm y)) fun c₂ ⟨v₂, k₂, O₂⟩ => ?_
  obtain hs₂ := hs₁.of_keepRegs k₂ (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (setConst_ok hs₂ (o := c.sl DZ) (hsl _ (by decide)) (sl_mod8 c _) (hm (c.C.p - y)))
    fun c₃ ⟨v₃, k₃, O₃⟩ => ?_
  obtain hs₃ := hs₂.of_keepRegs k₃ (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (setConst_ok hs₃ (o := c.sl TX) (hsl _ (by decide)) (sl_mod8 c _) (hm 1)) fun c₄ ⟨v₄, k₄, O₄⟩ => ?_
  obtain hs₄ := hs₃.of_keepRegs k₄ (by decide)
  obtain k₁₄ : KeepRegs [.x1] b c₄ := ((k₁.trans k₂).trans k₃).trans k₄
  -- `y` or `-y`
  rw [WP.block_append_iff]
  refine WP.mono (movX3_ok c₄) fun c₅ ⟨g₅, k₅⟩ => ?_
  obtain hs₅ := hs₄.of_keeps k₅ (by decide)
  have x3₅ : c₅.gpr .x3 = (if decide (k = c.C.n - e) = true then BitVec.allOnes 64 else 0) := by
    rw [g₅, k₁₄.gpr _ (by decide), b9', mask_dec]
  rw [WP.block_append_iff]
  refine WP.mono (sel_ok (decide (k = c.C.n - e)) c.n hs₅ (o := c.sl DY) (a := c.sl DY) (b := c.sl DZ) x3₅
    (hsl _ (by decide)) (hsl _ (by decide)) (hsl _ (by decide)) (sl_mod8 c _) (sl_mod8 c _) (sl_mod8 c _)
    (Or.inl (Nat.le_refl _)) (Or.inl (by rw [sl_eq c DY, sl_eq c DZ]; have := Nat.mul_le_mul_left (8 * c.n) (show DY + 1 ≤ DZ by decide); rw [Nat.mul_add, Nat.mul_one] at this; omega_using [this])))
    fun c₆ ⟨w₆, k₆, O₆⟩ => ?_
  obtain hs₆ := hs₅.of_keepRegs k₆ (by decide)
  -- either
  rw [WP.block_append_iff]
  refine WP.mono (orrX3_ok c₆) fun c₇ ⟨g₇, k₇⟩ => ?_
  obtain hs₇ := hs₆.of_keeps k₇ (by decide)
  have x3₇ : c₇.gpr .x3 = (if decide (k = e ∨ k = c.C.n - e) = true then BitVec.allOnes 64 else 0) := by
    rw [g₇, k₆.gpr _ (by decide), k₆.gpr _ (by decide), (k₅.gpr _ (by decide) : c₅.gpr .x8 = c₄.gpr .x8),
      (k₅.gpr _ (by decide) : c₅.gpr .x9 = c₄.gpr .x9), k₁₄.gpr _ (by decide), k₁₄.gpr _ (by decide), b8, b9',
      mask_or]
  rw [WP.block_append_iff]
  refine WP.mono (sel_ok (decide (k = e ∨ k = c.C.n - e)) c.n hs₇ (o := c.sl RX) (a := c.sl RX) (b := c.sl DX) x3₇
    (hsl _ (by decide)) (hsl _ (by decide)) (hsl _ (by decide)) (sl_mod8 c _) (sl_mod8 c _) (sl_mod8 c _)
    (Or.inl (Nat.le_refl _)) (Or.inl (by rw [sl_eq c RX, sl_eq c DX]; have := Nat.mul_le_mul_left (8 * c.n) (show RX + 1 ≤ DX by decide); rw [Nat.mul_add, Nat.mul_one] at this; omega_using [this])))
    fun c₈ ⟨w₈, k₈, O₈⟩ => ?_
  obtain hs₈ := hs₇.of_keepRegs k₈ (by decide)
  obtain x3₈ : c₈.gpr .x3 = _ := (k₈.gpr _ (by decide)).trans x3₇
  rw [WP.block_append_iff]
  refine WP.mono (sel_ok (decide (k = e ∨ k = c.C.n - e)) c.n hs₈ (o := c.sl RY) (a := c.sl RY) (b := c.sl DY) x3₈
    (hsl _ (by decide)) (hsl _ (by decide)) (hsl _ (by decide)) (sl_mod8 c _) (sl_mod8 c _) (sl_mod8 c _)
    (Or.inl (Nat.le_refl _)) (Or.inl (by rw [sl_eq c RY, sl_eq c DY]; have := Nat.mul_le_mul_left (8 * c.n) (show RY + 1 ≤ DY by decide); rw [Nat.mul_add, Nat.mul_one] at this; omega_using [this])))
    fun c₉ ⟨w₉, k₉, O₉⟩ => ?_
  obtain hs₉ := hs₈.of_keepRegs k₉ (by decide)
  obtain x3₉ : c₉.gpr .x3 = _ := (k₉.gpr _ (by decide)).trans x3₈
  refine WP.mono (sel_ok (decide (k = e ∨ k = c.C.n - e)) c.n hs₉ (o := c.sl RZ) (a := c.sl RZ) (b := c.sl TX) x3₉
    (hsl _ (by decide)) (hsl _ (by decide)) (hsl _ (by decide)) (sl_mod8 c _) (sl_mod8 c _) (sl_mod8 c _)
    (Or.inl (Nat.le_refl _)) (Or.inl (by rw [sl_eq c RZ, sl_eq c TX]; have := Nat.mul_le_mul_left (8 * c.n) (show RZ + 1 ≤ TX by decide); rw [Nat.mul_add, Nat.mul_one] at this; omega_using [this])))
    fun t ⟨wt, kt, Ot⟩ => ?_
  -- what changed
  obtain ro : ∀ {i j : Nat} {A B : Mem}, Outside base (c.sl i) (8 * c.n) A B → i < 45 → j < 45 → i ≠ j →
      i ≠ TMP → j ≠ TMP → wordsVal B base (c.sl j) c.n = wordsVal A base (c.sl j) c.n := by
    intro i j A B O hi hj hij hiT hjT
    refine sv_unch O.unch h7 hn hj fun w hw => ?_
    rw [List.mem_singleton.mp hw, sl_eq c i hiT, sl_eq c j hjT]
    rcases Nat.lt_or_gt_of_ne hij with h | h
    · have := Nat.mul_le_mul_left (8 * c.n) (show i + 1 ≤ j by omega_using [h])
      right; rw [Nat.mul_add, Nat.mul_one] at this; omega_using [this]
    · have := Nat.mul_le_mul_left (8 * c.n) (show j + 1 ≤ i by omega_using [h])
      left; rw [Nat.mul_add, Nat.mul_one] at this; omega_using [this]
  have m5 : c₅.mem = c₄.mem := k₅.mem
  have m7 : c₇.mem = c₆.mem := k₇.mem
  obtain Ut : Unch base (slW c [DX, DY, DZ, TX, RX, RY, RZ]) b.mem t.mem := by
    have U6 : Unch base (slW c [DX, DY, DZ, TX, DY]) b.mem c₆.mem :=
      ((((O₁.unch.trans O₂.unch).trans O₃.unch).trans O₄.unch).trans (by rw [← m5]; exact O₆.unch))
    have U9 : Unch base (slW c [DX, DY, DZ, TX, DY, RX, RY, RZ]) b.mem t.mem :=
      ((U6.trans (by rw [← m7]; exact O₈.unch)).trans O₉.unch).trans Ot.unch
    refine U9.mono fun w hw => ?_
    simp only [slW, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hw ⊢
    rcases hw with h | h | h | h | h | h | h | h <;> simp only [h, true_or, or_true]
  -- the constants at `c₄`
  have dx4 : sv c base c₄ DX = c.mont x := by
    show wordsVal _ _ _ _ = _
    rw [ro O₄ (by decide) (by decide) (by decide) (by decide) (by decide),
      ro O₃ (by decide) (by decide) (by decide) (by decide) (by decide),
      ro O₂ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact v₁
  have dy4 : sv c base c₄ DY = c.mont y := by
    show wordsVal _ _ _ _ = _
    rw [ro O₄ (by decide) (by decide) (by decide) (by decide) (by decide),
      ro O₃ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact v₂
  have dz4 : sv c base c₄ DZ = c.mont (c.C.p - y) := by
    show wordsVal _ _ _ _ = _
    rw [ro O₄ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact v₃
  have tx4 : sv c base c₄ TX = c.mont 1 := v₄
  have r4 : ∀ i ∈ [RX, RY, RZ], sv c base c₄ i = sv c base s i := by
    intro i hi
    have hi' : i < 45 ∧ i ≠ TMP ∧ i ≠ DX ∧ i ≠ DY ∧ i ≠ DZ ∧ i ≠ TX := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; rcases hi with rfl | rfl | rfl <;> decide
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hi'
    show wordsVal _ _ _ _ = wordsVal _ _ _ _
    rw [ro O₄ (by decide) h1 (Ne.symm h6) (by decide) h2, ro O₃ (by decide) h1 (Ne.symm h5) (by decide) h2,
      ro O₂ (by decide) h1 (Ne.symm h4) (by decide) h2, ro O₁ (by decide) h1 (Ne.symm h3) (by decide) h2, bm]
  -- `DY` at `c₆`
  have dy6 : sv c base c₆ DY = if decide (k = c.C.n - e) = true then c.mont (c.C.p - y) else c.mont y := by
    show wordsVal _ _ _ _ = _
    rw [w₆]; show (if _ then sv c base c₅ DZ else sv c base c₅ DY) = _
    rw [show sv c base c₅ DZ = sv c base c₄ DZ from by show wordsVal _ _ _ _ = _; rw [m5],
      show sv c base c₅ DY = sv c base c₄ DY from by show wordsVal _ _ _ _ = _; rw [m5], dz4, dy4]
  have dx7 : sv c base c₇ DX = c.mont x := by
    show wordsVal _ _ _ _ = _
    rw [m7, ro O₆ (by decide) (by decide) (by decide) (by decide) (by decide), m5]; exact dx4
  have tx7 : sv c base c₇ TX = c.mont 1 := by
    show wordsVal _ _ _ _ = _
    rw [m7, ro O₆ (by decide) (by decide) (by decide) (by decide) (by decide), m5]; exact tx4
  have r7 : ∀ i ∈ [RX, RY, RZ], sv c base c₇ i = sv c base s i := by
    intro i hi
    have hi' : i < 45 ∧ i ≠ TMP ∧ i ≠ DY := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; rcases hi with rfl | rfl | rfl <;> decide
    show wordsVal _ _ _ _ = _
    rw [m7, ro O₆ (by decide) hi'.1 (Ne.symm hi'.2.2) (by decide) hi'.2.1, m5]; exact r4 i hi
  -- the results
  have rx : sv c base t RX = if decide (k = e ∨ k = c.C.n - e) = true then c.mont x else sv c base s RX := by
    show wordsVal _ _ _ _ = _
    rw [ro Ot (by decide) (by decide) (by decide) (by decide) (by decide),
      ro O₉ (by decide) (by decide) (by decide) (by decide) (by decide), w₈]
    show (if _ then sv c base c₇ DX else sv c base c₇ RX) = _
    rw [dx7, r7 RX (by decide)]
  have ry : sv c base t RY = if decide (k = e ∨ k = c.C.n - e) = true then
      (if decide (k = c.C.n - e) = true then c.mont (c.C.p - y) else c.mont y) else sv c base s RY := by
    show wordsVal _ _ _ _ = _
    rw [ro Ot (by decide) (by decide) (by decide) (by decide) (by decide), w₉]
    show (if _ then sv c base c₈ DY else sv c base c₈ RY) = _
    rw [show sv c base c₈ DY = sv c base c₇ DY from ro O₈ (by decide) (by decide) (by decide) (by decide) (by decide),
      show sv c base c₈ RY = sv c base c₇ RY from ro O₈ (by decide) (by decide) (by decide) (by decide) (by decide),
      show sv c base c₇ DY = sv c base c₆ DY from by show wordsVal _ _ _ _ = _; rw [m7], dy6, r7 RY (by decide)]
  have rz : sv c base t RZ = if decide (k = e ∨ k = c.C.n - e) = true then c.mont 1 else sv c base s RZ := by
    show wordsVal _ _ _ _ = _
    rw [wt]
    show (if _ then sv c base c₉ TX else sv c base c₉ RZ) = _
    rw [show sv c base c₉ TX = sv c base c₇ TX from by
        show wordsVal _ _ _ _ = _
        rw [ro O₉ (by decide) (by decide) (by decide) (by decide) (by decide),
          ro O₈ (by decide) (by decide) (by decide) (by decide) (by decide)],
      show sv c base c₉ RZ = sv c base c₇ RZ from by
        show wordsVal _ _ _ _ = _
        rw [ro O₉ (by decide) (by decide) (by decide) (by decide) (by decide),
          ro O₈ (by decide) (by decide) (by decide) (by decide) (by decide)],
      tx7, r7 RZ (by decide)]
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine (((((((Keeps.regs ka).mono (by decide)).trans ((Keeps.regs kb).mono (by decide))).trans
      (k₁₄.mono (by decide))).trans ((Keeps.regs k₅).mono (by decide))).trans (k₆.mono (by decide))).trans
      ((Keeps.regs k₇).mono (by decide))).trans (((k₈.mono (by decide)).trans (k₉.mono (by decide))).trans
      (kt.mono (by decide)))
  · intro z hz
    rw [Ut z hz, bm]
  · intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl
    · rw [rx]; split
      · exact hmp _
      · exact hlt _ (by simp)
    · rw [ry]; split
      · split <;> exact hmp _
      · exact hlt _ (by simp)
    · rw [rz]; split
      · exact hmp _
      · exact hlt _ (by simp)
  · intro hq
    show Rep c.C (toM c.C.p (2 ^ (64 * c.n)) (sv c base t RX)) (toM c.C.p (2 ^ (64 * c.n)) (sv c base t RY))
      (toM c.C.p (2 ^ (64 * c.n)) (sv c base t RZ)) _
    rw [rx, ry, rz]
    by_cases e1 : k = e
    · have hb : decide (k = e ∨ k = c.C.n - e) = true := by simp [e1]
      have hb2 : decide (k = c.C.n - e) = false := by simp [e1, he2]
      simp only [hb, hb2, ite_true, Bool.false_eq_true, ite_false]
      rw [toM_cmont hc, toM_cmont hc, toM_cmont hc, e1, hG1]
      exact rep_affine' hC _ _
    · by_cases e2 : k = c.C.n - e
      · have hb : decide (k = e ∨ k = c.C.n - e) = true := by simp [e2]
        have hb2 : decide (k = c.C.n - e) = true := by simp [e2]
        simp only [hb, hb2, ite_true]
        rw [toM_cmont hc, toM_cmont hc, toM_cmont hc, e2, hG2]
        exact rep_affine' hC _ _
      · have hb : decide (k = e ∨ k = c.C.n - e) = false := by simp [e1, e2]
        simp only [hb, Bool.false_eq_true, ite_false]
        exact hR (by rcases hq with h | h | h; exact h; exact absurd h e1; exact absurd h e2)

end VG.Proof.Ecdsa.AArch64
