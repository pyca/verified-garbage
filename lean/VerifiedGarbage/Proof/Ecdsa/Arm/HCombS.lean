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
open VG.Proof.X25519.Arm (Rest Upd Mupd wp_ldr wp_str wp_mov wp_dp wp_movw op2_reg op2_imm op2_lsr)

section
variable {c : Cfg}

/-- What the fixes write: `DX`, `T`, and `R`. -/
abbrev hfixW (c : Cfg) : List (Nat × Nat) := slW c [DX, TX, TY, TZ, RX, RY, RZ]

theorem sl_fit (hc : CfgOk c) {i : Nat} (hi : i < 45) : c.sl i + 8 * c.n ≤ size := by
  have h7 := hc.n10
  obtain e : c.sl i = 64 + 8 * c.n * i := sl_eq c i
  obtain hle : 8 * c.n * i ≤ 8 * c.n * 44 := Nat.mul_le_mul_left _ (by omega_using [hi])
  obtain hsz : size = 4096 := rfl
  omega_using [e, hle, hsz, h7]

/-- A slot's words, through writes of others. -/
theorem sv_slW (hc : CfgOk c) {base : Addr} {l : List Nat} {m m' : Mem} (hn : base.toNat + size ≤ 2 ^ 32)
    (U : Unch base (slW c l) m m') {i : Nat} (hi : i < 45) (hl : i ∉ l) :
    wordsVal m' base (c.sl i) c.n = wordsVal m base (c.sl i) c.n :=
  sv_unch U hc.n10 hn hi (apart_slW hl)

theorem setSlot_ok (hc : CfgOk c) {s : State} {base : Addr} (hs : Scr s base size) {i x : Nat} (hi : i < 45)
    (hx : x < 2 ^ (64 * c.n)) :
    WP isa (.block (setConst c.n (c.sl i) x)) s fun t =>
      sv c base t i = x ∧ Rest [.r4] s t ∧ Unch base (slW c [i]) s.mem t.mem :=
  WP.mono (setConst_ok hs (sl_fit hc hi) hx) fun _ ⟨v, k, o⟩ => ⟨v, k, o.unch⟩

theorem selSlot_ok (hc : CfgOk c) {s : State} {base : Addr} (hs : Scr s base size) (b : Bool)
    (hm : s.gpr .r10 = if b then BitVec.allOnes 32 else 0) {o a : Nat} (ho : o < 45) (ha : a < 45) (hoa : o ≠ a) :
    WP isa (.block (sel (2 * c.n) (c.sl o) (c.sl o) (c.sl a))) s fun t =>
      sv c base t o = (if b then sv c base s a else sv c base s o) ∧ Rest [.r4, .r5] s t ∧
        Unch base (slW c [o]) s.mem t.mem := by
  obtain fo := sl_fit hc ho
  obtain fa := sl_fit hc ha
  obtain e8 : 4 * (2 * c.n) = 8 * c.n := by omega_using []
  refine WP.mono (sel_ok b (2 * c.n) hs hm (o := c.sl o) (a := c.sl o) (b := c.sl a)
    (by omega_using [fo, e8]) (by omega_using [fo, e8]) (by omega_using [fa, e8]) (.inl (Nat.le_refl _))
    ((sl_apart c hoa).imp (fun h => by omega_using [h]) (fun h => by omega_using [h, e8])))
    fun t ⟨v, k, O⟩ => ⟨?_, k, ?_⟩
  · show wordsVal _ _ _ _ = if b then wordsVal _ _ _ _ else wordsVal _ _ _ _
    rw [wordsVal_eq_val32, wordsVal_eq_val32, wordsVal_eq_val32, v]
  · have := O.unch
    rw [e8] at this
    exact this

/-- `r10 = ¬r` for a mask `r`. -/
theorem notMask_ok {s : State} {r : Reg} (hr : r ≠ .r4) {P : Prop} [Decidable P] (hm : s.gpr r = mask32 P) :
    WP isa (.block (Cfg.notMask r)) s fun t =>
      t.gpr .r10 = (if !decide P then BitVec.allOnes 32 else 0) ∧ Rest [.r4, .r10] s t ∧ t.mem = s.mem := by
  unfold Cfg.notMask
  refine wp_mov (op2_imm (by decide)) fun s₁ u₁ => wp_dp (op2_reg _ _) fun s₂ u₂ =>
    wp_dp (op2_imm (by decide)) fun s₃ u₃ => WP.block_nil ⟨?_, ?_, by rw [u₃.mem, u₂.mem, u₁.mem]⟩
  · rw [u₃.gpr, u₂.gpr, u₁.other r hr, u₁.gpr, hm]
    by_cases e : P
    · simp only [mask32, e, ↓reduceIte, decide_true, Bool.not_true, Bool.false_eq_true, VG.Proof.X25519.Arm.dpVal]
      decide
    · simp only [mask32, e, ↓reduceIte, decide_false, Bool.not_false, VG.Proof.X25519.Arm.dpVal]
      decide
  · exact (u₁.rest (by simp)).trans ((u₂.rest (by simp)).trans (u₃.rest (by simp)))

/-- The words of a number are its digits. -/
theorem val32_digit (m : Mem) (base : Addr) : ∀ (o k j : Nat), j < k →
    (val32 m base o k >>> (32 * j)) % 2 ^ 32 = w32 m base (o + 4 * j)
  | o, k + 1, 0, _ => by
    simp only [val32, Nat.mul_zero, Nat.shiftRight_zero, Nat.add_zero, Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt (m.readW (off base o) 32).isLt
  | o, k + 1, j + 1, h => by
    have hw : w32 m base o < 2 ^ 32 := (m.readW (off base o) 32).isLt
    rw [val32, show 32 * (j + 1) = 32 + 32 * j by omega_using [], Nat.shiftRight_add,
      Nat.shiftRight_eq_div_pow (w32 m base o + _) 32, Nat.add_mul_div_left _ _ (by decide),
      Nat.div_eq_of_lt hw, Nat.zero_add, val32_digit m base (o + 4) k j (by omega_using [h]),
      show o + 4 + 4 * j = o + 4 * (j + 1) by omega_using []]

/-- The `xor`s of `neMask`. -/
theorem xorSteps_ok {s : State} {base : Addr} (hs : Scr s base size) {a v : Nat} :
    ∀ k, a + 4 * k ≤ size →
    WP isa (.block ((List.range k).flatMap (Cfg.xorStep a v))) s fun s' =>
      (s'.gpr .r5 = 0 ↔ s.gpr .r5 = 0 ∧ ∀ j < k, w32 s.mem base (a + 4 * j) = (v >>> (32 * j)) % 2 ^ 32) ∧
      Rest [.r4, .r5, .r6] s s' ∧ s'.mem = s.mem
  | 0, _ => WP.block_nil ⟨⟨fun h => ⟨h, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩, fun h => h.1⟩,
      Rest.refl _ _, rfl⟩
  | k + 1, hk => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    refine VG.Proof.X25519.Arm.WP.append (xorSteps_ok hs k (by omega_using [hk])) fun s₁ ⟨e₁, k₁, m₁⟩ => ?_
    obtain hs₁ := hs.of_rest k₁ (by decide)
    simp only [Cfg.xorStep, VG.Impl.Mont.Arm.movImm, List.cons_append, List.nil_append]
    refine wp_movw fun s₂ u₂ => wp_movt fun s₃ u₃ => ?_
    obtain hs₃ := hs₁.of_rest ((u₂.rest (ws := [.r4]) (by simp)).trans (u₃.rest (by simp))) (by decide)
    refine wp_ldr (hs.off_lt (by omega_using [hk])) (hs₃.ea (by omega_using [hk]))
      (hs₃.read (d := a + 4 * k) (n := 4) (by omega_using [hk])) fun s₄ u₄ => ?_
    refine wp_dp (op2_reg _ _) fun s₅ u₅ => wp_dp (op2_reg _ _) fun s₆ u₆ => WP.block_nil
      ⟨?_, k₁.trans ((u₂.rest (by simp)).trans ((u₃.rest (by simp)).trans ((u₄.rest (by simp)).trans
        ((u₅.rest (by simp)).trans (u₆.rest (by simp)))))), by rw [u₆.mem, u₅.mem, u₄.mem, u₃.mem, u₂.mem, m₁]⟩
    obtain hor : ∀ x y : BitVec 32, x ||| y = 0 ↔ x = 0 ∧ y = 0 := fun _ _ => BitVec.or_eq_zero_iff
    obtain hx : ∀ x y : BitVec 32, x ^^^ y = 0 ↔ x = y := fun _ _ => BitVec.xor_eq_zero_iff
    obtain r4 : s₄.gpr .r4 = BitVec.ofNat 32 (v >>> (32 * k)) := by
      rw [u₄.other _ (by decide), u₃.gpr, u₂.gpr, movImm_val]
    obtain r5 : s₅.gpr .r5 = s₁.gpr .r5 := by
      rw [u₅.other _ (by decide), u₄.other _ (by decide), u₃.other _ (by decide), u₂.other _ (by decide)]
    rw [u₆.gpr, VG.Proof.X25519.Arm.dpVal, hor, r5, e₁, u₅.gpr, VG.Proof.X25519.Arm.dpVal,
      hx, u₄.gpr, r4, u₃.mem, u₂.mem, m₁]
    obtain hw : (s.mem.readW (off base (a + 4 * k)) 32 = BitVec.ofNat 32 (v >>> (32 * k))) ↔
        w32 s.mem base (a + 4 * k) = (v >>> (32 * k)) % 2 ^ 32 :=
      ⟨fun h => by simp only [w32, h, BitVec.toNat_ofNat], fun h => BitVec.eq_of_toNat_eq (by
        rw [BitVec.toNat_ofNat]; exact h)⟩
    rw [hw]
    constructor
    · intro ⟨⟨h₀, h⟩, hw'⟩
      refine ⟨h₀, fun j hj => ?_⟩
      rcases Nat.lt_or_ge j k with hj' | hj'
      · exact h j hj'
      · obtain rfl : j = k := by omega_using [hj, hj']
        exact hw'
    · intro ⟨h₀, h⟩
      exact ⟨⟨h₀, fun j hj => h j (by omega_using [hj])⟩, h k (by omega_using [])⟩

/-- `nzTail`: `r5` all ones iff it was not zero. -/
theorem nzTail_ok {s : State} :
    WP isa (.block Cfg.nzTail) s fun s' =>
      s'.gpr .r5 = mask32 (s.gpr .r5 ≠ 0) ∧ Rest [.r4, .r5] s s' ∧ s'.mem = s.mem := by
  unfold Cfg.nzTail
  refine wp_mov (op2_imm (by decide)) fun s₃ u₃ => ?_
  refine wp_dp (op2_reg _ _) fun s₄ u₄ => ?_
  refine wp_dp (op2_reg _ _) fun s₅ u₅ => ?_
  refine wp_mov (op2_lsr (by decide)) fun s₆ u₆ => ?_
  refine wp_mov (op2_imm (by decide)) fun s₇ u₇ => ?_
  refine wp_dp (op2_reg _ _) fun s₈ u₈ => WP.block_nil ⟨?_, ?_, ?_⟩
  · have r5₅ : s₅.gpr .r5 = s.gpr .r5 := by
      rw [u₅.other _ (by decide), u₄.other _ (by decide), u₃.other _ (by decide)]
    obtain r4₆ : s₆.gpr .r4 = if s.gpr .r5 = 0 then 0 else 1 := by
      rw [u₆.gpr, u₅.gpr, VG.Proof.X25519.Arm.dpVal, u₄.gpr, VG.Proof.X25519.Arm.dpVal, u₃.gpr,
        u₄.other _ (by decide), u₃.other _ (by decide), negOr_shr]
    rw [u₈.gpr, VG.Proof.X25519.Arm.dpVal, u₇.gpr, u₇.other _ (by decide), r4₆]
    have : (if s.gpr .r5 = 0 then (0 : BitVec 32) else 1) = if decide (s.gpr .r5 ≠ 0) then 1 else 0 := by
      by_cases h : s.gpr .r5 = 0 <;> simp [h]
    rw [this, neg_bit32]
    simp only [mask32, decide_eq_true_eq]
  · exact (u₃.rest (by simp)).trans ((u₄.rest (by simp)).trans
      ((u₅.rest (by simp)).trans ((u₆.rest (by simp)).trans ((u₇.rest (by simp)).trans (u₈.rest (by simp))))))
  · rw [u₈.mem, u₇.mem, u₆.mem, u₅.mem, u₄.mem, u₃.mem]

/-- `r5` all ones iff the scalar `k` at `src` is not `v`. -/
theorem neMask_ok (hc : CfgOk c) {s : State} {base : Addr} (hs : Scr s base size) {src k : Nat}
    (_hsrc1 : PT < src) (hsrc2 : src < 45) (hk : sv c base s src = k) {v : Nat} (hv : v < 2 ^ (64 * c.n)) :
    WP isa (.block (c.neMask src v)) s fun t =>
      t.gpr .r5 = mask32 (k ≠ v) ∧ Rest [.r4, .r5, .r6] s t ∧ Unch base (slW c [DX, TX]) s.mem t.mem := by
  obtain fs := sl_fit hc hsrc2
  obtain e2n : 32 * (2 * c.n) = 64 * c.n := by omega_using []
  unfold Cfg.neMask
  simp only [List.cons_append, List.nil_append]
  refine wp_mov (op2_imm (by decide)) fun s₁ u₁ => ?_
  obtain hs₁ := hs.of_rest (u₁.rest (ws := [.r5]) (by simp)) (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (xorSteps_ok hs₁ (a := c.sl src) (v := v) (2 * c.n) (by omega_using [fs])) fun s₂ ⟨e₂, k₂, m₂⟩ => ?_
  refine WP.mono nzTail_ok fun t ⟨m₃, k₃, mem₃⟩ =>
    ⟨?_, (u₁.rest (by simp)).trans ((k₂.mono (by simp)).trans (k₃.mono (by simp))), ?_⟩
  · rw [m₃]
    obtain hz : s₂.gpr .r5 = 0 ↔ k = v := by
      rw [e₂, u₁.gpr, u₁.mem, ← hk]
      show _ ↔ wordsVal _ _ _ _ = v
      rw [wordsVal_eq_val32]
      constructor
      · intro ⟨_, h⟩
        exact val32_of_shifts _ _ _ _ _ (by rw [e2n]; exact hv) h
      · intro h
        refine ⟨rfl, fun j hj => ?_⟩
        rw [← h, val32_digit _ _ _ _ _ hj]
    simp only [mask32, ne_eq, hz]
  · rw [mem₃, m₂, u₁.mem]
    exact Unch.refl _ _ _

end

section
variable {c : Cfg}
open Spec.Weierstrass

/-- `Cfg.hfixS`: for `[k₁]G = (x, y)`, `R` stands for `[k]G`, the scalar at
`src`, where it held `jtoh` of a Jacobian triple of `[k]G` (`Q`), or `k` is
one of `k₁`, `n + k₁` and `n - k₁`. -/
theorem hfixS_ok (hc : CfgOk c) (hC : Law c.C) {s : State} {base : Addr} (hs : Scr s base size)
    {src k k1 x y : Nat} (hsrc1 : PT < src) (hsrc2 : src < 45) (hk : sv c base s src = k)
    (hk1 : c.C.n + k1 < 2 ^ (64 * c.n))
    (hlt : ∀ x ∈ [c.sl RX, c.sl RY, c.sl RZ], wordsVal s.mem base x c.n < c.C.p)
    (hG : mul k1 (G c.C) = ptN c.C (x, y)) (hGn : mul (c.C.n - k1) (G c.C) = ptN c.C (x, c.C.p - y))
    (hG2 : mul (c.C.n + k1) (G c.C) = mul k1 (G c.C)) {Q : Prop}
    (hR : Q → ∃ X Y Z : Fe c.C, InvJ c.C X Y Z (mul k (G c.C)) ∧ tmv c.C c.n base s (c.sl RX) = X * Z ∧
      tmv c.C c.n base s (c.sl RY) = Y ∧ tmv c.C c.n base s (c.sl RZ) = Z * Z * Z) :
    WP isa (.block (c.hfixS src k1 x y)) s fun t =>
      Rest [.r4, .r5, .r6, .r7, .r8, .r10] s t ∧ Unch base (hfixW c) s.mem t.mem ∧
      (∀ x ∈ [c.sl RX, c.sl RY, c.sl RZ], wordsVal t.mem base x c.n < c.C.p) ∧
      ((Q ∨ k = k1 ∨ k = c.C.n + k1 ∨ k = c.C.n - k1) → Rep c.C (tmv c.C c.n base t (c.sl RX))
        (tmv c.C c.n base t (c.sl RY)) (tmv c.C c.n base t (c.sl RZ)) (mul k (G c.C))) := by
  have hn := hs.nowrap
  obtain hpl := hc.p_lt
  obtain hp0 : 0 < c.C.p := by have := hc.p_ge; omega_using [this]
  obtain hm : ∀ x, c.mont x < 2 ^ (64 * c.n) := fun x => Nat.lt_trans (Nat.mod_lt _ hp0) hpl
  obtain hmp : ∀ x, c.mont x < c.C.p := fun x => Nat.mod_lt _ hp0
  obtain hpR := unitMod_pow_two hc.p_odd (64 * c.n)
  obtain hS : ∀ {t : State} {l : List Nat}, Unch base (slW c l) s.mem t.mem → (∀ i ∈ l, i ≤ 30) →
      sv c base t src = k := fun U hl =>
    (sv_slW hc hn U hsrc2 fun h => absurd (hl _ h) (by have : PT = 30 := rfl; omega_using [hsrc1, this])).trans hk
  unfold Cfg.hfixS
  simp only [List.append_assoc]
  -- The masks: `r7` of `k ∉ {k₁, n + k₁}`, `r8` of `k ≠ n - k₁`.
  rw [WP.block_append_iff]
  refine WP.mono (neMask_ok hc hs hsrc1 hsrc2 hk (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hk1))
    fun s₁ ⟨m₁, k₁, U₁⟩ => ?_
  have hs₁ := hs.of_rest k₁ (by decide)
  rw [WP.block_append_iff]
  refine wp_mov (op2_reg _ _) fun s₂ u₂ => WP.block_nil ?_
  have hs₂ := hs₁.of_rest (u₂.rest (ws := [.r7]) (by simp)) (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (neMask_ok hc hs₂ hsrc1 hsrc2 (k := k) (by rw [show sv c base s₂ src = sv c base s₁ src by
    show wordsVal _ _ _ _ = wordsVal _ _ _ _; rw [u₂.mem]]; exact hS U₁ (by decide)) hk1)
    fun s₃ ⟨m₃, k₃, U₃⟩ => ?_
  have hs₃ := hs₂.of_rest k₃ (by decide)
  rw [WP.block_append_iff]
  refine wp_dp (op2_reg _ _) fun s₄ u₄ => WP.block_nil ?_
  have hs₄ := hs₃.of_rest (u₄.rest (ws := [.r7]) (by simp)) (by decide)
  obtain mem₂ : s₂.mem = s₁.mem := u₂.mem
  obtain mem₄ : s₄.mem = s₃.mem := u₄.mem
  obtain U₄ : Unch base (slW c [DX, TX]) s.mem s₄.mem := by
    rw [mem₄]; have := U₁.trans (show Unch base (slW c [DX, TX]) s₁.mem s₃.mem by rw [← mem₂]; exact U₃)
    exact this.cover fun w hw => ⟨w, (List.mem_append.mp hw).elim id id, Nat.le_refl _, Nat.le_refl _⟩
  obtain r7 : s₄.gpr .r7 = mask32 (k ≠ k1 ∧ k ≠ c.C.n + k1) := by
    rw [u₄.gpr, k₃.gpr .r7 (by decide), u₂.gpr, m₃, m₁]
    exact mask32_and _ _
  rw [WP.block_append_iff]
  refine WP.mono (neMask_ok hc hs₄ hsrc1 hsrc2 (hS U₄ (by decide))
    (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hk1)))
    fun s₅ ⟨m₅, k₅, U₅⟩ => ?_
  have hs₅ := hs₄.of_rest k₅ (by decide)
  rw [WP.block_append_iff]
  refine wp_mov (op2_reg _ _) fun s₆ u₆ => WP.block_nil ?_
  have hs₆ := hs₅.of_rest (u₆.rest (ws := [.r8]) (by simp)) (by decide)
  obtain r8 : s₆.gpr .r8 = mask32 (k ≠ c.C.n - k1) := by rw [u₆.gpr, m₅]
  obtain r7' : s₆.gpr .r7 = mask32 (k ≠ k1 ∧ k ≠ c.C.n + k1) := by
    rw [u₆.other .r7 (by decide), k₅.gpr .r7 (by decide), r7]
  obtain mem₆ : s₆.mem = s₅.mem := u₆.mem
  -- `TY = ±y`.
  rw [WP.block_append_iff]
  refine WP.mono (setSlot_ok hc hs₆ (i := TY) (by decide) (hm y)) fun s₇ ⟨v₇, k₇, U₇⟩ => ?_
  have hs₇ := hs₆.of_rest k₇ (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (setSlot_ok hc hs₇ (i := TZ) (by decide) (hm (c.C.p - y))) fun s₈ ⟨v₈, k₈, U₈⟩ => ?_
  have hs₈ := hs₇.of_rest k₈ (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (notMask_ok (P := k ≠ c.C.n - k1) (by decide) (by rw [k₈.gpr .r8 (by decide), k₇.gpr .r8 (by decide), r8]))
    fun s₉ ⟨m₉, k₉, mem₉⟩ => ?_
  have hs₉ := hs₈.of_rest k₉ (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (selSlot_ok hc hs₉ _ m₉ (o := TY) (a := TZ) (by decide) (by decide) (by decide))
    fun s₁₀ ⟨v₁₀, k₁₀, U₁₀⟩ => ?_
  have hs₁₀ := hs₉.of_rest k₁₀ (by decide)
  obtain tY : sv c base s₁₀ TY = if k = c.C.n - k1 then c.mont (c.C.p - y) else c.mont y := by
    rw [v₁₀]
    show (if _ then wordsVal s₉.mem _ _ _ else wordsVal s₉.mem _ _ _) = _
    rw [mem₉, show wordsVal s₈.mem base (c.sl TY) c.n = c.mont y by
      rw [sv_slW hc hn U₈ (by decide) (by decide)]; exact v₇]
    by_cases e : k = c.C.n - k1
    · simp only [e, ne_eq, not_true_eq_false, decide_false, Bool.not_false, ↓reduceIte]; exact v₈
    · simp only [e, ne_eq, not_false_eq_true, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  -- `TX = x`, `TZ = 1`.
  rw [WP.block_append_iff]
  refine WP.mono (setSlot_ok hc hs₁₀ (i := TX) (by decide) (hm x)) fun s₁₁ ⟨v₁₁, k₁₁, U₁₁⟩ => ?_
  have hs₁₁ := hs₁₀.of_rest k₁₁ (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (setSlot_ok hc hs₁₁ (i := TZ) (by decide) (hm 1)) fun s₁₂ ⟨v₁₂, k₁₂, U₁₂⟩ => ?_
  have hs₁₂ := hs₁₁.of_rest k₁₂ (by decide)
  -- `R = T` where `k` is one of the three.
  obtain kR : Rest [.r4, .r5, .r10] s₆ s₁₂ :=
    (k₇.mono (by simp)).trans ((k₈.mono (by simp)).trans ((k₉.mono (by simp)).trans
      ((k₁₀.mono (by simp)).trans ((k₁₁.mono (by simp)).trans (k₁₂.mono (by simp))))))
  rw [WP.block_append_iff]
  refine wp_dp (op2_reg _ _) fun s₁₃ u₁₃ => WP.block_nil ?_
  have hs₁₃ := hs₁₂.of_rest (u₁₃.rest (ws := [.r5]) (by simp)) (by decide)
  obtain r5 : s₁₃.gpr .r5 = mask32 ((k ≠ k1 ∧ k ≠ c.C.n + k1) ∧ k ≠ c.C.n - k1) := by
    rw [u₁₃.gpr, kR.gpr .r7 (by decide), kR.gpr .r8 (by decide), r7', r8]
    exact mask32_and _ _
  rw [WP.block_append_iff]
  refine WP.mono (notMask_ok (by decide) r5) fun s₁₄ ⟨m₁₄, k₁₄, mem₁₄⟩ => ?_
  have hs₁₄ := hs₁₃.of_rest k₁₄ (by decide)
  -- `R = T` where `k` is one of the three, coordinate by coordinate.
  unfold selPt
  simp only [List.append_assoc]
  rw [WP.block_append_iff]
  refine WP.mono (selSlot_ok hc hs₁₄ _ m₁₄ (o := RX) (a := TX) (by decide) (by decide) (by decide))
    fun s₁₅ ⟨w₁₅, k₁₅, U₁₅⟩ => ?_
  have hs₁₅ := hs₁₄.of_rest k₁₅ (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (selSlot_ok hc hs₁₅ (!decide ((k ≠ k1 ∧ k ≠ c.C.n + k1) ∧ k ≠ c.C.n - k1)) (by rw [k₁₅.gpr .r10 (by decide)]; exact m₁₄) (o := RY) (a := TY)
    (by decide) (by decide) (by decide)) fun s₁₆ ⟨w₁₆, k₁₆, U₁₆⟩ => ?_
  have hs₁₆ := hs₁₅.of_rest k₁₆ (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (selSlot_ok hc hs₁₆ (!decide ((k ≠ k1 ∧ k ≠ c.C.n + k1) ∧ k ≠ c.C.n - k1)) (by rw [k₁₆.gpr .r10 (by decide), k₁₅.gpr .r10 (by decide)]; exact m₁₄)
    (o := RZ) (a := TZ) (by decide) (by decide) (by decide)) fun s₁₇ ⟨w₁₇, k₁₇, U₁₇⟩ => ?_
  have hs₁₇ := hs₁₆.of_rest k₁₇ (by decide)
  -- `Y = 1` where `Z = 0`.
  rw [WP.block_append_iff]
  refine WP.mono (nonzero_ok c hs₁₇ hc.n0 (a := c.sl RZ) (sl_fit hc (by decide))) fun s₁₈ ⟨m₁₈, k₁₈, mem₁₈⟩ => ?_
  have hs₁₈ := hs₁₇.of_rest k₁₈ (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (notMask_ok (by decide) m₁₈) fun s₁₉ ⟨m₁₉, k₁₉, mem₁₉⟩ => ?_
  have hs₁₉ := hs₁₈.of_rest k₁₉ (by decide)
  refine WP.mono (selSlot_ok hc hs₁₉ _ m₁₉ (o := RY) (a := TZ) (by decide) (by decide) (by decide))
    fun t ⟨wt, kt, Ut⟩ => ?_
  -- The frame.
  obtain rd : ∀ {A B : State} {l : List Nat}, Unch base (slW c l) A.mem B.mem → ∀ {i : Nat}, i < 45 → i ∉ l →
      sv c base B i = sv c base A i := fun U _ hi hl => sv_slW hc hn U hi hl
  obtain mem₁₉' : s₁₉.mem = s₁₇.mem := by rw [mem₁₉, mem₁₈]
  obtain mem₁₄' : s₁₄.mem = s₁₂.mem := by rw [mem₁₄, u₁₃.mem]
  obtain e14 : ∀ i, sv c base s₁₄ i = sv c base s₁₂ i := fun i => by
    show wordsVal _ _ _ _ = wordsVal _ _ _ _; rw [mem₁₄']
  obtain e19 : ∀ i, sv c base s₁₉ i = sv c base s₁₇ i := fun i => by
    show wordsVal _ _ _ _ = wordsVal _ _ _ _; rw [mem₁₉']
  obtain V₆ : Unch base (slW c [DX, TX, DX, TX]) s.mem s₆.mem := by
    rw [mem₆]; exact U₄.trans U₅
  obtain V₁₀ : Unch base (slW c [TY, TZ, TY]) s₆.mem s₁₀.mem :=
    (U₇.trans U₈).trans (by rw [← mem₉]; exact U₁₀)
  obtain V₁₂ : Unch base (slW c [DX, TX, DX, TX, TY, TZ, TY, TX, TZ]) s.mem s₁₂.mem :=
    ((V₆.trans V₁₀).trans U₁₁).trans U₁₂
  obtain Vall : Unch base (slW c [DX, TX, DX, TX, TY, TZ, TY, TX, TZ, RX, RY, RZ, RY]) s.mem t.mem :=
    ((((V₁₂.trans (by rw [← mem₁₄']; exact U₁₅)).trans U₁₆).trans U₁₇).trans (by rw [← mem₁₉']; exact Ut))
  -- The values.
  obtain sR : ∀ i ∈ [RX, RY, RZ], sv c base s₁₄ i = sv c base s i := by
    intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rw [e14]
    rcases hi with rfl | rfl | rfl <;> exact rd V₁₂ (by decide) (by decide)
  obtain t14x : sv c base s₁₄ TX = c.mont x := by rw [e14, rd U₁₂ (by decide) (by decide)]; exact v₁₁
  obtain t14z : sv c base s₁₄ TZ = c.mont 1 := by rw [e14]; exact v₁₂
  obtain t14y : sv c base s₁₄ TY = if k = c.C.n - k1 then c.mont (c.C.p - y) else c.mont y := by
    rw [e14, rd U₁₂ (by decide) (by decide), rd U₁₁ (by decide) (by decide)]; exact tY
  obtain x15 : sv c base s₁₅ RX = if !decide ((k ≠ k1 ∧ k ≠ c.C.n + k1) ∧ k ≠ c.C.n - k1) then c.mont x
      else sv c base s RX := by rw [w₁₅, t14x, sR RX (by decide)]
  obtain y16 : sv c base s₁₆ RY = if !decide ((k ≠ k1 ∧ k ≠ c.C.n + k1) ∧ k ≠ c.C.n - k1) then
      (if k = c.C.n - k1 then c.mont (c.C.p - y) else c.mont y) else sv c base s RY := by
    rw [w₁₆, rd U₁₅ (by decide) (by decide), rd U₁₅ (by decide) (by decide), t14y, sR RY (by decide)]
  obtain z17 : sv c base s₁₇ RZ = if !decide ((k ≠ k1 ∧ k ≠ c.C.n + k1) ∧ k ≠ c.C.n - k1) then c.mont 1
      else sv c base s RZ := by
    rw [w₁₇, rd U₁₆ (by decide) (by decide), rd U₁₆ (by decide) (by decide), rd U₁₅ (by decide) (by decide),
      rd U₁₅ (by decide) (by decide), t14z, sR RZ (by decide)]
  obtain fX : sv c base t RX = sv c base s₁₅ RX := by
    rw [rd Ut (by decide) (by decide), e19, rd U₁₇ (by decide) (by decide), rd U₁₆ (by decide) (by decide)]
  obtain fZ : sv c base t RZ = sv c base s₁₇ RZ := by rw [rd Ut (by decide) (by decide), e19]
  obtain fY : sv c base t RY = if !decide (sv c base s₁₇ RZ ≠ 0) then c.mont 1 else sv c base s₁₆ RY := by
    rw [wt, e19, e19, rd U₁₇ (by decide) (by decide), rd U₁₇ (by decide) (by decide),
      rd U₁₆ (by decide) (by decide), rd U₁₅ (by decide) (by decide), t14z]
  obtain m1 : c.mont 1 ≠ 0 := fun h => by
    have := toM_cmont hc 1
    rw [h] at this
    exact hC.one_ne_zero (by rw [← (toM_eq_zero_iff hpR hp0 |>.mpr rfl)]; exact this.symm.trans rfl)
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (k₁.mono (by simp)).trans ((u₂.rest (by simp)).trans ((k₃.mono (by simp)).trans
      ((u₄.rest (by simp)).trans ((k₅.mono (by simp)).trans ((u₆.rest (by simp)).trans ((kR.mono (by simp)).trans
      ((u₁₃.rest (by simp)).trans ((k₁₄.mono (by simp)).trans ((k₁₅.mono (by simp)).trans ((k₁₆.mono (by simp)).trans
      ((k₁₇.mono (by simp)).trans ((k₁₈.mono (by simp)).trans ((k₁₉.mono (by simp)).trans (kt.mono (by simp)))))))))))))))
  · exact Vall.cover fun w hw => ⟨w, by
      simp only [slW, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hw ⊢
      rcases hw with h | h | h | h | h | h | h | h | h | h | h | h | h <;> simp only [h, true_or, or_true],
      Nat.le_refl _, Nat.le_refl _⟩
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · show sv c base t RX < _
      rw [fX, x15]; split
      · exact hmp _
      · exact hlt _ (List.mem_cons_self ..)
    · show sv c base t RY < _
      rw [fY]; split
      · exact hmp _
      · rw [y16]; split
        · split <;> exact hmp _
        · exact hlt _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    · show sv c base t RZ < _
      rw [fZ, z17]; split
      · exact hmp _
      · exact hlt _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton_self _)))
  · intro hq
    show Rep c.C (toM c.C.p (2 ^ (64 * c.n)) (sv c base t RX)) (toM c.C.p (2 ^ (64 * c.n)) (sv c base t RY))
      (toM c.C.p (2 ^ (64 * c.n)) (sv c base t RZ)) _
    by_cases hE : k = k1 ∨ k = c.C.n + k1 ∨ k = c.C.n - k1
    · have hb : (!decide ((k ≠ k1 ∧ k ≠ c.C.n + k1) ∧ k ≠ c.C.n - k1)) = true := by
        rcases hE with e | e | e <;> simp [e]
      have hx : sv c base t RX = c.mont x := by rw [fX, x15, hb]; rfl
      have hz : sv c base t RZ = c.mont 1 := by rw [fZ, z17, hb]; rfl
      have hy : sv c base t RY = if k = c.C.n - k1 then c.mont (c.C.p - y) else c.mont y := by
        rw [fY, z17, hb, y16, hb]
        simp only [ne_eq, m1, not_false_eq_true, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [hx, hy, hz, toM_cmont hc, toM_cmont hc]
      by_cases e2 : k = c.C.n - k1
      · rw [ite_eq_left e2, toM_cmont hc, e2, hGn]; exact rep_affine' hC _ _
      · rw [ite_eq_right e2, toM_cmont hc]
        have hk' : mul k (G c.C) = ptN c.C (x, y) := by
          rcases hE with e | e | e
          · rw [e, hG]
          · rw [e, hG2, hG]
          · exact absurd e e2
        rw [hk']; exact rep_affine' hC _ _
    · obtain ⟨X, Y, Z, hJ, hx, hy, hz⟩ := hR (hq.resolve_right hE)
      have hb : (!decide ((k ≠ k1 ∧ k ≠ c.C.n + k1) ∧ k ≠ c.C.n - k1)) = false := by
        simp only [not_or] at hE
        simp [hE.1, hE.2.1, hE.2.2]
      have eX : sv c base t RX = sv c base s RX := by rw [fX, x15, hb]; rfl
      have eZ : sv c base t RZ = sv c base s RZ := by rw [fZ, z17, hb]; rfl
      have eY : sv c base t RY = if sv c base s RZ = 0 then c.mont 1 else sv c base s RY := by
        rw [fY, z17, hb, y16, hb]
        by_cases e0 : sv c base s RZ = 0 <;> simp [e0]
      have zlt : sv c base s RZ < c.C.p := hlt _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton_self _)))
      rw [eX, eZ, show toM c.C.p (2 ^ (64 * c.n)) (sv c base s RX) = X * Z from hx,
        show toM c.C.p (2 ^ (64 * c.n)) (sv c base s RZ) = Z * Z * Z from hz]
      refine VG.Proof.Weierstrass.Arm.TCombS.rep_of_invJ hC hJ (fun h0 => ?_) (fun h0 => ?_)
      · have : sv c base s RZ = 0 := (toM_eq_zero_iff hpR zlt).mp (by rw [← h0]; exact hz)
        rw [eY, ite_eq_left this, toM_cmont hc]
        exact hC.one_ne_zero
      · have : sv c base s RZ ≠ 0 := fun e => h0 (by rw [← hz]; exact (toM_eq_zero_iff hpR zlt).mpr e)
        rw [eY, ite_eq_right this]
        exact hy

end

section
variable {c : Cfg}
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
`jtoh` of a Jacobian triple of `[2 B + 1 - 2^N]P = [k]G` in `R` but for the
scalars `k ≡ ±k₁`, then those, and `Y` where `Z = 0` (`hfixS_ok`). -/
theorem hGenS_ok (hc : CfgOk c) (hn2 : 2 ≤ c.n) {K : TCombCfg} {P : Point c.C}
    {tbl : List (List (Nat × Nat))} (h : HConfig K c.C P tbl 2 (c.sl DX)) (hC : Law c.C)
    (hS : HSafe2 c.C K.J K.w) (hL : K.L = c.ladderCfg) (hz : K.zero = c.sl ZERO)
    (hcover : ∀ w ∈ hPrepWf c ++ writes K, ∃ v ∈ genW c, v.1 ≤ w.1 ∧ w.1 + w.2 ≤ v.1 + v.2)
    (hcoverF : ∀ w ∈ hfixW c, ∃ v ∈ genW c, v.1 ≤ w.1 ∧ w.1 + w.2 ≤ v.1 + v.2)
    (hNn : K.w * 2 * K.J ≤ 64 * (c.n + 1)) (hN1 : 1 ≤ K.w * 2 * K.J) (hlenN : 8 * c.C.len ≤ K.w * 2 * K.J)
    {k1 x y : Nat} (hk1 : c.C.n + k1 < 2 ^ (64 * c.n))
    (hG : mul k1 (G c.C) = ptN c.C (x, y)) (hGn : mul (c.C.n - k1) (G c.C) = ptN c.C (x, c.C.p - y))
    (hG2 : mul (c.C.n + k1) (G c.C) = mul k1 (G c.C))
    (hlen2 : 2 ^ (8 * c.C.len) ≤ 2 * c.C.n)
    (hsafe : ∀ k < 2 ^ (8 * c.C.len), k ≠ k1 → k ≠ c.C.n + k1 → k ≠ c.C.n - k1 →
      ¬ (c.C.n : Int) ∣ (((k % c.C.n : Nat) : Int) - hDig (k % c.C.n + c.hC0 (K.w * 2 * K.J)) K.w 2 0 0))
    {s : State} {base T : Addr} (hs : Scr s base size) (hf : Far s base 8192) {g : Reg → BitVec 32}
    (F : Fixed c base g s.mem) (ht : TableMem s T (tableWords K c.C tbl))
    (sym : State.addr (s.syms K.tsym) = T)
    (hd : Region.Disjoint ⟨T, 8 * (tableWords K c.C tbl).length⟩ ⟨base, 4096⟩)
    {src k : Nat} (hsrc1 : PT < src) (hsrc2 : src < 45)
    (hsrcA : ∀ w ∈ genW c, c.sl src + 8 * c.n ≤ w.1 ∨ w.1 + w.2 ≤ c.sl src)
    (hk : sv c base s src = k) (hkl : k < 2 ^ (8 * c.C.len)) :
    WP isa (c.hGenS K src k1 x y) s (GeneratorPostW c base k (genW c) s) := by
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
      ∃ X Y Z : Fe c.C, InvJ c.C X Y Z (mul k (G c.C)) ∧ tmv c.C c.n base t (c.sl RX) = X * Z ∧
        tmv c.C c.n base t (c.sl RY) = Y ∧ tmv c.C c.n base t (c.sl RZ) = Z * Z * Z := fun hg => by
    have R' := (rep hg).2
    rw [hHi_zero, Nat.mul_assoc K.J, Nat.mul_comm K.J] at R'
    unfold Cfg.hC0 at R'
    rw [hamb_final_mod hC h.hamb.onP h.hamb.dbl h.hamb.ord (by unfold Cfg.hC0 at hB; exact hB) hNC hN1
      hc.n_odd (Nat.mod_mod _ _)] at R'
    rw [hL] at R'
    exact R'
  refine WP.mono (hfixS_ok hc hC hst hsrc1 hsrc2 hkt hk1 lt hG hGn hG2 hR) fun t' ⟨kf, uf, lf, rf⟩ => ?_
  have UW' := (UW.trans uf).cover fun w hw => by
    rcases List.mem_append.mp hw with hw | hw
    · exact ⟨w, hw, Nat.le_refl _, Nat.le_refl _⟩
    · exact hcoverF w hw
  have Ft := F.unch h7 hnw ((fixedOk_slWkP h7 (by decide)).append (fixedOk_slW (by decide))) UW'
  refine ⟨((ku.mono (by simp [powClob, VG.Proof.Mont.Arm.clob])).trans rk).trans
    (kf.mono (by simp [powClob, VG.Proof.Mont.Arm.clob])), UW', modP_of hc Ft.mp, lf, rf ?_⟩
  by_cases hx : k = k1 ∨ k = c.C.n + k1 ∨ k = c.C.n - k1
  · exact .inr hx
  · refine .inl ?_
    simp only [not_or] at hx
    obtain hd' := hsafe k hkl hx.1 hx.2.1 hx.2.2
    have e2 : K.J * K.w * 2 = K.w * 2 * K.J := by rw [Nat.mul_assoc, Nat.mul_comm]
    have hHe : hHi (k % c.C.n + c.hC0 (K.w * 2 * K.J)) K.w 2 K.J 0 = 2 * ((k % c.C.n : Nat) : Int) - c.C.n :=
      hHi_zero_eq' hkn (by rw [e2]; exact hNC) hc.n_odd (by rw [e2]; exact hN1) (by rw [e2]; rfl)
    rw [SGood, hHe]
    refine fun hdv => hd' (dvd_of_dvd_two' hc.n_odd ?_)
    have : 2 * (((k % c.C.n : Nat) : Int) - hDig (k % c.C.n + c.hC0 (K.w * 2 * K.J)) K.w 2 0 0) =
        (2 * ((k % c.C.n : Nat) : Int) - c.C.n - 2 * hDig (k % c.C.n + c.hC0 (K.w * 2 * K.J)) K.w 2 0 0) + c.C.n := by
      omega_using []
    rw [this]
    exact Int.dvd_add hdv (Int.dvd_refl _)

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
but for `k mod n` one of `k₁` and `n - k₁`, where its first digit `d`
is `k` only for `k₁` (`lo`), and `k - n` only for `n - k₁` (`hi`): `n ∤ k mod n - d`. -/
theorem safe62 {n c0 k1 L : Nat} (hn : 1366 ≤ n) (hL : 2 ^ L ≤ 2 * n) (hk1 : 1 ≤ k1) (hk1' : k1 < 1366)
    (h2 : 2 ^ L ≤ 2 * n - k1)
    (lo : ∀ k < 1366, k ≠ k1 → hDig (k + c0) 6 2 0 0 ≠ (k : Int))
    (hi : ∀ j < 1366, j ≠ k1 - 1 → hDig (n - 1 - j + c0) 6 2 0 0 ≠ ((n - 1 - j : Nat) : Int) - n) :
    ∀ k < 2 ^ L, k ≠ k1 → k ≠ n + k1 → k ≠ n - k1 →
      ¬ (n : Int) ∣ (((k % n : Nat) : Int) - hDig (k % n + c0) 6 2 0 0) := by
  intro k hk a1 a4 a2
  have hk2 : k < 2 * n := Nat.lt_of_lt_of_le hk hL
  have hm : k % n = k ∨ (n ≤ k ∧ k % n = k - n) := by
    by_cases h : k < n
    · exact .inl (Nat.mod_eq_of_lt h)
    · exact .inr ⟨Nat.le_of_not_lt h,
        by rw [Nat.mod_eq_sub_mod (Nat.le_of_not_lt h), Nat.mod_eq_of_lt (show k - n < n by omega)]⟩
  have hkn : k % n < n := Nat.mod_lt _ (by omega)
  generalize k % n = r at hm hkn ⊢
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

end


end VG.Proof.Ecdsa.Arm
