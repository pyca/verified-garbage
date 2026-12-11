module

public import VerifiedGarbage.Proof.Ecdsa.RISCV64.CombH.Main
public import VerifiedGarbage.Proof.Ecdsa.RISCV64.Joint.Table
public import VerifiedGarbage.Proof.Ecdsa.RISCV64.P384.MulFn
public import VerifiedGarbage.Proof.P384.HComb
import VerifiedGarbage.Proof.Framework.RISCV64.Exec
import VerifiedGarbage.Proof.Weierstrass.RISCV64.Ladder
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Weierstrass.Words
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Ecdh.RISCV64.Bytes
import VerifiedGarbage.Proof.Framework.Apart

/-!
# Hamburg's comb on RISC-V over P-384: the body

`vg_p384_mul_g`'s body, as `Proof/Ecdsa/RISCV64/CombH/Main.lean` proves the
four-word curves', from its lemmas that do not depend on the words (the comb
and bit of a step, the teeth, Horner's rule, the accumulator, the carries).
What differs:

* The scan: a table's 64 entries of 96 bytes pass offset 2047, so quadword `q`
  of the entry is selected among four groups of 16 (`tree_ok` over bits 0 to
  3, at `a0` and at `a7` set to `a0` plus 16, 32 and 48 entries), the pairs
  by bit 4 and the two by bit 5 (`scanWord_ok`).
* `B`, seven words at `KC`, past 2047, which the window reads and the sum
  writes by `ldAt` and `sdAt`.
* The rows are `6144` bytes, `4096 c + 2048 c` (`row_ok`).
* The six-word slots, P-384's field and form (Algorithms 5 and 4, `b` at
  slot 40), and the table of 28 combs.
-/

@[expose] public section

-- `p`, below `2^384`, is evaluated.
set_option exponentiation.threshold 512

namespace VG.Proof.Ecdsa.RISCV64.P384.Comb

open VG.Proof.Ecdsa.RISCV64.Comb (upd_keep wp_and wp_sra pick_mask wp_pick mod_two_pow_succ' tree_ok wp_sllReg
  wp_xori mask_bit maskOfBit_ok masks_ok)
open VG.Proof.Ecdsa.RISCV64.CombH (hCmb hRnd hCmb_lt hRnd_le pos_ok horner_ok lowOf teeth_eq idx_fact top_fact
  hAcc hBefore hAcc_before hAcc_dbl hBefore_add hAcc_first hAcc_zero carry_step eval_eq_ofNat bv_of bv_shl ite_t ite_f
  funnel_bit wp_mul le_two_pow)

/-! ## The scan of a table's entries -/

section

open VG VG.RISCV64 VG.RISCV64.Steps VG.Impl.Ecdsa.RISCV64.Comb VG.Proof.Mont
open VG.Proof.Weierstrass.RISCV64 (maskOf WsReg sd_ws)
open VG.Impl.Ecdsa.RISCV64 (DX)
open VG.Proof.Ecdsa.RISCV64.Joint (wp_addAt)

/-- The address of quadword `q` of entry `e` of the row at `T`. -/
abbrev entAddr (T : Addr) (q e : Nat) : Addr := T + BitVec.ofNat 64 (8 * q + 96 * e)

/-- What the scan needs of the row at `a0`: each quadword `q` of its 64
entries aligned and readable. -/
structure RowOk (s : State) (q : Nat) : Prop where
  ent : ∀ e < 64, (entAddr (s.gpr .a0) q e).toNat % 8 = 0 ∧ InRegions (s.rd ++ s.wr) (entAddr (s.gpr .a0) q e) 8

/-- The registers apart from those of the masks and the bases. -/
theorem treeRegs_ne : ∀ (b : Reg), b = .a0 ∨ b = .a7 → ∀ r ∈ treeRegs, r ≠ b ∧ ∀ c < 4, r ≠ maskReg c := by
  intro b hb r hr
  simp only [treeRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
  refine ⟨?_, fun c hc => ?_⟩
  · rcases hb with rfl | rfl <;> rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · have : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by omega_using [hc]
    rcases this with rfl | rfl | rfl | rfl <;>
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Quadword `q` of entry `t % 64` of the row at `a0`, by the masks of
`t`'s bits, to `D`'s word `q`. -/
theorem scanWord_ok {s : State} {base : Addr} (hw : WsReg s base) {q t : Nat} (hq : q < 12)
    (hm : ∀ c < 6, s.gpr (maskReg c) = maskOf (t.testBit c)) (hr : RowOk s q) :
    WP isa (.block (Impl.Ecdsa.RISCV64.Comb.Cfg.scanWord Impl.Ecdsa.RISCV64.p384 q)) s fun s' =>
      s'.mem = s.mem.writeW (off base (Impl.Ecdsa.RISCV64.p384.sl DX + 8 * q))
        (s.mem.readW (entAddr (s.gpr .a0) q (t % 64)) 64) ∧
      Keep (treeRegs ++ ([.a7] : List Reg)) s s' := by
  have heb : Impl.Ecdsa.RISCV64.Comb.Cfg.eb Impl.Ecdsa.RISCV64.p384 = 96 := rfl
  have hDX : Impl.Ecdsa.RISCV64.p384.sl DX = 880 := rfl
  unfold Impl.Ecdsa.RISCV64.Comb.Cfg.scanWord
  simp only [show ¬ (Impl.Ecdsa.RISCV64.p384.n = 4) from by decide, ↓reduceIte]
  rw [heb, hDX, VG.Proof.Weierstrass.RISCV64.sdAt_lo (by omega_using [hq])]
  simp only [List.append_assoc, show 16 * 96 = 1536 from rfl, show 32 * 96 = 3072 from rfl,
    show 48 * 96 = 4608 from rfl]
  have hne := treeRegs_ne
  obtain hmk : ∀ {s₁ : State} {rs : List Reg}, Keep rs s s₁ → (∀ c < 6, maskReg c ∉ rs) →
      ∀ c < 6, s₁.gpr (maskReg c) = maskOf (t.testBit c) := fun k h c hc => by rw [k.gpr (h c hc)]; exact hm c hc
  obtain mr : ∀ c < 6, maskReg c ∉ treeRegs ++ ([.a7] : List Reg) := by
    intro c hc
    have : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 := by omega_using [hc]
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  obtain mr' : ∀ {rs : List Reg}, (∀ r ∈ rs, r ∈ treeRegs ++ ([.a7] : List Reg)) → ∀ c < 6, maskReg c ∉ rs :=
    fun h c hc hm' => mr c hc (h _ hm')
  obtain hgrp : ∀ {s₁ : State} (g : Nat), g < 4 → s₁.gpr .a0 = s.gpr .a0 → s₁.rd = s.rd → s₁.wr = s.wr →
      (g = 0 ∨ s₁.gpr .a7 = s.gpr .a0 + BitVec.ofNat 64 (1536 * g)) →
      ∀ e < 16, ((if g = 0 then s₁.gpr .a0 else s₁.gpr .a7) + BitVec.ofNat 64 (8 * q + 96 * e)).toNat % 8 = 0 ∧
        InRegions (s₁.rd ++ s₁.wr) ((if g = 0 then s₁.gpr .a0 else s₁.gpr .a7) + BitVec.ofNat 64 (8 * q + 96 * e)) 8 ∧
        (if g = 0 then s₁.gpr .a0 else s₁.gpr .a7) + BitVec.ofNat 64 (8 * q + 96 * e) =
          entAddr (s.gpr .a0) q (16 * g + e) := by
    intro s₁ g hg h0 hrd hwr h7 e he
    obtain hx : (if g = 0 then s₁.gpr .a0 else s₁.gpr .a7) + BitVec.ofNat 64 (8 * q + 96 * e) =
        entAddr (s.gpr .a0) q (16 * g + e) := by
      by_cases hg0 : g = 0
      · subst hg0; simp only [↓reduceIte, h0, entAddr, Nat.mul_zero, Nat.zero_add]
      · simp only [hg0, ↓reduceIte]
        rcases h7 with h7 | h7
        · exact absurd h7 hg0
        · rw [h7, BitVec.add_assoc, BitVec.ofNat_add_ofNat, entAddr]; congr 2; omega_using []
    rw [hx, hrd, hwr]
    exact ⟨(hr.ent _ (by omega_using [hg, he])).1, (hr.ent _ (by omega_using [hg, he])).2, rfl⟩
  -- Group 0, at `a0`.
  refine WP.block_append (WP.mono (tree_ok .a0 96 t 4 (8 * q) .t0 [.t1, .t2, .t3, .t4, .t5, .t6] s (by decide)
    (by decide) (hne .a0 (.inl rfl)) (fun c hc => hm c (by omega_using [hc])) (by omega_using [hq])
    (fun e he => by
      have := hgrp (s₁ := s) 0 (by decide) rfl rfl rfl (.inl rfl) e he
      simp only [↓reduceIte] at this
      exact ⟨this.1, this.2.1⟩)) fun s₁ ⟨v₁, k₁, m₁⟩ => ?_)
  obtain e0₁ : s₁.gpr .a0 = s.gpr .a0 := by exact k₁.gpr (by decide)
  have v₁' : s₁.gpr .t0 = s.mem.readW (entAddr (s.gpr .a0) q (t % 16)) 64 := v₁
  -- Group 1, at `a0 + 1536`.
  refine wp_addAt (v := 1536) (by decide) fun s₂ u₂ => ?_
  obtain k₂ := upd_keep u₂
  obtain a7₂ : s₂.gpr .a7 = s.gpr .a0 + BitVec.ofNat 64 (1536 * 1) := by rw [u₂.gpr, e0₁]
  obtain e0₂ : s₂.gpr .a0 = s.gpr .a0 := by rw [u₂.other .a0 (by decide), e0₁]
  obtain rd₂ : s₂.rd = s.rd := by rw [k₂.2.1, k₁.2.1]
  obtain wr₂ : s₂.wr = s.wr := by rw [k₂.2.2, k₁.2.2]
  obtain hm₂ := hmk (k₁.trans k₂) (mr' (by simp [treeRegs]))
  refine WP.block_append (WP.mono (tree_ok .a7 96 t 4 (8 * q) .t1 [.t2, .t3, .t4, .t5, .t6] s₂ (by decide)
    (by decide) (fun r hr => hne .a7 (.inr rfl) r (by simp only [treeRegs]; exact List.mem_cons_of_mem _ hr))
    (fun c hc => hm₂ c (by omega_using [hc])) (by omega_using [hq])
    (fun e he => by
      have := hgrp 1 (by decide) e0₂ rd₂ wr₂ (.inr a7₂) e he
      simp only [show (1 : Nat) ≠ 0 from by decide, ↓reduceIte] at this
      exact ⟨this.1, this.2.1⟩)) fun s₃ ⟨v₃, k₃, m₃⟩ => ?_)
  obtain g1 := hgrp 1 (by decide) e0₂ rd₂ wr₂ (.inr a7₂) (t % 16) (Nat.mod_lt _ (by decide))
  simp only [show (1 : Nat) ≠ 0 from by decide, ↓reduceIte] at g1
  obtain m₂ : s₂.mem = s.mem := by rw [u₂.mem, m₁]
  rw [g1.2.2, m₂] at v₃
  -- Entries `0 … 31`, by bit 4.
  obtain a5₃ : s₃.gpr (maskReg 4) = maskOf (t.testBit 4) := by rw [k₃.gpr (by decide)]; exact hm₂ 4 (by decide)
  obtain t0₃ : s₃.gpr .t0 = s.mem.readW (entAddr (s.gpr .a0) q (t % 16)) 64 := by
    rw [k₃.gpr (by decide), u₂.other .t0 (by decide), v₁']
  refine wp_pick (by decide) (by decide) a5₃ fun s₄ v₄ k₄ m₄ => ?_
  rw [t0₃, v₃] at v₄
  obtain e0₄ : s₄.gpr .a0 = s.gpr .a0 := by rw [k₄.gpr (by decide), k₃.gpr (by decide), e0₂]
  -- Group 2, at `a0 + 3072`.
  refine wp_addAt (v := 3072) (by decide) fun s₅ u₅ => ?_
  obtain a7₅ : s₅.gpr .a7 = s.gpr .a0 + BitVec.ofNat 64 (1536 * 2) := by rw [u₅.gpr, e0₄]
  obtain e0₅ : s₅.gpr .a0 = s.gpr .a0 := by rw [u₅.other .a0 (by decide), e0₄]
  obtain rd₅ : s₅.rd = s.rd := by rw [u₅.rd, k₄.2.1, k₃.2.1, rd₂]
  obtain wr₅ : s₅.wr = s.wr := by rw [u₅.wr, k₄.2.2, k₃.2.2, wr₂]
  obtain K₅ : Keep (treeRegs ++ ([.a7] : List Reg)) s s₅ :=
    (((k₁.trans k₂).trans k₃).trans (k₄.trans (upd_keep u₅))).mono (by simp [treeRegs])
  obtain hm₅ := hmk K₅ mr
  obtain m₅ : s₅.mem = s.mem := by rw [u₅.mem, m₄, m₃, m₂]
  refine WP.block_append (WP.mono (tree_ok .a7 96 t 4 (8 * q) .t1 [.t2, .t3, .t4, .t5, .t6] s₅ (by decide)
    (by decide) (fun r hr => hne .a7 (.inr rfl) r (by simp only [treeRegs]; exact List.mem_cons_of_mem _ hr))
    (fun c hc => hm₅ c (by omega_using [hc])) (by omega_using [hq])
    (fun e he => by
      have := hgrp 2 (by decide) e0₅ rd₅ wr₅ (.inr a7₅) e he
      simp only [show (2 : Nat) ≠ 0 from by decide, ↓reduceIte] at this
      exact ⟨this.1, this.2.1⟩)) fun s₆ ⟨v₆, k₆, m₆⟩ => ?_)
  obtain g2 := hgrp 2 (by decide) e0₅ rd₅ wr₅ (.inr a7₅) (t % 16) (Nat.mod_lt _ (by decide))
  simp only [show (2 : Nat) ≠ 0 from by decide, ↓reduceIte] at g2
  rw [g2.2.2, m₅] at v₆
  -- Group 3, at `a0 + 4608`.
  obtain e0₆ : s₆.gpr .a0 = s.gpr .a0 := by rw [k₆.gpr (by decide), e0₅]
  refine wp_addAt (v := 4608) (by decide) fun s₇ u₇ => ?_
  obtain a7₇ : s₇.gpr .a7 = s.gpr .a0 + BitVec.ofNat 64 (1536 * 3) := by rw [u₇.gpr, e0₆]
  obtain e0₇ : s₇.gpr .a0 = s.gpr .a0 := by rw [u₇.other .a0 (by decide), e0₆]
  obtain rd₇ : s₇.rd = s.rd := by rw [u₇.rd, k₆.2.1, rd₅]
  obtain wr₇ : s₇.wr = s.wr := by rw [u₇.wr, k₆.2.2, wr₅]
  obtain K₇ : Keep (treeRegs ++ ([.a7] : List Reg)) s s₇ := ((K₅.trans k₆).trans (upd_keep u₇)).mono (by simp [treeRegs])
  obtain hm₇ := hmk K₇ mr
  obtain m₇ : s₇.mem = s.mem := by rw [u₇.mem, m₆, m₅]
  refine WP.block_append (WP.mono (tree_ok .a7 96 t 4 (8 * q) .t2 [.t3, .t4, .t5, .t6] s₇ (by decide)
    (by decide) (fun r hr => hne .a7 (.inr rfl) r (by
      simp only [treeRegs]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr)))
    (fun c hc => hm₇ c (by omega_using [hc])) (by omega_using [hq])
    (fun e he => by
      have := hgrp 3 (by decide) e0₇ rd₇ wr₇ (.inr a7₇) e he
      simp only [show (3 : Nat) ≠ 0 from by decide, ↓reduceIte] at this
      exact ⟨this.1, this.2.1⟩)) fun s₈ ⟨v₈, k₈, m₈⟩ => ?_)
  obtain g3 := hgrp 3 (by decide) e0₇ rd₇ wr₇ (.inr a7₇) (t % 16) (Nat.mod_lt _ (by decide))
  simp only [show (3 : Nat) ≠ 0 from by decide, ↓reduceIte] at g3
  rw [g3.2.2, m₇] at v₈
  -- Entries `32 … 63`, by bit 4, then all by bit 5.
  obtain a5₈ : s₈.gpr (maskReg 4) = maskOf (t.testBit 4) := by rw [k₈.gpr (by decide)]; exact hm₇ 4 (by decide)
  obtain t1₈ : s₈.gpr .t1 = s₆.gpr .t1 := by rw [k₈.1 .t1 (by decide), u₇.other .t1 (by decide)]
  refine wp_pick (by decide) (by decide) a5₈ fun s₉ v₉ k₉ m₉ => ?_
  rw [t1₈, v₆, v₈] at v₉
  obtain a6₉ : s₉.gpr (maskReg 5) = maskOf (t.testBit 5) := by
    rw [k₉.gpr (by decide), k₈.gpr (by decide)]; exact hm₇ 5 (by decide)
  refine wp_pick (by decide) (by decide) a6₉ fun s₁₀ v₁₀ k₁₀ m₁₀ => ?_
  obtain t0₉ : s₉.gpr .t0 = s₆.gpr .t0 := by
    rw [k₉.1 .t0 (by decide), k₈.1 .t0 (by decide), u₇.other .t0 (by decide)]
  obtain t0₆ : s₆.gpr .t0 = s₄.gpr .t0 := by rw [k₆.gpr (by decide), u₅.other .t0 (by decide)]
  rw [t0₉, t0₆, v₄, v₉] at v₁₀
  -- The store.
  obtain K₁₀ : Keep (treeRegs ++ ([.a7] : List Reg)) s s₁₀ :=
    ((((K₇.trans k₈).trans k₉).trans k₁₀)).mono (by simp [treeRegs])
  obtain hw₁₀ : WsReg s₁₀ base := ⟨by rw [K₁₀.gpr (by decide), hw.s0], by rw [K₁₀.2.2]; exact hw.wr, hw.nowrap, hw.al⟩
  refine sd_ws hw₁₀ (by omega_using [hq]) (by omega_using []) fun s₁₁ u₁₁ => WP.block_nil ⟨?_, ?_⟩
  · have hE : ∀ x y, x = y → s.mem.readW (entAddr (s.gpr .a0) q x) 64 = s.mem.readW (entAddr (s.gpr .a0) q y) 64 :=
      fun x y h => by rw [h]
    rw [u₁₁.mem, m₁₀, m₉, m₈, m₇, v₁₀]
    congr 1
    rw [show 64 = 2 ^ (5 + 1) from rfl, mod_two_pow_succ' t 5, show 2 ^ 5 = 2 ^ (4 + 1) from rfl,
      mod_two_pow_succ' t 4]
    by_cases h5 : t.testBit 5 <;> by_cases h4 : t.testBit 4 <;>
      simp only [h5, h4, ↓reduceIte, Bool.false_eq_true] <;> exact hE _ _ (by simp only [Nat.reducePow]; omega_using [])
  · exact ⟨fun r hr => by rw [u₁₁.gpr, K₁₀.gpr hr], by rw [u₁₁.rd, K₁₀.2.1], by rw [u₁₁.wr, K₁₀.2.2]⟩

end


/-! ## The window and the digit -/

section

open VG VG.RISCV64 VG.RISCV64.Steps VG.Impl.Ecdsa.RISCV64 VG.Impl.Weierstrass.RISCV64 VG.Proof.Mont
open VG.Proof.Weierstrass.RISCV64 (maskOf WsReg sd_ws)
open VG.Proof.X25519.RISCV64 (Rest)

/-- The shift of the high word. -/
theorem shamt_eq' : ∀ a < 6, ∀ r < 64,
    (BitVec.ofNat 64 (64 * a + r) ^^^ BitVec.ofInt 64 63).toNat % 64 = 63 - r := by
  decide

theorem shamt_eq {p : Nat} (hp : p < 384) : (BitVec.ofNat 64 p ^^^ BitVec.ofInt 64 63).toNat % 64 = 63 - p % 64 := by
  have := shamt_eq' (p / 64) (by omega_using [hp]) (p % 64) (Nat.mod_lt _ (by decide))
  rwa [Nat.div_add_mod] at this

/-- Bit `b < 13` of `t6` is bit `p + b` of the five words at `KC`, for `p`
in `t0`. -/
theorem window_ok {s : State} {base : Addr} (hw : WsReg s base) {p : Nat} (hp : p < 384)
    (h0 : s.gpr .t0 = BitVec.ofNat 64 p) :
    WP isa (.block (Impl.Ecdsa.RISCV64.CombH.Cfg.window p384)) s fun s' =>
      (∀ b < 13, (s'.gpr .t6).getLsbD b = (wordsVal s.mem base 2272 7).testBit (p + b)) ∧
        Rest [.t1, .t2, .t3, .t4, .t6] s s' ∧ s'.mem = s.mem := by
  have hn := hw.nowrap
  have hal := hw.al
  obtain hq : p / 64 ≤ 5 := by omega_using [hp]
  rw [Impl.Ecdsa.RISCV64.CombH.Cfg.window, show p384.sl Comb.KC = 2272 from rfl]
  simp only [List.cons_append, List.nil_append, List.append_assoc]
  refine wp_srl (by decide) fun s₃ u₃ => wp_sll (by decide) fun s₄ u₄ => wp_add fun s₅ u₅ => ?_
  obtain e₅' : s₅.gpr .t1 = base + BitVec.ofNat 64 (8 * (p / 64)) := by
    rw [u₅.gpr, u₄.gpr, u₄.other .s0 (by decide), u₃.gpr, u₃.other .s0 (by decide), hw.s0, h0]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
      Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.reducePow]
    rw [Nat.mod_eq_of_lt (by omega_using [hp] : p < 18446744073709551616),
      Nat.mod_eq_of_lt (by omega_using [hp] : p / 64 * 8 < 18446744073709551616),
      Nat.mod_eq_of_lt (by omega_using [hp] : 8 * (p / 64) < 18446744073709551616)]
    omega_using []
  obtain e₅ : ∀ d, s₅.gpr .t1 + BitVec.ofNat 64 d = off base (d + 8 * (p / 64)) := by
    intro d
    rw [e₅', BitVec.add_assoc, BitVec.ofNat_add_ofNat, off, Nat.add_comm]
  obtain r₅ : Rest [.t1] s s₅ :=
    (u₃.rest (by decide)).trans ((u₄.rest (by decide)).trans (u₅.rest (by decide)))
  obtain m₅ : s₅.mem = s.mem := by rw [u₅.mem, u₄.mem, u₃.mem]
  obtain inr : ∀ d, d + 8 ≤ 8192 → InRegions (s₅.rd ++ s₅.wr) (off base d) 8 := fun d hd =>
    ⟨_, List.mem_append_right _ (r₅.wr ▸ hw.wr), Offset.contains_base base hd (by omega_using [hd])⟩
  obtain alg : ∀ d, d % 8 = 0 → d < 8192 → (off base d).toNat % 8 = 0 := fun d h8 hd => by
    simp only [off]; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega_using [hal, h8]
  refine VG.Proof.Weierstrass.RISCV64.wp_ldAt (by omega_using []) (e₅ 2272) (alg _ (by omega_using []) (by omega_using [hq]))
    (inr _ (by omega_using [hq])) fun s₆ u₆ => ?_
  refine VG.Proof.Weierstrass.RISCV64.wp_ldAt (by omega_using []) (by rw [u₆.other .t1 (by decide)]; exact e₅ 2280)
    (alg _ (by omega_using []) (by omega_using [hq])) (by rw [u₆.rd, u₆.wr]; exact inr _ (by omega_using [hq]))
    fun s₇ u₇ => ?_
  refine VG.Proof.Weierstrass.RISCV64.wp_srlReg fun s₈ u₈ => Comb.wp_xori (by decide) fun s₉ u₉ => ?_
  refine wp_sll (by decide) fun s₁₀ u₁₀ => Comb.wp_sllReg fun s₁₁ u₁₁ => wp_or fun s₁₂ u₁₂ => WP.block_nil ⟨?_, ?_, ?_⟩
  · have t0₈ : s₈.gpr .t0 = BitVec.ofNat 64 p := by
      rw [u₈.other .t0 (by decide), u₇.other .t0 (by decide), u₆.other .t0 (by decide), u₅.other .t0 (by decide),
        u₄.other .t0 (by decide), u₃.other .t0 (by decide)]
      exact h0
    obtain sh : (s₉.gpr .t4).toNat % 64 = 63 - p % 64 := by
      rw [u₉.gpr, t0₈]; exact shamt_eq hp
    obtain sh7 : (s₇.gpr .t0).toNat % 64 = p % 64 := by
      rw [u₇.other .t0 (by decide), u₆.other .t0 (by decide), u₅.other .t0 (by decide), u₄.other .t0 (by decide),
        u₃.other .t0 (by decide), h0, BitVec.toNat_ofNat]
      omega_using []
    rw [u₁₂.gpr, u₁₁.gpr, u₁₁.other .t2 (by decide), u₁₀.gpr, u₁₀.other .t2 (by decide),
      u₁₀.other .t4 (by decide), sh, u₉.other .t2 (by decide), u₉.other .t3 (by decide), u₈.gpr,
      u₈.other .t3 (by decide), sh7, u₇.gpr, u₇.other .t2 (by decide), u₆.gpr, u₆.mem, m₅]
    intro i hi
    rw [funnel_bit _ _ (by omega_using []) (by omega_using [hi])]
    rw [← VG.Proof.Weierstrass.RISCV64.testBit_wordsVal s.mem base 7 2272 (p + i) (by omega_using [hp, hi])]
    by_cases h : p % 64 + i < 64
    · simp only [h, ↓reduceIte]
      rw [show (p + i) / 64 = p / 64 by omega_using [h], show (p + i) % 64 = p % 64 + i by omega_using [h],
        ← BitVec.testBit_toNat]
    · simp only [h, ↓reduceIte]
      rw [show (p + i) / 64 = p / 64 + 1 by omega_using [hi, h],
        show (p + i) % 64 = p % 64 + i - 64 by omega_using [hi, h], ← BitVec.testBit_toNat,
        show 2272 + 8 * (p / 64 + 1) = 2280 + 8 * (p / 64) by omega_using []]
  · exact (r₅.mono (by decide)).trans ((u₆.rest (by decide)).trans ((u₇.rest (by decide)).trans
      ((u₈.rest (by decide)).trans ((u₉.rest (by decide)).trans ((u₁₀.rest (by decide)).trans
        ((u₁₁.rest (by decide)).trans (u₁₂.rest (by decide))))))))
  · rw [u₁₂.mem, u₁₁.mem, u₁₀.mem, u₉.mem, u₈.mem, u₇.mem, u₆.mem, m₅]


/-- The digit of the window in `t6`: the entry's number in `t2`, the top
tooth's mask in `PT`'s first word. -/
theorem digit_ok {s : State} {base : Addr} (hw : WsReg s base) :
    WP isa (.block (Impl.Ecdsa.RISCV64.CombH.Cfg.digit p384)) s fun s' =>
      s'.gpr .t2 = BitVec.ofNat 64 (if (s.gpr .t6).getLsbD 12 then lowOf (s.gpr .t6) else 63 - lowOf (s.gpr .t6)) ∧
      word s'.mem base 1504 = maskOf (!(s.gpr .t6).getLsbD 12) ∧
      Outside base 1504 8 s.mem s'.mem ∧ Rest [.t1, .t2, .t3, .t4] s s' := by
  have hn := hw.nowrap
  rw [Impl.Ecdsa.RISCV64.CombH.Cfg.digit, show p384.sl PT = 1504 from rfl,
    VG.Proof.Weierstrass.RISCV64.sdAt_lo (by decide)]
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  refine WP.block_append (WP.mono (horner_ok 6 0 (by decide)) fun s₁ ⟨v₁, r₁, m₁⟩ => ?_)
  refine wp_srl (by decide) fun s₂ u₂ => wp_andi (by decide) fun s₃ u₃ => wp_subi (imm := 1) (by decide) fun s₄ u₄ => ?_
  obtain hw₄ : WsReg s₄ base := hw.of_rest (((r₁.mono (ws' := [.t1, .t2, .t3]) (by decide)).trans
    ((u₂.rest (ws := [.t1, .t2, .t3]) (by decide)).trans ((u₃.rest (by decide)).trans (u₄.rest (by decide))))))
  obtain a4 : s₄.gpr .t3 = maskOf (!(s.gpr .t6).getLsbD 12) := by
    rw [u₄.gpr, u₃.gpr, u₂.gpr, r₁.gpr .t6 (by decide), show BitVec.ofInt 64 1 = 1 from rfl,
      VG.Proof.Weierstrass.RISCV64.and1, ← BitVec.testBit_toNat, top_fact]
  refine sd_ws hw₄ (d := 1504) (by decide) (by decide) fun s₅ u₅ => ?_
  refine wp_srl (by decide) fun s₆ u₆ => wp_xor fun s₇ u₇ => WP.block_nil ⟨?_, ?_, ?_, ?_⟩
  · have hl : lowOf (s.gpr .t6) < 64 :=
      VG.Proof.Weierstrass.hornerS_lt (fun _ => Bool.toNat_le _) 2 0 6
    rw [u₇.gpr, u₆.gpr, u₆.other .t2 (by decide), u₅.gpr, a4, u₄.other .t2 (by decide),
      u₃.other .t2 (by decide), u₂.other .t2 (by decide), v₁]
    exact idx_fact _ hl _
  · rw [u₇.mem, u₆.mem, u₅.mem, word_writeW_self, a4]
  · rw [u₇.mem, u₆.mem, u₅.mem, u₄.mem, u₃.mem, u₂.mem, m₁]; exact writeW_outside _ _ _ (by omega_using [])
  · exact (r₁.mono (by decide)).trans ((u₂.rest (by decide)).trans ((u₃.rest (by decide)).trans
      ((u₄.rest (by decide)).trans (((u₅.rest []).mono (by decide)).trans ((u₆.rest (by decide)).trans (u₇.rest (by decide)))))))

end

/-! ## The table and the entry -/

section

open VG VG.RISCV64 VG.RISCV64.Steps VG.Impl.Ecdsa.RISCV64.Comb VG.Proof.Mont VG.Impl.Ecdsa.RISCV64
open VG.Impl.Weierstrass.RISCV64
open VG.Proof.Weierstrass.RISCV64 (maskOf WsReg copy_ok)
open VG.Proof.Weierstrass (Unch hIdx hTop combAt)
open VG.Proof.X25519.RISCV64 (Rest)

/-- A six-word curve's code, with the field `F`: P-384's slots. -/
abbrev c6 (F : Field) : Cfg := { p384 with FP := F }

/-- What the comb needs of the table of `J` rows of words `words` at `T`,
for the working space at `base`. -/
structure TabH (J : Nat) (words : List (BitVec 64)) (s : State) (base T : Addr) : Prop where
  held : ∀ i < 768 * J, s.mem.readW (T + BitVec.ofNat 64 (8 * i)) 64 = words.getD i 0
  al : T.toNat % 64 = 0
  rd : (⟨T, 6144 * J⟩ : Region) ∈ s.rd
  fit : T.toNat + 6144 * J ≤ 2 ^ 64
  far : ∀ d < 6144 * J, 8192 ≤ ofs base (T + BitVec.ofNat 64 d)

/-- Memory changed only in the working space keeps the table. -/
theorem TabH.of_mem {J words} {s s' : State} {base T : Addr} (h : TabH J words s base T) (hrd : s'.rd = s.rd)
    (hm : ∀ x, 8192 ≤ ofs base x → s'.mem x = s.mem x) : TabH J words s' base T where
  held i hi := by
    rw [← h.held i hi]
    refine Mem.readW_congr fun b hb => hm _ ?_
    rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
    exact h.far _ (by omega_using [hi, hb])
  al := h.al
  rd := hrd ▸ h.rd
  fit := h.fit
  far := h.far

theorem TabH.of_outside {J words} {s s' : State} {base T : Addr} (h : TabH J words s base T) (hrd : s'.rd = s.rd)
    {o n : Nat} (hon : o + n ≤ 8192) (ho : Outside base o n s.mem s'.mem) : TabH J words s' base T :=
  h.of_mem hrd fun x hx => ho x (.inr (by omega_using [hon, hx]))

/-- Memory but the working space keeps the table. -/
theorem TabH.of_unch {J words} {s s' : State} {base T : Addr} (h : TabH J words s base T) (hrd : s'.rd = s.rd)
    {W : List (Nat × Nat)} (hW : ∀ w ∈ W, w.1 + w.2 ≤ 8192) (hu : Unch base W s.mem s'.mem) : TabH J words s' base T :=
  h.of_mem hrd fun x hx => hu.far fun w hw => by have := hW w hw; omega_using [hx, this]

/-- The address of quadword `q` of entry `e` of row `j`. -/
theorem entAddr_row (T : Addr) (j q e : Nat) :
    entAddr (T + BitVec.ofNat 64 (6144 * j)) q e = T + BitVec.ofNat 64 (8 * (j * (64 * (2 * 6)) + e * (2 * 6) + q)) := by
  rw [entAddr, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  congr 2
  omega_using []

/-- What the scan of row `j` needs. -/
theorem rowOk_of_tab {J words} {s : State} {base T : Addr} (h : TabH J words s base T) {j q : Nat} (hj : j < J)
    (hq : q < 12)
    (h0 : s.gpr .a0 = T + BitVec.ofNat 64 (6144 * j)) :
    RowOk s q where
  ent e he := by
    rw [h0, entAddr_row]
    obtain hd : 8 * (j * (64 * (2 * 6)) + e * (2 * 6) + q) + 8 ≤ 6144 * J := by omega_using [hj, hq, he]
    have hf := h.fit
    refine ⟨?_, ⟨_, List.mem_append_left _ h.rd, Offset.contains_base T hd (by omega_using [hd, hf])⟩⟩
    obtain e : (T + BitVec.ofNat 64 (8 * (j * (64 * (2 * 6)) + e * (2 * 6) + q))).toNat =
        T.toNat + 8 * (j * (64 * (2 * 6)) + e * (2 * 6) + q) := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 8 * (j * (64 * (2 * 6)) + e * (2 * 6) + q) <
        2 ^ 64 by omega_using [hd, hf]), Nat.mod_eq_of_lt (by omega_using [hd, hf])]
    have := h.al
    rw [e]
    omega_using [this]

/-- The `2 n` quadwords of entry `t % 64` of row `j` to `D`. -/
theorem scans_ok {J words} {base T : Addr} {j t : Nat} (hj : j < J) : ∀ n ≤ 12, ∀ {s : State}, WsReg s base →
    TabH J words s base T →
    s.gpr .a0 = T + BitVec.ofNat 64 (6144 * j) →
    (∀ c < 6, s.gpr (maskReg c) = maskOf (t.testBit c)) →
    WP isa (.block ((List.range n).flatMap (Cfg.scanWord p384))) s fun s' =>
      (∀ q < n, word s'.mem base (880 + 8 * q) = s.mem.readW (entAddr (s.gpr .a0) q (t % 64)) 64) ∧
      Outside base 880 (8 * n) s.mem s'.mem ∧ Keep (treeRegs ++ ([.a7] : List Reg)) s s'
  | 0, _, s, _, _, _, _ => WP.block_nil ⟨fun q hq => absurd hq (by omega_using []), Outside.refl _ _ _ _, Keep.refl _ _⟩
  | n + 1, hn, s, hw, hT, h0, hm => by
    have hnw := hw.nowrap
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    refine WP.block_append (WP.mono (scans_ok hj n (by omega_using [hn]) hw hT h0 hm) fun s₁ ⟨v₁, O₁, k₁⟩ => ?_)
    obtain ne : ∀ r ∈ [Reg.s0, .a0, .a1, .a2, .a3, .a4, .a5, .a6], r ∉ treeRegs ++ ([.a7] : List Reg) := by decide
    obtain e0 : s₁.gpr .a0 = s.gpr .a0 := k₁.gpr (ne _ (by simp))
    obtain hw₁ : WsReg s₁ base := ⟨by rw [k₁.gpr (ne _ (by simp)), hw.s0], by rw [k₁.2.2]; exact hw.wr, hw.nowrap, hw.al⟩
    obtain hT₁ : TabH J words s₁ base T := hT.of_outside k₁.2.1 (by omega_using [hn]) O₁
    obtain hm₁ : ∀ c < 6, s₁.gpr (maskReg c) = maskOf (t.testBit c) := fun c hc => by
      rw [k₁.gpr (by
        have : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 := by omega_using [hc]
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)]
      exact hm c hc
    refine WP.mono (scanWord_ok hw₁ (q := n) (by omega_using [hn]) hm₁
      (rowOk_of_tab hT₁ hj (by omega_using [hn]) (by rw [e0, h0]))) fun s₂ ⟨m₂, k₂⟩ => ?_
    rw [show p384.sl DX = 880 from rfl, e0] at m₂
    obtain hr : s₁.mem.readW (entAddr (s.gpr .a0) n (t % 64)) 64 = s.mem.readW (entAddr (s.gpr .a0) n (t % 64)) 64 := by
      refine Mem.readW_congr fun b hb => O₁ _ (.inr ?_)
      rw [h0, entAddr_row, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
      have := hT.far (8 * (j * (64 * (2 * 6)) + t % 64 * (2 * 6) + n) + b) (by
        have := Nat.mod_lt t (show 64 > 0 by decide); omega_using [hj, hn, hb])
      omega
    obtain O₂ : Outside base (880 + 8 * n) 8 s₁.mem s₂.mem := by rw [m₂]; exact writeW_outside _ _ _ (by omega_using [hn])
    refine ⟨fun q hq => ?_, ?_, k₁.trans k₂ |>.mono (fun r hr => (List.mem_append.mp hr).elim id id)⟩
    · by_cases hqn : q < n
      · rw [O₂.word (by omega_using [hqn]) (by omega_using [hn, hq]), v₁ q hqn]
      · obtain rfl : q = n := by omega_using [hq, hqn]
        rw [m₂, word_writeW_self, hr]
    · exact (O₁.mono (Nat.le_refl _) (by omega_using [])).trans (O₂.mono (by omega_using []) (by omega_using []))

/-- `x R mod p`. -/
abbrev montOf (p x : Nat) : Nat := x * 2 ^ 384 % p

/-- Quadword `q` of entry `e` of row `j` of a table of `J` rows of 64
entries: the words of `x`, then of `y`, in Montgomery's form. -/
theorem entry_word {J p : Nat} {comb : List (List (Nat × Nat))} (hl : comb.length = J)
    (hh : ∀ j < J, (comb.getD j []).length = 64) {s : State} {base T : Addr}
    (hT : TabH J (Impl.Weierstrass.tcombWords 6 (2 ^ 384) p comb) s base T) {j e q : Nat} (hj : j < J) (he : e < 64)
    (hq : q < 12) :
    s.mem.readW (entAddr (T + BitVec.ofNat 64 (6144 * j)) q e) 64 =
      if q < 6 then Impl.Weierstrass.wordOf (montOf p (combAt comb j e).1) q
      else Impl.Weierstrass.wordOf (montOf p (combAt comb j e).2) (q - 6) := by
  rw [entAddr_row, hT.held _ (by omega_using [hj, he, hq])]
  exact Proof.Weierstrass.tcombWords_getD hl hh hj he hq

/-- The row: `a0 = s4 + 6144 c` for `c` in `t5`. -/
theorem row_ok {s : State} {c : Nat} (hc : c < 2 ^ 32) (h5 : s.gpr .t5 = BitVec.ofNat 64 c) :
    WP isa (.block (Impl.Ecdsa.RISCV64.CombH.Cfg.row p384)) s fun s' =>
      s'.gpr .a0 = s.gpr .s4 + BitVec.ofNat 64 (6144 * c) ∧ Rest [.t0, .t1, .a0] s s' ∧ s'.mem = s.mem := by
  simp only [Impl.Ecdsa.RISCV64.CombH.Cfg.row, show ¬ (p384.n = 4) from by decide, ↓reduceIte]
  refine wp_sll (by decide) fun s₁ u₁ => wp_sll (by decide) fun s₂ u₂ => wp_add fun s₃ u₃ => ?_
  refine wp_add fun s₄ u₄ => WP.block_nil ⟨?_, ?_, ?_⟩
  · rw [u₄.gpr, u₃.other .s4 (by decide), u₂.other .s4 (by decide), u₁.other .s4 (by decide), u₃.gpr,
      u₂.other .t0 (by decide), u₁.gpr, u₂.gpr, u₁.other .t5 (by decide), h5]
    congr 1
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.shiftLeft_eq, Nat.shiftLeft_eq]
    have := hc
    omega_using []
  · exact (u₁.rest (by decide)).trans ((u₂.rest (by decide)).trans ((u₃.rest (by decide)).trans
      (u₄.rest (by decide))))
  · rw [u₄.mem, u₃.mem, u₂.mem, u₁.mem]

/-- The registers the entry's selection writes. -/
abbrev selRegs : List Reg := [.t0, .t1, .t2, .t3, .t4, .t5, .t6, .a0, .a1, .a2, .a3, .a4, .a5, .a6, .a7]

theorem select_eq (F : Field) (nc : Nat) :
    Impl.Ecdsa.RISCV64.CombH.Cfg.select (c6 F) nc = Impl.Ecdsa.RISCV64.CombH.Cfg.select p384 nc := rfl

/-- The entry of step `q` (`s1 = q`, after the decrement), for the comb
`c = hCmb nc q` in round `i = hRnd nc q`, of `B` the seven words at `KC`:
`D` the affine entry `hIdx` of row `c`, in Montgomery's form, with `Z` the one
at `ONEP`, and the mask of the top tooth's complement in `PT`'s first word. -/
theorem select_ok (F : Field) {nc p : Nat} {comb : List (List (Nat × Nat))} (hl : comb.length = nc)
    (hh : ∀ j < nc, (comb.getD j []).length = 64) (hp0 : 0 < p) (hp : p < 2 ^ 384) (hnc : nc ≤ 28)
    {s : State} {base T : Addr} (hw : WsReg s base) {q : Nat} (hq : q < 2 * nc)
    (h1 : s.gpr .s1 = BitVec.ofNat 64 q) (h2 : s.gpr .s4 = T)
    (hT : TabH nc (Impl.Weierstrass.tcombWords 6 (2 ^ 384) p comb) s base T) :
    WP isa (.block (Impl.Ecdsa.RISCV64.CombH.Cfg.select (c6 F) nc)) s fun s' =>
      wordsVal s'.mem base 880 6 = montOf p (combAt comb (hCmb nc q)
        (hIdx (wordsVal s.mem base 2272 7) 7 2 (hCmb nc q) (hRnd nc q))).1 ∧
      wordsVal s'.mem base 928 6 = montOf p (combAt comb (hCmb nc q)
        (hIdx (wordsVal s.mem base 2272 7) 7 2 (hCmb nc q) (hRnd nc q))).2 ∧
      wordsVal s'.mem base 976 6 = wordsVal s.mem base 304 6 ∧
      word s'.mem base 1504 = maskOf (!hTop (wordsVal s.mem base 2272 7) 7 2 (hCmb nc q) (hRnd nc q)) ∧
      Unch base [(880, 144), (1504, 8)] s.mem s'.mem ∧ Rest selRegs s s' := by
  have hn := hw.nowrap
  have hc := hCmb_lt hq
  have hr := hRnd_le nc q
  generalize hB : wordsVal s.mem base 2272 7 = B
  rw [select_eq, Impl.Ecdsa.RISCV64.CombH.Cfg.select]
  simp only [List.append_assoc]
  -- The comb and the bit.
  refine WP.block_append (WP.mono (pos_ok (by omega_using [hnc]) hq h1) fun s₁ ⟨c₁, p₁, r₁, m₁⟩ => ?_)
  obtain hw₁ := hw.of_rest r₁
  -- The window.
  refine WP.block_append (WP.mono (window_ok hw₁ (p := 14 * hCmb nc q + hRnd nc q) (by omega_using [hc, hnc, hr]) p₁)
    fun s₂ ⟨t₂, r₂, m₂⟩ => ?_)
  rw [m₁, hB] at t₂
  obtain hw₂ := hw₁.of_rest r₂
  -- The digit.
  refine WP.block_append (WP.mono (digit_ok hw₂) fun s₃ ⟨t₃, pt₃, O₃, r₃⟩ => ?_)
  obtain ⟨ei, et⟩ := teeth_eq (x := s₂.gpr .t6) (B := B) (c := hCmb nc q) (i := hRnd nc q) t₂
  rw [ei] at t₃
  rw [et] at pt₃
  obtain hw₃ := hw₂.of_rest r₃
  generalize hix : hIdx B 7 2 (hCmb nc q) (hRnd nc q) = ix at t₃
  obtain hix64 : ix < 64 := hix ▸ VG.Proof.Weierstrass.hIdx_lt B 7 2 _ _
  -- The masks.
  refine WP.block_append (WP.mono masks_ok fun s₄ ⟨v₄, r₄, m₄⟩ => ?_)
  obtain hw₄ := hw₃.of_rest r₄
  -- The row.
  obtain c₄ : s₄.gpr .t5 = BitVec.ofNat 64 (hCmb nc q) := by
    rw [r₄.gpr _ (by decide), r₃.gpr _ (by decide), r₂.gpr _ (by decide), c₁]
  obtain e2 : s₄.gpr .s4 = T := by
    rw [r₄.gpr _ (by decide), r₃.gpr _ (by decide), r₂.gpr _ (by decide), r₁.gpr _ (by decide), h2]
  refine WP.block_append (WP.mono (row_ok (by omega_using [hc, hnc]) c₄) fun s₅ ⟨a₅, r₅, m₅⟩ => ?_)
  rw [e2] at a₅
  obtain hw₅ := hw₄.of_rest r₅
  obtain U₅ : Unch base [(1504, 8)] s.mem s₅.mem := by
    rw [m₅, m₄, ← m₁, ← m₂]; exact O₃.unch
  obtain hT₅ : TabH nc (Impl.Weierstrass.tcombWords 6 (2 ^ 384) p comb) s₅ base T := hT.of_unch (by rw [r₅.rd, r₄.rd, r₃.rd, r₂.rd, r₁.rd]) (by simp) U₅
  obtain hm₅ : ∀ c < 6, s₅.gpr (maskReg c) = maskOf (ix.testBit c) := fun c hc => by
    rw [r₅.gpr _ (by
      have : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 := by omega_using [hc]
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> decide), v₄ c hc, t₃, BitVec.getLsbD_ofNat]
    simp only [show c < 64 by omega_using [hc], decide_true, Bool.true_and]
  -- The scans.
  refine WP.block_append (WP.mono (WP.rdwr (scans_ok hc 12 (Nat.le_refl _) hw₅ hT₅ a₅ hm₅))
    fun s₆ ⟨⟨v₆, O₆, k₆⟩, rd₆, wr₆, sp₆⟩ => ?_)
  obtain r₆ : Rest (treeRegs ++ ([.a7] : List Reg)) s₅ s₆ := ⟨k₆.1, rd₆, wr₆, sp₆⟩
  obtain hw₆ := hw₅.of_rest r₆
  -- `Z = 1`.
  refine WP.mono (copy_ok 6 hw₆ (o := 976) (a := 304) (by decide) (by decide) (by decide)
    (by decide) (by decide)) fun s₇ ⟨e₇, r₇, O₇⟩ => ?_
  -- What the slots hold.
  obtain hD : ∀ q' < 12, word s₇.mem base (880 + 8 * q') =
      if q' < 6 then Impl.Weierstrass.wordOf (montOf p (combAt comb (hCmb nc q) ix).1) q'
      else Impl.Weierstrass.wordOf (montOf p (combAt comb (hCmb nc q) ix).2) (q' - 6) := by
    intro q' hq'
    rw [O₇.word (by omega_using [hq']) (by omega_using [hq']), v₆ q' hq', a₅, Nat.mod_eq_of_lt hix64,
      entry_word hl hh hT₅ hc hix64 hq']
  obtain hpx : montOf p (combAt comb (hCmb nc q) ix).1 < 2 ^ 384 := Nat.lt_trans (Nat.mod_lt _ hp0) hp
  obtain hpy : montOf p (combAt comb (hCmb nc q) ix).2 < 2 ^ 384 := Nat.lt_trans (Nat.mod_lt _ hp0) hp
  obtain U₆ : Unch base [(1504, 8), (880, 96)] s.mem s₆.mem := U₅.trans O₆.unch
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine Proof.Weierstrass.wordsVal_of_shifts _ _ _ _ _ hpx fun i hi => ?_
    rw [hD i (by omega_using [hi])]; simp only [show i < 6 from hi, ↓reduceIte]; rfl
  · refine Proof.Weierstrass.wordsVal_of_shifts _ _ _ _ _ hpy fun i hi => ?_
    rw [show 928 + 8 * i = 880 + 8 * (i + 6) by omega_using [], hD (i + 6) (by omega_using [hi])]
    simp only [show ¬ i + 6 < 6 by omega_using [], ↓reduceIte, Nat.add_sub_cancel]; rfl
  · rw [e₇, U₆.wordsVal (by simp) (by omega_using [])]
  · rw [O₇.word (by omega_using []) (by omega_using []), O₆.word (by omega_using []) (by omega_using []), m₅, m₄, pt₃]
  · exact (U₆.trans O₇.unch).cover (by decide)
  · exact (r₁.mono (by decide)).trans ((r₂.mono (by decide)).trans ((r₃.mono (by decide)).trans
      ((r₄.mono (by decide)).trans ((r₅.mono (by decide)).trans ((r₆.mono (by decide)).trans
      (r₇.mono (by decide)))))))

end


/-! ## The negation and the additions -/

section

open VG VG.RISCV64 VG.RISCV64.Steps VG.Impl.Ecdsa.RISCV64.Comb VG.Proof.Mont VG.Impl.Ecdsa.RISCV64
open VG.Impl.Weierstrass VG.Impl.Weierstrass.RISCV64
open VG.Proof.Weierstrass VG.Proof.Weierstrass.RISCV64
open VG.Proof.Ecdsa.RISCV64.P384 (W field_ok unit)
open VG.Proof.X25519.RISCV64 (Rest)
open VG.Spec.Weierstrass (Curve Fe Point)

/-- `y = -y` by the sign's mask in `PT`. -/
theorem negate_ok (F : Field) (hF : FieldOk F) (hk : F.S.k = 6) {s : State} {base : Addr} (hw : WsReg s base)
    (hZ : wordsVal s.mem base 208 6 = 0) (hY : wordsVal s.mem base 928 6 < F.S.m) {c : Bool}
    (hPT : word s.mem base 1504 = maskOf c) :
    WP isa (Impl.Ecdsa.RISCV64.Comb.Cfg.negate (c6 F)) s fun s' =>
      wordsVal s'.mem base 928 6 = (if c then (0 + F.S.m - wordsVal s.mem base 928 6) % F.S.m
        else wordsVal s.mem base 928 6) ∧
      Unch base [(1456, 48), (3712, 384), (928, 48)] s.mem s'.mem ∧ Kp s s' := by
  rw [show Impl.Ecdsa.RISCV64.Comb.Cfg.negate (c6 F) = .seq (subCall F (p384.sl ACC) (p384.sl ZERO) (p384.sl DY))
      (.block ([.load .d .a7 wb (p384.sl PT)] ++ sel p384.n (p384.sl DY) (p384.sl DY) (p384.sl ACC))) from rfl,
    show p384.sl ACC = 1456 from rfl, show p384.sl ZERO = 208 from rfl, show p384.sl DY = 928 from rfl,
    show p384.sl PT = 1504 from rfl, show p384.n = 6 from rfl]
  have hn := hw.nowrap
  refine WP.seq (WP.mono (subCall_ok hF hw (o := 1456) (a := 208) (b := 928)
    (by rw [hk]; decide) (by rw [hk]; decide) (by rw [hk]; decide) (by decide) (by decide) (by decide)
    (by rw [hk, hZ]; exact Nat.lt_of_le_of_lt (Nat.zero_le _) hY) (by rw [hk]; exact hY))
    fun s₁ ⟨K₁, v₁⟩ => ?_)
  rw [hk] at K₁ v₁
  generalize F.S.m = m at v₁ ⊢
  obtain hw₁ := hw.of_kp K₁.kp
  obtain U₁ : Unch base [(1456, 48), (3712, 384)] s.mem s₁.mem := fun x hx => K₁.mem x hx
  rw [List.cons_append, List.nil_append]
  refine ld_ws hw₁ (d := 1504) (by decide) (by decide) fun s₂ u₂ => ?_
  obtain a7 : s₂.gpr .a7 = maskOf c := by
    rw [u₂.gpr, U₁.word (by simp) (by omega_using []), hPT]
  obtain hw₂ := hw₁.of_rest (u₂.rest (ws := [.a7]) (by decide))
  refine WP.mono (sel_ok c 6 hw₂ a7 (o := 928) (a := 928) (b := 1456) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)) fun s₃ ⟨e₃, r₃, O₃⟩ => ⟨?_, ?_, ?_⟩
  · have hacc : wordsVal s₂.mem base 1456 6 = (0 + m - wordsVal s.mem base 928 6) % m := by
      rw [u₂.mem]
      have : wordsVal s₁.mem base 1456 6 = (wordsVal s.mem base 208 6 + m - wordsVal s.mem base 928 6) % m := v₁
      rw [hZ] at this
      exact this
    obtain hy : wordsVal s₂.mem base 928 6 = wordsVal s.mem base 928 6 := by
      rw [u₂.mem]; exact U₁.wordsVal (by simp) (by omega_using [])
    rw [e₃, hacc, hy]
  · have O₃' := O₃; rw [u₂.mem] at O₃'; exact U₁.trans O₃'.unch
  · exact K₁.kp.trans (Kp.of_rest ((u₂.rest (ws := [.a7]) (by decide)).mono (by decide) |>.trans
      (r₃.mono (by decide))) (ws := [.a7, .t0, .t1]) (by decide))


/-- The slots of the additions. -/
abbrev addSl : List Nat :=
  [352, 400, 1984, 736, 784, 832, 880, 928, 976, 1024, 1072, 1120, 1168, 1216, 1264, 1312, 1360, 1408]

theorem addLay : Lay p384.MP' (own 6) (· ∈ addSl) :=
  ⟨by decide, fun x y hx hy => apart_of (n := 8 * 6) (l := addSl) (by decide +kernel) x hx y hy, by decide, by decide⟩

/-- The slot of `b` (`a = -3`) or `3 b`, for the form `f`. -/
def b3At : CombForm → Nat
  | .m3 => 1984
  | _ => 400

theorem slotsOf_a (f : CombForm) : (Impl.Ecdsa.RISCV64.CombH.Cfg.slotsOf p384 f).a = 352 := by
  cases f <;> rfl

theorem slotsOf_b3 (f : CombForm) :
    (Impl.Ecdsa.RISCV64.CombH.Cfg.slotsOf p384 f).b3 = b3At f := by
  cases f <;> rfl

/-- The slots an addition reads. -/
abbrev addV (f : CombForm) : List Nat := [352, b3At f, 736, 784, 832, 880, 928, 976]

/-- `T = R + D` by the form `f` (`D` affine if `aff`), copied to `R`: `R`
then represents `P + Q`, for `R` representing `P` and `D` `Q`. -/
theorem addF_ok {C : Curve} (hL : Law C) {f : CombForm} (hfo : FormOk C f) (aff : Bool)
    (F : Field) (hF : FieldOk F) (hk : F.S.k = 6) (hm : F.S.m = C.p) (hu : UnitMod C.p (2 ^ 384))
    {s : State} {base : Addr} (hw : WsReg s base) (hlt : ∀ x ∈ addV f, wordsVal s.mem base x 6 < C.p)
    {P Q : Point C} (hP : Spec.Weierstrass.onCurve C P = true) (hQ : Spec.Weierstrass.onCurve C Q = true)
    (ha : tmv C 6 base s 352 = Fin.ofNat C.p C.a) (hb : tmv C 6 base s (b3At f) = Fin.ofNat C.p (f.b3 C.b))
    (hz : aff = true → tmv C 6 base s 976 = 1)
    (hR : Rep C (tmv C 6 base s 736) (tmv C 6 base s 784) (tmv C 6 base s 832) P)
    (hD : Rep C (tmv C 6 base s 880) (tmv C 6 base s 928) (tmv C 6 base s 976) Q) :
    WP isa (Impl.Ecdsa.RISCV64.CombH.Cfg.addR (c6 F) f aff) s fun s' =>
      Kp s s' ∧ Unch base [(736, 768), (3712, 384)] s.mem s'.mem ∧
      (∀ x ∈ [736, 784, 832], wordsVal s'.mem base x 6 < C.p) ∧
      Rep C (tmv C 6 base s' 736) (tmv C 6 base s' 784) (tmv C 6 base s' 832) (Spec.Weierstrass.add P Q) := by
  rw [show Impl.Ecdsa.RISCV64.CombH.Cfg.addR (c6 F) f aff =
      .seq (fprog F (f.ops aff (Impl.Ecdsa.RISCV64.CombH.Cfg.slotsOf p384 f) (p384.pt RX RY RZ) (p384.pt DX DY DZ)
        (p384.pt TX TY TZ)))
      (.block (copy p384.n (p384.sl RX) (p384.sl TX) ++ copy p384.n (p384.sl RY) (p384.sl TY) ++
        copy p384.n (p384.sl RZ) (p384.sl TZ))) from rfl,
    show p384.pt RX RY RZ = ⟨736, 784, 832⟩ from rfl, show p384.pt DX DY DZ = ⟨880, 928, 976⟩ from rfl,
    show p384.pt TX TY TZ = ⟨1024, 1072, 1120⟩ from rfl, show p384.n = 6 from rfl, show p384.sl RX = 736 from rfl,
    show p384.sl RY = 784 from rfl, show p384.sl RZ = 832 from rfl, show p384.sl TX = 1024 from rfl,
    show p384.sl TY = 1072 from rfl, show p384.sl TZ = 1120 from rfl]
  obtain ⟨⟨cv, wh, m, k, ds⟩, fmul, fadd, fsub, fmulA, faddA, fsubA⟩ := F
  dsimp only at hk hm
  subst hk hm
  have hn := hw.nowrap
  generalize hS : Impl.Ecdsa.RISCV64.CombH.Cfg.slotsOf p384 f = S
  obtain hSa : S.a = 352 := hS ▸ slotsOf_a f
  obtain hSb : S.b3 = b3At f := hS ▸ slotsOf_b3 f
  obtain hSt : S.t0 = 1168 ∧ S.t1 = 1216 ∧ S.t2 = 1264 ∧ S.t3 = 1312 ∧ S.t4 = 1360 ∧ S.t5 = 1408 := by
    rw [← hS]; cases f <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨t0, t1, t2, t3, t4, t5⟩ := hSt
  have hb3 : b3At f = 400 ∨ b3At f = 1984 := by cases f <;> simp [b3At]
  obtain hW : rcbW S ⟨1024, 1072, 1120⟩ = [1168, 1216, 1264, 1312, 1360, 1408, 1024, 1072, 1120] := by
    simp only [rcbW, t0, t1, t2, t3, t4, t5]
  obtain hRd : rcbR S ⟨736, 784, 832⟩ ⟨880, 928, 976⟩ = [352, b3At f, 736, 784, 832, 880, 928, 976] := by
    simp only [rcbR, hSa, hSb]
  obtain hA : RcbApart S ⟨736, 784, 832⟩ ⟨880, 928, 976⟩ ⟨1024, 1072, 1120⟩ := by
    refine ⟨by rw [hW]; decide, fun x hx => ?_⟩
    rw [hRd] at hx; rw [hW]
    rcases hb3 with h | h <;> rw [h] at hx <;> revert x <;> decide
  obtain hI : Inv 6 base C.p (· ∈ addSl) (addV f) (fun x => tmv C 6 base s x) s :=
    ⟨hw, fun x hx => by rcases hb3 with h | h <;> rw [addV, h] at hx <;> revert x <;> decide, hlt, fun _ _ => rfl⟩
  rw [ops_eq]
  refine WP.seq (WP.mono (ofN_ok (M := p384.MP') (F := ⟨⟨cv, wh, C.p, 6, ds⟩, fmul, fadd, fsub, fmulA, faddA, fsubA⟩)
    hF rfl addLay (fun x hx => by have := (by decide : ∀ x ∈ addSl, x < 4095) x hx; exact this) hu
    (formN_ok f aff) hA
    (fun x hx => by
      rw [hW, hRd] at hx
      rcases hb3 with h | h <;> rw [h] at hx <;> revert x <;> decide)
    hI (fun x hx => by rw [hRd] at hx; exact hx)) fun s₁ ⟨K₁, I₁, v₁, _⟩ => ?_)
  obtain hw₁ := hw.of_kp K₁.kp
  simp only [List.append_assoc]
  refine WP.block_append (WP.mono (copy_ok 6 hw₁ (o := 736) (a := 1024) (by decide) (by decide) (by decide)
    (by decide) (by decide)) fun s₂ ⟨e₂, r₂, O₂⟩ => ?_)
  obtain hw₂ := hw₁.of_rest r₂
  refine WP.block_append (WP.mono (copy_ok 6 hw₂ (o := 784) (a := 1072) (by decide) (by decide) (by decide)
    (by decide) (by decide)) fun s₃ ⟨e₃, r₃, O₃⟩ => ?_)
  obtain hw₃ := hw₂.of_rest r₃
  refine WP.mono (copy_ok 6 hw₃ (o := 832) (a := 1120) (by decide) (by decide) (by decide)
    (by decide) (by decide)) fun s₄ ⟨e₄, r₄, O₄⟩ => ?_
  obtain tx : wordsVal s₄.mem base 736 6 = wordsVal s₁.mem base 1024 6 := by
    rw [O₄.wordsVal (by omega_using []) (by omega_using []), O₃.wordsVal (by omega_using []) (by omega_using []), e₂]
  obtain ty : wordsVal s₄.mem base 784 6 = wordsVal s₁.mem base 1072 6 := by
    rw [O₄.wordsVal (by omega_using []) (by omega_using []), e₃, O₂.wordsVal (by omega_using []) (by omega_using [])]
  obtain tz : wordsVal s₄.mem base 832 6 = wordsVal s₁.mem base 1120 6 := by
    rw [e₄, O₃.wordsVal (by omega_using []) (by omega_using []), O₂.wordsVal (by omega_using []) (by omega_using [])]
  obtain hT : ∀ x ∈ [1024, 1072, 1120], x ∈ [(Pt.mk 1024 1072 1120).x, (Pt.mk 1024 1072 1120).y,
      (Pt.mk 1024 1072 1120).z] ++ addV f := fun x hx => List.mem_append_left _ hx
  refine ⟨K₁.kp.trans (Kp.of_rest ((r₂.trans r₃).trans r₄)), ?_, ?_, ?_⟩
  · have U₁ : Unch base ((rcbW S ⟨1024, 1072, 1120⟩).map (fun w => (w, 8 * 6)) ++ [(own 6, 64 * 6)])
        s.mem s₁.mem := fun x hx => K₁.mem x hx
    rw [hW] at U₁
    exact (((U₁.trans O₂.unch).trans O₃.unch).trans O₄.unch).cover (by decide)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · rw [tx]; exact I₁.lt 1024 (hT 1024 (by simp))
    · rw [ty]; exact I₁.lt 1072 (hT 1072 (by simp))
    · rw [tz]; exact I₁.lt 1120 (hT 1120 (by simp))
  · simp only [tmv]
    obtain h704 : toM C.p (2 ^ (64 * 6)) (wordsVal s₁.mem base 1024 6) = _ := I₁.val 1024 (hT 1024 (by simp))
    obtain h736 : toM C.p (2 ^ (64 * 6)) (wordsVal s₁.mem base 1072 6) = _ := I₁.val 1072 (hT 1072 (by simp))
    obtain h768 : toM C.p (2 ^ (64 * 6)) (wordsVal s₁.mem base 1120 6) = _ := I₁.val 1120 (hT 1120 (by simp))
    rw [tx, ty, tz, h704, h736, h768]
    rw [Prod.mk.injEq, Prod.mk.injEq] at v₁
    obtain ⟨vx, vy, vz⟩ := v₁
    rw [show (⟨1024, 1072, 1120⟩ : Pt).x = 1024 from rfl] at vx
    rw [show (⟨1024, 1072, 1120⟩ : Pt).y = 1072 from rfl] at vy
    rw [show (⟨1024, 1072, 1120⟩ : Pt).z = 1120 from rfl] at vz
    rw [vx, vy, vz]
    have rσ : ∀ i, rcbσ S ⟨736, 784, 832⟩ ⟨880, 928, 976⟩ ⟨1024, 1072, 1120⟩ i =
        ([1168, 1216, 1264, 1312, 1360, 1408, 1024, 1072, 1120] ++ [352, b3At f, 736, 784, 832, 880, 928, 976]).getD i 352 := by
      intro i; rw [rcbσ, hW, hRd, hSa]
    refine formN_rep (e := fun y => tmv C 6 base s (rcbσ S ⟨736, 784, 832⟩ ⟨880, 928, 976⟩ ⟨1024, 1072, 1120⟩ y))
      hL hfo hP hQ ?_ ?_ ?_ ?_ ?_
    · show tmv C 6 base s (rcbσ _ _ _ _ 9) = _; rw [rσ]; exact ha
    · show tmv C 6 base s (rcbσ _ _ _ _ 10) = _; rw [rσ]; exact hb
    · intro haff; show tmv C 6 base s (rcbσ _ _ _ _ 16) = _; rw [rσ]; exact hz haff
    · show Rep C (tmv C 6 base s (rcbσ _ _ _ _ 11)) (tmv C 6 base s (rcbσ _ _ _ _ 12))
        (tmv C 6 base s (rcbσ _ _ _ _ 13)) P
      rw [rσ, rσ, rσ]; exact hR
    · show Rep C (tmv C 6 base s (rcbσ _ _ _ _ 14)) (tmv C 6 base s (rcbσ _ _ _ _ 15))
        (tmv C 6 base s (rcbσ _ _ _ _ 16)) Q
      rw [rσ, rσ, rσ]; exact hD

end

/-! ## A step -/

section

open VG VG.RISCV64 VG.RISCV64.Steps VG.Impl.Ecdsa.RISCV64.Comb VG.Proof.Mont VG.Impl.Ecdsa.RISCV64
open VG.Impl.Weierstrass VG.Impl.Weierstrass.RISCV64
open VG.Proof.Weierstrass VG.Proof.Weierstrass.RISCV64
open VG.Proof.Ecdsa.RISCV64.P384 (W field_ok unit)
open VG.Proof.X25519.RISCV64 (Rest)
open VG.Spec.Weierstrass (Curve Fe Point)

/-- `beq` of two registers holding numbers. -/
theorem eval_eq_ofNat (s : State) {a b : Reg} {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64)
    (ha : s.gpr a = BitVec.ofNat 64 x) (hb : s.gpr b = BitVec.ofNat 64 y) :
    isa.eval (.eq a b) s = some (decide (x = y)) := by
  show some (s.gpr a == s.gpr b) = _
  rw [ha, hb]
  congr 1
  by_cases h : x = y
  · subst h; simp
  · have : BitVec.ofNat 64 x ≠ BitVec.ofNat 64 y := fun e => h (by
      have := congrArg BitVec.toNat e
      rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at this)
    simp [h, this]

/-- What the comb's steps need of the curve, its field, its form and its
table: `nc` combs, whose entries are `[hVal]P`. -/
structure HCfg (C : Curve) (F : Field) (f : CombForm) (P : Point C) (tbl : List (List (Nat × Nat)))
    (nc : Nat) : Prop where
  law : Law C
  form : FormOk C f
  field : FieldOk F
  k : F.S.k = 6
  m : F.S.m = C.p
  unit : UnitMod C.p (2 ^ 384)
  hamb : HambOk C P nc 7 2 tbl
  nc1 : 1 ≤ nc
  nc19 : nc ≤ 28
  plt : C.p < 2 ^ 384

/-- The table's words, in Montgomery's form. -/
abbrev hWords (p : Nat) (tbl : List (List (Nat × Nat))) : List (BitVec 64) :=
  Impl.Weierstrass.tcombWords 6 (2 ^ 384) p tbl

/-- What the steps read, as the loop's start `s₀` holds it. -/
structure HPre (C : Curve) (f : CombForm) (base T : Addr) (s₀ : State) : Prop where
  s4 : s₀.gpr .s4 = T
  zero : wordsVal s₀.mem base 208 6 = 0
  one : wordsVal s₀.mem base 304 6 = 2 ^ 384 % C.p
  a : tmv C 6 base s₀ 352 = Fin.ofNat C.p C.a
  b : tmv C 6 base s₀ (b3At f) = Fin.ofNat C.p (f.b3 C.b)
  alt : wordsVal s₀.mem base 352 6 < C.p
  blt : wordsVal s₀.mem base (b3At f) 6 < C.p

/-- What the steps write. -/
abbrev stepW : List (Nat × Nat) := [(736, 816), (3712, 384)]

/-- `B`, as the loop's start holds it. -/
abbrev bOf (m : Mem) (base : Addr) : Nat := wordsVal m base 2272 7

/-- The loop's invariant at `s1 = j`: but before the first step, `R`
represents `[hAcc j]P`. -/
structure HInv (C : Curve) (P : Point C) (tbl : List (List (Nat × Nat))) (nc : Nat) (base T : Addr)
    (s₀ s : State) (j : Nat) : Prop where
  ws : WsReg s base
  ctr : s.gpr .s1 = BitVec.ofNat 64 j
  keep : Kc s₀ s
  unch : Unch base stepW s₀.mem s.mem
  tab : TabH nc (hWords C.p tbl) s base T
  lt : j < 2 * nc → ∀ x ∈ [736, 784, 832], wordsVal s.mem base x 6 < C.p
  rep : j < 2 * nc → Rep C (tmv C 6 base s 736) (tmv C 6 base s 784) (tmv C 6 base s 832)
    (zmul (hAcc (bOf s₀.mem base) nc j) P)

/-- The signed entry, `y` negated for a clear top tooth, represents the digit's
point. -/
theorem entryH_rep {C : Curve} {F : Field} {f : CombForm} {P : Point C} {tbl : List (List (Nat × Nat))}
    {nc : Nat} (h : HCfg C F f P tbl nc) {B c i : Nat} (hc : c < nc) :
    Rep C (toM C.p (2 ^ 384) (montOf C.p (combAt tbl c (hIdx B 7 2 c i)).1))
      (toM C.p (2 ^ 384) (if !hTop B 7 2 c i then
        (0 + C.p - montOf C.p (combAt tbl c (hIdx B 7 2 c i)).2) % C.p
        else montOf C.p (combAt tbl c (hIdx B 7 2 c i)).2))
      (toM C.p (2 ^ 384) (2 ^ 384 % C.p)) (zmul (hDig B 7 2 c i) P) := by
  rw [hDig_pt h.hamb (by decide) hc B i, toM_mont h.unit, toM_one h.unit]
  generalize combAt tbl c (hIdx B 7 2 c i) = e
  cases hTop B 7 2 c i
  · simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true]
    rw [toM_sub (A := 0) (B := montOf C.p e.2) (Nat.le_of_lt (Nat.lt_of_lt_of_le
        (Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne C.p))) (Nat.le_of_eq (Nat.zero_add _).symm))),
      toM_zero, toM_mont h.unit]
    have := rep_affine' h.law (Fin.ofNat C.p e.1) (-Fin.ofNat C.p e.2)
    simp only [ptN, negPt]
    -- `-lia`: Lean 4.36's `grind` builds a proof the kernel rejects from `lia`
    -- over `Fin` of a non-literal modulus (lean4#15857, fixed in 4.37).
    rwa [show (0 : Fe C) - Fin.ofNat C.p e.2 = -Fin.ofNat C.p e.2 by grind -lia]
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [toM_mont h.unit]
    exact rep_affine' h.law _ _

/-- `R = 2 R`: `D = R`, then `R = R + D`. -/
theorem dbl_ok {C : Curve} {F : Field} {f : CombForm} {P : Point C} {tbl : List (List (Nat × Nat))}
    {nc : Nat} (h : HCfg C F f P tbl nc) {s : State} {base : Addr} (hw : WsReg s base)
    (hlt : ∀ x ∈ [352, b3At f, 736, 784, 832], wordsVal s.mem base x 6 < C.p)
    (ha : tmv C 6 base s 352 = Fin.ofNat C.p C.a) (hb : tmv C 6 base s (b3At f) = Fin.ofNat C.p (f.b3 C.b))
    {z : Int} (hR : Rep C (tmv C 6 base s 736) (tmv C 6 base s 784) (tmv C 6 base s 832) (zmul z P)) :
    WP isa (Impl.Ecdsa.RISCV64.CombH.Cfg.dbl (c6 F) f) s fun s' =>
      Kp s s' ∧ Unch base [(736, 768), (3712, 384)] s.mem s'.mem ∧
      (∀ x ∈ [736, 784, 832], wordsVal s'.mem base x 6 < C.p) ∧
      Rep C (tmv C 6 base s' 736) (tmv C 6 base s' 784) (tmv C 6 base s' 832) (zmul (2 * z) P) := by
  have hn := hw.nowrap
  have hb3 : b3At f = 400 ∨ b3At f = 1984 := by cases f <;> simp [b3At]
  rw [show Impl.Ecdsa.RISCV64.CombH.Cfg.dbl (c6 F) f =
      .seq (.block (copy p384.n (p384.sl DX) (p384.sl RX) ++ copy p384.n (p384.sl DY) (p384.sl RY) ++
        copy p384.n (p384.sl DZ) (p384.sl RZ))) (Impl.Ecdsa.RISCV64.CombH.Cfg.addR (c6 F) f false) from rfl,
    show p384.n = 6 from rfl, show p384.sl DX = 880 from rfl, show p384.sl DY = 928 from rfl,
    show p384.sl DZ = 976 from rfl, show p384.sl RX = 736 from rfl, show p384.sl RY = 784 from rfl,
    show p384.sl RZ = 832 from rfl]
  simp only [List.append_assoc]
  refine WP.seq (WP.block_append (WP.mono (copy_ok 6 hw (o := 880) (a := 736) (by decide) (by decide) (by decide)
    (by decide) (by decide)) fun s₁ ⟨e₁, r₁, O₁⟩ => ?_))
  obtain hw₁ := hw.of_rest r₁
  refine WP.block_append (WP.mono (copy_ok 6 hw₁ (o := 928) (a := 784) (by decide) (by decide) (by decide)
    (by decide) (by decide)) fun s₂ ⟨e₂, r₂, O₂⟩ => ?_)
  obtain hw₂ := hw₁.of_rest r₂
  refine WP.mono (copy_ok 6 hw₂ (o := 976) (a := 832) (by decide) (by decide) (by decide)
    (by decide) (by decide)) fun s₃ ⟨e₃, r₃, O₃⟩ => ?_
  obtain hw₃ := hw₂.of_rest r₃
  obtain U₃ : Unch base [(880, 48), (928, 48), (976, 48)] s.mem s₃.mem := (O₁.unch.trans O₂.unch).trans O₃.unch
  obtain key : ∀ x ∈ [352, b3At f, 736, 784, 832], (∀ w ∈ [(880, 48), (928, 48), (976, 48)],
      x + 8 * 6 ≤ w.1 ∨ w.1 + w.2 ≤ x) ∧ x + 8 * 6 ≤ 4096 := by
    rcases hb3 with e | e <;> rw [e] <;> decide
  obtain eS : ∀ x ∈ [352, b3At f, 736, 784, 832], wordsVal s₃.mem base x 6 = wordsVal s.mem base x 6 :=
    fun x hx => U₃.wordsVal (key x hx).1 (by have := (key x hx).2; omega_using [this])
  obtain dx : wordsVal s₃.mem base 880 6 = wordsVal s.mem base 736 6 := by
    rw [O₃.wordsVal (by omega_using []) (by omega_using []), O₂.wordsVal (by omega_using []) (by omega_using []), e₁]
  obtain dy : wordsVal s₃.mem base 928 6 = wordsVal s.mem base 784 6 := by
    rw [O₃.wordsVal (by omega_using []) (by omega_using []), e₂, O₁.wordsVal (by omega_using []) (by omega_using [])]
  obtain dz : wordsVal s₃.mem base 976 6 = wordsVal s.mem base 832 6 := by
    rw [e₃, O₂.wordsVal (by omega_using []) (by omega_using []), O₁.wordsVal (by omega_using []) (by omega_using [])]
  have hP := h.hamb.onP
  refine WP.mono (addF_ok h.law h.form false F h.field h.k h.m h.unit hw₃ (fun x hx => ?_)
    (h.law.onCurve_zmul hP z) (h.law.onCurve_zmul hP z)
    (by simp only [tmv]; rw [eS 352 (by simp)]; exact ha)
    (by simp only [tmv]; rw [eS (b3At f) (by simp)]; exact hb)
    (fun e => absurd e (by decide))
    (by simp only [tmv]; rw [eS 736 (by simp), eS 784 (by simp), eS 832 (by simp)]; exact hR)
    (by simp only [tmv]; rw [dx, dy, dz]; exact hR)) fun s₄ ⟨K₄, U₄, lt₄, R₄⟩ => ⟨?_, ?_, lt₄, ?_⟩
  · simp only [addV, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [eS 352 (by simp)]; exact hlt 352 (by simp)
    · rw [eS (b3At f) (by simp)]; exact hlt _ (by simp)
    · rw [eS 736 (by simp)]; exact hlt 736 (by simp)
    · rw [eS 784 (by simp)]; exact hlt 784 (by simp)
    · rw [eS 832 (by simp)]; exact hlt 832 (by simp)
    · rw [dx]; exact hlt 736 (by simp)
    · rw [dy]; exact hlt 784 (by simp)
    · rw [dz]; exact hlt 832 (by simp)
  · exact (Kp.of_rest ((r₁.trans r₂).trans r₃)).trans K₄
  · exact (U₃.trans U₄).cover (by decide)
  · rw [h.law.add_zmul hP, show z + z = 2 * z by omega_using []] at R₄
    exact R₄

/-- A step after the doubling: `s1 -= 1`, the signed entry `D`, then `R = D`
for the first, else `R = R + D`. -/
theorem tail_ok {C : Curve} {F : Field} {f : CombForm} {P : Point C} {tbl : List (List (Nat × Nat))}
    {nc : Nat} (h : HCfg C F f P tbl nc) {base T : Addr} {s₀ : State} (hP : HPre C f base T s₀) {j : Nat}
    (hj1 : 1 ≤ j) (hj : j ≤ 2 * nc) {s : State} (hw : WsReg s base) (hc : s.gpr .s1 = BitVec.ofNat 64 j)
    (hk : Kc s₀ s) (hu : Unch base stepW s₀.mem s.mem) (hT : TabH nc (hWords C.p tbl) s base T)
    (hlt : j < 2 * nc → ∀ x ∈ [736, 784, 832], wordsVal s.mem base x 6 < C.p)
    (hR : j < 2 * nc → Rep C (tmv C 6 base s 736) (tmv C 6 base s 784) (tmv C 6 base s 832)
      (zmul (hBefore (bOf s₀.mem base) nc (j - 1)) P)) :
    WP isa (.seq (.block (decCounter :: Impl.Ecdsa.RISCV64.CombH.Cfg.select (c6 F) nc)) <|
      .seq (Impl.Ecdsa.RISCV64.Comb.Cfg.negate (c6 F)) <|
      .seq (.block (liAt .t0 (2 * nc - 1)))
        (.ite (.eq ctr .t0)
          (.block (copy (c6 F).n ((c6 F).sl RX) ((c6 F).sl DX) ++ copy (c6 F).n ((c6 F).sl RY) ((c6 F).sl DY) ++
            copy (c6 F).n ((c6 F).sl RZ) ((c6 F).sl DZ)))
          (Impl.Ecdsa.RISCV64.CombH.Cfg.addR (c6 F) f true))) s
      fun s' => HInv C P tbl nc base T s₀ s' (j - 1) := by
  have hn := hw.nowrap
  have hnc := h.nc19
  have hp0 : 0 < C.p := Nat.pos_of_ne_zero (NeZero.ne C.p)
  obtain uS : ∀ d, d + 48 ≤ 736 ∨ 1552 ≤ d → d + 48 ≤ 3712 →
      wordsVal s.mem base d 6 = wordsVal s₀.mem base d 6 := fun d h1 h2 =>
    hu.wordsVal (by simp; omega_using [h1, h2]) (by omega_using [h2])
  obtain hB : wordsVal s.mem base 2272 7 = bOf s₀.mem base :=
    hu.wordsVal (by simp) (by omega_using [])
  rw [show (c6 F).n = 6 from rfl]
  rw [show copy 6 ((c6 F).sl RX) ((c6 F).sl DX) = copy 6 (p384.sl RX) (p384.sl DX) from rfl,
    show copy 6 ((c6 F).sl RY) ((c6 F).sl DY) = copy 6 (p384.sl RY) (p384.sl DY) from rfl,
    show copy 6 ((c6 F).sl RZ) ((c6 F).sl DZ) = copy 6 (p384.sl RZ) (p384.sl DZ) from rfl,
    show p384.sl DX = 880 from rfl, show p384.sl DY = 928 from rfl,
    show p384.sl DZ = 976 from rfl, show p384.sl RX = 736 from rfl, show p384.sl RY = 784 from rfl,
    show p384.sl RZ = 832 from rfl]
  -- `s1 -= 1` and the entry.
  refine WP.seq (wp_decCounter hj1 hc fun s₁ u₁ => ?_)
  obtain hw₁ := hw.of_kc (Kc.of_rest (u₁.rest (ws := [.s1]) (by decide)))
  refine WP.mono (select_ok F h.hamb.len (fun c hc => h.hamb.lenH c hc) hp0 h.plt hnc hw₁ (q := j - 1)
    (by omega_using [hj, hj1]) u₁.gpr
    (by rw [u₁.other _ (by decide), hk.gpr _ (by decide) (by decide), hP.s4])
    (hT.of_mem u₁.rd fun x _ => by rw [u₁.mem])) fun s₂ ⟨dx₂, dy₂, dz₂, pt₂, U₂, r₂⟩ => ?_
  rw [u₁.mem, hB] at dx₂ dy₂ pt₂
  rw [u₁.mem] at dz₂ U₂
  rw [uS 304 (by omega_using []) (by omega_using []), hP.one] at dz₂
  obtain hw₂ := hw₁.of_rest r₂
  generalize hcq : hCmb nc (j - 1) = c at dx₂ dy₂ pt₂
  generalize hiq : hRnd nc (j - 1) = i at dx₂ dy₂ pt₂
  obtain hc : c < nc := hcq ▸ hCmb_lt (by omega_using [hj, hj1])
  generalize hE : combAt tbl c (hIdx (bOf s₀.mem base) 7 2 c i) = E at dx₂ dy₂
  obtain uS₂ : ∀ d, d + 48 ≤ 736 ∨ 1552 ≤ d → d + 48 ≤ 3712 →
      wordsVal s₂.mem base d 6 = wordsVal s₀.mem base d 6 := fun d h1 h2 => by
    rw [U₂.wordsVal (by simp; omega_using [h1]) (by omega_using [h2]), uS d h1 h2]
  -- The negation.
  refine WP.seq (WP.mono (negate_ok F h.field h.k hw₂ (by rw [uS₂ 208 (by omega_using []) (by omega_using []), hP.zero])
    (by rw [dy₂, h.m]; exact Nat.mod_lt _ hp0) pt₂) fun s₃ ⟨dy₃, U₃, K₃⟩ => ?_)
  rw [dy₂, h.m] at dy₃
  obtain hw₃ := hw₂.of_kp K₃
  obtain e₃ : ∀ d, (d + 48 ≤ 928 ∨ 976 ≤ d) → (d + 48 ≤ 1456 ∨ 1504 ≤ d) → d + 48 ≤ 3712 →
      wordsVal s₃.mem base d 6 = wordsVal s₂.mem base d 6 := fun d h1 h2 h3 =>
    U₃.wordsVal (by simp; omega_using [h1, h2, h3]) (by omega_using [h3])
  obtain ex : wordsVal s₃.mem base 880 6 = montOf C.p E.1 := by
    rw [e₃ _ (by omega_using []) (by omega_using []) (by omega_using []), dx₂]
  obtain ez : wordsVal s₃.mem base 976 6 = 2 ^ 384 % C.p := by
    rw [e₃ _ (by omega_using []) (by omega_using []) (by omega_using []), dz₂]
  obtain hD : Rep C (tmv C 6 base s₃ 880) (tmv C 6 base s₃ 928) (tmv C 6 base s₃ 976)
      (zmul (hDig (bOf s₀.mem base) 7 2 c i) P) := by
    simp only [tmv]
    rw [ex, ez, dy₃, ← hE]
    exact entryH_rep h hc
  obtain hDlt : ∀ x ∈ [880, 928, 976], wordsVal s₃.mem base x 6 < C.p := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · rw [ex]; exact Nat.mod_lt _ hp0
    · rw [dy₃]; split
      · exact Nat.mod_lt _ hp0
      · exact Nat.mod_lt _ hp0
    · rw [ez]; exact Nat.mod_lt _ hp0
  obtain c₃ : s₃.gpr .s1 = BitVec.ofNat 64 (j - 1) := by
    rw [K₃.gpr _ (by decide), r₂.gpr _ (by decide), u₁.gpr]
  obtain U₃' : Unch base [(880, 144), (1504, 8), (1456, 48), (3712, 384), (928, 48)] s.mem s₃.mem := U₂.trans U₃
  obtain Kc₃ : Kc s₀ s₃ := ((hk.trans (Kc.of_rest (u₁.rest (ws := [.s1]) (by decide)))).trans
    (Kc.of_rest r₂)).trans K₃.kc
  obtain hT₃ : TabH nc (hWords C.p tbl) s₃ base T :=
    hT.of_unch (by rw [K₃.rd, r₂.rd, u₁.rd]) (by decide) U₃'
  -- The first entry, or the addition.
  refine WP.seq ?_
  rw [show liAt .t0 (2 * nc - 1) = [.li .t0 ((2 * nc - 1 : Nat) : Int)] by
    simp only [liAt, show 2 * nc - 1 < 2048 by omega_using [hnc], ↓reduceIte]]
  refine wp_li (by omega_using [hnc]) fun s₄ u₄ => WP.block_nil ?_
  obtain r₄ : Rest [.t0] s₃ s₄ := u₄.rest (by decide)
  obtain hw₄ := hw₃.of_rest r₄
  obtain m₄ : s₄.mem = s₃.mem := u₄.mem
  obtain c₄ : s₄.gpr .s1 = BitVec.ofNat 64 (j - 1) := by rw [u₄.other _ (by decide), c₃]
  obtain hT₄ : TabH nc (hWords C.p tbl) s₄ base T := hT₃.of_mem u₄.rd fun x _ => by rw [m₄]
  obtain Kc₄ : Kc s₀ s₄ := Kc₃.trans (Kc.of_rest r₄)
  obtain U₄ : Unch base [(880, 144), (1504, 8), (1456, 48), (3712, 384), (928, 48)] s.mem s₄.mem := by
    rw [m₄]; exact U₃'
  refine WP.ite (decide (j - 1 = 2 * nc - 1))
    (eval_eq_ofNat s₄ (by omega_using [hj, hnc]) (by omega_using [hnc]) c₄ u₄.gpr) (fun ht => ?_) (fun hf => ?_)
  · -- The first entry: `R = D`.
    obtain hjn : j - 1 = 2 * nc - 1 := of_decide_eq_true ht
    simp only [List.append_assoc]
    refine WP.block_append (WP.mono (copy_ok 6 hw₄ (o := 736) (a := 880) (by decide) (by decide) (by decide)
      (by decide) (by decide)) fun s₅ ⟨e₅, r₅, O₅⟩ => ?_)
    obtain hw₅ := hw₄.of_rest r₅
    refine WP.block_append (WP.mono (copy_ok 6 hw₅ (o := 784) (a := 928) (by decide) (by decide) (by decide)
      (by decide) (by decide)) fun s₆ ⟨e₆, r₆, O₆⟩ => ?_)
    obtain hw₆ := hw₅.of_rest r₆
    refine WP.mono (copy_ok 6 hw₆ (o := 832) (a := 976) (by decide) (by decide) (by decide)
      (by decide) (by decide)) fun s₇ ⟨e₇, r₇, O₇⟩ => ?_
    obtain rx : wordsVal s₇.mem base 736 6 = wordsVal s₃.mem base 880 6 := by
      rw [O₇.wordsVal (by omega_using []) (by omega_using []), O₆.wordsVal (by omega_using []) (by omega_using []), e₅, m₄]
    obtain ry : wordsVal s₇.mem base 784 6 = wordsVal s₃.mem base 928 6 := by
      rw [O₇.wordsVal (by omega_using []) (by omega_using []), e₆, O₅.wordsVal (by omega_using []) (by omega_using []), m₄]
    obtain rz : wordsVal s₇.mem base 832 6 = wordsVal s₃.mem base 976 6 := by
      rw [e₇, O₆.wordsVal (by omega_using []) (by omega_using []), O₅.wordsVal (by omega_using []) (by omega_using []), m₄]
    obtain U₇ : Unch base [(736, 48), (784, 48), (832, 48)] s₄.mem s₇.mem := (O₅.unch.trans O₆.unch).trans O₇.unch
    refine ⟨hw₄.of_rest ((r₅.trans r₆).trans r₇), by rw [r₇.gpr _ (by decide), r₆.gpr _ (by decide),
      r₅.gpr _ (by decide), c₄], Kc₄.trans (Kc.of_rest ((r₅.trans r₆).trans r₇)), ?_,
      hT₄.of_unch (by rw [r₇.rd, r₆.rd, r₅.rd]) (by decide) U₇, fun _ => ?_, fun _ => ?_⟩
    · exact ((hu.trans U₄).trans U₇).cover (by decide)
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · rw [rx]; exact hDlt 880 (by simp)
      · rw [ry]; exact hDlt 928 (by simp)
      · rw [rz]; exact hDlt 976 (by simp)
    · simp only [tmv]
      rw [rx, ry, rz, hjn, ← hAcc_first h.nc1, ← show j - 1 = 2 * nc - 1 from hjn, hcq, hiq]
      exact hD
  · -- `R = R + D`.
    obtain hjn : j < 2 * nc := by
      have := of_decide_eq_false hf; omega_using [this, hj, hj1]
    obtain eR : ∀ d ∈ [736, 784, 832], wordsVal s₄.mem base d 6 = wordsVal s.mem base d 6 := by
      intro d hd
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rw [m₄]
      rcases hd with rfl | rfl | rfl <;>
        rw [e₃ _ (by omega_using []) (by omega_using []) (by omega_using []),
          U₂.wordsVal (by simp) (by omega_using [])]
    obtain eA : ∀ d ∈ [352, b3At f], wordsVal s₄.mem base d 6 = wordsVal s₀.mem base d 6 := by
      have hb3 : b3At f = 400 ∨ b3At f = 1984 := by cases f <;> simp [b3At]
      intro d hd
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rw [m₄]
      rcases hd with rfl | e
      · rw [e₃ _ (by omega_using []) (by omega_using []) (by omega_using []), uS₂ _ (by omega_using []) (by omega_using [])]
      · rw [e]
        rcases hb3 with e' | e' <;> rw [e'] <;>
          rw [e₃ _ (by omega_using []) (by omega_using []) (by omega_using []),
            uS₂ _ (by omega_using []) (by omega_using [])]
    have hPt := h.hamb.onP
    refine WP.mono (addF_ok h.law h.form true F h.field h.k h.m h.unit hw₄ (fun x hx => ?_)
      (h.law.onCurve_zmul hPt (hBefore (bOf s₀.mem base) nc (j - 1)))
      (h.law.onCurve_zmul hPt (hDig (bOf s₀.mem base) 7 2 c i))
      (by simp only [tmv]; rw [eA 352 (by simp)]; exact hP.a)
      (by simp only [tmv]; rw [eA (b3At f) (by simp)]; exact hP.b)
      (fun _ => by simp only [tmv]; rw [m₄, ez]; exact toM_one h.unit)
      (by simp only [tmv]; rw [eR 736 (by simp), eR 784 (by simp), eR 832 (by simp)]; exact hR hjn)
      (by simp only [tmv]; rw [m₄]; exact hD)) fun s₅ ⟨K₅, U₅, lt₅, R₅⟩ => ?_
    · simp only [addV, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | e | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [eA 352 (by simp)]; exact hP.alt
      · rw [e, eA (b3At f) (by simp)]; exact hP.blt
      · rw [eR 736 (by simp)]; exact hlt hjn 736 (by simp)
      · rw [eR 784 (by simp)]; exact hlt hjn 784 (by simp)
      · rw [eR 832 (by simp)]; exact hlt hjn 832 (by simp)
      · rw [m₄]; exact hDlt 880 (by simp)
      · rw [m₄]; exact hDlt 928 (by simp)
      · rw [m₄]; exact hDlt 976 (by simp)
    refine ⟨hw₄.of_kp K₅, by rw [K₅.gpr _ (by decide), c₄], Kc₄.trans K₅.kc, ?_,
      hT₄.of_unch K₅.rd (by decide) U₅, fun _ => lt₅, fun _ => ?_⟩
    · exact ((hu.trans U₄).trans U₅).cover (by decide)
    · rw [h.law.add_zmul hPt, ← hcq, ← hiq, hBefore_add (by omega_using [hj, hjn])] at R₅
      exact R₅

/-- A step: from `[hAcc j]P` to `[hAcc (j - 1)]P`. -/
theorem step_ok {C : Curve} {F : Field} {f : CombForm} {P : Point C} {tbl : List (List (Nat × Nat))}
    {nc : Nat} (h : HCfg C F f P tbl nc) {base T : Addr} {s₀ : State} (hP : HPre C f base T s₀) {j : Nat}
    (hj1 : 1 ≤ j) (hj : j ≤ 2 * nc) {s : State} (hI : HInv C P tbl nc base T s₀ s j) :
    WP isa (Impl.Ecdsa.RISCV64.CombH.Cfg.step (c6 F) f nc) s fun s' => HInv C P tbl nc base T s₀ s' (j - 1) := by
  have hn := hI.ws.nowrap
  have hnc := h.nc19
  rw [Impl.Ecdsa.RISCV64.CombH.Cfg.step]
  rw [show liAt .t0 nc = [.li .t0 (nc : Int)] by simp only [liAt, show nc < 2048 by omega_using [hnc], ↓reduceIte]]
  refine WP.seq (wp_li (by omega_using [hnc]) fun s₁ u₁ => WP.block_nil ?_)
  obtain r₁ : Rest [.t0] s s₁ := u₁.rest (by decide)
  obtain hw₁ := hI.ws.of_rest r₁
  obtain c₁ : s₁.gpr .s1 = BitVec.ofNat 64 j := by rw [u₁.other _ (by decide), hI.ctr]
  obtain eA : ∀ d ∈ [352, b3At f], wordsVal s₁.mem base d 6 = wordsVal s₀.mem base d 6 := by
    have hb3 : b3At f = 400 ∨ b3At f = 1984 := by cases f <;> simp [b3At]
    intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rw [u₁.mem]
    rcases hd with rfl | e
    · exact hI.unch.wordsVal (by simp) (by omega_using [])
    · rw [e]; rcases hb3 with e' | e' <;> rw [e'] <;> exact hI.unch.wordsVal (by simp) (by omega_using [])
  refine WP.seq (WP.ite (decide (j = nc))
    (eval_eq_ofNat s₁ (by omega_using [hj, hnc]) (by omega_using [hnc]) c₁ u₁.gpr) (fun ht => ?_) (fun hf => ?_))
  · -- `R = 2 R` between the rounds.
    obtain hjn : j = nc := of_decide_eq_true ht
    obtain hj2 : j < 2 * nc := by omega_using [hjn, h.nc1]
    refine WP.mono (dbl_ok h hw₁ (z := hAcc (bOf s₀.mem base) nc j) (fun x hx => ?_)
      (by simp only [tmv]; rw [eA 352 (by simp)]; exact hP.a)
      (by simp only [tmv]; rw [eA (b3At f) (by simp)]; exact hP.b)
      (by simp only [tmv]; rw [u₁.mem]; exact hI.rep hj2)) fun s₂ ⟨K₂, U₂, lt₂, R₂⟩ => ?_
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | e | rfl | rfl | rfl
      · rw [eA 352 (by simp)]; exact hP.alt
      · rw [e, eA (b3At f) (by simp)]; exact hP.blt
      · rw [u₁.mem]; exact hI.lt hj2 736 (by simp)
      · rw [u₁.mem]; exact hI.lt hj2 784 (by simp)
      · rw [u₁.mem]; exact hI.lt hj2 832 (by simp)
    refine tail_ok h hP hj1 hj (hw₁.of_kp K₂) (by rw [K₂.gpr _ (by decide), c₁])
      ((hI.keep.trans (Kc.of_rest r₁)).trans K₂.kc)
      ((hI.unch.trans (show Unch base [(736, 768), (3712, 384)] s.mem s₂.mem by rw [← u₁.mem]; exact U₂)).cover
        (by decide))
      ((hI.tab.of_mem u₁.rd fun x _ => by rw [u₁.mem]).of_unch K₂.rd (by decide) U₂) (fun _ => lt₂) (fun _ => ?_)
    rw [hjn, ← hAcc_dbl h.nc1]
    rw [hjn] at R₂
    exact R₂
  · -- No doubling.
    obtain hjn : j ≠ nc := of_decide_eq_false hf
    refine WP.block_nil (tail_ok h hP hj1 hj hw₁ c₁ (hI.keep.trans (Kc.of_rest r₁)) (by rw [u₁.mem]; exact hI.unch)
      (hI.tab.of_mem u₁.rd fun x _ => by rw [u₁.mem]) (fun hl => by rw [u₁.mem]; exact hI.lt hl)
      (fun hl => ?_))
    simp only [tmv]
    rw [u₁.mem, ← hAcc_before hj1 hjn]
    exact hI.rep hl

/-! ## `B = k + c₀` -/

/-- `k`'s words, but past its four. -/
abbrev kLow (m : Mem) (base : Addr) (j : Nat) : Nat := wordsVal m base 1552 (min j 6)

/-- `t0` = word `m` of `k`, zero past its four. -/
theorem loadK_ok {is : List Instr} {Q : State → Prop} {s : State} {base : Addr} (hw : WsReg s base) {m : Nat}
    (k : ∀ s', Rest [.t0] s s' → s'.mem = s.mem →
      (s'.gpr .t0).toNat = (if m < 6 then (word s.mem base (1552 + 8 * m)).toNat else 0) → WP isa (.block is) s' Q) :
    WP isa (.block ((if m < 6 then ldAt .t0 wb (1552 + 8 * m) else [.li .t0 0]) ++ is)) s Q := by
  by_cases h : m < 6
  · simp only [h, ↓reduceIte, VG.Proof.Weierstrass.RISCV64.ldAt_lo (show 1552 + 8 * m < 2048 by omega_using [h]),
      List.cons_append, List.nil_append]
    exact VG.Proof.Weierstrass.RISCV64.ld_ws hw (by omega_using [h]) (by omega_using []) fun s' u =>
      k s' (u.rest (by decide)) u.mem (by rw [u.gpr, ite_t h])
  · simp only [h, ↓reduceIte, List.cons_append, List.nil_append]
    exact wp_li (imm := 0) (by decide) fun s' u => k s' (u.rest (by decide)) u.mem (by rw [u.gpr, ite_f h]; rfl)

/-- Words `0 … m - 1` of `k + c₀`, for `c₀`'s at `DX`, to `KC`'s slot, with the
carry in `t3`. -/
theorem addWords_ok : ∀ (m : Nat), m ≤ 7 → ∀ {s : State} {base : Addr}, WsReg s base →
    WP isa (.block (Impl.Ecdsa.RISCV64.CombH.Cfg.addWords p384 m)) s fun s' =>
      wordsVal s'.mem base 2272 m + 2 ^ (64 * m) * (s'.gpr .t3).toNat =
        kLow s.mem base m + wordsVal s.mem base 880 m ∧
      (s'.gpr .t3).toNat ≤ 1 ∧ Rest [.t0, .t1, .t2, .t3, .t4] s s' ∧ Outside base 2272 (8 * m) s.mem s'.mem
  | 0, _, s, base, hw => by
    rw [Impl.Ecdsa.RISCV64.CombH.Cfg.addWords]
    refine wp_li (imm := 0) (by decide) fun s' u => WP.block_nil ⟨?_, ?_, u.rest (by decide), ?_⟩
    · rw [u.gpr]; simp [wordsVal, kLow]
    · rw [u.gpr]; decide
    · rw [u.mem]; exact Outside.refl _ _ _ _
  | m + 1, hm, s, base, hw => by
    have hn := hw.nowrap
    rw [Impl.Ecdsa.RISCV64.CombH.Cfg.addWords]
    refine WP.block_append (WP.mono (addWords_ok m (by omega_using [hm]) hw) fun s₁ ⟨v₁, c₁, r₁, O₁⟩ => ?_)
    obtain hw₁ := hw.of_rest r₁
    rw [Impl.Ecdsa.RISCV64.CombH.Cfg.addWord, show p384.n = 6 from rfl, show p384.sl K = 1552 from rfl,
      show p384.sl DX = 880 from rfl, show p384.sl Comb.KC = 2272 from rfl,
      VG.Proof.Weierstrass.RISCV64.ldAt_lo (show 880 + 8 * m < 2048 by omega_using [hm])]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    rw [← List.append_nil (sdAt .t0 wb (2272 + 8 * m))]
    refine loadK_ok hw₁ fun s₂ r₂ m₂ k₂ => ?_
    obtain hw₂ := hw₁.of_rest r₂
    refine VG.Proof.Weierstrass.RISCV64.ld_ws hw₂ (d := 880 + 8 * m) (by omega_using [hm]) (by omega_using [])
      fun s₃ u₃ => ?_
    refine wp_add fun s₄ u₄ => wp_sltu fun s₅ u₅ => wp_add fun s₆ u₆ => wp_sltu fun s₇ u₇ => ?_
    refine wp_or fun s₈ u₈ => ?_
    obtain hw₈ : WsReg s₈ base := hw₂.of_rest ((u₃.rest (ws := [.t0, .t1, .t2, .t3, .t4]) (by decide)).trans
      ((u₄.rest (by decide)).trans ((u₅.rest (by decide)).trans ((u₆.rest (by decide)).trans
      ((u₇.rest (by decide)).trans (u₈.rest (by decide)))))))
    refine VG.Proof.Weierstrass.RISCV64.sdAt_ws hw₈ (d := 2272 + 8 * m) (by decide) (by omega_using [hm]) (by omega_using [])
      fun s₉ u₉ => WP.block_nil ?_
    -- The values.
    have a0 : s₃.gpr .t0 = s₂.gpr .t0 := u₃.other _ (by decide)
    have a1 : s₃.gpr .t1 = word s₂.mem base (880 + 8 * m) := u₃.gpr
    have a3 : s₃.gpr .t3 = s₁.gpr .t3 := by rw [u₃.other _ (by decide), r₂.gpr _ (by decide)]
    obtain ⟨hcar, hc1⟩ := carry_step (s₃.gpr .t0) (s₃.gpr .t1) (s₃.gpr .t3) (by rw [a3]; exact c₁)
    have g4t0 : s₄.gpr .t0 = s₃.gpr .t0 + s₃.gpr .t1 := u₄.gpr
    have g4t1 : s₄.gpr .t1 = s₃.gpr .t1 := u₄.other _ (by decide)
    have g4t3 : s₄.gpr .t3 = s₃.gpr .t3 := u₄.other _ (by decide)
    have g5t2 : s₅.gpr .t2 = if s₃.gpr .t0 + s₃.gpr .t1 < s₃.gpr .t1 then 1 else 0 := by
      rw [u₅.gpr, g4t0, g4t1]
    have g5t0 : s₅.gpr .t0 = s₃.gpr .t0 + s₃.gpr .t1 := by rw [u₅.other _ (by decide), g4t0]
    have g5t3 : s₅.gpr .t3 = s₃.gpr .t3 := by rw [u₅.other _ (by decide), g4t3]
    have g6t0 : s₆.gpr .t0 = (s₃.gpr .t0 + s₃.gpr .t1) + s₃.gpr .t3 := by rw [u₆.gpr, g5t0, g5t3]
    have g6t2 : s₆.gpr .t2 = if s₃.gpr .t0 + s₃.gpr .t1 < s₃.gpr .t1 then 1 else 0 := by
      rw [u₆.other _ (by decide), g5t2]
    have g6t3 : s₆.gpr .t3 = s₃.gpr .t3 := by rw [u₆.other _ (by decide), g5t3]
    have g7t4 : s₇.gpr .t4 = if (s₃.gpr .t0 + s₃.gpr .t1) + s₃.gpr .t3 < s₃.gpr .t3 then 1 else 0 := by
      rw [u₇.gpr, g6t0, g6t3]
    have g7t2 : s₇.gpr .t2 = if s₃.gpr .t0 + s₃.gpr .t1 < s₃.gpr .t1 then 1 else 0 := by
      rw [u₇.other _ (by decide), g6t2]
    have g7t0 : s₇.gpr .t0 = (s₃.gpr .t0 + s₃.gpr .t1) + s₃.gpr .t3 := by rw [u₇.other _ (by decide), g6t0]
    have e8 : s₈.gpr .t3 = ((if s₃.gpr .t0 + s₃.gpr .t1 < s₃.gpr .t1 then (1 : BitVec 64) else 0) |||
        (if (s₃.gpr .t0 + s₃.gpr .t1) + s₃.gpr .t3 < s₃.gpr .t3 then 1 else 0)) := by
      rw [u₈.gpr, g7t2, g7t4]
    have e0 : s₈.gpr .t0 = (s₃.gpr .t0 + s₃.gpr .t1) + s₃.gpr .t3 := by rw [u₈.other _ (by decide), g7t0]
    have m₈ : s₈.mem = s₁.mem := by rw [u₈.mem, u₇.mem, u₆.mem, u₅.mem, u₄.mem, u₃.mem, m₂]
    obtain O₉ : Outside base (2272 + 8 * m) 8 s₈.mem s₉.mem := by
      rw [u₉.mem]; exact writeW_outside _ _ _ (by omega_using [hm])
    -- The words of `k` and of `c₀`, as they were.
    obtain O₁' : ∀ d, d + 8 ≤ 2272 → word s₁.mem base d = word s.mem base d := fun d hd =>
      O₁.word (by omega_using [hd]) (by omega_using [hd])
    have kw : (s₃.gpr .t0).toNat = (if m < 6 then (word s.mem base (1552 + 8 * m)).toNat else 0) := by
      rw [a0, k₂, O₁' _ (by omega_using [hm])]
    have dw : (s₃.gpr .t1).toNat = (word s.mem base (880 + 8 * m)).toNat := by
      rw [a1, m₂, O₁' _ (by omega_using [hm])]
    have kL : kLow s.mem base (m + 1) = kLow s.mem base m +
        2 ^ (64 * m) * (if m < 6 then (word s.mem base (1552 + 8 * m)).toNat else 0) := by
      simp only [kLow]
      by_cases h4 : m < 6
      · rw [show min (m + 1) 6 = m + 1 by omega_using [h4], show min m 6 = m by omega_using [h4],
          wordsVal_succ_top]
        simp only [h4, ↓reduceIte]
      · rw [show min (m + 1) 6 = 6 by omega_using [h4], show min m 6 = 6 by omega_using [h4, hm]]
        simp only [h4, ↓reduceIte, Nat.mul_zero, Nat.add_zero]
    have dL : wordsVal s.mem base 880 (m + 1) = wordsVal s.mem base 880 m +
        2 ^ (64 * m) * (word s.mem base (880 + 8 * m)).toNat := wordsVal_succ_top _ _ _ _
    have vL : wordsVal s₉.mem base 2272 (m + 1) = wordsVal s₁.mem base 2272 m +
        2 ^ (64 * m) * (s₈.gpr .t0).toNat := by
      rw [wordsVal_succ_top, u₉.mem, word_writeW_self, ← u₉.mem, O₉.wordsVal (by omega_using [hm]) (by omega_using [hm]),
        m₈]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [vL, kL, dL, u₉.gpr, e8, e0, show 64 * (m + 1) = 64 * m + 64 by omega_using [], Nat.pow_add]
      rw [← kw, ← dw]
      have hP := congrArg (2 ^ (64 * m) * ·) hcar
      simp only [Nat.mul_add] at hP
      rw [← a3] at v₁
      rw [Nat.mul_assoc]
      omega_using [hP, v₁]
    · rw [u₉.gpr, e8]; exact hc1
    · exact r₁.trans ((r₂.mono (by decide)).trans ((u₃.rest (by decide)).trans ((u₄.rest (by decide)).trans
        ((u₅.rest (by decide)).trans ((u₆.rest (by decide)).trans ((u₇.rest (by decide)).trans
        ((u₈.rest (by decide)).trans ((u₉.rest []).mono (by decide)))))))))
    · rw [← m₈] at O₁
      exact (O₁.mono (Nat.le_refl _) (by omega_using [])).trans (O₉.mono (by omega_using []) (by omega_using []))

/-! ## The body -/

/-- What the body writes. -/
abbrev bodyW : List (Nat × Nat) := [(2272, 56), (736, 816), (3712, 384)]

/-- The body: `B = k + c₀` at `KC`, then the `2 nc` steps leave `R`
representing `[hHi B]P`, both rounds of the comb. -/
theorem body_ok {C : Curve} {F : Field} {f : CombForm} {P : Point C} {tbl : List (List (Nat × Nat))}
    {nc : Nat} (h : HCfg C F f P tbl nc) {s : State} {base T : Addr} (hw : WsReg s base) (h2 : s.gpr .s4 = T)
    (hT : TabH nc (hWords C.p tbl) s base T) (hz : wordsVal s.mem base 208 6 = 0)
    (hone : wordsVal s.mem base 304 6 = 2 ^ 384 % C.p)
    (ha : tmv C 6 base s 352 = Fin.ofNat C.p C.a) (hb : tmv C 6 base s (b3At f) = Fin.ofNat C.p (f.b3 C.b))
    (hap : wordsVal s.mem base 352 6 < C.p) (hbp : wordsVal s.mem base (b3At f) 6 < C.p)
    {c0 : Nat} (hc0 : c0 + 2 ^ (64 * 6) ≤ 2 ^ (64 * 7)) :
    WP isa (Impl.Ecdsa.RISCV64.CombH.Cfg.body (c6 F) f nc c0) s fun s' =>
      Kc s s' ∧ Unch base bodyW s.mem s'.mem ∧ TabH nc (hWords C.p tbl) s' base T ∧
      (∀ x ∈ [736, 784, 832], wordsVal s'.mem base x 6 < C.p) ∧
      Rep C (tmv C 6 base s' 736) (tmv C 6 base s' 784) (tmv C 6 base s' 832)
        (zmul (hHi (wordsVal s.mem base 1552 6 + c0) 7 2 nc 0) P) := by
  have hn := hw.nowrap
  have hnc := h.nc19
  have hb3 : b3At f = 400 ∨ b3At f = 1984 := by cases f <;> simp [b3At]
  rw [show Impl.Ecdsa.RISCV64.CombH.Cfg.body (c6 F) f nc c0 =
      .seq (.block (Impl.Ecdh.RISCV64.setConst (p384.n + 1) (p384.sl DX) c0 ++
        Impl.Ecdsa.RISCV64.CombH.Cfg.addWords p384 (p384.n + 1) ++ [.li ctr ((2 * nc : Nat) : Int)]))
        (.loop (Impl.Ecdsa.RISCV64.CombH.Cfg.step (c6 F) f nc) more) from rfl,
    show p384.n = 6 from rfl, show p384.sl DX = 880 from rfl, show (6 + 1 : Nat) = 7 from rfl]
  simp only [List.append_assoc]
  refine WP.seq ?_
  -- `c₀` at `DX`.
  refine WP.block_append (WP.mono (VG.Proof.Weierstrass.RISCV64.setConst_ok 7 hw (o := 880) (x := c0) (by decide)
    (by decide)) fun s₁ ⟨r₁, O₁, e₁⟩ => ?_)
  obtain hw₁ := hw.of_rest r₁
  -- `B = k + c₀` at `KC`.
  refine WP.block_append (WP.mono (addWords_ok 7 (by decide) hw₁) fun s₂ ⟨v₂, c₂, r₂, O₂⟩ => ?_)
  obtain hw₂ := hw₁.of_rest r₂
  refine wp_li (by omega_using [hnc]) fun s₃ u₃ => WP.block_nil ?_
  obtain hw₃ : WsReg s₃ base := hw₂.of_kc (Kc.of_rest (u₃.rest (ws := [.s1]) (by decide)))
  obtain m₃ : s₃.mem = s₂.mem := u₃.mem
  obtain U₃ : Unch base [(880, 56), (2272, 56)] s.mem s₃.mem := by rw [m₃]; exact O₁.unch.trans O₂.unch
  obtain e₃ : ∀ d, d + 48 ≤ 880 ∨ 936 ≤ d → d + 48 ≤ 2272 ∨ 2328 ≤ d → d + 48 ≤ 4096 →
      wordsVal s₃.mem base d 6 = wordsVal s.mem base d 6 := fun d h1 h2 h3 =>
    U₃.wordsVal (by simp; omega_using [h1, h2]) (by omega_using [h3])
  obtain hk : wordsVal s₁.mem base 1552 6 = wordsVal s.mem base 1552 6 :=
    O₁.wordsVal (by omega_using []) (by omega_using [])
  obtain hB : bOf s₃.mem base = wordsVal s.mem base 1552 6 + c0 := by
    have hl := wordsVal_lt s.mem base 1552 6
    have hv := wordsVal_lt s₂.mem base 2272 7
    simp only [kLow, show min 7 6 = 6 from rfl, hk] at v₂
    rw [e₁] at v₂
    show wordsVal s₃.mem base 2272 7 = _
    rw [m₃]
    generalize 2 ^ (64 * 7) = W at hc0 v₂ hv
    generalize 2 ^ (64 * 6) = W' at hc0 hl
    rw [Nat.mod_eq_of_lt (show c0 < W by omega_using [hc0, hl])] at v₂
    rcases Nat.lt_or_ge (s₂.gpr .t3).toNat 1 with hc | hc
    · rw [show (s₂.gpr .t3).toNat = 0 by omega_using [hc], Nat.mul_zero, Nat.add_zero] at v₂; exact v₂
    · exfalso
      have : W * 1 ≤ W * (s₂.gpr .t3).toNat := Nat.mul_le_mul_left _ hc
      omega_using [v₂, this, hl, hc0, hv]
  obtain hT₃ : TabH nc (hWords C.p tbl) s₃ base T :=
    hT.of_unch (by rw [u₃.rd, r₂.rd, r₁.rd]) (by decide) U₃
  obtain eA : ∀ d ∈ [352, b3At f], wordsVal s₃.mem base d 6 = wordsVal s.mem base d 6 := by
    intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | e
    · exact e₃ _ (by omega_using []) (by omega_using []) (by omega_using [])
    · rw [e]; rcases hb3 with e' | e' <;> rw [e'] <;>
        exact e₃ _ (by omega_using []) (by omega_using []) (by omega_using [])
  obtain hP : HPre C f base T s₃ := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [u₃.other _ (by decide), r₂.gpr _ (by decide), r₁.gpr _ (by decide), h2]
    · rw [e₃ 208 (by omega_using []) (by omega_using []) (by omega_using [])]; exact hz
    · rw [e₃ 304 (by omega_using []) (by omega_using []) (by omega_using [])]; exact hone
    · simp only [tmv]; rw [eA 352 (by simp)]; exact ha
    · simp only [tmv]; rw [eA (b3At f) (by simp)]; exact hb
    · rw [eA 352 (by simp)]; exact hap
    · rw [eA (b3At f) (by simp)]; exact hbp
  obtain hI : HInv C P tbl nc base T s₃ s₃ (2 * nc) :=
    ⟨hw₃, u₃.gpr, Kc.refl _, Unch.refl _ _ _, hT₃, fun hl => absurd hl (Nat.lt_irrefl _),
      fun hl => absurd hl (Nat.lt_irrefl _)⟩
  -- The steps.
  refine countLoop_ok (Inv := fun j s' => HInv C P tbl nc base T s₃ s' j) (n := 2 * nc) (fun j s' hi => hi.ctr)
    (fun j s' h1 h2 hi => step_ok h hP h1 h2 hi) (fun s' hi => ?_) (by omega_using [h.nc1])
    (by omega_using [hnc]) hI
  obtain r₀ : Rest [.t0, .t1, .t2, .t3, .t4] s s₂ := (r₁.mono (by decide)).trans r₂
  refine ⟨(Kc.of_rest r₀).trans ((Kc.of_rest (u₃.rest (ws := [.s1]) (by decide))).trans hi.keep),
    ((U₃.trans hi.unch).cover (by decide)), hi.tab, hi.lt (by omega_using [h.nc1]), ?_⟩
  have hr := hi.rep (by omega_using [h.nc1])
  rw [hAcc_zero _ _ h.nc1, hB] at hr
  exact hr

/-- `[hHi B]P = [k]G`, for `B = k + c₀`, `P` the table's point. -/
theorem hamb_rep {C : Curve} {F : Field} {f : CombForm} {P : Point C} {tbl : List (List (Nat × Nat))}
    {nc : Nat} (h : HCfg C F f P tbl nc) {b : Nat} (hnb : C.n < 2 ^ b) (hb : b ≤ 14 * nc) (hodd : C.n % 2 = 1)
    {k : Nat} (hk : k < C.n) :
    zmul (hHi (k + Impl.Ecdsa.RISCV64.CombH.hC0 C.n nc) 7 2 nc 0) P = Spec.Weierstrass.mul k (Spec.Weierstrass.G C) := by
  rw [hHi_zero, show nc * 7 * 2 = 14 * nc by omega_using []]
  exact hamb_final h.law h.hamb.onP h.hamb.dbl h.hamb.ord hk (le_two_pow hnb hb) (by have := h.nc1; omega_using [this])
    hodd

/-- `c₀ + 2³⁸⁴ ≤ 2⁴⁴⁸`: `B` fits the seven words at `KC`. -/
theorem hC0_fits (n : Nat) {nc : Nat} (hnc : nc ≤ 28) :
    Impl.Ecdsa.RISCV64.CombH.hC0 n nc + 2 ^ (64 * 6) ≤ 2 ^ (64 * 7) := by
  -- The exponents as a variable, so that no power past the elaborator's threshold is evaluated.
  generalize hE : (447 : Nat) = E
  rw [show 64 * 6 = 384 from rfl, show 64 * 7 = E + 1 by omega_using [hE], Nat.pow_succ' (n := E)]
  obtain h1 : Impl.Ecdsa.RISCV64.CombH.hC0 n nc ≤ 2 ^ E := by
    unfold Impl.Ecdsa.RISCV64.CombH.hC0
    have := Nat.pow_le_pow_right (n := 2) (show 0 < 2 by decide) (show 14 * nc ≤ E by omega_using [hnc, hE])
    exact Nat.le_trans (Nat.div_le_self _ _) (Nat.le_trans (Nat.sub_le _ _) (Nat.le_trans (Nat.sub_le _ _) this))
  obtain h2 : 2 ^ 384 ≤ 2 ^ E := Nat.pow_le_pow_right (n := 2) (show 0 < 2 by decide) (by omega_using [hE])
  generalize 2 ^ E = X at h1 h2 ⊢
  omega_using [h1, h2]

end

end VG.Proof.Ecdsa.RISCV64.P384.Comb
