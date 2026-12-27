module

public import VerifiedGarbage.Proof.Ecdsa.RISCV64.CombH.Main
public import VerifiedGarbage.Proof.Ecdsa.RISCV64.CombH.Acc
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
  carry_step eval_eq_ofNat bv_of bv_shl ite_t ite_f funnel_bit wp_mul le_two_pow hCmbA hCmbA_lt posA_ok aJ aT aJ_pre
  aJ_post aJ_dbl aJ_top1 aJ_top0 aJ_first aT_first aT_dbl aT_mid aT_pre0 aT_zero aJ_aT HSafe aJ_zero_ne aT_zero_ne
  invJ_rep_ne invJ_z_ne maddIP_run dblIP_run fromJIP_run hRnd_lo hCmbA_lo hCmbA_succ_lt hCmbA_pos liAt_lt)

/-! ## The scan of a table's entries -/

section

open VG VG.RISCV64 VG.RISCV64.Steps VG.Impl.Ecdsa.RISCV64.Comb VG.Proof.Mont
open VG.Proof.Weierstrass.RISCV64 (maskOf WsReg sd_ws)
open VG.Impl.Ecdsa.RISCV64 (DX)
open VG.Proof.Ecdsa.RISCV64.Joint (wp_addAt)

/-- The address of quadword `q` of entry `e` of the row at `T`. -/
abbrev entAddr (T : Addr) (q e : Nat) : Addr := T + BitVec.ofNat 64 (8 * q + 96 * e)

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
    rw [u₅.gpr, u₄.gpr, u₄.other .s5 (by decide), u₃.gpr, u₃.other .s5 (by decide), hw.s0, h0]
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

/-- `x R mod p`. -/
abbrev montOf (p x : Nat) : Nat := x * 2 ^ 384 % p

/-- The registers the entry's selection writes. -/
abbrev selRegs : List Reg := [.t0, .t1, .t2, .t3, .t4, .t5, .t6, .a0, .a1, .a2, .a3, .a4, .a5, .a6, .a7]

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

end

/-! ## A step -/

section

open VG VG.RISCV64 VG.RISCV64.Steps VG.Impl.Ecdsa.RISCV64.Comb VG.Proof.Mont VG.Impl.Ecdsa.RISCV64
open VG.Impl.Weierstrass VG.Impl.Weierstrass.RISCV64
open VG.Proof.Weierstrass VG.Proof.Weierstrass.RISCV64
open VG.Proof.Ecdsa.RISCV64.P384 (W field_ok unit)
open VG.Proof.X25519.RISCV64 (Rest)
open VG.Spec.Weierstrass (Curve Fe Point)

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

/-! ## One accumulator over the rounds (`combFnA`) -/

section

open VG.Impl.Weierstrass VG.Proof.Weierstrass VG.Proof.Weierstrass.RISCV64
open VG.Spec.Weierstrass (Curve Fe Point)

/-- The slots of the formulas: zero, `a`, `b`, `R`, `D`, `T`, the
temporaries and `J`. -/
abbrev accSl : List Nat :=
  [208, 352, 1984, 736, 784, 832, 880, 928, 976, 1024, 1072, 1120, 1168, 1216, 1264, 1312, 1360, 1408, 2416, 2464, 2512]

theorem accLay : Lay p384.MP' (own 6) (· ∈ accSl) :=
  ⟨by decide, fun x y hx hy => apart_of (n := 8 * 6) (l := accSl) (by decide) x hx y hy, by decide, by decide⟩

/-- A field program on the slots `accSl`, from the values the state holds. -/
theorem fp4_ok {C : Curve} (F : Field) (hF : FieldOk F) (hk : F.S.k = 6) (hm : F.S.m = C.p)
    (hu : UnitMod C.p (2 ^ 384)) {s : State} {base : Addr} (hw : WsReg s base) (ops : List FOp) (V : List Nat)
    (hS : ∀ op ∈ ops, ∀ x ∈ op.out :: op.ins, x ∈ accSl) (hV : ∀ x ∈ V, x ∈ accSl)
    (hlt : ∀ x ∈ V, wordsVal s.mem base x 6 < C.p) (hR : readsOk ops V = true) :
    WP isa (fprog F ops) s fun s' => KeepR 6 base (ops.map FOp.out) s s' ∧
      ∀ x ∈ validAfter ops V, wordsVal s'.mem base x 6 < C.p ∧
        tmv C 6 base s' x = runOps ops (fun y => tmv C 6 base s y) x := by
  obtain ⟨⟨cv, wh, m, k, ds⟩, fmul, fadd, fsub, fmulA, faddA, fsubA⟩ := F
  dsimp only at hk hm
  subst hk hm
  have hI : Inv 6 base C.p (· ∈ accSl) V (fun x => tmv C 6 base s x) s := ⟨hw, hV, hlt, fun _ _ => rfl⟩
  exact WP.mono (fprog_ok (M := p384.MP') (F := ⟨⟨cv, wh, C.p, 6, ds⟩, fmul, fadd, fsub, fmulA, faddA, fsubA⟩)
    hF rfl accLay (fun x hx => by have := (by decide : ∀ x ∈ accSl, x < 4095) x hx; exact this) hu ops hI hS hR)
    fun s' ⟨K, I⟩ => ⟨K, fun x hx => ⟨I.lt x hx, I.val x hx⟩⟩

end

end

end VG.Proof.Ecdsa.RISCV64.P384.Comb
