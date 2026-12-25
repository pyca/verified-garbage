module

public import VerifiedGarbage.Impl.Weierstrass.AArch64.InvNeon
public import VerifiedGarbage.Proof.Divstep.PeriodThree
public import VerifiedGarbage.Proof.Ed25519.AArch64.Step
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
import VerifiedGarbage.Proof.Framework.AArch64.Exec
import VerifiedGarbage.Proof.Framework.AArch64.Simd64
import VerifiedGarbage.Proof.Framework.AArch64.Simd
public import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Framework.PlainSimp
import VerifiedGarbage.Proof.Weierstrass.AArch64.InvStep
import VerifiedGarbage.Proof.Bignum.Math
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The NEON inversion: a group's divsteps on words

`Neon.stepCode k`, divstep `k` of a group on the registers `x1`, `x4`–`x8`
(`wstep`), and the rows' representation of a state of `periodThree`
(`Rep`): `x5` is `f`, `x6` is `g` times 4 before an even step and 2 before an
odd one, the counter is `-y` in `x4` before phase 0 and `y` in `x1` before
phases 1 and 2.
-/

-- separate module: the core's limb steps, which a change to the proofs of its groups (`InvNeonGroup`) does not rebuild

@[expose] public section

namespace VG.Proof.Weierstrass.AArch64.Neon

open VG VG.AArch64 VG.Impl.Weierstrass.AArch64.Neon
open VG.Proof.Ed25519.AArch64 (read_x)
open VG.Proof.Divstep.Periodic (step periodThree step_cases publicKind sign bit run run_succ run_odd mat mat_spec
  mat_rowsLe mat_abs_qr_lt Mat Rule bit_cases)
open VG.Proof.Weierstrass.AArch64 (one64 add_not0_one' toInt_not0 int_m1p1)

/-- The registers a step reads and writes: `x1`, `x4`, `x5`, `x6`, `x8`. -/
structure Rows where
  b : BitVec 64
  y : BitVec 64
  F : BitVec 64
  G : BitVec 64
  H : BitVec 64

/-- The rows of a state. -/
def rowsOf (s : State) : Rows := ⟨s.gpr .x1, s.gpr .x4, s.gpr .x5, s.gpr .x6, s.gpr .x8⟩

/-- Divstep `k` on the rows, as `stepCode k` computes it. -/
def wstep (k : Nat) (w : Rows) : Rows :=
  let even := k % 2 = 0
  let t : Bool := if even then w.G.getLsbD 2 else w.G.getLsbD 1
  let H := if even then (if 0 < k then w.G.sshiftRight 2 else w.H) else w.G.sshiftRight 1
  let P := if even then (if k % 3 = 2 then H + w.F else H - w.F)
    else (if k % 3 = 2 then w.G + (w.F <<< 1) else w.G - (w.F <<< 1))
  let G := if t then P else (if even then H else w.G)
  let swap : Bool := if k % 3 = 0 then t && decide (w.y.toInt ≤ 0) else t && decide (0 ≤ w.b.toInt)
  let F := if swap then H else w.F
  match k % 3 with
  | 0 => ⟨if swap then w.y else -w.y, w.y, F, G, H⟩
  | 1 => ⟨if swap then w.y else w.b + 1, w.y, F, G, H⟩
  | _ => ⟨w.b, if swap then w.b else ~~~w.b, F, G, H⟩

/-- What a block of scalar code keeps: the other registers, the memory, the
vector registers and the permissions. -/
def Kp (rs : List Reg) (s s' : State) : Prop :=
  (∀ r, r ∉ rs → s'.gpr r = s.gpr r) ∧ s'.mem = s.mem ∧ s'.v = s.v ∧ s'.rd = s.rd ∧ s'.wr = s.wr ∧
    s'.sp = s.sp

/-- The registers `stepCode` writes. -/
abbrev stepRegs : List Reg := [.x1, .x4, .x5, .x6, .x7, .x8]

theorem stepCode_shape (k : Nat) :
    (k = 0) ∨ (0 < k ∧ k % 6 = 0) ∨ k % 6 = 1 ∨ k % 6 = 2 ∨ k % 6 = 3 ∨ k % 6 = 4 ∨ k % 6 = 5 := by
  omega_arith


theorem bm4_valid : decodeBitMaskValid 1 62 0 = true := by decide
theorem bm2_valid : decodeBitMaskValid 1 63 0 = true := by decide
theorem bm4 : decodeBitMask 1 62 0 = 4#64 := by decide
theorem bm2 : decodeBitMask 1 63 0 = 2#64 := by decide

/-- Bit `j < 64` by its mask. -/
theorem and_pow_eq_zero (G : BitVec 64) {j : Nat} (hj : j < 64) :
    (G &&& BitVec.ofNat 64 (2 ^ j) = 0) = (G.getLsbD j = false) := by
  apply propext; constructor
  · intro h
    have := congrArg (fun x => x.getLsbD j) h
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_ofNat, Nat.testBit_two_pow_self] at this
    simpa [hj] using this
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_ofNat, Nat.testBit_two_pow]
    by_cases e : j = i
    · subst e; simp [h]
    · simp [e]

theorem and4_zero (G : BitVec 64) : (G &&& 4#64 = 0) = (G.getLsbD 2 = false) := and_pow_eq_zero G (j := 2) (by decide)
theorem and2_zero (G : BitVec 64) : (G &&& 2#64 = 0) = (G.getLsbD 1 = false) := and_pow_eq_zero G (j := 1) (by decide)

/-- A mask of one low bit has a clear sign bit. -/
theorem and_small_msb (G : BitVec 64) {c : BitVec 64} (hc : c.msb = false) : (G &&& c).msb = false := by
  simp [BitVec.msb_and, hc]


/-- `le` and `ge` after comparing `x` with `0`. -/
theorem le_flags (x : BitVec 64) : (!((x.msb == false) && !decide (x = 0))) = decide (x.toInt ≤ 0) := by
  have hm : x.msb = decide (x.toInt < 0) := BitVec.msb_eq_toInt
  have hz : decide (x = 0) = decide (x.toInt = 0) := by
    by_cases h : x = 0
    · subst h; decide
    · rw [decide_eq_false h, decide_eq_false (fun e => h (BitVec.eq_of_toInt_eq (by rw [e]; rfl)))]
  rw [hm, hz]
  by_cases n : x.toInt < 0
  · rw [decide_eq_true n, decide_eq_false (show ¬ x.toInt = 0 by omega), decide_eq_true (show x.toInt ≤ 0 by omega)]; rfl
  · by_cases z : x.toInt = 0
    · rw [decide_eq_false n, decide_eq_true z, decide_eq_true (show x.toInt ≤ 0 by omega)]; rfl
    · rw [decide_eq_false n, decide_eq_false z, decide_eq_false (show ¬ x.toInt ≤ 0 by omega)]; rfl
theorem ge_flags (x : BitVec 64) : (x.msb == false) = decide (0 ≤ x.toInt) := by
  have hm : x.msb = decide (x.toInt < 0) := BitVec.msb_eq_toInt
  rw [hm]; by_cases n : x.toInt < 0
  · rw [decide_eq_true n, decide_eq_false (show ¬ 0 ≤ x.toInt by omega)]; rfl
  · rw [decide_eq_false n, decide_eq_true (show 0 ≤ x.toInt by omega)]; rfl

theorem le_flags' (x : BitVec 64) : (!(decide (0 ≤ x.toInt) && !decide (x = 0))) = decide (x.toInt ≤ 0) := by
  rw [← ge_flags]; exact le_flags x

theorem testBit_nzcv0 (i : Nat) : Nat.testBit 0 i = false := Nat.zero_testBit i
theorem testBit_nzcv8 : Nat.testBit 8 3 = true ∧ Nat.testBit 8 2 = false ∧ Nat.testBit 8 1 = false ∧
    Nat.testBit 8 0 = false := by decide

/-- Step `k`'s block computes `wstep k`. -/
theorem stepCode_ok (s : State) (k : Nat) :
    WP isa (.block (stepCode k)) s fun s' => rowsOf s' = wstep k (rowsOf s) ∧ Kp stepRegs s s' := by
  apply WP.of_runBlock
  obtain ⟨t2, ht2⟩ : ∃ t, (s.gpr .x6).getLsbD 2 = t := ⟨_, rfl⟩
  obtain ⟨t1, ht1⟩ : ∃ t, (s.gpr .x6).getLsbD 1 = t := ⟨_, rfl⟩
  rcases stepCode_shape k with h | ⟨hk, h⟩ | h | h | h | h | h
  · subst h
    by_cases hc : (s.gpr .x4).toInt ≤ 0 <;> cases t2 <;>
    simp only [stepCode, wstep, rowsOf, Nat.zero_mod, Nat.lt_irrefl, gt_iff_lt, ↓reduceIte, bne_iff_ne, ne_eq,
      not_false_eq_true, List.cons_append, List.nil_append, List.append_nil,
      runBlock_cons, runStep_some, runBlock_nil, exec, read_x, RegUpd.gpr_write, BitVec.setWidth_eq,
      reduceCtorEq, Option.some.injEq, exists_eq_left', CondCode.holds, State.flagsAdd, bm4_valid, bm4,
      and4_zero, RegUpd.nf_write, RegUpd.zf_write, RegUpd.vf_write, one64,
      add_not0_one', toInt_not0, int_m1p1, show (0 : Nat) < 32 ∧ (0 : Nat) < 16 from by decide, and_self,
      Size.bits, Bool.toNat_true, ge_flags, le_flags', ht2, hc, decide_true, decide_false, Bool.not_true,
      Bool.not_false, Bool.false_eq_true, Bool.and_true, Bool.and_false,
      testBit_nzcv0, beq_self_eq_true,
      Kp, RegUpd.mem_write, RegUpd.v_write, RegUpd.rd_write, RegUpd.wr_write, RegUpd.sp_write, and_true, true_and,
      Nat.cast_one, not_true_eq_false]
    all_goals
      intro r hr
      simp only [stepRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      obtain ⟨h1, h4, h5, h6, h7, h8⟩ := hr
      simp only [h1, h5, h6, h7, ↓reduceIte]
  · obtain h2 : k % 2 = 0 := by omega
    obtain h3 : k % 3 = 0 := by omega
    by_cases hc : (s.gpr .x4).toInt ≤ 0 <;> cases t2 <;>
    simp only [stepCode, wstep, rowsOf, gt_iff_lt, Nat.reduceLT, ↓reduceIte, bne_iff_ne, ne_eq,
      not_false_eq_true, List.cons_append, List.nil_append,
      runBlock_cons, runStep_some, runBlock_nil, exec, read_x, RegUpd.gpr_write, BitVec.setWidth_eq,
      reduceCtorEq, Option.some.injEq, exists_eq_left', CondCode.holds, State.flagsAdd, bm4_valid, bm4,
      and4_zero, RegUpd.nf_write, RegUpd.zf_write, RegUpd.vf_write, one64,
      add_not0_one', toInt_not0, int_m1p1, show (0 : Nat) < 32 ∧ (0 : Nat) < 16 from by decide, and_self,
      Size.bits, Bool.toNat_true, ge_flags, le_flags', ht2, hc, h2, h3, hk, decide_true, decide_false, Bool.not_true,
      Bool.not_false, Bool.false_eq_true, Bool.and_true, Bool.and_false,
      testBit_nzcv0, beq_self_eq_true,
      Kp, RegUpd.mem_write, RegUpd.v_write, RegUpd.rd_write, RegUpd.wr_write, RegUpd.sp_write, and_true, true_and,
      Nat.cast_one, not_true_eq_false]
    all_goals
      intro r hr
      simp only [stepRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      obtain ⟨h1, h4, h5, h6, h7, h8⟩ := hr
      simp only [h1, h5, h6, h7, h8, ↓reduceIte]
  · obtain h2 : k % 2 = 1 := by omega
    obtain h3 : k % 3 = 1 := by omega
    obtain hk : 0 < k := by omega
    by_cases hc : 0 ≤ (s.gpr .x1).toInt <;> cases t1 <;>
    simp only [stepCode, wstep, rowsOf, Nat.reduceLT, Bool.true_beq, RegShift.eval, ↓reduceIte, bne_iff_ne, ne_eq,
      Nat.reduceEqDiff, not_false_eq_true, List.cons_append, List.nil_append,
      runBlock_cons, runStep_some, runBlock_nil, exec, read_x, RegUpd.gpr_write, BitVec.setWidth_eq,
      reduceCtorEq, Option.some.injEq, exists_eq_left', CondCode.holds, State.flagsAdd, bm2_valid, bm2,
      and2_zero, RegUpd.nf_write, RegUpd.zf_write, RegUpd.vf_write, one64,
      add_not0_one', toInt_not0, int_m1p1, show (0 : Nat) < 32 ∧ (0 : Nat) < 16 from by decide, and_self,
      Size.bits, Bool.toNat_true, ge_flags, ht1, hc, h2, h3, decide_true, decide_false, Bool.not_true,
      Bool.not_false, Bool.false_eq_true, Bool.and_true, Bool.and_false,
      testBit_nzcv8.1, testBit_nzcv8.2.1, testBit_nzcv8.2.2.1, testBit_nzcv8.2.2.2,
      Kp, RegUpd.mem_write, RegUpd.v_write, RegUpd.rd_write, RegUpd.wr_write, RegUpd.sp_write, and_true, true_and,
      Nat.cast_one, not_true_eq_false]
    all_goals
      intro r hr
      simp only [stepRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      obtain ⟨h1, h4, h5, h6, h7, h8⟩ := hr
      simp only [h1, h5, h6, h7, h8, ↓reduceIte]
  · obtain h2 : k % 2 = 0 := by omega
    obtain h3 : k % 3 = 2 := by omega
    obtain hk : 0 < k := by omega
    by_cases hc : 0 ≤ (s.gpr .x1).toInt <;> cases t2 <;>
    simp only [stepCode, wstep, rowsOf, gt_iff_lt, Nat.reduceLT, Bool.true_beq, ↓reduceIte, bne_iff_ne, ne_eq,
      List.cons_append, List.nil_append,
      runBlock_cons, runStep_some, runBlock_nil, exec, read_x, RegUpd.gpr_write, BitVec.setWidth_eq,
      reduceCtorEq, Option.some.injEq, exists_eq_left', CondCode.holds, State.flagsAdd, bm4_valid, bm4,
      and4_zero, RegUpd.nf_write, RegUpd.zf_write, RegUpd.vf_write, one64,
      add_not0_one', toInt_not0, int_m1p1, show (0 : Nat) < 32 ∧ (0 : Nat) < 16 from by decide, and_self,
      Size.bits, Bool.toNat_true, ge_flags, ht2, hc, h2, h3, hk, decide_true, decide_false, Bool.not_true,
      Bool.not_false, Bool.false_eq_true, Bool.and_true, Bool.and_false,
      testBit_nzcv8.1, testBit_nzcv8.2.1, testBit_nzcv8.2.2.1, testBit_nzcv8.2.2.2,
      Kp, RegUpd.mem_write, RegUpd.v_write, RegUpd.rd_write, RegUpd.wr_write, RegUpd.sp_write, and_true, true_and,
      Nat.cast_one, not_true_eq_false]
    all_goals
      intro r hr
      simp only [stepRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      obtain ⟨h1, h4, h5, h6, h7, h8⟩ := hr
      simp only [h4, h5, h6, h7, h8, ↓reduceIte]
  · obtain h2 : k % 2 = 1 := by omega
    obtain h3 : k % 3 = 0 := by omega
    obtain hk : 0 < k := by omega
    by_cases hc : (s.gpr .x4).toInt ≤ 0 <;> cases t1 <;>
    simp only [stepCode, wstep, rowsOf, Nat.reduceLT, RegShift.eval, ↓reduceIte, bne_iff_ne, ne_eq,
      not_false_eq_true, List.cons_append, List.nil_append,
      runBlock_cons, runStep_some, runBlock_nil, exec, read_x, RegUpd.gpr_write, BitVec.setWidth_eq,
      reduceCtorEq, Option.some.injEq, exists_eq_left', CondCode.holds, State.flagsAdd, bm2_valid, bm2,
      and2_zero, RegUpd.nf_write, RegUpd.zf_write, RegUpd.vf_write, one64,
      add_not0_one', toInt_not0, int_m1p1, show (0 : Nat) < 32 ∧ (0 : Nat) < 16 from by decide, and_self,
      Size.bits, Bool.toNat_true, ge_flags, le_flags', ht1, hc, h2, h3, decide_true, decide_false, Bool.not_true,
      Bool.not_false, Bool.false_eq_true, Bool.and_true, Bool.and_false,
      testBit_nzcv0, beq_self_eq_true,
      Kp, RegUpd.mem_write, RegUpd.v_write, RegUpd.rd_write, RegUpd.wr_write, RegUpd.sp_write, and_true, true_and,
      Nat.cast_one, not_true_eq_false]
    all_goals
      intro r hr
      simp only [stepRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      obtain ⟨h1, h4, h5, h6, h7, h8⟩ := hr
      simp only [h1, h5, h6, h7, h8, ↓reduceIte]
  · obtain h2 : k % 2 = 0 := by omega
    obtain h3 : k % 3 = 1 := by omega
    obtain hk : 0 < k := by omega
    by_cases hc : 0 ≤ (s.gpr .x1).toInt <;> cases t2 <;>
    simp only [stepCode, wstep, rowsOf, gt_iff_lt, Nat.reduceLT, Bool.true_beq, ↓reduceIte, bne_iff_ne, ne_eq,
      Nat.reduceEqDiff, not_false_eq_true, List.cons_append, List.nil_append,
      runBlock_cons, runStep_some, runBlock_nil, exec, read_x, RegUpd.gpr_write, BitVec.setWidth_eq,
      reduceCtorEq, Option.some.injEq, exists_eq_left', CondCode.holds, State.flagsAdd, bm4_valid, bm4,
      and4_zero, RegUpd.nf_write, RegUpd.zf_write, RegUpd.vf_write, one64,
      add_not0_one', toInt_not0, int_m1p1, show (0 : Nat) < 32 ∧ (0 : Nat) < 16 from by decide, and_self,
      Size.bits, Bool.toNat_true, ge_flags, ht2, hc, h2, h3, hk, decide_true, decide_false, Bool.not_true,
      Bool.not_false, Bool.false_eq_true, Bool.and_true, Bool.and_false,
      testBit_nzcv8.1, testBit_nzcv8.2.1, testBit_nzcv8.2.2.1, testBit_nzcv8.2.2.2,
      Kp, RegUpd.mem_write, RegUpd.v_write, RegUpd.rd_write, RegUpd.wr_write, RegUpd.sp_write, and_true, true_and,
      Nat.cast_one, not_true_eq_false]
    all_goals
      intro r hr
      simp only [stepRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      obtain ⟨h1, h4, h5, h6, h7, h8⟩ := hr
      simp only [h1, h5, h6, h7, h8, ↓reduceIte]
  · obtain h2 : k % 2 = 1 := by omega
    obtain h3 : k % 3 = 2 := by omega
    obtain hk : 0 < k := by omega
    by_cases hc : 0 ≤ (s.gpr .x1).toInt <;> cases t1 <;>
    simp only [stepCode, wstep, rowsOf, Nat.reduceLT, Bool.true_beq, RegShift.eval, ↓reduceIte, bne_iff_ne, ne_eq,
      List.cons_append, List.nil_append,
      runBlock_cons, runStep_some, runBlock_nil, exec, read_x, RegUpd.gpr_write, BitVec.setWidth_eq,
      reduceCtorEq, Option.some.injEq, exists_eq_left', CondCode.holds, State.flagsAdd, bm2_valid, bm2,
      and2_zero, RegUpd.nf_write, RegUpd.zf_write, RegUpd.vf_write, one64,
      add_not0_one', toInt_not0, int_m1p1, show (0 : Nat) < 32 ∧ (0 : Nat) < 16 from by decide, and_self,
      Size.bits, Bool.toNat_true, ge_flags, ht1, hc, h2, h3, decide_true, decide_false, Bool.not_true,
      Bool.not_false, Bool.false_eq_true, Bool.and_true, Bool.and_false,
      testBit_nzcv8.1, testBit_nzcv8.2.1, testBit_nzcv8.2.2.1, testBit_nzcv8.2.2.2,
      Kp, RegUpd.mem_write, RegUpd.v_write, RegUpd.rd_write, RegUpd.wr_write, RegUpd.sp_write, and_true, true_and,
      Nat.cast_one, not_true_eq_false]
    all_goals
      intro r hr
      simp only [stepRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      obtain ⟨h1, h4, h5, h6, h7, h8⟩ := hr
      simp only [h4, h5, h6, h7, h8, ↓reduceIte]

/-- The word of an integer. -/
def word (a : Int) : BitVec 64 := BitVec.ofInt 64 a

theorem word_toInt {a : Int} (h1 : -2^63 ≤ a) (h2 : a < 2^63) : (word a).toInt = a := by
  rw [word, BitVec.toInt_ofInt, Int.bmod_def]; split <;> omega

theorem word_sshift {a : Int} {n : Nat} (hn : n = 1 ∨ n = 2) (h1 : -2^63 ≤ 2^n * a) (h2 : 2^n * a < 2^63) :
    (word (2^n * a)).sshiftRight n = word a := by
  apply BitVec.eq_of_toInt_eq
  have ha : -2^63 ≤ a ∧ a < 2^63 := by rcases hn with rfl | rfl <;> omega
  rw [BitVec.toInt_sshiftRight, word_toInt h1 h2, word_toInt ha.1 ha.2, Int.shiftRight_eq_div_pow]
  rcases hn with rfl | rfl <;> push_cast <;> omega

theorem word_bit {a : Int} {n : Nat} (hn : n = 1 ∨ n = 2) : (word (2^n * a)).getLsbD n = decide (a % 2 = 1) := by
  rw [BitVec.getLsbD, word, BitVec.toNat_ofInt, Nat.testBit_eq_decide_div_mod_eq]
  rcases hn with rfl | rfl <;> (apply decide_eq_decide.2; push_cast; omega)

theorem word_shl (a : Int) : word a <<< 1 = word (2 * a) := by
  rw [BitVec.shiftLeft_eq_mul_twoPow, word, word, BitVec.ofInt_mul, BitVec.mul_comm]
  congr 1

theorem word_not (a : Int) : ~~~word a = word (-a - 1) := by
  rw [BitVec.not_eq_neg_add, word, word, Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg, BitVec.ofInt_neg,
    BitVec.sub_eq_add_neg]
  congr 2

theorem word_add (a b : Int) : word a + word b = word (a + b) := (BitVec.ofInt_add a b).symm
theorem word_sub (a b : Int) : word a - word b = word (a - b) := by
  rw [word, word, word, Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg, BitVec.sub_eq_add_neg]
theorem word_neg (a : Int) : -word a = word (-a) := BitVec.ofInt_neg.symm
theorem word_add_one (a : Int) : word a + 1 = word (a + 1) := by rw [← word_add]; congr 1

/-- The rows before step `k` of a group represent `s`. -/
def Rep (k : Nat) (w : Rows) (s : Divstep.Periodic.State) : Prop :=
  w.F = word s.f ∧
  (if k = 0 then w.H = word s.g ∧ w.G.getLsbD 2 = decide (s.g % 2 = 1)
    else w.G = word (2 ^ (if k % 2 = 0 then 2 else 1) * s.g)) ∧
  (if k % 3 = 0 then w.y = word (-s.y) else w.b = word s.y) ∧
  (k % 3 = 1 → 0 ≤ s.y → w.y = word (-s.y))

theorem rep_step {k : Nat} {w : Rows} {s : Divstep.Periodic.State} (ho : s.f % 2 = 1) (hy : -2^62 ≤ s.y ∧ s.y < 2^62)
    (hg : k ≠ 0 → -2^63 ≤ 2 ^ (if k % 2 = 0 then 2 else 1) * s.g ∧ 2 ^ (if k % 2 = 0 then 2 else 1) * s.g < 2^63)
    (h : Rep k w s) : Rep (k + 1) (wstep k w) (step (periodThree k) s) := by
  obtain ⟨hF, hG, hc, h1⟩ := h
  -- H and the tested bit
  obtain ⟨hH, ht⟩ : (if k % 2 = 0 then (if 0 < k then w.G.sshiftRight 2 else w.H) else w.G.sshiftRight 1) = word s.g ∧
      (if k % 2 = 0 then w.G.getLsbD 2 else w.G.getLsbD 1) = decide (s.g % 2 = 1) := by
    by_cases k0 : k = 0
    · subst k0; simp only [↓reduceIte] at hG; simpa using hG
    · simp only [k0, ↓reduceIte] at hG
      obtain ⟨g1, g2⟩ := hg k0
      split <;> rename_i h2 <;> simp only [h2, ↓reduceIte] at hG g1 g2 <;> rw [hG]
      · simp only [show 0 < k by omega, ↓reduceIte]
        exact ⟨word_sshift (by omega) g1 g2, word_bit (by omega)⟩
      · exact ⟨word_sshift (by omega) g1 g2, word_bit (by omega)⟩
  have c := step_cases (periodThree k) s ho
  generalize step (periodThree k) s = s' at c
  simp only [periodThree] at c
  have hy0 : (word (-s.y)).toInt = -s.y := word_toInt (by omega) (by omega)
  have hy1 : (word s.y).toInt = s.y := word_toInt (by omega) (by omega)
  simp only [wstep, hH, ht, hF]
  rcases Nat.mod_two_eq_zero_or_one k with h2 | h2 <;>
  obtain h3 | h3 | h3 : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  all_goals
    simp only [h2, h3, ↓reduceIte, Rep, show (k + 1) % 2 = 1 - k % 2 by omega,
      show (k + 1) % 3 = (k % 3 + 1) % 3 by omega, Nat.add_one_ne_zero, publicKind, sign, bit,
      Nat.reduceAdd, Nat.reduceMod, Nat.reduceSub, Bool.false_eq_true, Nat.zero_ne_one,
      Nat.reduceEqDiff, show k % 2 = 1 → k ≠ 0 by omega, false_implies, forall_const,
      Int.reducePow, pow_one, add_zero, sub_zero, neg_mul, one_mul] at hc h1 hG c ⊢
  all_goals
    by_cases hys : 0 ≤ s.y <;>
    rcases c with ⟨hg2, hy', hf', hg'⟩ | ⟨hg2, hy2, hy', hf', hg'⟩ | ⟨hg2, hy2, hy', hf', hg'⟩ <;>
    (try omega) <;>
    simp only [hc, hy0, hy1, hG, hf', hy', word_add, word_sub, word_shl, word_neg, word_not, word_add_one,
      hg2, Int.reduceEq, decide_false, decide_true, Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte,
      neg_nonpos, hys, true_and, and_true, implies_true]
    repeat' apply And.intro
    all_goals first | (congr 1; omega) | exact h1 (by omega) | (intro _; congr 1; omega)

/-! ## A group's steps -/

/-- The state at a group's start: the low limbs of `f` and `g`, `g` with the marker `2^61`. -/
def gstart (y f0 g0 : Int) : Divstep.Periodic.State := ⟨y, f0, g0 + 2 ^ 61⟩

/-- Within a group, `g` stays below `2^61` in size. -/
theorem gstart_g_lt {y f0 g0 : Int} (hf : 0 ≤ f0 ∧ f0 < 2 ^ 30) (hg : 0 ≤ g0 ∧ g0 < 2 ^ 30) (hf1 : f0 % 2 = 1)
    {k : Nat} (hk1 : 1 ≤ k) (hk : k ≤ 30) : |(run periodThree (gstart y f0 g0) k).g| < 2 ^ 61 := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  have hs := (mat_spec periodThree (gstart y f0 g0) hf1 (n + 1)).2
  obtain ⟨-, hrow⟩ := mat_rowsLe periodThree (gstart y f0 g0) (n + 1)
  obtain ⟨-, hr⟩ := mat_abs_qr_lt periodThree (gstart y f0 g0) n
  set T := mat periodThree (gstart y f0 g0) (n + 1)
  set P : Int := 2 ^ (n + 1) with hP
  have hP30 : P ≤ 2 ^ 30 := by rw [hP]; exact pow_le_pow_right₀ (by decide) (by omega)
  have hP0 : 0 < P := by positivity
  simp only [gstart] at hs
  have h1 : |T.q * f0| ≤ |T.q| * 2 ^ 30 := by
    rw [abs_mul, abs_of_nonneg hf.1]; exact mul_le_mul_of_nonneg_left hf.2.le (abs_nonneg _)
  have h2 : |T.r * (g0 + 2 ^ 61)| ≤ |T.r| * (2 ^ 30 + 2 ^ 61) := by
    rw [abs_mul, abs_of_nonneg (show (0 : Int) ≤ g0 + 2 ^ 61 by omega)]
    exact mul_le_mul_of_nonneg_left (show g0 + 2 ^ 61 ≤ 2 ^ 30 + 2 ^ 61 by omega) (abs_nonneg _)
  have h3 := abs_add_le (T.q * f0) (T.r * (g0 + 2 ^ 61))
  have h4 : |P * (run periodThree ⟨y, f0, g0 + 2 ^ 61⟩ (n + 1)).g| < P * 2 ^ 61 := by
    rw [hs]; omega
  rw [abs_mul, abs_of_pos hP0] at h4
  exact lt_of_mul_lt_mul_left h4 hP0.le

theorem run_abs_y (r : Rule) (s : Divstep.Periodic.State) (hf : s.f % 2 = 1) (k : Nat) : |(run r s k).y| ≤ |s.y| + k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [run_succ]
    have := step_cases (r k) (run r s k) (run_odd r s hf k)
    rcases bit_cases (r k).inc with hi | hi <;> rcases bit_cases (r k).off with ho | ho <;>
      rcases this with ⟨-, h, -⟩ | ⟨-, -, h, -⟩ | ⟨-, -, h, -⟩ <;> rw [h] <;> push_cast <;>
      rw [abs_le] at * <;> constructor <;> omega

/-- The rows after the first `k` steps of a group. -/
def wrun : Nat → Rows → Rows
  | 0, w => w
  | k + 1, w => wstep k (wrun k w)

/-- A group's steps on the rows follow `periodThree`. -/
theorem rep_run {w : Rows} {y f0 g0 : Int} (hf : 0 ≤ f0 ∧ f0 < 2 ^ 30) (hg : 0 ≤ g0 ∧ g0 < 2 ^ 30)
    (hf1 : f0 % 2 = 1) (hy : |y| + 30 < 2 ^ 62) (h : Rep 0 w (gstart y f0 g0)) :
    ∀ k ≤ 30, Rep k (wrun k w) (run periodThree (gstart y f0 g0) k) := by
  intro k hk
  induction k with
  | zero => exact h
  | succ k ih =>
    have hy' := run_abs_y periodThree (gstart y f0 g0) hf1 k
    refine rep_step (run_odd _ _ hf1 k) (by rw [show (gstart y f0 g0).y = y from rfl, abs_le] at hy'; omega) ?_ (ih (by omega))
    intro hk0
    have := gstart_g_lt (y := y) hf hg hf1 (k := k) (by omega) (by omega)
    rw [abs_lt] at this
    split <;> constructor <;> omega

/-! ## The group's matrix -/

/-- The seed of the inverse: `a ((3 a) xor 2) ≡ 1 (mod 2^5)` for odd `a`. -/
theorem newton_seed (a : BitVec 64) (ha : a.toNat % 2 = 1) :
    ((a.toNat : Int) * (((a + a <<< 1) ^^^ 2#64)).toNat - 1) % 2 ^ 5 = 0 := by
  have h : (a * ((a + a <<< 1) ^^^ 2#64)).setWidth 5 = 1#5 := by
    rw [BitVec.setWidth_mul _ _ (by decide), BitVec.setWidth_xor, BitVec.setWidth_add _ _ (by decide),
      BitVec.setWidth_shiftLeft_of_le (by decide)]
    have hb : (a.setWidth 5).toNat % 2 = 1 := by rw [BitVec.toNat_setWidth]; omega
    generalize a.setWidth 5 = b at hb
    revert b; decide
  have := congrArg BitVec.toNat h
  rw [BitVec.toNat_setWidth, BitVec.toNat_mul] at this
  generalize ((a + a <<< 1) ^^^ 2#64).toNat = x at this ⊢
  generalize a.toNat = A at this ⊢
  have h2 : A * x % 2 ^ 64 % 2 ^ 5 = 1 := this
  rw [Nat.mod_mod_of_dvd _ (by decide)] at h2
  rw [← Int.natCast_mul]; omega

/-- A Newton step as the code computes it is the step on integers, modulo `2⁶⁴`. -/
theorem newton_val' (a x : BitVec 64) :
    (((x * (-(a * x) + 2#64)).toNat : Int) - x.toNat * (2 - a.toNat * x.toNat)) % 2 ^ 64 = 0 := by
  have e : -(a * x) + 2#64 = BitVec.ofNat 64 2 - a * x := by
    rw [BitVec.sub_eq_add_neg, BitVec.add_comm]
  rw [e]
  have hx := x.isLt; have ha := a.isLt
  have hR : (x * (BitVec.ofNat 64 2 - a * x)).toNat = x.toNat * (BitVec.ofNat 64 2 - a * x).toNat % 2 ^ 64 :=
    BitVec.toNat_mul _ _
  have hD : (BitVec.ofNat 64 2 - a * x).toNat = (2 ^ 64 - a.toNat * x.toNat % 2 ^ 64 + 2) % 2 ^ 64 := by
    rw [BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_ofNat]
  generalize (BitVec.ofNat 64 2 - a * x).toNat = D at hR hD
  generalize (x * (BitVec.ofNat 64 2 - a * x)).toNat = R at hR ⊢
  generalize x.toNat = X at *
  generalize a.toNat = A at *
  have hDj : (D : Int) = 2 - (A * X : Nat) + 2 ^ 64 * (((D : Int) - 2 + (A * X : Nat)) / 2 ^ 64) := by
    have : ((A * X : Nat) : Int) % 2 ^ 64 = ((A * X % 2 ^ 64 : Nat) : Int) := by omega
    omega
  generalize (((D : Int) - 2 + (A * X : Nat)) / 2 ^ 64) = j at hDj
  have hXD : ((X * D : Nat) : Int) = 2 * X - (X : Int) * (A * X : Nat) + 2 ^ 64 * (X * j) := by
    rw [Int.natCast_mul, hDj, Int.mul_add, Int.mul_sub, Int.mul_left_comm (X : Int) (2 ^ 64) j]
    omega
  have e : (X : Int) * (2 - (A : Int) * X) = 2 * X - (X : Int) * (A * X : Nat) := by
    rw [Int.mul_sub, Int.natCast_mul, Int.mul_comm (X : Int) 2]
  rw [e]
  have : ((X * D % 2 ^ 64 : Nat) : Int) = ((X * D : Nat) : Int) % 2 ^ 64 := by omega
  rw [hR, this, hXD]
  omega

/-- One Newton step as the code computes it. -/
def nstep (a x : BitVec 64) : BitVec 64 := x * (-(a * x) + 2#64)

/-- Three Newton steps from the seed: `f0⁻¹` modulo `2^32`. -/
theorem newton3 (a : BitVec 64) (ha : a.toNat % 2 = 1) :
    ((a.toNat : Int) * (nstep a (nstep a (nstep a ((a + a <<< 1) ^^^ 2#64)))).toNat - 1) % 2 ^ 32 = 0 := by
  have s : ∀ (x : BitVec 64) (j : Nat), 2 * j ≤ 64 → (((a.toNat : Int) * x.toNat - 1) % (2 ^ j : Int) = 0) →
      ((a.toNat : Int) * (nstep a x).toNat - 1) % (2 ^ (2 * j) : Int) = 0 :=
    fun x j hj h => VG.Proof.Bignum.newton_step hj h (newton_val' a x)
  have h5 := newton_seed a ha
  have h10 := s _ 5 (by decide) h5
  have h20 := s _ 10 (by decide) h10
  have h40 := s _ 20 (by decide) h20
  exact VG.Proof.Bignum.emod_pow_weaken (i := 32) (j := 2 * 20) (by decide) h40

/-- Sign extension from 32 bits. -/
def sext32 (z : BitVec 32) : BitVec 64 := (z.setWidth 64 <<< 32).sshiftRight 32

theorem sext32_eq (z : BitVec 32) : sext32 z = word z.toInt := by
  apply BitVec.eq_of_toInt_eq
  have h1 := z.toInt_lt; have h2 := z.le_toInt
  have e : z.setWidth 64 <<< 32 = word (z.toInt * 2 ^ 32) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, word, BitVec.toNat_ofInt, BitVec.toInt_eq_toNat_cond]
    have := z.isLt
    split <;> push_cast at * <;> omega
  rw [word_toInt (by omega) (by omega), sext32, e, BitVec.toInt_sshiftRight, word_toInt (by push_cast at *; omega)
    (by push_cast at *; omega), Int.shiftRight_eq_div_pow]
  push_cast; omega

/-- Rounding by an arithmetic shift. -/
theorem word_asr_round {x c e : Int} {n : Nat} (hn : n = 31 ∨ n = 33) (hx : x = c * 2 ^ n + e)
    (he : 0 ≤ e ∧ e < 2 ^ n) (h1 : -2 ^ 63 ≤ x) (h2 : x < 2 ^ 63) : (word x).sshiftRight n = word c := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_sshiftRight, word_toInt h1 h2, Int.shiftRight_eq_div_pow]
  rcases hn with rfl | rfl <;> push_cast at * <;>
    rw [word_toInt (by omega) (by omega)] <;> omega

theorem word_mul (a b : Int) : word a * word b = word (a * b) := (BitVec.ofInt_mul a b).symm

theorem setWidth32_word (A : Int) : (word A).setWidth 32 = BitVec.ofInt 32 A := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, word, BitVec.toNat_ofInt, BitVec.toNat_ofInt]; omega

theorem setWidth32_nat (x : BitVec 64) : x.setWidth 32 = BitVec.ofInt 32 x.toNat := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofInt]; omega

theorem ofInt32_congr {A B : Int} (h : (A - B) % 2 ^ 32 = 0) : BitVec.ofInt 32 A = BitVec.ofInt 32 B := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofInt, BitVec.toNat_ofInt]; omega

theorem word_shl_n (a : Int) {n : Nat} (hn : n = 2 ∨ n = 28 ∨ n = 30) : word a <<< n = word (2 ^ n * a) := by
  rw [BitVec.shiftLeft_eq_mul_twoPow, word, word, BitVec.ofInt_mul, BitVec.mul_comm]
  congr 1
  rcases hn with rfl | rfl | rfl <;> decide

/-- Reading a group's matrix back from the rows. -/
theorem extract {f0 g0 f30 g30 : Int} {T : Mat} {x9 : BitVec 64}
    (hf : 0 ≤ f0 ∧ f0 < 2 ^ 30) (hg : 0 ≤ g0 ∧ g0 < 2 ^ 30)
    (h1 : 2 ^ 30 * f30 = T.u * f0 + T.v * (g0 + 2 ^ 61)) (h2 : 2 ^ 30 * g30 = T.q * f0 + T.r * (g0 + 2 ^ 61))
    (hrow : T.RowsLe (2 ^ 30)) (hr : |T.r| < 2 ^ 30) (hinv : (f0 * x9.toNat - 1) % 2 ^ 32 = 0) :
    (0x40000000#64 + word f30).sshiftRight 31 = word T.v ∧
    (word (4 * g30) + 0x40000000#64 <<< 2).sshiftRight 33 = word T.r ∧
    sext32 ((word f30 <<< 30 - word T.v * word g0).setWidth 32 * x9.setWidth 32) = word T.u ∧
    sext32 ((word (4 * g30) <<< 28 - word T.r * word g0).setWidth 32 * x9.setWidth 32) = word T.q := by
  obtain ⟨hu, hq⟩ := hrow
  have au := abs_nonneg T.u; have av := abs_nonneg T.v; have aq := abs_nonneg T.q; have ar := abs_nonneg T.r
  -- the low parts
  have hA : |T.u * f0 + T.v * g0| < 2 ^ 60 := by
    have e1 : |T.u * f0| ≤ |T.u| * (2 ^ 30 - 1) := by
      rw [abs_mul, abs_of_nonneg hf.1]; exact mul_le_mul_of_nonneg_left (by omega) au
    have e2 : |T.v * g0| ≤ |T.v| * (2 ^ 30 - 1) := by
      rw [abs_mul, abs_of_nonneg hg.1]; exact mul_le_mul_of_nonneg_left (by omega) av
    have := abs_add_le (T.u * f0) (T.v * g0)
    omega
  have hB : |T.q * f0 + T.r * g0| < 2 ^ 60 := by
    have e1 : |T.q * f0| ≤ |T.q| * (2 ^ 30 - 1) := by
      rw [abs_mul, abs_of_nonneg hf.1]; exact mul_le_mul_of_nonneg_left (by omega) aq
    have e2 : |T.r * g0| ≤ |T.r| * (2 ^ 30 - 1) := by
      rw [abs_mul, abs_of_nonneg hg.1]; exact mul_le_mul_of_nonneg_left (by omega) ar
    have := abs_add_le (T.q * f0) (T.r * g0)
    omega
  rw [abs_lt] at hA hB hr
  have h1' : 2 ^ 30 * f30 = T.u * f0 + T.v * g0 + 2 ^ 61 * T.v := by rw [h1]; ring
  have h2' : 2 ^ 30 * g30 = T.q * f0 + T.r * g0 + 2 ^ 61 * T.r := by rw [h2]; ring
  clear h1 h2
  have := le_abs_self T.u; have := neg_abs_le T.u; have := le_abs_self T.v; have := neg_abs_le T.v
  have := le_abs_self T.q; have := neg_abs_le T.q
  have c30 : (0x40000000#64 : BitVec 64) = word (2 ^ 30) := by decide
  have c32 : (0x40000000#64 : BitVec 64) <<< 2 = word (2 ^ 32) := by decide
  have hv : (0x40000000#64 + word f30).sshiftRight 31 = word T.v := by
    rw [c30, word_add]
    exact word_asr_round (e := f30 - 2 ^ 31 * T.v + 2 ^ 30) (Or.inl rfl) (by ring) (by omega) (by omega) (by omega)
  have hr' : (word (4 * g30) + 0x40000000#64 <<< 2).sshiftRight 33 = word T.r := by
    rw [c32, word_add]
    exact word_asr_round (e := 4 * g30 - 2 ^ 33 * T.r + 2 ^ 32) (Or.inr rfl) (by ring) (by omega) (by omega) (by omega)
  obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero hinv
  refine ⟨hv, hr', ?_, ?_⟩
  · rw [word_shl_n _ (by omega), word_mul, word_sub, setWidth32_word, setWidth32_nat,
      ← BitVec.ofInt_mul, ofInt32_congr (B := T.u), sext32_eq, BitVec.toInt_ofInt, Int.bmod_def]
    · congr 1; split <;> omega
    · apply Int.emod_eq_zero_of_dvd
      exact ⟨T.u * k + 2 ^ 29 * T.v * x9.toNat, by
        rw [show 2 ^ 30 * f30 - T.v * g0 = T.u * f0 + 2 ^ 61 * T.v by omega]; linear_combination T.u * hk⟩
  · rw [show (4 : Int) * g30 = 2 ^ 2 * g30 by ring, word_shl_n _ (by omega), ← Int.mul_assoc, word_mul, word_sub,
      setWidth32_word, setWidth32_nat, ← BitVec.ofInt_mul, ofInt32_congr (B := T.q), sext32_eq, BitVec.toInt_ofInt,
      Int.bmod_def]
    · congr 1; split <;> omega
    · apply Int.emod_eq_zero_of_dvd
      exact ⟨T.q * k + 2 ^ 29 * T.r * x9.toNat, by
        rw [show 2 ^ 28 * 2 ^ 2 * g30 - T.r * g0 = T.q * f0 + 2 ^ 61 * T.r by omega]; linear_combination T.q * hk⟩

/-! ## A limb of the NEON pass -/

/-- The products of an entry `w` (unveiled) by the matrix `a` (`u, q`) and `b` (`v, r`), lanes `i`, `k`. -/
def prod2 (a w : BitVec 128) (i : Nat) : BitVec 128 :=
  ofVDwords ((vword a 0).signExtend 64 * (vword w i).signExtend 64)
    ((vword a 1).signExtend 64 * (vword w i).signExtend 64)

def addD (x y : BitVec 128) : BitVec 128 := ofVDwords (vdword x 0 + vdword y 0) (vdword x 1 + vdword y 1)

/-- Limb `j`'s accumulators: `fg`, `de`. -/
def limbAcc (v26 v27 v28 v1 w lfg lde : BitVec 128) (j : Nat) : BitVec 128 × BitVec 128 :=
  (VArr.d2.map2 (fun w x y => VShiftOp.ssra.eval 30 w x y) (addD (prod2 v26 w 0) (prod2 v27 w 1)) lfg,
   VArr.d2.map2 (fun w x y => VShiftOp.ssra.eval 30 w x y)
     (addD (addD (prod2 v26 w 2) (prod2 v27 w 3)) (prod2 v28 v1 j)) lde)

/-- What limb `j`'s code does. -/
def LimbPost (j : Nat) (s s' : State) : Prop :=
  let v1 := if j = 0 then s.mem.read (s.gpr .x17) 16 else s.v .v1
  let W := s.mem.read (s.gpr .x16 + 16#64) 16 ^^^ s.v .v25
  let a := limbAcc (s.v .v26) (s.v .v27) (s.v .v28) v1 W (s.v (pairOf (j + 3)).1) (s.v (pairOf (j + 3)).2) j
  s'.v (pairOf j).1 = a.1 ∧ s'.v (pairOf j).2 = a.2 ∧
  s'.mem = s.mem.write (s.gpr .x16) 16 ((VPermOp.uzp1.eval .s4 a.1 a.2 &&& s.v .v31) ^^^ s.v .v25) ∧
  s'.gpr .x16 = s.gpr .x16 + 16#64 ∧ s'.gpr .x17 = (if j = 0 then s.gpr .x17 + 16#64 else s.gpr .x17) ∧
  s'.v .v1 = v1 ∧ (∀ r, r ≠ .x16 → r ≠ .x17 → s'.gpr r = s.gpr r) ∧
  (∀ r, r ≠ .v0 → r ≠ .v1 → r ≠ (pairOf j).1 → r ≠ (pairOf j).2 → s'.v r = s.v r) ∧
  s'.rd = s.rd ∧ s'.wr = s.wr ∧ s'.sp = s.sp

theorem limbCode_ok (s : State) {j : Nat} (hj : j < 4)
    (hl : InRegions (s.rd ++ s.wr) (s.gpr .x16 + 16#64) 16) (hw : InRegions s.wr (s.gpr .x16) 16)
    (h17 : j = 0 → InRegions (s.rd ++ s.wr) (s.gpr .x17) 16) :
    WP isa (.block (limbCode j)) s (LimbPost j s) := by
  apply WP.of_runBlock
  obtain rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  all_goals try replace h17 := h17 rfl
  all_goals
    simp only [limbCode, pairOf, Nat.reduceMod, Nat.reduceAdd, ↓reduceIte, List.nil_append, List.cons_append,
      runBlock_cons, runStep_some, runBlock_nil, exec, VOp.eval, AArch64.addr, State.load, Option.bind_some,
      Option.map_some, VShiftOp.ok, VArr.esize, RegUpd.v_setV, RegUpd.wr_setV, RegUpd.rd_setV,
      RegUpd.gpr_setV, RegUpd.mem_setV, State.store, Bool.and_self, Nat.reduceLeDiff, decide_true, and_self,
      Nat.reduceMul, Nat.reduceLT, reduceCtorEq, Option.some.injEq, exists_eq_left', hl, hw,
      BitVec.ofNat_eq_ofNat, RegUpd.gpr_write, RegUpd.wr_write, RegUpd.rd_write, RegUpd.mem_write, RegUpd.v_write,
      Size.bits, h17]
    simp only [LimbPost, pairOf, Nat.reduceMod, Nat.reduceAdd, ↓reduceIte, RegUpd.v_setV, RegUpd.gpr_write,
      RegUpd.gpr_setV, RegUpd.v_write, RegUpd.mem_write, RegUpd.rd_write, RegUpd.wr_write, RegUpd.sp_write,
      RegUpd.sp_setV, limbAcc, prod2, addD, VArr.map2, VShiftOp.eval, vdword_ofVDwords_0, vdword_ofVDwords_1,
      reduceCtorEq, Nat.one_ne_zero, OfNat.ofNat_ne_zero, true_and, and_true, BitVec.setWidth_eq]
    refine ⟨?_, ?_⟩ <;> intro r <;> intros <;> simp only [*, ↓reduceIte]

theorem sext_mul (x y : BitVec 32) : x.signExtend 64 * y.signExtend 64 = word (x.toInt * y.toInt) := by
  rw [word, BitVec.ofInt_mul]; rfl

theorem word_asr30 {A : Int} (h1 : -2 ^ 63 ≤ A) (h2 : A < 2 ^ 63) : (word A).sshiftRight 30 = word (A / 2 ^ 30) := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_sshiftRight, word_toInt h1 h2, Int.shiftRight_eq_div_pow, word_toInt (by omega) (by omega)]
  rfl

/-- An entry: the limbs of `f`, `g`, `d`, `e` in its words. -/
def ofLimb (f g d e : Int) : BitVec 128 :=
  ofVWords (BitVec.ofInt 32 f) (BitVec.ofInt 32 g) (BitVec.ofInt 32 d) (BitVec.ofInt 32 e)

theorem uzp1_and (a b c d : BitVec 64) (m : BitVec 32) :
    VPermOp.uzp1.eval .s4 (ofVDwords a b) (ofVDwords c d) &&& ofVWords m m m m =
      ofVWords (a.setWidth 32 &&& m) (b.setWidth 32 &&& m) (c.setWidth 32 &&& m) (d.setWidth 32 &&& m) := by
  simp only [VPermOp.eval, VArr.lanes, VArr.ofLanes, List.length_cons, List.length_nil, Nat.reduceAdd,
    List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.map_cons, List.map_nil,
    List.getD_cons_zero, List.getD_cons_succ, Nat.reduceMul]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [ofVWords, ofVDwords, vword, BitVec.getLsbD_and, BitVec.getLsbD_append, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_extractLsb']
  split_ifs <;> (try omega) <;>
    simp only [*, decide_true, Bool.true_and, Nat.mul_zero, Nat.zero_add, show i < 128 from hi, Bool.and_assoc,
      show i - 32 < 128 by omega, show i - 32 - 32 < 128 by omega, show i - 32 - 32 - 32 < 128 by omega] <;>
    (try simp only [show i - 32 - 32 - 32 < 32 by omega, decide_true, Bool.true_and]) <;>
    simp only [show ∀ x : Nat, 32 * 2 + x - 64 = x by omega]

theorem low30 (A : Int) : (word A).setWidth 32 &&& 0x3fffffff#32 = BitVec.ofInt 32 (A % 2 ^ 30) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_setWidth, word, BitVec.toNat_ofInt, BitVec.toNat_ofInt,
    show (0x3fffffff#32).toNat = 2 ^ 30 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

/-- A limb's lanes on integers. -/
theorem limbAcc_lanes {v26 v27 v28 v1 W : BitVec 128} {j : Nat}
    {u q v r kd ke mj F G D E Af Ag Ad Ae : Int}
    (h26 : (vword v26 0).toInt = u ∧ (vword v26 1).toInt = q) (h27 : (vword v27 0).toInt = v ∧ (vword v27 1).toInt = r)
    (h28 : (vword v28 0).toInt = kd ∧ (vword v28 1).toInt = ke) (h1 : (vword v1 j).toInt = mj)
    (hW : (vword W 0).toInt = F ∧ (vword W 1).toInt = G ∧ (vword W 2).toInt = D ∧ (vword W 3).toInt = E)
    (hA : ∀ A ∈ [Af, Ag, Ad, Ae], -2 ^ 63 ≤ A ∧ A < 2 ^ 63) :
    limbAcc v26 v27 v28 v1 W (ofVDwords (word Af) (word Ag)) (ofVDwords (word Ad) (word Ae)) j =
      (ofVDwords (word (u * F + v * G + Af / 2 ^ 30)) (word (q * F + r * G + Ag / 2 ^ 30)),
       ofVDwords (word (u * D + v * E + kd * mj + Ad / 2 ^ 30)) (word (q * D + r * E + ke * mj + Ae / 2 ^ 30))) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hA
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩, ⟨d1, d2⟩⟩ := hA
  simp only [limbAcc, prod2, addD, VArr.map2, VShiftOp.eval, vdword_ofVDwords_0, vdword_ofVDwords_1, sext_mul,
    word_add, word_asr30 a1 a2, word_asr30 b1 b2, word_asr30 c1 c2, word_asr30 d1 d2, h26.1, h26.2, h27.1, h27.2,
    h28.1, h28.2, h1, hW.1, hW.2.1, hW.2.2.1, hW.2.2.2]

/-! ## The pass over the limbs -/

/-- The accumulator of limb `t` of a pass: its products plus the carry of the limb below. -/
def acc (p : Nat → Int) : Nat → Int
  | 0 => p 0
  | t + 1 => p (t + 1) + acc p t / 2 ^ 30

/-- `∑_{t < i} f t 2^(30 t)`. -/
def lsum (f : Nat → Int) : Nat → Int
  | 0 => 0
  | i + 1 => lsum f i + f i * 2 ^ (30 * i)

/-- The limbs written and the carry left give the sum of the products. -/
theorem acc_sum (p : Nat → Int) (i : Nat) :
    lsum p (i + 1) = lsum (fun t => acc p t % 2 ^ 30) (i + 1) + acc p i / 2 ^ 30 * 2 ^ (30 * (i + 1)) := by
  induction i with
  | zero => simp only [lsum, acc]; have := Int.mul_ediv_add_emod (p 0) (2 ^ 30); ring_nf; omega
  | succ i ih =>
    rw [lsum.eq_2 p (i + 1), ih, lsum.eq_2 (fun t => acc p t % 2 ^ 30) (i + 1)]
    have := Int.mul_ediv_add_emod (acc p (i + 1)) (2 ^ 30)
    rw [acc] at this ⊢
    rw [show 30 * (i + 1 + 1) = 30 * (i + 1) + 30 by ring, pow_add]
    linear_combination -(2 : Int) ^ (30 * (i + 1)) * this


/-- Slot `t` of 16 bytes from `B`. -/
def slotA (B : Addr) (t : Nat) : Addr := B + BitVec.ofNat 64 (16 * t)

theorem slot_sep (B : Addr) {t i n : Nat} (ht : t < n) (hi : i < n) (hne : t ≠ i) (hn : 16 * n ≤ 2 ^ 64) :
    VG.Mem.Sep (slotA B t) 16 (slotA B i) 16 := by
  intro x h1 h2
  simp only [slotA, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat] at h1 h2
  have := x.isLt; have := B.isLt
  omega

theorem read_write16 (m : Mem) (a : Addr) (v : BitVec 128) : (m.write a 16 v).read a 16 = v :=
  Mem.read_eq_of_bytes fun i hi => by
    simp only [Mem.write, Mem.sub_ofNat_toNat a (show i < 2 ^ 64 by omega), hi, ite_true]

theorem read_slot_write (m : Mem) (B : Addr) {t i n : Nat} (ht : t < n) (hi : i < n) (hn : 16 * n ≤ 2 ^ 64)
    (v : BitVec 128) :
    (m.write (slotA B i) 16 v).read (slotA B t) 16 = if t = i then v else m.read (slotA B t) 16 := by
  split
  · subst t; exact read_write16 m _ v
  · exact Mem.read_write_sep (slot_sep B ht hi ‹_› hn) (by decide)

/-- Memory unchanged but in the slots `0` to `L` from `B`. -/
def SlotFrame (B : Addr) (L : Nat) (m m' : Mem) : Prop :=
  ∀ x : Addr, 16 * (L + 1) ≤ (x - B).toNat → m' x = m x

theorem SlotFrame.refl (B : Addr) (L : Nat) (m : Mem) : SlotFrame B L m m := fun _ _ => rfl

theorem SlotFrame.trans {B : Addr} {L : Nat} {m₁ m₂ m₃ : Mem} (h₁ : SlotFrame B L m₁ m₂)
    (h₂ : SlotFrame B L m₂ m₃) : SlotFrame B L m₁ m₃ := fun x hx => (h₂ x hx).trans (h₁ x hx)

theorem SlotFrame.write (m : Mem) (B : Addr) {L i : Nat} (hi : i ≤ L) (v : BitVec 128) :
    SlotFrame B L m (m.write (slotA B i) 16 v) := fun x hx => by
  have e : (x - slotA B i).toNat = (x - B).toNat - 16 * i := by
    have := (x - B).isLt
    simp only [slotA, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat] at hx ⊢
    have := x.isLt; have := B.isLt
    omega
  simp only [Mem.write, e, show ¬ ((x - B).toNat - 16 * i < 16) by omega, ite_false]


/-- A pass of the limbs of a group: the entries' slots from `B` (entry `t + 1` holds limb `t`),
the modulus' blocks after them (slot `L + 1 + c` holds limbs `4 c` to `4 c + 3`), the old limbs
and the matrix. -/
structure Pass where
  B : Addr
  L : Nat
  F : Nat → Int
  G : Nat → Int
  D : Nat → Int
  E : Nat → Int
  m : Nat → Int
  u : Int
  v : Int
  q : Int
  r : Int
  kd : Int
  ke : Int

namespace Pass
variable (P : Pass)
def pF (t : Nat) : Int := P.u * P.F t + P.v * P.G t
def pG (t : Nat) : Int := P.q * P.F t + P.r * P.G t
def pD (t : Nat) : Int := P.u * P.D t + P.v * P.E t + P.kd * P.m t
def pE (t : Nat) : Int := P.q * P.D t + P.r * P.E t + P.ke * P.m t
/-- Block `c` of the modulus' limbs. -/
def mblock (c : Nat) : BitVec 128 := ofLimb (P.m (4 * c)) (P.m (4 * c + 1)) (P.m (4 * c + 2)) (P.m (4 * c + 3))
end Pass

/-- The accumulator before limb `i`. -/
def prev (p : Nat → Int) (i : Nat) : Int := if i = 0 then 0 else acc p (i - 1)

theorem acc_eq (p : Nat → Int) (i : Nat) : acc p i = p i + prev p i / 2 ^ 30 := by
  cases i with
  | zero => simp [acc, prev]
  | succ i => simp [acc, prev]

/-- The state before limb `i` of a pass. -/
def LimbInv (P : Pass) (veil : BitVec 128) (i : Nat) (s : State) : Prop :=
  s.gpr .x16 = slotA P.B i ∧ s.gpr .x17 = slotA P.B (P.L + 1 + (i + 3) / 4) ∧
  (i % 4 ≠ 0 → s.v .v1 = P.mblock (i / 4)) ∧
  (∀ t < i, s.mem.read (slotA P.B t) 16 =
    ofLimb (acc P.pF t % 2 ^ 30) (acc P.pG t % 2 ^ 30) (acc P.pD t % 2 ^ 30) (acc P.pE t % 2 ^ 30) ^^^ veil) ∧
  (∀ t, i ≤ t → t < P.L → s.mem.read (slotA P.B (t + 1)) 16 = ofLimb (P.F t) (P.G t) (P.D t) (P.E t) ^^^ veil) ∧
  (∀ c, 4 * c < P.L → s.mem.read (slotA P.B (P.L + 1 + c)) 16 = P.mblock c) ∧
  s.v (pairOf (i + 3)).1 = ofVDwords (word (prev P.pF i)) (word (prev P.pG i)) ∧
  s.v (pairOf (i + 3)).2 = ofVDwords (word (prev P.pD i)) (word (prev P.pE i))

/-- The constants of a pass in the vector registers. -/
def PassConsts (P : Pass) (veil : BitVec 128) (s : State) : Prop :=
  s.v .v25 = veil ∧ s.v .v31 = ofVWords 0x3fffffff#32 0x3fffffff#32 0x3fffffff#32 0x3fffffff#32 ∧
  (vword (s.v .v26) 0).toInt = P.u ∧ (vword (s.v .v26) 1).toInt = P.q ∧
  (vword (s.v .v27) 0).toInt = P.v ∧ (vword (s.v .v27) 1).toInt = P.r ∧
  (vword (s.v .v28) 0).toInt = P.kd ∧ (vword (s.v .v28) 1).toInt = P.ke

theorem slotA_succ (B : Addr) (i : Nat) : slotA B i + 16#64 = slotA B (i + 1) := by
  simp only [slotA, BitVec.add_assoc]; congr 1
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

theorem toInt_ofInt32 {x : Int} (h1 : -2 ^ 31 ≤ x) (h2 : x < 2 ^ 31) : (BitVec.ofInt 32 x).toInt = x := by
  rw [BitVec.toInt_ofInt, Int.bmod_def]; split <;> omega

theorem vword_ofLimb (a b c d : Int) : vword (ofLimb a b c d) 0 = BitVec.ofInt 32 a ∧
    vword (ofLimb a b c d) 1 = BitVec.ofInt 32 b ∧ vword (ofLimb a b c d) 2 = BitVec.ofInt 32 c ∧
    vword (ofLimb a b c d) 3 = BitVec.ofInt 32 d :=
  ⟨vword_ofVWords_0 _ _ _ _, vword_ofVWords_1 _ _ _ _, vword_ofVWords_2 _ _ _ _, vword_ofVWords_3 _ _ _ _⟩

theorem xor_veil (x veil : BitVec 128) : x ^^^ veil ^^^ veil = x := by
  rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

theorem pairOf_mod (i : Nat) : pairOf (i % 4 + 3) = pairOf (i + 3) := by
  unfold pairOf; rw [show (i % 4 + 3) % 4 = (i + 3) % 4 by omega]

theorem inRegions_rd {rd wr : List Region} {a : Addr} {n : Nat} (h : InRegions wr a n) : InRegions (rd ++ wr) a n := by
  obtain ⟨r, hr, hc⟩ := h; exact ⟨r, List.mem_append_right _ hr, hc⟩

/-- The lanes of block `c` of the modulus. -/
theorem mblock_lane (P : Pass) {i : Nat} (hm : 0 ≤ P.m i ∧ P.m i < 2 ^ 30) :
    (vword (P.mblock (i / 4)) (i % 4)).toInt = P.m i := by
  have e : 4 * (i / 4) + i % 4 = i := Nat.div_add_mod i 4
  obtain ⟨h0, h1, h2, h3⟩ := vword_ofLimb (P.m (4 * (i / 4))) (P.m (4 * (i / 4) + 1)) (P.m (4 * (i / 4) + 2))
    (P.m (4 * (i / 4) + 3))
  have hr : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
  rcases hr with h | h | h | h
  · rw [h, Pass.mblock, h0, show 4 * (i / 4) = i by omega, toInt_ofInt32 (by omega) (by omega)]
  · rw [h, Pass.mblock, h1, show 4 * (i / 4) + 1 = i by omega, toInt_ofInt32 (by omega) (by omega)]
  · rw [h, Pass.mblock, h2, show 4 * (i / 4) + 2 = i by omega, toInt_ofInt32 (by omega) (by omega)]
  · rw [h, Pass.mblock, h3, show 4 * (i / 4) + 3 = i by omega, toInt_ofInt32 (by omega) (by omega)]

/-- Bounds a pass needs: the limbs' lanes fit 32 signed bits, the modulus' limbs 30 bits, and
the accumulators 64 signed bits. -/
def PassOk (P : Pass) : Prop :=
  (∀ t < P.L, ∀ x ∈ [P.F t, P.G t, P.D t, P.E t], -2 ^ 31 ≤ x ∧ x < 2 ^ 31) ∧
  (∀ t < P.L, 0 ≤ P.m t ∧ P.m t < 2 ^ 30) ∧
  (∀ t < P.L, ∀ p ∈ [P.pF, P.pG, P.pD, P.pE], -2 ^ 63 ≤ acc p t ∧ acc p t < 2 ^ 63) ∧
  P.L % 4 = 0 ∧ 16 * (P.L + 2 + P.L / 4) ≤ 2 ^ 64

theorem prev_range {P : Pass} (hP : PassOk P) {i : Nat} (hi : i < P.L) :
    ∀ p ∈ [P.pF, P.pG, P.pD, P.pE], -2 ^ 63 ≤ prev p i ∧ prev p i < 2 ^ 63 := by
  intro p hp
  unfold prev; split
  · omega
  · exact hP.2.2.1 (i - 1) (by omega) p hp

/-- One limb of the pass. -/
theorem limb_step (P : Pass) (veil : BitVec 128) {i : Nat} (s : State) (hi : i < P.L) (hP : PassOk P)
    (hw : ∀ t < P.L + 1 + P.L / 4, InRegions s.wr (slotA P.B t) 16)
    (hc : PassConsts P veil s) (h : LimbInv P veil i s) :
    WP isa (.block (limbCode (i % 4))) s fun s' => LimbInv P veil (i + 1) s' ∧ PassConsts P veil s' ∧
      (∀ r, r ≠ .x16 → r ≠ .x17 → s'.gpr r = s.gpr r) ∧ s'.rd = s.rd ∧ s'.wr = s.wr ∧ s'.sp = s.sp ∧
      s'.v .v30 = s.v .v30 ∧ SlotFrame P.B P.L s.mem s'.mem := by
  obtain ⟨hlane, hm, hA, hL4, hN⟩ := hP
  obtain ⟨h16, h17, hv1, hnew, hold, hmod, hp1, hp2⟩ := h
  have hl : InRegions (s.rd ++ s.wr) (s.gpr .x16 + 16#64) 16 := by
    rw [h16, slotA_succ]; exact inRegions_rd (hw _ (by omega))
  have hw16 : InRegions s.wr (s.gpr .x16) 16 := by rw [h16]; exact hw _ (by omega)
  have h17' : i % 4 = 0 → InRegions (s.rd ++ s.wr) (s.gpr .x17) 16 := fun h0 => by
    rw [h17]; exact inRegions_rd (hw _ (by omega))
  refine WP.mono (limbCode_ok s (by omega) hl hw16 h17') fun s' hs' => ?_
  obtain ⟨e1, e2, em, e16, e17, ev1, egpr, ev, erd, ewr, esp⟩ := hs'
  obtain ⟨c25, c29, c26u, c26q, c27v, c27r, c28d, c28e⟩ := hc
  have hW : s.mem.read (s.gpr .x16 + 16#64) 16 ^^^ s.v .v25 = ofLimb (P.F i) (P.G i) (P.D i) (P.E i) := by
    rw [h16, slotA_succ, hold i (Nat.le_refl i) hi, c25, xor_veil]
  have hV1 : (if i % 4 = 0 then s.mem.read (s.gpr .x17) 16 else s.v .v1) = P.mblock (i / 4) := by
    split
    · rw [h17, show (i + 3) / 4 = i / 4 by omega]; exact hmod _ (by omega)
    · exact hv1 ‹_›
  obtain ⟨w0, w1, w2, w3⟩ := vword_ofLimb (P.F i) (P.G i) (P.D i) (P.E i)
  have hli := hlane i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hli
  have hpr := prev_range ⟨hlane, hm, hA, hL4, hN⟩ hi
  have hacc := limbAcc_lanes (v26 := s.v .v26) (v27 := s.v .v27) (v28 := s.v .v28) (v1 := P.mblock (i / 4))
    (W := ofLimb (P.F i) (P.G i) (P.D i) (P.E i)) (j := i % 4) ⟨c26u, c26q⟩ ⟨c27v, c27r⟩ ⟨c28d, c28e⟩
    (mblock_lane P (hm i hi))
    ⟨by rw [w0, toInt_ofInt32 hli.1.1 hli.1.2], by rw [w1, toInt_ofInt32 hli.2.1.1 hli.2.1.2],
     by rw [w2, toInt_ofInt32 hli.2.2.1.1 hli.2.2.1.2], by rw [w3, toInt_ofInt32 hli.2.2.2.1 hli.2.2.2.2]⟩
    (by simpa only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] using hpr)
  rw [hW, hV1, pairOf_mod, hp1, hp2, hacc] at e1 e2 em
  have pq : pairOf (i + 1 + 3) = pairOf (i % 4) := by
    unfold pairOf; rw [show (i + 1 + 3) % 4 = i % 4 % 4 by omega]
  have hne : ∀ r : VReg, r = (pairOf (i % 4)).1 ∨ r = (pairOf (i % 4)).2 → r ∉ [VReg.v25, .v26, .v27, .v28, .v31, .v30] := by
    intro r hr
    have : i % 4 % 4 = 0 ∨ i % 4 % 4 = 1 ∨ i % 4 % 4 = 2 ∨ i % 4 % 4 = 3 := by omega
    unfold pairOf at hr
    rcases this with h | h | h | h <;> rw [h] at hr <;> rcases hr with rfl | rfl <;> decide
  have keep : ∀ r ∈ [VReg.v25, .v26, .v27, .v28, .v31, .v30], s'.v r = s.v r := by
    intro r hr
    refine ev r (by rintro rfl; simp at hr) (by rintro rfl; simp at hr) (fun e => hne r (.inl e) hr)
      (fun e => hne r (.inr e) hr)
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at keep
  obtain ⟨k25, k26, k27, k28, k29, k30⟩ := keep
  have eacc : ∀ p : Nat → Int, acc p i = p i + prev p i / 2 ^ 30 := fun p => acc_eq p i
  have eprev : ∀ p : Nat → Int, prev p (i + 1) = acc p i := fun p => by simp [prev]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨by rw [k25, c25], by rw [k29, c29], by rw [k26, c26u],
    by rw [k26, c26q], by rw [k27, c27v], by rw [k27, c27r], by rw [k28, c28d], by rw [k28, c28e]⟩,
    egpr, erd, ewr, esp, k30, by rw [em, h16]; exact SlotFrame.write _ _ (by omega) _⟩
  · rw [e16, h16, slotA_succ]
  · rw [e17]; split
    · rw [h17, slotA_succ]; congr 1; omega
    · rw [h17]; congr 1; omega
  · intro h1; rw [ev1, hV1, show (i + 1) / 4 = i / 4 by omega]
  · intro t ht
    rw [em, h16, read_slot_write _ _ (n := P.L + 1 + P.L / 4) (by omega) (by omega) (by omega)]
    split
    · subst t
      rw [c29, c25, uzp1_and, low30, low30, low30, low30, eacc P.pF, eacc P.pG, eacc P.pD, eacc P.pE]
      rfl
    · exact hnew t (by omega)
  · intro t ht htL
    rw [em, h16, read_slot_write _ _ (n := P.L + 1 + P.L / 4) (by omega) (by omega) (by omega)]
    split
    · omega
    · exact hold t (by omega) htL
  · intro c hc
    rw [em, h16, read_slot_write _ _ (n := P.L + 1 + P.L / 4) (by omega) (by omega) (by omega)]
    split
    · omega
    · exact hmod c hc
  · rw [pq, e1, eprev, eprev, eacc P.pF, eacc P.pG]; rfl
  · rw [pq, e2, eprev, eprev, eacc P.pD, eacc P.pE]; rfl

end VG.Proof.Weierstrass.AArch64.Neon
