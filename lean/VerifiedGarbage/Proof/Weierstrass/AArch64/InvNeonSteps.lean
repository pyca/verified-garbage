module

public import VerifiedGarbage.Impl.Weierstrass.AArch64.InvNeon
public import VerifiedGarbage.Proof.Divstep.PeriodThree
public import VerifiedGarbage.Proof.Ed25519.AArch64.Step
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
import VerifiedGarbage.Proof.Framework.AArch64.Exec
import VerifiedGarbage.Proof.Framework.PlainSimp
import VerifiedGarbage.Proof.Weierstrass.AArch64.InvStep

/-!
# The NEON inversion: a group's divsteps on words

`Neon.stepCode k`, divstep `k` of a group on the registers `x1`, `x4`–`x8`
(`wstep`), and the rows' representation of a state of `periodThree`
(`Rep`): `x5` is `f`, `x6` is `g` times 4 before an even step and 2 before an
odd one, the counter is `-y` in `x4` before phase 0 and `y` in `x1` before
phases 1 and 2.
-/

@[expose] public section

namespace VG.Proof.Weierstrass.AArch64.Neon

open VG VG.AArch64 VG.Impl.Weierstrass.AArch64.Neon
open VG.Proof.Ed25519.AArch64 (read_x)
open VG.Proof.Divstep.Periodic (step periodThree step_cases publicKind sign bit)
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

end VG.Proof.Weierstrass.AArch64.Neon
