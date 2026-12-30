module

public import VerifiedGarbage.Impl.Argon2.AArch64.Remainder
public import VerifiedGarbage.Proof.Argon2.AArch64.DivideStep
public import VerifiedGarbage.Proof.Framework.RelCT
import VerifiedGarbage.Proof.Framework.AArch64.Exec
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Argon2.AArch64.Divide
import VerifiedGarbage.Proof.Framework.AArch64.Lit
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.AArch64.Taint
import VerifiedGarbage.Proof.Argon2.AArch64.HPrime.RelCT
meta import VerifiedGarbage.Proof.Framework.AArch64.Taint
meta import VerifiedGarbage.Proof.Argon2.AArch64.HPrime.RelCT
meta import VerifiedGarbage.Impl.Argon2.AArch64.Remainder
meta import VerifiedGarbage.Proof.Argon2.AArch64.DivideStep
meta import VerifiedGarbage.Proof.Framework.RelCT
meta import VerifiedGarbage.Proof.Framework.AArch64.Exec
meta import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
meta import VerifiedGarbage.Proof.Framework.Block
meta import VerifiedGarbage.Proof.Argon2.AArch64.Divide
meta import VerifiedGarbage.Proof.Framework.AArch64.Lit
meta import VerifiedGarbage.Proof.Framework.Lit

/-! # The fixed-time remainder for ARM64 reference lanes -/

@[expose] public section

namespace VG
materialize_code Impl.Argon2.AArch64.Remainder.code
end VG

namespace VG.Proof.Argon2.AArch64.Remainder

open VG VG.AArch64 VG.Impl.Argon2.AArch64.Remainder
open VG.Proof.Argon2.AArch64.Divide (Keeps)

def changed : List Reg := [.x0, .x4, .x9]

theorem extr_value (a x : BitVec 64) (ha : a.toNat < 2 ^ 32) :
    ((a ++ x).extractLsb' 63 64).toNat = 2 * a.toNat + x.toNat / 2 ^ 63 := by
  have hx := x.isLt
  rw [BitVec.extractLsb'_toNat, BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt hx,
    Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  simp only [Nat.reducePow] at *
  omega_using [ha]

theorem reduce_value (e l : BitVec 64) (hl : l.toNat < 2 ^ 32) (he : e.toNat < 2 * l.toNat) :
    (if decide (2 ^ 64 ≤ e.toNat + (~~~l).toNat + (true).toNat) = true
      then e + ~~~l + BitVec.ofNat 64 (true).toNat else e).toNat = e.toNat % l.toNat := by
  have hn := BitVec.toNat_not (x := l)
  simp only [Bool.toNat_true, decide_eq_true_eq, Nat.reducePow] at *
  split
  · have hle : l.toNat ≤ e.toNat := by omega_arith
    have hm : e.toNat % l.toNat = e.toNat - l.toNat := by
      rw [Nat.mod_eq_sub_mod hle, Nat.mod_eq_of_lt (by omega_using [he] : e.toNat - l.toNat < l.toNat)]
    rw [BitVec.toNat_add, BitVec.toNat_add, hn, BitVec.toNat_ofNat, hm]
    omega_arith
  · rw [Nat.mod_eq_of_lt (by omega_arith)]

theorem step_ok (s : State) (ha : (s.gpr .x4).toNat < (s.gpr .x1).toNat)
    (hl : (s.gpr .x1).toNat < 2 ^ 32) :
    WP isa (.block step) s fun t =>
      (t.gpr .x4).toNat = (2 * (s.gpr .x4).toNat + (s.gpr .x0).toNat / 2 ^ 63) %
        (s.gpr .x1).toNat ∧
      t.gpr .x0 = s.gpr .x0 <<< 1 ∧ t.gpr .x1 = s.gpr .x1 ∧ Keeps changed s t := by
  have he := extr_value (s.gpr .x4) (s.gpr .x0) (by omega_using [ha, hl])
  apply WP.of_runBlock
  simp only [step, runBlock_cons, runStep_some, runBlock_nil, exec, State.read, Size.bits,
    show 63 < 64 from by decide, show 1 < 64 from by decide, ite_true, CondCode.holds,
    RegUpd.gpr_write, RegUpd.gpr_addWithCarry, RegUpd.c_addWithCarry, BitVec.setWidth_eq,
    reduceCtorEq, ite_false, Option.some.injEq, exists_eq_left']
  refine ⟨?_, trivial, trivial, ?_⟩
  · have hr := reduce_value _ _ hl (by rw [he]; have := (s.gpr .x0).isLt; omega_using [ha])
    rw [hr, he]
  · constructor
    · intro r hr
      simp only [changed, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      simp only [RegUpd.gpr_write, RegUpd.gpr_addWithCarry, hr.1, hr.2.1, hr.2.2, ite_false]
    all_goals rfl

/-- After `k` steps, x0 holds the unconsumed bits at the top and x4 the
remainder of the consumed ones. -/
structure Invariant (n l : BitVec 64) (k : Nat) (s : State) : Prop where
  numerator : s.gpr .x0 = n <<< (32 + k)
  divisor : s.gpr .x1 = l
  remainder : (s.gpr .x4).toNat = n.toNat / 2 ^ (32 - k) % l.toNat

theorem next_bit (n : BitVec 64) (k : Nat) (hk : k < 32) :
    n.toNat / 2 ^ (32 - (k + 1)) =
      2 * (n.toNat / 2 ^ (32 - k)) + (n <<< (32 + k)).toNat / 2 ^ 63 := by
  have hj : 32 - k = (32 - (k + 1)) + 1 := by omega_using [hk]
  rw [hj, Divide.prefix_step n (32 - (k + 1))]
  congr 1
  have hlt := (n <<< (32 + k)).isLt
  have hbit : (n <<< (32 + k)).toNat / 2 ^ 63 = ((n <<< (32 + k)).getLsbD 63).toNat := by
    rw [← BitVec.testBit_toNat, Nat.testBit_eq_decide_div_mod_eq]
    generalize (n <<< (32 + k)).toNat = v at hlt ⊢
    have : v / 2 ^ 63 < 2 := by
      rw [Nat.div_lt_iff_lt_mul (by decide)]; simpa using hlt
    rcases (by omega_using [hlt] : v / 2 ^ 63 = 0 ∨ v / 2 ^ 63 = 1) with h | h <;> rw [h] <;> rfl
  rw [hbit, BitVec.getLsbD_shiftLeft]
  simp only [show (63 : Nat) < 64 from by decide, decide_true, Bool.true_and,
    show ¬ (63 < 32 + k) from by omega_using [hk], decide_false, Bool.not_false,
    show 63 - (32 + k) = 32 - (k + 1) from by omega_using []]

theorem steps_ok (n l : BitVec 64) (hl0 : 0 < l.toNat)
    (hl : l.toNat < 2 ^ 32) (k m : Nat) (hkm : k + m = 32) (s : State)
    (h : Invariant n l k s) :
    WP isa (.block (steps m)) s fun t => Invariant n l 32 t ∧ Keeps changed s t := by
  induction m generalizing k s with
  | zero =>
    rw [show k = 32 by omega_using [hkm]] at h
    exact WP.block_nil ⟨h, fun _ _ => rfl, rfl, rfl, rfl, rfl⟩
  | succ m ih =>
    rw [steps, List.replicate_succ, List.flatten_cons, WP.block_append_iff]
    have ha : (s.gpr .x4).toNat < (s.gpr .x1).toNat := by
      rw [h.remainder, h.divisor]; exact Nat.mod_lt _ hl0
    refine (step_ok s ha (by rw [h.divisor]; exact hl)).mono ?_
    rintro t ⟨h4, h0, h1, kt⟩
    have ht : Invariant n l (k + 1) t := by
      refine ⟨?_, h1.trans h.divisor, ?_⟩
      · rw [h0, h.numerator, ← BitVec.shiftLeft_add, Nat.add_assoc]
      · rw [h4, h.remainder, h.divisor, h.numerator, next_bit n k (by omega_using [hkm]),
          Nat.add_mod (2 * (_ % _)), Nat.add_mod (2 * _), Nat.mul_mod 2 (_ % _),
          Nat.mul_mod 2 (_ / _), Nat.mod_mod]
    refine (ih (k + 1) (by omega_using [hkm]) t ht).mono ?_
    rintro u ⟨hu, ku⟩
    exact ⟨hu, kt.trans ku⟩

theorem setup_ok (s : State) (hn : (s.gpr .x0).toNat < 2 ^ 32) :
    WP isa (.block setup) s fun t =>
      Invariant (s.gpr .x0) (s.gpr .x1) 0 t ∧ Keeps changed s t := by
  apply WP.of_runBlock
  simp only [setup, runBlock_cons, runStep_some, runBlock_nil, exec, State.read, Size.bits,
    Nat.reduceMul, Nat.reduceLT, show 32 < 64 from by decide, ite_true,
    BitVec.shiftLeft_zero, RegUpd.gpr_write, BitVec.setWidth_eq, reduceCtorEq, ite_false,
    Option.some.injEq, exists_eq_left']
  refine ⟨⟨rfl, rfl, ?_⟩, ?_⟩
  · rw [Nat.div_eq_of_lt hn, Nat.zero_mod]
    rfl
  · constructor
    · intro r hr
      simp only [changed, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      simp only [RegUpd.gpr_write, hr.1, hr.2.1, ite_false]
    all_goals rfl

theorem division_ok (s : State) (hn : (s.gpr .x0).toNat < 2 ^ 32)
    (hd : 0 < (s.gpr .x1).toNat) (hd' : (s.gpr .x1).toNat < 2 ^ 32) :
    WP isa division s fun t =>
      (t.gpr .x4).toNat = (s.gpr .x0).toNat % (s.gpr .x1).toNat ∧ Keeps changed s t := by
  rw [division, WP.block_append_iff]
  refine (setup_ok s hn).mono ?_
  rintro u ⟨hu, ku⟩
  refine (steps_ok _ _ hd hd' 0 32 rfl u hu).mono ?_
  rintro t ⟨ht, kt⟩
  refine ⟨?_, ku.trans kt⟩
  rw [ht.remainder, Nat.sub_self, Nat.pow_zero, Nat.div_one]

theorem test_ok (s : State) : WP isa (.block test) s fun t =>
    t.gpr .x4 = s.gpr .x1 - 1 ∧ t.gpr .x9 = s.gpr .x1 &&& (s.gpr .x1 - 1) ∧
    t.gpr .x0 = s.gpr .x0 ∧ Keeps changed s t := by
  apply WP.of_runBlock
  simp only [test, runBlock_cons, runStep_some, runBlock_nil, exec, State.read,
    RegUpd.gpr_write, Size.bits, BitVec.setWidth_eq,
    show 1 < 4096 from by decide, reduceCtorEq, ite_true, ite_false,
    Option.some.injEq, exists_eq_left']
  refine ⟨rfl, rfl, trivial, ?_⟩
  constructor
  · intro r hr
    simp only [changed, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [RegUpd.gpr_write, hr.2.1, hr.2.2, ite_false]
  all_goals rfl

theorem mask_ok (s : State) : WP isa (.block mask) s fun t =>
    t.gpr .x4 = s.gpr .x0 &&& s.gpr .x4 ∧ Keeps changed s t := by
  apply WP.of_runBlock
  simp only [mask, runBlock_cons, runStep_some, runBlock_nil, exec, State.read,
    RegUpd.gpr_write, Size.bits, BitVec.setWidth_eq,
    ite_true, Option.some.injEq, exists_eq_left']
  refine ⟨trivial, ?_⟩
  constructor
  · intro r hr
    simp only [changed, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [RegUpd.gpr_write, hr.2.1, ite_false]
  all_goals rfl

/-- When `l + 1` and `l` share no bit, masking with `l` is the remainder by `l + 1`. -/
theorem and_eq_mod (l : Nat) (h : (l + 1) &&& l = 0) (n : Nat) : n &&& l = n % (l + 1) := by
  induction l using Nat.strongRecOn generalizing n with
  | _ l ih =>
    rcases Nat.mod_two_eq_zero_or_one l with even | odd
    · have half : (l + 1) / 2 = l / 2 := by omega
      have low : l / 2 = 0 := by
        have := congrArg (· / 2) h
        simpa only [Nat.and_div_two, half, Nat.and_self, Nat.zero_div] using this
      have : l = 0 := by omega
      subst this
      rw [Nat.and_zero, Nat.mod_one]
    · have half : (l + 1) / 2 = l / 2 + 1 := by omega
      have rest : (l / 2 + 1) &&& (l / 2) = 0 := by
        have := congrArg (· / 2) h
        simpa only [Nat.and_div_two, half, Nat.zero_div] using this
      have key := ih (l / 2) (by omega) rest (n / 2)
      rw [← Nat.and_div_two] at key
      have bit : (n &&& l) % 2 = n % 2 := by
        have := Nat.and_mod_two_pow (a := n) (b := l) (n := 1)
        rw [Nat.pow_one, odd, Nat.and_one_is_mod, Nat.mod_mod] at this
        exact this
      have size : l + 1 = 2 * (l / 2 + 1) := by omega
      rw [size, Nat.mod_mul]
      omega

/-- Masking with `l - 1` is the remainder when `l` and `l - 1` share no bit. -/
theorem mask_eq_mod (n l : BitVec 64) (hl : 0 < l.toNat) (h : l &&& (l - 1) = 0) :
    (n &&& (l - 1)).toNat = n.toNat % l.toNat := by
  have pred : (l - 1).toNat = l.toNat - 1 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hl)]; rfl
  have hz := congrArg BitVec.toNat h
  rw [BitVec.toNat_and, pred] at hz
  have next : l.toNat - 1 + 1 = l.toNat := Nat.sub_add_cancel hl
  rw [BitVec.toNat_and, pred, and_eq_mod _ (by rw [next]; exact hz), next]

theorem code_ok (s : State) (hn : (s.gpr .x0).toNat < 2 ^ 32)
    (hd : 0 < (s.gpr .x1).toNat) (hd' : (s.gpr .x1).toNat < 2 ^ 32) :
    WP isa code s fun t =>
      (t.gpr .x4).toNat = (s.gpr .x0).toNat % (s.gpr .x1).toNat ∧ Keeps changed s t := by
  unfold code
  refine WP.seq ((test_ok s).mono ?_)
  rintro a ⟨h4, h9, h0, ka⟩
  have h1 := ka.regs .x1 (by decide)
  refine WP.ite (decide (a.gpr .x9 = 0))
    (by simp only [eval, State.read, Size.bits, BitVec.setWidth_eq, Bool.beq_eq_decide_eq]) ?_ ?_
  · intro hz
    refine (mask_ok a).mono ?_
    rintro t ⟨ht, kt⟩
    refine ⟨?_, ka.trans kt⟩
    rw [ht, h0, h4]
    exact mask_eq_mod _ _ hd (h9.symm.trans (of_decide_eq_true hz))
  · intro _
    refine (division_ok a (by rw [h0]; exact hn) (by rw [h1]; exact hd)
      (by rw [h1]; exact hd')).mono ?_
    rintro t ⟨ht, kt⟩
    exact ⟨by rw [ht, h0, h1], ka.trans kt⟩

/-- The trace depends on the divisor, which is public, and not on a secret
numerator. -/
theorem code_secret_rel : RelCT isa (fun s t => s.sp = t.sp ∧ s.gpr .x1 = t.gpr .x1) code
    (fun s t => s.sp = t.sp) :=
  (RelCT.taintRegs (τ := Taint.ofRegs [.x1])
    (fun _ _ h => ⟨h.1, by
      intro r hr
      simp only [Taint.mem_ofRegs, List.mem_singleton] at hr
      subst r
      exact h.2⟩) [] (by taint_decide)).mono
    (fun _ _ h => h) (fun _ _ h => h.1)

end VG.Proof.Argon2.AArch64.Remainder
