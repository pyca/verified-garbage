module

public import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Framework.Bswap
public import VerifiedGarbage.TCB.AArch64.Isa
public import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.AArch64.Reduce
import VerifiedGarbage.Proof.Framework.Contract -- shake: keep (`realize_eqns`)

/-!
# AArch64: instruction-level rewrite lemmas for symbolic execution
-/

@[expose] public section

namespace VG.AArch64

-- For the modules whose `simp` unfolds them.
realize_eqns exec VOp.eval

theorem exec_ldr_w {s : State} {t n : Reg} {off : Nat} (ho : off % 4 = 0 ∧ off < 16384)
    (h : InRegions (s.rd ++ s.wr) (s.gpr n + BitVec.ofNat 64 off) 4) :
    exec (.ldr .w t n off) s = some (s.write .w t (s.mem.readW (s.gpr n + BitVec.ofNat 64 off) 32)) := by
  simp only [reduceExec, addr, Size.bytes, ho, and_self, ite_true, Option.bind_some, State.load, h,
    Option.map_some, Mem.readW]

theorem exec_str_w {s : State} {t n : Reg} {off : Nat} (ho : off % 4 = 0 ∧ off < 16384)
    (h : InRegions s.wr (s.gpr n + BitVec.ofNat 64 off) 4) :
    exec (.str .w t n off) s =
      some { s with mem := s.mem.writeW (s.gpr n + BitVec.ofNat 64 off) ((s.gpr t).setWidth 32) } := by
  simp only [reduceExec, addr, Size.bytes, ho, and_self, ite_true, Option.bind_some, State.store, h,
    Mem.writeW]
  rfl

theorem exec_movz_w {s : State} {d : Reg} {imm : BitVec 16} :
    exec (.movz .w d imm 0) s = some (s.write .w d (imm.setWidth 32)) := by
  simp only [reduceExec, Size.bits, Nat.mul_zero, show (0 : Nat) < 32 from by decide, ite_true]
  exact congrArg (fun v => some (s.write .w d v)) (BitVec.shiftLeft_zero _)

theorem exec_movk_w {s : State} {d : Reg} {imm : BitVec 16} :
    exec (.movk .w d imm 1) s =
      some (s.write .w d ((s.gpr d).setWidth 32 &&& (0xFFFF : BitVec 32) ||| imm.setWidth 32 <<< 16 :
        BitVec 32)) := by
  simp [reduceExec, Size.bits, State.read]

theorem testBit_65535 (i : Nat) : Nat.testBit 65535 i = decide (i < 16) :=
  Nat.testBit_two_pow_sub_one 16 i

/-- `movz` of the low half then `movk` of the high half builds the word. -/
theorem movz_movk (x : BitVec 32) :
    (x.extractLsb' 0 16).setWidth 32 &&& 0xFFFF ||| (x.extractLsb' 16 16).setWidth 32 <<< 16 = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_extractLsb', BitVec.natCast_eq_ofNat,
    BitVec.getLsbD_ofNat, testBit_65535, hi, decide_true, Bool.true_and, Nat.zero_add]
  rcases (by omega_using [] : i < 16 ∨ 16 ≤ i) with h | h <;>
  simp (disch := omega) only [decide_eq_true, decide_eq_false, Bool.true_and, Bool.false_and,
    Bool.and_false, Bool.or_false, Bool.false_or, Bool.not_false, Bool.not_true, Bool.and_true]
  all_goals exact congrArg _ (by omega_using [h])

theorem exec_add {sz : Size} {s : State} {d n m : Reg} :
    exec (.add sz d n m) s = some (s.write sz d (s.read sz n + s.read sz m)) := rfl

theorem exec_csel {sz : Size} {s : State} {d n m : Reg} :
    exec (.csel sz d n m) s =
      some (s.write sz d (if s.c then s.read sz n else s.read sz m)) := rfl

theorem exec_adrSym {s : State} {d : Reg} {name : String} :
    exec (.adrSym d name) s = some (s.write .x d (s.syms name)) := rfl

theorem exec_logic {op : LogicOp} {sz : Size} {s : State} {d n m : Reg} :
    exec (.logic op sz d n m) s = some (s.write sz d (match op with
      | .and => s.read sz n &&& s.read sz m | .orr => s.read sz n ||| s.read sz m
      | .eor => s.read sz n ^^^ s.read sz m)) := rfl

theorem exec_logicRor {op : LogicOp} {sz : Size} {s : State} {d n m : Reg} {sh : Nat}
    (h : sh < sz.bits) :
    exec (.logicRor op sz d n m sh) s = some (s.write sz d (match op with
      | .and => s.read sz n &&& (s.read sz m).rotateRight sh
      | .orr => s.read sz n ||| (s.read sz m).rotateRight sh
      | .eor => s.read sz n ^^^ (s.read sz m).rotateRight sh)) := by
  simp only [reduceExec, h, ite_true]
  rfl

theorem exec_bicRor {sz : Size} {s : State} {d n m : Reg} {sh : Nat}
    (h : sh < sz.bits) :
    exec (.bicRor sz d n m sh) s =
      some (s.write sz d (s.read sz n &&& ~~~((s.read sz m).rotateRight sh))) := by
  simp only [reduceExec, h, ite_true]

theorem exec_extr {sz : Size} {s : State} {d n m : Reg} {lsb : Nat} (h : lsb < sz.bits) :
    exec (.extr sz d n m lsb) s =
      some (s.write sz d ((s.read sz n ++ s.read sz m).extractLsb' lsb sz.bits)) := by
  simp only [reduceExec, h, ite_true]

theorem exec_ror_w {s : State} {d n : Reg} {sh : Nat} (h : sh < 32) :
    exec (.ror .w d n sh) s = some (s.write .w d ((s.read .w n).rotateRight sh)) := by
  simp [reduceExec, Size.bits, h]

theorem exec_lsr_w {s : State} {d n : Reg} {sh : Nat} (h : sh < 32) :
    exec (.lsr .w d n sh) s = some (s.write .w d (s.read .w n >>> sh)) := by
  simp [reduceExec, Size.bits, h]

theorem exec_rev32 {s : State} {d n : Reg} :
    exec (.rev32 d n) s = some (s.write .w d (rev32 (s.read .w n))) := rfl

theorem exec_addImm_x {s : State} {d n : Reg} {imm : Nat} (h : imm < 4096) :
    exec (.addImm .x d n imm) s = some (s.write .x d (s.read .x n + BitVec.ofNat _ imm)) := by
  simp [reduceExec, h]

theorem exec_andImm {s : State} {d n : Reg} {bitN immr imms : Nat} (h : decodeBitMaskValid bitN immr imms) :
    exec (.andImm d n bitN immr imms) s = some (s.write .x d (s.read .x n &&& decodeBitMask bitN immr imms)) := by
  simp [reduceExec, h]

theorem exec_subImm_x {s : State} {d n : Reg} {imm : Nat} (h : imm < 4096) :
    exec (.subImm .x d n imm) s = some (s.write .x d (s.read .x n - BitVec.ofNat _ imm)) := by
  simp [reduceExec, h]

/-- `movz` of the low half then `movk` of the high half, as the symbolic
execution leaves them. -/
theorem movz_movk' (x : BitVec 32) :
    (x.extractLsb' 0 16).setWidth 32 <<< (16 * 0) &&& ~~~((65535 : BitVec 32) <<< (16 * 1)) |||
      (x.extractLsb' 16 16).setWidth 32 <<< (16 * 1) = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_extractLsb', BitVec.getLsbD_not, BitVec.ofNat_eq_ofNat,
    BitVec.getLsbD_ofNat, testBit_65535, hi, decide_true, Bool.true_and, Nat.zero_add,
    Nat.reduceMul, Nat.sub_zero]
  rcases (by omega_using [] : i < 16 ∨ 16 ≤ i) with h | h <;>
  simp (disch := omega) only [decide_eq_true, decide_eq_false, Bool.true_and, Bool.false_and,
    Bool.and_false, Bool.or_false, Bool.false_or, Bool.not_false, Bool.not_true, Bool.and_true]
  all_goals exact congrArg _ (by omega_using [h])

theorem rev32_readW (m : Mem) (a : Addr) :
    rev32 (m.readW a 32) = (m a ++ m (a + 1) ++ m (a + 1 + 1) ++ m (a + 1 + 1 + 1) : BitVec 32) :=
  byteRev32_readW m a

theorem exec_ldr_x {s : State} {t n : Reg} {off : Nat} (ho : off % 8 = 0 ∧ off < 32768)
    (h : InRegions (s.rd ++ s.wr) (s.gpr n + BitVec.ofNat 64 off) 8) :
    exec (.ldr .x t n off) s = some (s.write .x t (s.mem.readW (s.gpr n + BitVec.ofNat 64 off) 64)) := by
  simp only [reduceExec, addr, Size.bytes, ho, and_self, ite_true, Option.bind_some, State.load, h,
    Option.map_some, Mem.readW]

theorem exec_str_x {s : State} {t n : Reg} {off : Nat} (ho : off % 8 = 0 ∧ off < 32768)
    (h : InRegions s.wr (s.gpr n + BitVec.ofNat 64 off) 8) :
    exec (.str .x t n off) s =
      some { s with mem := s.mem.writeW (s.gpr n + BitVec.ofNat 64 off) (s.gpr t) } := by
  simp only [reduceExec, addr, Size.bytes, ho, and_self, ite_true, Option.bind_some, State.store, h,
    Mem.writeW]
  rfl

theorem exec_ror_x {s : State} {d n : Reg} {sh : Nat} (h : sh < 64) :
    exec (.ror .x d n sh) s = some (s.write .x d ((s.read .x n).rotateRight sh)) := by
  simp [reduceExec, Size.bits, h]

theorem exec_lsr_x {s : State} {d n : Reg} {sh : Nat} (h : sh < 64) :
    exec (.lsr .x d n sh) s = some (s.write .x d (s.read .x n >>> sh)) := by
  simp [reduceExec, Size.bits, h]

theorem exec_rev {s : State} {d n : Reg} :
    exec (.rev d n) s = some (s.write .x d (rev64 (s.read .x n))) := rfl

/-- `movz` then three `movk`s, as the symbolic execution leaves them, build the
64-bit word. -/
theorem movz_movk64' (x : BitVec 64) :
    (((x.extractLsb' 0 16).setWidth 64 <<< (16 * 0) &&& ~~~((65535 : BitVec 64) <<< (16 * 1)) |||
      (x.extractLsb' 16 16).setWidth 64 <<< (16 * 1)) &&& ~~~((65535 : BitVec 64) <<< (16 * 2)) |||
      (x.extractLsb' 32 16).setWidth 64 <<< (16 * 2)) &&& ~~~((65535 : BitVec 64) <<< (16 * 3)) |||
      (x.extractLsb' 48 16).setWidth 64 <<< (16 * 3) = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_extractLsb', BitVec.getLsbD_not, BitVec.ofNat_eq_ofNat,
    BitVec.getLsbD_ofNat, testBit_65535, hi, decide_true, Bool.true_and, Nat.zero_add,
    Nat.reduceMul, Nat.sub_zero]
  rcases (by omega_using [] : i < 16 ∨ (16 ≤ i ∧ i < 32) ∨ (32 ≤ i ∧ i < 48) ∨ 48 ≤ i) with h | h | h | h <;>
  simp (disch := omega) only [decide_eq_true, decide_eq_false, Bool.true_and, Bool.false_and,
    Bool.and_false, Bool.or_false, Bool.false_or, Bool.not_false, Bool.not_true, Bool.and_true] <;>
  exact congrArg _ (by omega_using [h])

/-- A 64-bit load followed by `rev` reads the eight bytes big-endian. -/
theorem rev64_readW (m : Mem) (a : Addr) :
    rev64 (m.readW a 64) = (m a ++ m (a + 1) ++ m (a + 1 + 1) ++ m (a + 1 + 1 + 1) ++
      m (a + 1 + 1 + 1 + 1) ++ m (a + 1 + 1 + 1 + 1 + 1) ++ m (a + 1 + 1 + 1 + 1 + 1 + 1) ++
      m (a + 1 + 1 + 1 + 1 + 1 + 1 + 1) : BitVec 64) :=
  byteRev64_readW m a

end VG.AArch64

namespace VG.AArch64

theorem exec_sp {i : Instr} {s s' : State} (h : exec i s = some s') : s'.sp = s.sp := by
  cases i with
  | str sz t n off | strb t n off | strq t n off =>
    simp only [reduceExec, Option.bind_eq_some_iff, State.store] at h
    obtain ⟨a, -, h⟩ := h
    split at h <;> cases h; rfl
  | ldr sz t n off | ldrb t n off | ldrq t n off =>
    simp only [reduceExec, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨a, -, v, -, rfl⟩ := h; rfl
  | ldrqTbl t n off name ws => simp only [reduceExec] at h; split at h <;> cases h; rfl
  | vop op =>
    simp only [reduceExec, Option.map_eq_some_iff] at h
    obtain ⟨⟨_, _⟩, -, rfl⟩ := h; rfl
  | ldrSp t off =>
    obtain ⟨-, h⟩ := Option.ite_none_right_eq_some.mp h
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h; rfl
  | strSp t off =>
    obtain ⟨-, h⟩ := Option.ite_none_right_eq_some.mp h
    simp only [State.store] at h
    split at h <;> cases h; rfl
  | ldp t1 t2 n off | ldpq t1 t2 n off =>
    obtain ⟨-, h⟩ := Option.ite_none_right_eq_some.mp h
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨_, -, _, -, rfl⟩ := h; rfl
  | stp t1 t2 n off | stpq t1 t2 n off =>
    obtain ⟨-, h⟩ := Option.ite_none_right_eq_some.mp h
    simp only [Option.bind_eq_some_iff, State.store] at h
    obtain ⟨_, h₁, h₂⟩ := h
    split at h₁ <;> cases h₁; split at h₂ <;> cases h₂; rfl
  | ccmp sz n imm nzcv cond =>
    obtain ⟨-, h⟩ := Option.ite_none_right_eq_some.mp h; obtain rfl := Option.some.inj h
    split <;> rfl
  | push _ | pop _ | pushPair _ _ _ | popPair _ _ _ | pushFp _ | popFp _ | alloc _ | free _ | allocDyn _ _ _ | freeDyn _
  | blr _ => simp only [reduceExec, reduceCtorEq] at h
  | logicRor _ _ _ _ _ _ | bicRor _ _ _ _ _ | extr _ _ _ _ _ | addSp _ _ | addImm _ _ _ _ | andImm _ _ _ _ _
  | subImm _ _ _ _ | ror _ _ _ _ | lsr _ _ _ _ | lsl _ _ _ _ | movz _ _ _ _ | movn _ _ _ _ | movk _ _ _ _
  | umov _ _ _ _ | ldrTbl _ _ _ _ _ _ =>
    obtain ⟨-, h⟩ := Option.ite_none_right_eq_some.mp h; obtain rfl := Option.some.inj h; rfl
  | _ => obtain rfl := Option.some.inj h; rfl

theorem execBlock_sp {is : List Instr} {s s' : State} {t : List Leak}
    (h : VG.execBlock isa is s = some (s', t)) : s'.sp = s.sp := by
  induction is generalizing s t with
  | nil => simp only [VG.execBlock, Option.some.injEq, Prod.mk.injEq] at h; rw [h.1]
  | cons i is ih =>
    simp only [VG.execBlock] at h
    split at h
    · cases h
    · rename_i s₁ he
      simp only [Option.map_eq_some_iff, Prod.exists] at h
      obtain ⟨s₂, _, h, he'⟩ := h
      simp only [Prod.mk.injEq] at he'
      obtain ⟨rfl, -⟩ := he'
      rw [ih h]; exact exec_sp he

/-- An instruction sets the frame pointer to the stack pointer, or leaves it
as it was. -/
theorem exec_fp {i : Instr} {s s' : State} (h : exec i s = some s') :
    s'.fp = if i = .setFp then s.sp else s.fp := by
  cases i with
  | setFp => obtain rfl := Option.some.inj h; rfl
  | str sz t n off | strb t n off | strq t n off =>
    simp only [reduceExec, Option.bind_eq_some_iff, State.store] at h
    obtain ⟨a, -, h⟩ := h
    split at h <;> cases h; rfl
  | ldr sz t n off | ldrb t n off | ldrq t n off =>
    simp only [reduceExec, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨a, -, v, -, rfl⟩ := h; rfl
  | ldrqTbl t n off name ws => simp only [reduceExec] at h; split at h <;> cases h; rfl
  | vop op =>
    simp only [reduceExec, Option.map_eq_some_iff] at h
    obtain ⟨⟨_, _⟩, -, rfl⟩ := h; rfl
  | ldrSp t off =>
    obtain ⟨-, h⟩ := Option.ite_none_right_eq_some.mp h
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h; rfl
  | strSp t off =>
    obtain ⟨-, h⟩ := Option.ite_none_right_eq_some.mp h
    simp only [State.store] at h
    split at h <;> cases h; rfl
  | ldp t1 t2 n off | ldpq t1 t2 n off =>
    obtain ⟨-, h⟩ := Option.ite_none_right_eq_some.mp h
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨_, -, _, -, rfl⟩ := h; rfl
  | stp t1 t2 n off | stpq t1 t2 n off =>
    obtain ⟨-, h⟩ := Option.ite_none_right_eq_some.mp h
    simp only [Option.bind_eq_some_iff, State.store] at h
    obtain ⟨_, h₁, h₂⟩ := h
    split at h₁ <;> cases h₁; split at h₂ <;> cases h₂; rfl
  | ccmp sz n imm nzcv cond =>
    obtain ⟨-, h⟩ := Option.ite_none_right_eq_some.mp h; obtain rfl := Option.some.inj h
    split <;> rfl
  | push _ | pop _ | pushPair _ _ _ | popPair _ _ _ | pushFp _ | popFp _ | alloc _ | free _ | allocDyn _ _ _ | freeDyn _
  | blr _ => simp only [reduceExec, reduceCtorEq] at h
  | logicRor _ _ _ _ _ _ | bicRor _ _ _ _ _ | extr _ _ _ _ _ | addSp _ _ | addImm _ _ _ _ | andImm _ _ _ _ _
  | subImm _ _ _ _ | ror _ _ _ _ | lsr _ _ _ _ | lsl _ _ _ _ | movz _ _ _ _ | movn _ _ _ _ | movk _ _ _ _
  | umov _ _ _ _ | ldrTbl _ _ _ _ _ _ =>
    obtain ⟨-, h⟩ := Option.ite_none_right_eq_some.mp h; obtain rfl := Option.some.inj h; rfl
  | _ => obtain rfl := Option.some.inj h; rfl

/-- Two runs of a block from the same stack pointer and frame pointer end with
the same frame pointer. -/
theorem execBlock_fp {is : List Instr} {s₁ s₂ s₁' s₂' : State} {t₁ t₂ : List Leak} (hsp : s₁.sp = s₂.sp)
    (hf : s₁.fp = s₂.fp) (h₁ : VG.execBlock isa is s₁ = some (s₁', t₁))
    (h₂ : VG.execBlock isa is s₂ = some (s₂', t₂)) : s₁'.fp = s₂'.fp := by
  induction is generalizing s₁ s₂ t₁ t₂ with
  | nil =>
    simp only [VG.execBlock, Option.some.injEq, Prod.mk.injEq] at h₁ h₂
    rw [← h₁.1, ← h₂.1]; exact hf
  | cons i is ih =>
    simp only [VG.execBlock] at h₁ h₂
    split at h₁ <;> [cases h₁; skip]
    split at h₂ <;> [cases h₂; skip]
    rename_i u₁ e₁ _ u₂ e₂
    obtain ⟨⟨_, _⟩, r₁, q₁⟩ := Option.map_eq_some_iff.mp h₁
    obtain ⟨⟨_, _⟩, r₂, q₂⟩ := Option.map_eq_some_iff.mp h₂
    obtain ⟨rfl, -⟩ := Prod.mk.inj q₁
    obtain ⟨rfl, -⟩ := Prod.mk.inj q₂
    refine ih ?_ ?_ r₁ r₂
    · rw [exec_sp e₁, exec_sp e₂, hsp]
    · rw [exec_fp e₁, exec_fp e₂, hsp, hf]

/-- Opening a frame subtracts its size from SP: its region's, `k` bytes
above the new SP, and those `k` bytes. -/
theorem push_sp {i : Instr} {s s₁ : State} (h : push i s = some s₁) :
    ∃ k n, s₁.wr.head? = some ⟨s₁.sp + BitVec.ofNat 64 k, n⟩ ∧
      s₁.sp = s.sp - (BitVec.ofNat 64 k + BitVec.ofNat 64 n) := by
  cases i <;> simp only [push, reduceCtorEq] at h
  all_goals split at h <;> cases h
  case allocDyn => exact ⟨16, _, rfl, by rw [← BitVec.ofNat_add, Nat.add_comm] <;> rfl⟩
  case pushFp hc => exact ⟨16, _, rfl, by rw [← BitVec.ofNat_add, Nat.add_sub_cancel' hc.1]⟩
  all_goals exact ⟨0, _, by rw [BitVec.add_zero] <;> rfl, by rw [BitVec.zero_add] <;> rfl⟩

/-- Closing a frame adds back exactly its region's size. -/
theorem pop_sp {j : Instr} {s₁ s₂ s' : State} (h : pop j s₁ s₂ = some s') :
    s₂.sp = s₁.sp ∧ ∃ k n, s₁.wr.head? = some ⟨s₁.sp + BitVec.ofNat 64 k, n⟩ ∧
      s'.sp = s₂.sp + (BitVec.ofNat 64 k + BitVec.ofNat 64 n) := by
  cases j <;> simp only [pop, reduceCtorEq] at h
  case freeDyn =>
    split at h
    · rename_i b v hd
      split at h <;> cases h
      rename_i hc
      exact ⟨hc.2.1, 16, v, by rw [hd, hc.1]; rfl, by rw [← BitVec.ofNat_add, Nat.add_comm] <;> rfl⟩
    · cases h
  all_goals split at h <;> cases h
  case pop r hc =>
    exact ⟨hc.1, 0, 16, by rw [BitVec.add_zero]; exact hc.2.2, by rw [BitVec.zero_add] <;> rfl⟩
  case free bytes hc =>
    exact ⟨hc.2.2.2.1, 0, _, by rw [BitVec.add_zero]; exact hc.2.2.2.2.2, by rw [BitVec.zero_add] <;> rfl⟩
  case popFp bytes hc =>
    exact ⟨hc.2.2.2.1, 16, _, hc.2.2.2.2.2.1, by rw [← BitVec.ofNat_add, Nat.add_sub_cancel' hc.1]⟩
  case popPair bytes hc =>
    exact ⟨hc.2.2.2.2.1, 0, _, by rw [BitVec.add_zero]; exact hc.2.2.2.2.2.2, by rw [BitVec.zero_add] <;> rfl⟩

theorem Exec.sp {c : Prog isa} {s s' : State} {t : List Leak} (h : VG.Exec isa c s t s') :
    s'.sp = s.sp := by
  induction h with
  | icall _ hc _ hr ih =>
    simp only [isa, call, ret, Option.some.injEq] at hc hr
    subst hc; obtain ⟨-, h⟩ := Option.ite_none_right_eq_some.mp hr; cases h; exact ih
  | icallNext _ _ _ ih => exact ih
  | block h => exact execBlock_sp h
  | seq _ _ ih₁ ih₂ => exact ih₂.trans ih₁
  | iteT _ _ ih => exact ih
  | iteF _ _ ih => exact ih
  | loopExit _ _ ih => exact ih
  | loopNext _ _ _ ih₁ ih₂ => exact ih₂.trans ih₁
  | call hc _ hr ih =>
    simp only [isa, call, ret, Option.some.injEq] at hc hr
    subst hc; obtain ⟨-, h⟩ := Option.ite_none_right_eq_some.mp hr; cases h; exact ih
  | frame hp _ hq ih =>
    obtain ⟨h₁, k', n', hh', h₂⟩ := pop_sp hq
    obtain ⟨k, n, hh, hs⟩ := push_sp hp
    rw [hh] at hh'
    simp only [Option.some.injEq, Region.mk.injEq] at hh'
    obtain ⟨hk, rfl⟩ := hh'
    rw [h₂, ih, ← (BitVec.add_right_inj _).mp hk, hs, BitVec.sub_add_cancel]

/-- Opening a frame leaves the frame pointer as it was. -/
theorem push_fp {i : Instr} {s s₁ : State} (h : push i s = some s₁) : s₁.fp = s.fp := by
  cases i <;> simp only [push, reduceCtorEq] at h
  all_goals split at h <;> cases h; rfl

/-- Closing a frame leaves the frame pointer as the body did, or, if the pop
restores it, as it was when the frame was opened. -/
theorem pop_fp {j : Instr} {s₁ s₂ s' : State} (h : pop j s₁ s₂ = some s') :
    s'.fp = if isa.savesFp j then s₁.fp else s₂.fp := by
  cases j <;> simp only [pop, reduceCtorEq] at h
  case freeDyn =>
    split at h
    · split at h <;> cases h; rfl
    · cases h
  all_goals split at h <;> cases h; rfl

end VG.AArch64

namespace VG.AArch64

/-! Symbolic execution of a block, one instruction at a time (see `runStep`).
These are deliberately not proved by `rfl`: `simp` would use an `rfl` lemma
as a definitional unfolding, which the kernel then re-checks by unfolding the
structural recursion of `runBlock` over the whole remaining block, at every
instruction. -/

theorem runBlock_nil {s : State} : runBlock isa ([] : List Instr) s = some s := by
  rw [runBlock]

theorem runBlock_cons {i : Instr} {is : List Instr} {s : State} :
    runBlock isa (i :: is : List Instr) s = runStep isa (exec i s) is := by
  rw [runBlock]; rfl

theorem runStep_some {s : State} {is : List Instr} :
    runStep isa (some s : Option State) is = runBlock isa is s := by
  rw [runStep]; rfl

end VG.AArch64
