module

public import VerifiedGarbage.TCB.AArch64.Isa

/-!
# AArch64: reading a state after a write, for symbolic execution

The registers of a state after a write, read one write at a time, with
`State.write` kept folded, as in `VG.X86_64.RegUpd` (which explains why):
`gpr_write` for registers that are literals, `gpr_write_self` and
`gpr_write_of_ne` for variables.
-/

@[expose] public section

namespace VG.AArch64.RegUpd

variable (s : State)

theorem gpr_write (sz : Size) (d : Reg) (v : BitVec sz.bits) (r : Reg) :
    (s.write sz d v).gpr r = if r = d then v.setWidth 64 else s.gpr r := rfl

theorem gpr_write_self (sz : Size) (r : Reg) (v : BitVec sz.bits) :
    (s.write sz r v).gpr r = v.setWidth 64 := by
  simp [State.write]

theorem gpr_write_of_ne (sz : Size) {r r' : Reg} (v : BitVec sz.bits) (h : ¬r' = r) :
    (s.write sz r v).gpr r' = s.gpr r' := by
  simp [State.write, h]

theorem mem_write (sz : Size) (r : Reg) (v : BitVec sz.bits) : (s.write sz r v).mem = s.mem := rfl
theorem rd_write (sz : Size) (r : Reg) (v : BitVec sz.bits) : (s.write sz r v).rd = s.rd := rfl
theorem wr_write (sz : Size) (r : Reg) (v : BitVec sz.bits) : (s.write sz r v).wr = s.wr := rfl
theorem sp_write (sz : Size) (r : Reg) (v : BitVec sz.bits) : (s.write sz r v).sp = s.sp := rfl
theorem c_write (sz : Size) (r : Reg) (v : BitVec sz.bits) : (s.write sz r v).c = s.c := rfl
theorem nf_write (sz : Size) (r : Reg) (v : BitVec sz.bits) : (s.write sz r v).nf = s.nf := rfl
theorem zf_write (sz : Size) (r : Reg) (v : BitVec sz.bits) : (s.write sz r v).zf = s.zf := rfl
theorem vf_write (sz : Size) (r : Reg) (v : BitVec sz.bits) : (s.write sz r v).vf = s.vf := rfl
theorem dit_write (sz : Size) (r : Reg) (v : BitVec sz.bits) : (s.write sz r v).dit = s.dit := rfl

theorem gpr_addWithCarry (sz : Size) (d : Reg) (a b : BitVec sz.bits) (c : Bool) (r : Reg) :
    (s.addWithCarry sz d a b c).gpr r =
      if r = d then (a + b + BitVec.ofNat sz.bits c.toNat).setWidth 64 else s.gpr r := rfl

theorem c_addWithCarry (sz : Size) (d : Reg) (a b : BitVec sz.bits) (c : Bool) :
    (s.addWithCarry sz d a b c).c = decide (2 ^ sz.bits ≤ a.toNat + b.toNat + c.toNat) := rfl

theorem mem_addWithCarry (sz : Size) (d : Reg) (a b : BitVec sz.bits) (c : Bool) :
    (s.addWithCarry sz d a b c).mem = s.mem := rfl
theorem rd_addWithCarry (sz : Size) (d : Reg) (a b : BitVec sz.bits) (c : Bool) :
    (s.addWithCarry sz d a b c).rd = s.rd := rfl
theorem wr_addWithCarry (sz : Size) (d : Reg) (a b : BitVec sz.bits) (c : Bool) :
    (s.addWithCarry sz d a b c).wr = s.wr := rfl
theorem sp_addWithCarry (sz : Size) (d : Reg) (a b : BitVec sz.bits) (c : Bool) :
    (s.addWithCarry sz d a b c).sp = s.sp := rfl

theorem v_write (sz : Size) (r : Reg) (x : BitVec sz.bits) : (s.write sz r x).v = s.v := rfl

theorem v_setV (d : VReg) (x : BitVec 128) (r : VReg) :
    (s.setV d x).v r = if r = d then x else s.v r := rfl

theorem v_setV_self (r : VReg) (x : BitVec 128) : (s.setV r x).v r = x := by
  simp [State.setV]

theorem v_setV_of_ne {r r' : VReg} (x : BitVec 128) (h : r' ≠ r) :
    (s.setV r x).v r' = s.v r' := by simp [State.setV, h]

theorem gpr_setV (r : VReg) (x : BitVec 128) : (s.setV r x).gpr = s.gpr := rfl
theorem mem_setV (r : VReg) (x : BitVec 128) : (s.setV r x).mem = s.mem := rfl
theorem rd_setV (r : VReg) (x : BitVec 128) : (s.setV r x).rd = s.rd := rfl
theorem wr_setV (r : VReg) (x : BitVec 128) : (s.setV r x).wr = s.wr := rfl
theorem sp_setV (r : VReg) (x : BitVec 128) : (s.setV r x).sp = s.sp := rfl

end VG.AArch64.RegUpd

namespace VG.AArch64

/-- A successful `ldp` writes its two registers and nothing else. -/
theorem exec_ldp_eq {t1 t2 n : Reg} {off : Nat} {s s' : State} (h : exec (.ldp t1 t2 n off) s = some s') :
    ∃ v₁ v₂ : BitVec 64, s' = (s.write .x t1 v₁).write .x t2 v₂ := by
  obtain ⟨-, h⟩ := Option.ite_none_right_eq_some.mp h
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨_, -, _, -, rfl⟩ := h
  exact ⟨_, _, rfl⟩

/-- A successful `ldp32` writes its two registers and nothing else. -/
theorem exec_ldp32_eq {t1 t2 n : Reg} {off : Nat} {s s' : State} (h : exec (.ldp32 t1 t2 n off) s = some s') :
    ∃ v₁ v₂ : BitVec 64, s' = (s.write .x t1 v₁).write .x t2 v₂ := by
  obtain ⟨-, h⟩ := Option.ite_none_right_eq_some.mp h
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨_, -, _, -, rfl⟩ := h
  exact ⟨_, _, rfl⟩

/-- A successful `ldpSp` writes its two registers and nothing else. -/
theorem exec_ldpSp_eq {t1 t2 : Reg} {off : Nat} {s s' : State} (h : exec (.ldpSp t1 t2 off) s = some s') :
    ∃ v₁ v₂ : BitVec 64, s' = (s.write .x t1 v₁).write .x t2 v₂ := by
  obtain ⟨-, h⟩ := Option.ite_none_right_eq_some.mp h
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨_, -, _, -, rfl⟩ := h
  exact ⟨_, _, rfl⟩

/-- A successful `ldpPost` writes its two registers, then its base. -/
theorem exec_ldpPost_eq {t1 t2 n : Reg} {off : Nat} {s s' : State} (h : exec (.ldpPost t1 t2 n off) s = some s') :
    ∃ v₁ v₂ : BitVec 64, s' = ((s.write .x t1 v₁).write .x t2 v₂).write .x n (s.gpr n + BitVec.ofNat 64 off) := by
  obtain ⟨-, h⟩ := Option.ite_none_right_eq_some.mp h
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨_, -, _, -, rfl⟩ := h
  exact ⟨_, _, rfl⟩

/-- A successful `stp` changes memory and nothing else. -/
theorem exec_stp_eq {t1 t2 n : Reg} {off : Nat} {s s' : State} (h : exec (.stp t1 t2 n off) s = some s') :
    ∃ m : Mem, s' = { s with mem := m } := by
  obtain ⟨-, h⟩ := Option.ite_none_right_eq_some.mp h
  simp only [Option.bind_eq_some_iff, State.store] at h
  obtain ⟨_, h₁, h₂⟩ := h
  split at h₁ <;> cases h₁
  split at h₂ <;> cases h₂
  exact ⟨_, rfl⟩

/-- A successful `stp32` changes memory and nothing else. -/
theorem exec_stp32_eq {t1 t2 n : Reg} {off : Nat} {s s' : State} (h : exec (.stp32 t1 t2 n off) s = some s') :
    ∃ m : Mem, s' = { s with mem := m } := by
  obtain ⟨-, h⟩ := Option.ite_none_right_eq_some.mp h
  simp only [Option.bind_eq_some_iff, State.store] at h
  obtain ⟨_, h₁, h₂⟩ := h
  split at h₁ <;> cases h₁
  split at h₂ <;> cases h₂
  exact ⟨_, rfl⟩

/-- A successful `stpz` changes memory and nothing else. -/
theorem exec_stpz_eq {n : Reg} {off : Nat} {s s' : State} (h : exec (.stpz n off) s = some s') :
    ∃ m : Mem, s' = { s with mem := m } := by
  obtain ⟨-, h⟩ := Option.ite_none_right_eq_some.mp h
  simp only [Option.bind_eq_some_iff, State.store] at h
  obtain ⟨_, h₁, h₂⟩ := h
  split at h₁ <;> cases h₁
  split at h₂ <;> cases h₂
  exact ⟨_, rfl⟩

/-- A successful `ldpq` writes its two vector registers and nothing else. -/
theorem exec_ldpq_eq {t1 t2 : VReg} {n : Reg} {off : Nat} {s s' : State}
    (h : exec (.ldpq t1 t2 n off) s = some s') :
    ∃ x₁ x₂ : BitVec 128, s' = (s.setV t1 x₁).setV t2 x₂ := by
  obtain ⟨-, h⟩ := Option.ite_none_right_eq_some.mp h
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨_, -, _, -, rfl⟩ := h
  exact ⟨_, _, rfl⟩

/-- A successful `stpq` changes memory and nothing else. -/
theorem exec_stpq_eq {t1 t2 : VReg} {n : Reg} {off : Nat} {s s' : State}
    (h : exec (.stpq t1 t2 n off) s = some s') : ∃ m : Mem, s' = { s with mem := m } := by
  obtain ⟨-, h⟩ := Option.ite_none_right_eq_some.mp h
  simp only [Option.bind_eq_some_iff, State.store] at h
  obtain ⟨_, h₁, h₂⟩ := h
  split at h₁ <;> cases h₁
  split at h₂ <;> cases h₂
  exact ⟨_, rfl⟩

/-- A successful `ldrPost` writes its register, then its base, which differ. -/
theorem exec_ldrPost_eq {ms : MemSize} {t n : Reg} {off : Nat} {s s' : State}
    (h : exec (.ldrPost ms t n off) s = some s') : t ≠ n ∧ ∃ v : BitVec 64,
      s' = (s.write .x t v).write .x n (s.gpr n + BitVec.ofNat 64 off) := by
  obtain ⟨h₀, h⟩ := Option.ite_none_right_eq_some.mp h
  obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨h₀.1, _, rfl⟩

/-- A successful `ldpqPost` writes its two vector registers and its base. -/
theorem exec_ldpqPost_eq {t1 t2 : VReg} {n : Reg} {off : Nat} {s s' : State}
    (h : exec (.ldpqPost t1 t2 n off) s = some s') : ∃ x₁ x₂ : BitVec 128,
      s' = ((s.setV t1 x₁).setV t2 x₂).write .x n (s.gpr n + BitVec.ofNat 64 off) := by
  obtain ⟨-, h⟩ := Option.ite_none_right_eq_some.mp h
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨_, -, _, -, rfl⟩ := h
  exact ⟨_, _, rfl⟩

/-- A successful `ld1Post` writes its vector register and its base. -/
theorem exec_ld1Post_eq {t : VReg} {n : Reg} {s s' : State} (h : exec (.ld1Post t n) s = some s') :
    ∃ x : BitVec 128, s' = (s.setV t x).write .x n (s.gpr n + 16) := by
  obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨_, rfl⟩

/-- A successful `stpqPost` changes memory and its base. -/
theorem exec_stpqPost_eq {t1 t2 : VReg} {n : Reg} {off : Nat} {s s' : State}
    (h : exec (.stpqPost t1 t2 n off) s = some s') : ∃ m : Mem,
      s' = State.write { s with mem := m } .x n (s.gpr n + BitVec.ofNat 64 off) := by
  obtain ⟨-, h⟩ := Option.ite_none_right_eq_some.mp h
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, State.store] at h
  obtain ⟨_, h₁, _, h₂, rfl⟩ := h
  split at h₁ <;> cases h₁
  split at h₂ <;> cases h₂
  exact ⟨_, rfl⟩

/-- A successful `strPost` changes memory and its base. -/
theorem exec_strPost_eq {ms : MemSize} {t n : Reg} {off : Nat} {s s' : State}
    (h : exec (.strPost ms t n off) s = some s') : ∃ m : Mem,
      s' = State.write { s with mem := m } .x n (s.gpr n + BitVec.ofNat 64 off) := by
  obtain ⟨-, h⟩ := Option.ite_none_right_eq_some.mp h
  obtain ⟨_, h₁, rfl⟩ := Option.map_eq_some_iff.mp h
  simp only [State.store] at h₁
  split at h₁ <;> cases h₁
  exact ⟨_, rfl⟩

/-- A successful `ldrdPost` writes its vector register and its base. -/
theorem exec_ldrdPost_eq {t : VReg} {n : Reg} {off : Nat} {s s' : State} (h : exec (.ldrdPost t n off) s = some s') :
    ∃ x : BitVec 128, s' = (s.setV t x).write .x n (s.gpr n + BitVec.ofNat 64 off) := by
  obtain ⟨-, h⟩ := Option.ite_none_right_eq_some.mp h
  obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨_, rfl⟩

/-- A successful `ld1PostR` writes its vector register and its base. -/
theorem exec_ld1PostR_eq {t : VReg} {n m : Reg} {s s' : State} (h : exec (.ld1PostR t n m) s = some s') :
    ∃ x : BitVec 128, s' = (s.setV t x).write .x n (s.gpr n + s.gpr m) := by
  obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨_, rfl⟩

/-- A successful `ld1rPost` writes its vector register and its base. -/
theorem exec_ld1rPost_eq {t : VReg} {n : Reg} {s s' : State} (h : exec (.ld1rPost t n) s = some s') :
    ∃ x : BitVec 128, s' = (s.setV t x).write .x n (s.gpr n + 2) := by
  obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨_, rfl⟩

/-- A successful `ld1x4` writes its four vector registers and nothing else. -/
theorem exec_ld1x4_eq {t : VReg} {n : Reg} {s s' : State} (h : exec (.ld1x4 t n) s = some s') :
    ∃ x₀ x₁ x₂ x₃ : BitVec 128,
      s' = (((s.setV t x₀).setV t.succ x₁).setV t.succ.succ x₂).setV t.succ.succ.succ x₃ := by
  obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨_, _, _, _, rfl⟩

/-- A successful `ld1x4Post` writes its four vector registers and its base. -/
theorem exec_ld1x4Post_eq {t : VReg} {n : Reg} {s s' : State} (h : exec (.ld1x4Post t n) s = some s') :
    ∃ x₀ x₁ x₂ x₃ : BitVec 128, s' = ((((s.setV t x₀).setV t.succ x₁).setV t.succ.succ x₂).setV
      t.succ.succ.succ x₃).write .x n (s.gpr n + 64) := by
  obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨_, _, _, _, rfl⟩

/-- A successful `st1Post` changes memory and its base. -/
theorem exec_st1Post_eq {t : VReg} {n : Reg} {s s' : State} (h : exec (.st1Post t n) s = some s') :
    ∃ m : Mem, s' = State.write { s with mem := m } .x n (s.gpr n + 16) := by
  obtain ⟨_, h₁, rfl⟩ := Option.map_eq_some_iff.mp h
  simp only [State.store] at h₁
  split at h₁ <;> cases h₁
  exact ⟨_, rfl⟩

/-- A successful `st1PostR` changes memory and its base. -/
theorem exec_st1PostR_eq {t : VReg} {n m : Reg} {s s' : State} (h : exec (.st1PostR t n m) s = some s') :
    ∃ m' : Mem, s' = State.write { s with mem := m' } .x n (s.gpr n + s.gpr m) := by
  obtain ⟨_, h₁, rfl⟩ := Option.map_eq_some_iff.mp h
  simp only [State.store] at h₁
  split at h₁ <;> cases h₁
  exact ⟨_, rfl⟩

/-- A successful `st1x4` changes memory and nothing else. -/
theorem exec_st1x4_eq {t : VReg} {n : Reg} {s s' : State} (h : exec (.st1x4 t n) s = some s') :
    ∃ m : Mem, s' = { s with mem := m } := by
  obtain ⟨_, h₁, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, h₂, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, h₃, h₄⟩ := Option.bind_eq_some_iff.mp h
  simp only [State.store] at h₁ h₂ h₃ h₄
  split at h₁ <;> cases h₁
  split at h₂ <;> cases h₂
  split at h₃ <;> cases h₃
  split at h₄ <;> cases h₄
  exact ⟨_, rfl⟩

/-- A successful `st1x4Post` changes memory and its base. -/
theorem exec_st1x4Post_eq {t : VReg} {n : Reg} {s s' : State} (h : exec (.st1x4Post t n) s = some s') :
    ∃ m : Mem, s' = State.write { s with mem := m } .x n (s.gpr n + 64) := by
  obtain ⟨_, h₁, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, h₂, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, h₃, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, h₄, rfl⟩ := Option.map_eq_some_iff.mp h
  simp only [State.store] at h₁ h₂ h₃ h₄
  split at h₁ <;> cases h₁
  split at h₂ <;> cases h₂
  split at h₃ <;> cases h₃
  split at h₄ <;> cases h₄
  exact ⟨_, rfl⟩

end VG.AArch64
