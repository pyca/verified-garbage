module

public import VerifiedGarbage.TCB.PPC64LE.Isa

/-!
# PPC64LE: vector-scalar registers

Code on vector-scalar registers alone (`readX`, `writeX`): the state after it
differs from the one before in those registers only (`OnlyX`), and a register
reads as its last write (`readX_writeX`).
-/

@[expose] public section

namespace VG.PPC64LE

/-- Only vector-scalar registers differ. -/
def OnlyX (s s' : State) : Prop := ∃ v f, s' = { s with vpr := v, fsr := f }

theorem OnlyX.refl (s : State) : OnlyX s s := ⟨s.vpr, s.fsr, rfl⟩

theorem OnlyX.trans {s t u : State} : OnlyX s t → OnlyX t u → OnlyX s u := by
  rintro ⟨v, f, rfl⟩ ⟨w, g, rfl⟩; exact ⟨w, g, rfl⟩

theorem OnlyX.writeX (s : State) (d : VSR) (x : BitVec 128) : OnlyX s (s.writeX d x) := by
  cases d
  · exact ⟨s.vpr, _, rfl⟩
  · exact ⟨_, s.fsr, rfl⟩

theorem OnlyX.gpr {s t : State} (o : OnlyX s t) : t.gpr = s.gpr := by obtain ⟨v, f, rfl⟩ := o; rfl
theorem OnlyX.mem {s t : State} (o : OnlyX s t) : t.mem = s.mem := by obtain ⟨v, f, rfl⟩ := o; rfl
theorem OnlyX.rd {s t : State} (o : OnlyX s t) : t.rd = s.rd := by obtain ⟨v, f, rfl⟩ := o; rfl
theorem OnlyX.wr {s t : State} (o : OnlyX s t) : t.wr = s.wr := by obtain ⟨v, f, rfl⟩ := o; rfl
theorem OnlyX.syms {s t : State} (o : OnlyX s t) : t.syms = s.syms := by obtain ⟨v, f, rfl⟩ := o; rfl

theorem OnlyX.facts {s t : State} (o : OnlyX s t) :
    t.gpr = s.gpr ∧ t.mem = s.mem ∧ t.rd = s.rd ∧ t.wr = s.wr ∧ t.sp = s.sp ∧ t.lr = s.lr ∧ t.syms = s.syms := by
  obtain ⟨v, f, rfl⟩ := o; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem writeV_eq (s : State) (r : VReg) (x : BitVec 128) : s.writeV r x = s.writeX (.v r) x := rfl

theorem readX_writeX (s : State) (d x : VSR) (v : BitVec 128) :
    (s.writeX d v).readX x = if x = d then v else s.readX x := by
  cases d <;> cases x <;> simp [State.writeX, State.readX, State.writeV]

theorem readX_writeX_self (s : State) (d : VSR) (v : BitVec 128) : (s.writeX d v).readX d = v := by
  rw [readX_writeX, ite_eq_left_of_eq_true _ _ (eq_true rfl)]

theorem readX_writeX_of_ne (s : State) {d x : VSR} (v : BitVec 128) (h : ¬x = d) :
    (s.writeX d v).readX x = s.readX x := by
  rw [readX_writeX, ite_eq_right_iff.mpr fun e => absurd e h]

theorem readX_write (s : State) (d : Reg) (v : BitVec 64) (x : VSR) : (s.write d v).readX x = s.readX x := by
  cases x <;> rfl

end VG.PPC64LE
