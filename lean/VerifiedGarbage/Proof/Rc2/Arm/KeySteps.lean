module

public import VerifiedGarbage.Impl.Rc2.Arm.ExpandKey
public import VerifiedGarbage.Proof.Rc2.Arm.Lookup
import VerifiedGarbage.Proof.Framework.Arm.RegUpd
import VerifiedGarbage.Proof.Framework.Arm.Exec
import VerifiedGarbage.Proof.Framework.PlainSimp
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Rc2.Select32

/-! # Individual Arm RC2 key-expansion steps -/

@[expose] public section

namespace VG.Proof.Rc2.Arm

open VG VG.Arm VG.Arm.RegUpd VG.Impl.Rc2.Arm VG.Proof.Rc2.Word32

def keyTemps : List Reg := [.r12, .r0, .r2, .r3, .r9, .r10, .lr]

/-- The public zero flag controls the key-expansion loops. -/
def zeroFlag (s : State) : Option Bool := some s.z

theorem eval_nonzero (s : State) :
    eval .ne s = (zeroFlag s).map (!·) := rfl

theorem gpr_subFlags (s : State) (x y : BitVec 32) (r : Reg) :
    (subFlags s x y).gpr r = s.gpr r := rfl

theorem mem_subFlags (s : State) (x y : BitVec 32) : (subFlags s x y).mem = s.mem := rfl

theorem rd_subFlags (s : State) (x y : BitVec 32) : (subFlags s x y).rd = s.rd := rfl

theorem wr_subFlags (s : State) (x y : BitVec 32) : (subFlags s x y).wr = s.wr := rfl

theorem zeroFlag_subFlags (s : State) (x y : BitVec 32) :
    zeroFlag (subFlags s x y) = some (x - y == 0) := rfl

theorem copyKey_ok (s : State)
    (readable : InRegions (s.rd ++ s.wr) (State.addr (s.gpr .r4 + s.gpr .r0)) 1)
    (writable : InRegions s.wr (State.addr (s.gpr .r6 + s.gpr .r0)) 1) :
    ∃ s', runBlock isa copyKey s = some s' ∧
      s'.gpr .r0 = s.gpr .r0 + 1 ∧
      zeroFlag s' = some ((s.gpr .r0 + 1 - s.gpr .r5) == 0) ∧
      Keep keyTemps
        {s with mem := s.mem.writeW (State.addr (s.gpr .r6 + s.gpr .r0)) (s.mem (State.addr (s.gpr .r4 + s.gpr .r0)))} s' := by
  refine ⟨_, by
    simp (config := {decide := true}) only [copyKey, runBlock_cons, runStep_some,
      runBlock_nil, exec, Op2.eval, Option.map_some, State.load8, State.store8,
      BitVec.add_zero, gpr_setReg,
      mem_setReg, rd_setReg, wr_setReg, readable, writable, ite_true, ite_false]
    rfl, ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · simp only [gpr_setReg, gpr_subFlags, reduceCtorEq, ite_false, ite_true]
  · simp only [zeroFlag_subFlags]
  · constructor
    · intro r hr
      have h8 : r ≠ .r12 := by intro h; subst r; exact hr (by decide)
      have h23 : r ≠ .r0 := by intro h; subst r; exact hr (by decide)
      have h9 : r ≠ .lr := by intro h; subst r; exact hr (by decide)
      simp only [gpr_setReg, gpr_subFlags, h8, h23, h9, ite_false]
    · simp only [mem_subFlags, mem_setReg,
        BitVec.setWidth_setWidth_of_le _ (show 8 ≤ 32 by decide), BitVec.setWidth_eq]
    · rfl
    · rfl

/-- The immediates of key expansion's code, which `Op2.eval` expands. -/
theorem enc0 : encodable (0 : BitVec 32) = true := by decide
theorem enc1 : encodable (1 : BitVec 32) = true := by decide
theorem enc7 : encodable (7 : BitVec 32) = true := by decide
theorem enc127 : encodable (127 : BitVec 32) = true := by decide
theorem enc128 : encodable (128 : BitVec 32) = true := by decide
theorem enc209 : encodable (209 : BitVec 32) = true := by decide

/-- The `eq` condition, the zero flag. -/
theorem eval_zero (s : State) : eval .eq s = zeroFlag s := rfl

/-- `r3 := L[q]`, the first `prev` of `vg_rc2_pi_loop`. -/
theorem piLoad_ok (s : State)
    (readable : InRegions (s.rd ++ s.wr) (State.addr (s.gpr .r0)) 1) :
    ∃ s', runBlock isa [.ldrb .r3 .r0 0] s = some s' ∧
      s'.gpr .r3 = (s.mem (State.addr (s.gpr .r0))).setWidth 32 ∧ Keep [.r3] s s' := by
  refine ⟨_, by
    simp only [runBlock_cons, runStep_some, runBlock_nil, exec, Option.map_some, State.load8, BitVec.add_zero, Nat.reduceLT, ↓reduceIte, readable]
    rfl, ?_⟩
  constructor
  · simp only [gpr_setReg_self]
  · constructor
    · intro r hr
      have h3 : r ≠ .r3 := by intro h; subst r; exact hr (by decide)
      simp only [gpr_setReg, h3, ite_false]
    · rfl
    · rfl
    · rfl

/-- A step's start: `q := q + s`, `L[q + d]` into `r12`, and the flags of
`s - 1`. -/
theorem piStep_ok (s : State)
    (readable : InRegions (s.rd ++ s.wr) (State.addr (s.gpr .r0 + s.gpr .r1 + s.gpr .r4)) 1) :
    ∃ s', runBlock isa piStep s = some s' ∧
      s'.gpr .r0 = s.gpr .r0 + s.gpr .r1 ∧
      s'.gpr .r12 = (s.mem (State.addr (s.gpr .r0 + s.gpr .r1 + s.gpr .r4))).setWidth 32 ∧
      zeroFlag s' = some ((s.gpr .r1 - 1) == 0) ∧ Keep [.r0, .r12] s s' := by
  refine ⟨_, by
    simp only [piStep, runBlock_cons, runStep_some, runBlock_nil, exec, Op2.eval, Option.map_some, State.load8, BitVec.add_zero, gpr_setReg, mem_setReg, rd_setReg, wr_setReg, reduceCtorEq, Nat.reduceLT, ↓reduceIte, enc1, readable]
    rfl, ?_⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [gpr_setReg, gpr_subFlags, reduceCtorEq, ite_false, ite_true]
  · simp only [gpr_setReg, gpr_subFlags, reduceCtorEq, ite_false, ite_true]
  · simp only [zeroFlag_subFlags]
  · constructor
    · intro r hr
      have h0 : r ≠ .r0 := by intro h; subst r; exact hr (by decide)
      have h12 : r ≠ .r12 := by intro h; subst r; exact hr (by decide)
      simp only [gpr_setReg, gpr_subFlags, h0, h12, ite_false]
    · rfl
    · rfl
    · rfl

/-- `r3 := r3 + r12`, the fill's operation. -/
theorem piAdd_ok (s : State) :
    ∃ s', runBlock isa [.dp .add .r3 .r3 (.reg .r12)] s = some s' ∧
      s'.gpr .r3 = s.gpr .r3 + s.gpr .r12 ∧ Keep [.r3] s s' := by
  refine ⟨s.setReg .r3 (s.gpr .r3 + s.gpr .r12), (by
    simp only [runBlock_cons, runStep_some, runBlock_nil, exec, Op2.eval, Option.map_some]),
    gpr_setReg_self _ _ _, ?_⟩
  constructor
  · intro r hr
    have h3 : r ≠ .r3 := by intro h; subst r; exact hr (by decide)
    simp only [gpr_setReg, h3, ite_false]
  · rfl
  · rfl
  · rfl

/-- `r3 := r3 XOR r12`, the other phases' operation. -/
theorem piEor_ok (s : State) :
    ∃ s', runBlock isa [.dp .eor .r3 .r3 (.reg .r12)] s = some s' ∧
      s'.gpr .r3 = s.gpr .r3 ^^^ s.gpr .r12 ∧ Keep [.r3] s s' := by
  refine ⟨s.setReg .r3 (s.gpr .r3 ^^^ s.gpr .r12), (by
    simp only [runBlock_cons, runStep_some, runBlock_nil, exec, Op2.eval, Option.map_some]),
    gpr_setReg_self _ _ _, ?_⟩
  constructor
  · intro r hr
    have h3 : r ≠ .r3 := by intro h; subst r; exact hr (by decide)
    simp only [gpr_setReg, h3, ite_false]
  · rfl
  · rfl
  · rfl

/-- A step's end: `L[q] := r3`, and the flags of `q - e`. -/
theorem piStoreCmp_ok (s : State)
    (writable : InRegions s.wr (State.addr (s.gpr .r0)) 1) :
    ∃ s', runBlock isa [.strb .r3 .r0 0, .cmp .r0 (.reg .r5)] s = some s' ∧
      zeroFlag s' = some ((s.gpr .r0 - s.gpr .r5) == 0) ∧
      Keep [] {s with mem := s.mem.writeW (State.addr (s.gpr .r0)) ((s.gpr .r3).setWidth 8)} s' := by
  refine ⟨_, by
    simp only [runBlock_cons, runStep_some, runBlock_nil, exec, Op2.eval, Option.map_some, State.store8, BitVec.add_zero, Nat.reduceLT, ↓reduceIte, writable]
    rfl, ?_⟩
  refine ⟨?_, ?_⟩
  · simp only [zeroFlag_subFlags]
  · constructor
    · intro r _
      simp only [gpr_subFlags]
    · simp only [mem_subFlags]
    · rfl
    · rfl

/-- The fill's arguments. -/
theorem fillArgs_ok (s : State) :
    ∃ s', runBlock isa fillArgs s = some s' ∧
      s'.gpr .r0 = s.gpr .r6 + s.gpr .r0 - 1 ∧ s'.gpr .r4 = s.gpr .r6 - (s.gpr .r6 + s.gpr .r0) ∧
      s'.gpr .r1 = 1 ∧ s'.gpr .r5 = s.gpr .r6 + 127 ∧ s'.gpr .r6 = s.gpr .r7 ∧
      Keep [.r0, .r4, .r1, .r5, .r6] s s' := by
  refine ⟨_, by
    simp only [fillArgs, rr, imm, runBlock_cons, runStep_some, runBlock_nil, exec, Op2.eval, Option.map_some, gpr_setReg, reduceCtorEq, ↓reduceIte, enc1, enc127]
    rfl, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [gpr_setReg, reduceCtorEq, ite_false, ite_true]
  · simp only [gpr_setReg, reduceCtorEq, ite_false, ite_true]
  · simp only [gpr_setReg, reduceCtorEq, ite_false, ite_true]; rfl
  · simp only [gpr_setReg, reduceCtorEq, ite_false, ite_true]
  · simp only [gpr_setReg, reduceCtorEq, ite_false, ite_true]
  · constructor
    · intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      simp only [gpr_setReg, hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2, ite_false]
    · rfl
    · rfl
    · rfl

/-- After the fill: `effective_bits` in `r7` and `L` in `r6`. -/
theorem fillRestore_ok (s : State) :
    ∃ s', runBlock isa fillRestore s = some s' ∧
      s'.gpr .r7 = s.gpr .r6 ∧ s'.gpr .r6 = s.gpr .r5 - 127 ∧ Keep [.r7, .r6] s s' := by
  refine ⟨_, by
    simp only [fillRestore, rr, runBlock_cons, runStep_some, runBlock_nil, exec, Op2.eval, Option.map_some, gpr_setReg, reduceCtorEq, ↓reduceIte, enc127]
    rfl, ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · simp only [gpr_setReg, reduceCtorEq, ite_false, ite_true]
  · simp only [gpr_setReg, reduceCtorEq, ite_false, ite_true]
  · constructor
    · intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      simp only [gpr_setReg, hr.1, hr.2, ite_false]
    · rfl
    · rfl
    · rfl

/-- The reduction's setup: `T8` into `r7`, `p = L + 128 - T8` into `r0`. -/
theorem reduceSetup_ok (s : State) :
    ∃ s', runBlock isa reduceSetup s = some s' ∧
      s'.gpr .r7 = (s.gpr .r7 + 7#32) >>> 3 ∧
      s'.gpr .r0 = s.gpr .r6 + 128 - (s.gpr .r7 + 7#32) >>> 3 ∧ Keep [.r7, .r0] s s' := by
  refine ⟨_, by
    simp only [reduceSetup, runBlock_cons, runStep_some, runBlock_nil, exec, Op2.eval, Option.map_some, gpr_setReg, reduceCtorEq, Nat.reduceLeDiff, ↓reduceIte, and_self, enc7, enc128]
    rfl, ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · simp only [gpr_setReg, reduceCtorEq, ite_false, ite_true]; rfl
  · simp only [gpr_setReg, reduceCtorEq, ite_false, ite_true]; rfl
  · constructor
    · intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      simp only [gpr_setReg, hr.1, hr.2, ite_false]
    · rfl
    · rfl
    · rfl

/-- `L[p] := L[p] AND TM`. -/
theorem reduceMask_ok (s : State)
    (writable : InRegions s.wr (State.addr (s.gpr .r0)) 1) :
    ∃ s', runBlock isa reduceMask s = some s' ∧
      Keep [.r12] {s with
        mem := s.mem.writeW (State.addr (s.gpr .r0)) (s.mem (State.addr (s.gpr .r0)) &&& (s.gpr .r2).setWidth 8)}
        s' := by
  have readable : InRegions (s.rd ++ s.wr) (State.addr (s.gpr .r0)) 1 := by
    obtain ⟨r, hr, hc⟩ := writable
    exact ⟨r, List.mem_append_right _ hr, hc⟩
  refine ⟨_, by
    simp only [reduceMask, runBlock_cons, runStep_some, runBlock_nil, exec, Op2.eval, Option.map_some, State.load8, State.store8, BitVec.add_zero, gpr_setReg, mem_setReg, rd_setReg, wr_setReg, reduceCtorEq, Nat.reduceLT, ↓reduceIte, readable, writable]
    rfl, ?_⟩
  constructor
  · intro r hr
    have h12 : r ≠ .r12 := by intro h; subst r; exact hr (by decide)
    simp only [gpr_setReg, h12, ite_false]
  · simp only []
    congr 1
    rw [BitVec.setWidth_and, BitVec.setWidth_setWidth_of_le _ (show 8 ≤ 32 by decide), BitVec.setWidth_eq]
  · rfl
  · rfl

/-- The reduction's arguments. -/
theorem reduceArgs_ok (s : State) :
    ∃ s', runBlock isa reduceArgs s = some s' ∧
      s'.gpr .r5 = s.gpr .r0 ∧ s'.gpr .r1 = 0 ∧
      s'.gpr .r4 = s.syms Impl.Rc2.piSym + 209 - s.gpr .r0 ∧ Keep [.r5, .r1, .r4] s s' := by
  refine ⟨_, by
    simp only [reduceArgs, rr, imm, runBlock_cons, runStep_some, runBlock_nil, exec, Op2.eval, Option.map_some, gpr_setReg, reduceCtorEq, ↓reduceIte, enc209]
    rfl, ?_⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [gpr_setReg, reduceCtorEq, ite_false, ite_true]
  · simp only [gpr_setReg, reduceCtorEq, ite_false, ite_true]; rfl
  · simp only [gpr_setReg, reduceCtorEq, ite_false, ite_true, syms_setReg]
  · constructor
    · intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      simp only [gpr_setReg, hr.1, hr.2.1, hr.2.2, ite_false]
    · rfl
    · rfl
    · rfl

/-- The descending loop's arguments. -/
theorem descendArgs_ok (s : State) :
    ∃ s', runBlock isa descendArgs s = some s' ∧
      s'.gpr .r4 = s.gpr .r6 + 128 - s.gpr .r0 ∧ s'.gpr .r1 = ~~~0 ∧ s'.gpr .r5 = s.gpr .r6 ∧ Keep [.r4, .r1, .r5] s s' := by
  refine ⟨_, by
    simp only [descendArgs, rr, runBlock_cons, runStep_some, runBlock_nil, exec, Op2.eval, Option.map_some, gpr_setReg, reduceCtorEq, ↓reduceIte, enc0, enc128]
    rfl, ?_⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [gpr_setReg, reduceCtorEq, ite_false, ite_true]
  · simp only [gpr_setReg, reduceCtorEq, ite_false, ite_true]
  · simp only [gpr_setReg, reduceCtorEq, ite_false, ite_true]
  · constructor
    · intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      simp only [gpr_setReg, hr.1, hr.2.1, hr.2.2, ite_false]
    · rfl
    · rfl
    · rfl

/-- `cmp r0, r6`: is `q` at `L`? -/
theorem cmpBase_ok (s : State) :
    ∃ s', runBlock isa [.cmp .r0 (.reg .r6)] s = some s' ∧
      zeroFlag s' = some ((s.gpr .r0 - s.gpr .r6) == 0) ∧ Keep [] s s' :=
  ⟨subFlags s (s.gpr .r0) (s.gpr .r6), rfl, rfl, ⟨fun _ _ => rfl, rfl, rfl, rfl⟩⟩

theorem cmpZero_ok (s : State) :
    ∃ s', runBlock isa [.cmp .r0 (.imm 0)] s = some s' ∧
      zeroFlag s' = some (s.gpr .r0 == 0) ∧ Keep [] s s' := by
  refine ⟨subFlags s (s.gpr .r0) 0, ?_, ?_⟩
  · simp (config := {decide := true}) only [runBlock_cons, exec, Op2.eval,
      ite_true, Option.map_some, runStep_some, runBlock_nil]
  constructor
  · exact congrArg (fun x : BitVec 32 => some (x == 0)) (by bv_omega)
  · exact ⟨fun _ _ => rfl, rfl, rfl, rfl⟩

end VG.Proof.Rc2.Arm
