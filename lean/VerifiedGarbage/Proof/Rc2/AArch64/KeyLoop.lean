module

public import VerifiedGarbage.Impl.Rc2.AArch64.ExpandKey
public import VerifiedGarbage.Proof.Framework.Mem
public import VerifiedGarbage.Proof.Rc2.AArch64.Lookup
import VerifiedGarbage.Proof.Framework.AArch64.Exec
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.PlainSimp
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Framework.Taint
import VerifiedGarbage.Proof.Rc2.AArch64.MemOps


/-! # Individual AArch64 RC2 key-expansion steps -/

@[expose] public section

namespace VG.Proof.Rc2.AArch64

open VG VG.AArch64 VG.AArch64.RegUpd VG.Impl.Rc2.AArch64

def keyTemps : List Reg := [.x8, .x23, .x3, .x5, .x6, .x7, .x9, .x10]

/-- The public comparison register represents the loop's zero test. -/
def zeroFlag (s : State) : Option Bool := some (s.gpr .x10 == 0)

theorem eval_nonzero (s : State) :
    eval (.nonzero .x .x10) s = (zeroFlag s).map (!·) := rfl

theorem copyKey_ok (s : State)
    (readable : InRegions (s.rd ++ s.wr) (s.gpr .x19 + s.gpr .x23) 1)
    (writable : InRegions s.wr (s.gpr .x21 + s.gpr .x23) 1) :
    ∃ s', runBlock isa copyKey s = some s' ∧
      s'.gpr .x23 = s.gpr .x23 + 1 ∧
      zeroFlag s' = some ((s.gpr .x23 + 1 - s.gpr .x20) == 0) ∧
      Keep keyTemps
        {s with mem := s.mem.writeW (s.gpr .x21 + s.gpr .x23) (s.mem (s.gpr .x19 + s.gpr .x23))} s' := by
  refine ⟨_, by
    simp (config := {decide := true}) only [copyKey, runBlock_cons, runStep_some,
      runBlock_nil, exec, State.read, State.load, State.store, addr, readByte,
      BitVec.add_zero, Option.map_some, Option.bind_some, gpr_write, BitVec.setWidth_eq,
      mem_write, rd_write, wr_write, readable, writable, ite_true, ite_false]
    rfl, ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · simp only [gpr_write, BitVec.setWidth_eq, reduceCtorEq, ite_false, ite_true]
    rfl
  · simp only [zeroFlag, gpr_write_self, BitVec.setWidth_eq]
    rfl
  · constructor
    · intro r hr
      have h8 : r ≠ .x8 := by intro h; subst r; exact hr (by decide)
      have h23 : r ≠ .x23 := by intro h; subst r; exact hr (by decide)
      have h9 : r ≠ .x9 := by intro h; subst r; exact hr (by decide)
      have h10 : r ≠ .x10 := by intro h; subst r; exact hr (by decide)
      simp only [gpr_write, BitVec.setWidth_eq, h8, h23, h9, h10, ite_false]
    · simp only [mem_write, BitVec.setWidth_setWidth_of_le _ (show 8 ≤ 64 by decide),
        BitVec.setWidth_setWidth_of_le _ (show 8 ≤ 32 by decide), BitVec.setWidth_eq]
      rfl
    · rfl
    · rfl

theorem fillInput_ok (s : State)
    (readLo : InRegions (s.rd ++ s.wr) (s.gpr .x21 + s.gpr .x23 - 1#64) 1)
    (readHi : InRegions (s.rd ++ s.wr) (s.gpr .x21 + (s.gpr .x23 - s.gpr .x20)) 1) :
    ∃ s', runBlock isa fillInput s = some s' ∧
      s'.gpr .x8 = (s.mem (s.gpr .x21 + s.gpr .x23 - 1#64)).setWidth 64 +
        (s.mem (s.gpr .x21 + (s.gpr .x23 - s.gpr .x20))).setWidth 64 ∧
      Keep [.x8, .x3, .x5, .x9] s s' := by
  refine ⟨_, by
    simp (config := {decide := true}) only [fillInput, runBlock_cons, runStep_some,
      runBlock_nil, exec, State.read, State.load, addr, readByte,
      BitVec.add_zero, Option.map_some, Option.bind_some, gpr_write, BitVec.setWidth_eq,
      mem_write, rd_write, wr_write, readLo, readHi, ite_true, ite_false]
    rfl, ?_⟩
  constructor
  · simp only [gpr_write_self, BitVec.setWidth_eq,
      BitVec.setWidth_setWidth (by decide : ¬(32 < 8 ∧ 32 < 64))]
  · constructor
    · intro r hr
      have h8 : r ≠ .x8 := by intro h; subst r; exact hr (by decide)
      have h3 : r ≠ .x3 := by intro h; subst r; exact hr (by decide)
      have h5 : r ≠ .x5 := by intro h; subst r; exact hr (by decide)
      have h9 : r ≠ .x9 := by intro h; subst r; exact hr (by decide)
      simp only [gpr_write, BitVec.setWidth_eq, h8, h3, h5, h9, ite_false]
    · rfl
    · rfl
    · rfl

theorem fillOutput_ok (s : State)
    (writable : InRegions s.wr (s.gpr .x21 + s.gpr .x23) 1) :
    ∃ s', runBlock isa fillFinish s = some s' ∧
      s'.gpr .x23 = s.gpr .x23 + 1 ∧
      zeroFlag s' = some ((s.gpr .x23 + 1 - 128) == 0) ∧
      Keep keyTemps {s with mem := s.mem.writeW (s.gpr .x21 + s.gpr .x23) ((s.gpr .x8).setWidth 8)} s' := by
  refine ⟨_, by
    simp (config := {decide := true}) only [fillFinish, storeKey, List.cons_append, List.nil_append, runBlock_cons, runStep_some,
      runBlock_nil, exec, State.read, State.store, addr,
      BitVec.add_zero, Option.bind_some, gpr_write, BitVec.setWidth_eq,
      mem_write, rd_write, wr_write, writable, ite_true, ite_false]
    rfl, ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · simp only [gpr_write, BitVec.setWidth_eq, reduceCtorEq, ite_true, ite_false]
    rfl
  · simp only [zeroFlag, gpr_write_self, BitVec.setWidth_eq]
    rfl
  · constructor
    · intro r hr
      have h23 : r ≠ .x23 := by intro h; subst r; exact hr (by decide)
      have h9 : r ≠ .x9 := by intro h; subst r; exact hr (by decide)
      have h10 : r ≠ .x10 := by intro h; subst r; exact hr (by decide)
      simp only [gpr_write, BitVec.setWidth_eq, h23, h9, h10, ite_false]
    · simp only [mem_write, BitVec.setWidth_setWidth_of_le _ (show 8 ≤ 32 by decide)]
      rfl
    · rfl
    · rfl

theorem reduceInput_ok (s : State)
    (readable : InRegions (s.rd ++ s.wr) (s.gpr .x21 + s.gpr .x23) 1) :
    ∃ s', runBlock isa reduceInput s = some s' ∧
      s'.gpr .x8 = (s.mem (s.gpr .x21 + s.gpr .x23)).setWidth 64 &&& s.gpr .x2 ∧
      Keep [.x8, .x9] s s' := by
  refine ⟨_, by
    simp (config := {decide := true}) only [reduceInput, runBlock_cons, runStep_some,
      runBlock_nil, exec, State.read, State.load, addr, readByte,
      BitVec.add_zero, Option.map_some, Option.bind_some, gpr_write, BitVec.setWidth_eq,
      mem_write, rd_write, wr_write, readable, ite_true, ite_false]
    rfl, ?_⟩
  constructor
  · simp only [gpr_write_self, BitVec.setWidth_eq,
      BitVec.setWidth_setWidth (by decide : ¬(32 < 8 ∧ 32 < 64))]
  · constructor
    · intro r hr
      have h8 : r ≠ .x8 := by intro h; subst r; exact hr (by decide)
      have h9 : r ≠ .x9 := by intro h; subst r; exact hr (by decide)
      simp only [gpr_write, BitVec.setWidth_eq, h8, h9, ite_false]
    · rfl
    · rfl
    · rfl

theorem storeByte_ok (s : State)
    (writable : InRegions s.wr (s.gpr .x21 + s.gpr .x23) 1) :
    ∃ s', runBlock isa storeKey s = some s' ∧ s'.gpr .x23 = s.gpr .x23 ∧
      Keep [.x9] {s with mem := s.mem.writeW (s.gpr .x21 + s.gpr .x23) ((s.gpr .x8).setWidth 8)} s' := by
  refine ⟨_, by
    simp (config := {decide := true}) only [storeKey, runBlock_cons, runStep_some,
      runBlock_nil, exec, State.read, State.store, addr,
      BitVec.add_zero, Option.bind_some, gpr_write, BitVec.setWidth_eq,
      mem_write, rd_write, wr_write, writable, ite_true, ite_false]
    rfl, ?_⟩
  constructor
  · rfl
  · constructor
    · intro r hr
      have h9 : r ≠ .x9 := by intro h; subst r; exact hr (by decide)
      simp only [gpr_write, BitVec.setWidth_eq, h9, ite_false]
    · simp only [BitVec.setWidth_setWidth_of_le _ (show 8 ≤ 32 by decide)]
      rfl
    · rfl
    · rfl

theorem descendInput_ok (s : State)
    (readLo : InRegions (s.rd ++ s.wr) (s.gpr .x21 + (s.gpr .x23 - 1#64) + 1#64) 1)
    (readHi : InRegions (s.rd ++ s.wr) (s.gpr .x21 + (s.gpr .x23 - 1#64 + s.gpr .x24)) 1) :
    ∃ s', runBlock isa descendInput s = some s' ∧
      s'.gpr .x23 = s.gpr .x23 - 1 ∧
      s'.gpr .x8 = (s.mem (s.gpr .x21 + (s.gpr .x23 - 1#64) + 1#64)).setWidth 64 ^^^
        (s.mem (s.gpr .x21 + (s.gpr .x23 - 1#64 + s.gpr .x24))).setWidth 64 ∧
      Keep [.x8, .x23, .x3, .x5, .x9] s s' := by
  refine ⟨_, by
    simp (config := {decide := true}) only [descendInput, runBlock_cons, runStep_some,
      runBlock_nil, exec, State.read, State.load, addr, readByte,
      BitVec.add_zero, Option.map_some, Option.bind_some, gpr_write, BitVec.setWidth_eq,
      mem_write, rd_write, wr_write, readLo, readHi, ite_true, ite_false]
    rfl, ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · simp only [gpr_write, BitVec.setWidth_eq, reduceCtorEq, ite_true, ite_false]
    rfl
  · simp only [gpr_write_self, BitVec.setWidth_eq,
      BitVec.setWidth_setWidth (by decide : ¬(32 < 8 ∧ 32 < 64))]
  · constructor
    · intro r hr
      have h8 : r ≠ .x8 := by intro h; subst r; exact hr (by decide)
      have h23 : r ≠ .x23 := by intro h; subst r; exact hr (by decide)
      have h3 : r ≠ .x3 := by intro h; subst r; exact hr (by decide)
      have h5 : r ≠ .x5 := by intro h; subst r; exact hr (by decide)
      have h9 : r ≠ .x9 := by intro h; subst r; exact hr (by decide)
      simp only [gpr_write, BitVec.setWidth_eq, h8, h23, h3, h5, h9, ite_false]
    · rfl
    · rfl
    · rfl

theorem cmpZero_ok (s : State) :
    ∃ s', runBlock isa [rr .x10 .x23] s = some s' ∧
      zeroFlag s' = some (s.gpr .x23 == 0) ∧ Keep [.x10] s s' := by
  refine ⟨s.write .x .x10 (s.gpr .x23), ?_, ?_⟩
  · simp only [rr, runBlock_cons, exec, show 0 < 4096 by decide, ite_true,
      State.read, BitVec.setWidth_eq, BitVec.add_zero, runStep_some, runBlock_nil]
  constructor
  · rfl
  · exact ⟨fun r hr => gpr_write_of_ne _ _ _ (by simpa using hr), rfl, rfl, rfl⟩

end VG.Proof.Rc2.AArch64

end

/-! # A bounded loop rule and frame invariant for key expansion -/

@[expose] public section

namespace VG.Proof.Rc2.AArch64

open VG VG.AArch64 VG.Impl.Rc2.AArch64

theorem forwardLoop (body : Prog isa) (I : Nat → State → Prop) (stop : Nat)
    (step : ∀ i < stop, ∀ s, I i s → WP isa body s (fun s' =>
      I (i + 1) s' ∧ zeroFlag s' = some (decide (i + 1 = stop))))
    (i : Nat) (hi : i < stop) (s : State) (hs : I i s) :
    WP isa (.loop body (.nonzero .x .x10)) s (I stop) := by
  let Inv (n : Nat) (s : State) := ∃ i, i < stop ∧ stop - i = n ∧ I i s
  refine WP.loop (M := isa) Inv ?_ (stop - i) s ⟨i, hi, rfl, hs⟩
  intro n s ⟨j, hj, hn, hI⟩
  apply WP.mono (step j hj s hI)
  intro s' h'
  by_cases he : j + 1 = stop
  · left
    constructor
    · simp only [eval_nonzero, h'.2, he, decide_true, Option.map_some, Bool.not_true]
    · rw [he] at h'
      exact h'.1
  · right
    constructor
    · simp only [eval_nonzero, h'.2, he, decide_false, Option.map_some, Bool.not_false]
    · exact ⟨stop - (j + 1), by omega_using [hj, hn], j + 1, by omega_using [hj, he], rfl, h'.1⟩

/-- Across a key-expansion loop only the six temporaries and the schedule
buffer change. The key, scratch saves, and return address are separate. -/
structure KeyFrame (s₀ s : State) : Prop where
  reg : ∀ r, r ∉ keyTemps → s.gpr r = s₀.gpr r
  rd : s.rd = s₀.rd
  wr : s.wr = s₀.wr
  mem : Frame [⟨s₀.gpr .x21, 128⟩] s₀.mem s.mem

theorem KeyFrame.refl (s : State) : KeyFrame s s :=
  ⟨fun _ _ => rfl, rfl, rfl, Frame.refl _ _⟩

theorem KeyFrame.trans {s₀ s₁ s₂ : State} (h₁ : KeyFrame s₀ s₁) (h₂ : KeyFrame s₁ s₂) :
    KeyFrame s₀ s₂ := by
  refine ⟨fun r hr => (h₂.reg r hr).trans (h₁.reg r hr), h₂.rd.trans h₁.rd,
    h₂.wr.trans h₁.wr, ?_⟩
  have frame₂ := h₂.mem
  rw [h₁.reg .x21 (by decide)] at frame₂
  exact h₁.mem.trans frame₂

theorem KeyFrame.step {s₀ s s' : State} (h : KeyFrame s₀ s) (i : Nat) (hi : i < 128)
    (b : Byte) (keep : Keep keyTemps {s with mem := s.mem.writeW (s₀.gpr .x21 + BitVec.ofNat 64 i) b} s') : KeyFrame s₀ s' := by
  refine ⟨fun r hr => (keep.reg r hr).trans (h.reg r hr), keep.rd.trans h.rd,
    keep.wr.trans h.wr, ?_⟩
  rw [keep.mem]
  exact h.mem.writeW List.mem_cons_self _ (Offset.contains_base _ (by omega_using [hi]) (by omega_using [hi]))

theorem KeyFrame.keep {s₀ s s' : State} (h : KeyFrame s₀ s) (keep : Keep keyTemps s s') :
    KeyFrame s₀ s' := by
  refine ⟨fun r hr => (keep.reg r hr).trans (h.reg r hr), keep.rd.trans h.rd,
    keep.wr.trans h.wr, ?_⟩
  rw [keep.mem]; exact h.mem

theorem counter_add (i : Nat) : BitVec.ofNat 64 i + 1 = BitVec.ofNat 64 (i + 1) := by
  rw [BitVec.ofNat_add]
  rfl

theorem counter_eq (i n : Nat) (hi : i < 2 ^ 64) (hn : n < 2 ^ 64) :
    ((BitVec.ofNat 64 i - BitVec.ofNat 64 n) == 0#64) = decide (i = n) := by
  have he : (BitVec.ofNat 64 i - BitVec.ofNat 64 n = 0#64) ↔ i = n := by bv_omega
  apply Bool.eq_iff_iff.mpr
  simpa only [beq_iff_eq, decide_eq_true_eq] using he

end VG.Proof.Rc2.AArch64
