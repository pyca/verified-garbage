module

public import VerifiedGarbage.Proof.Framework.X86.Inline
public import VerifiedGarbage.Proof.Framework.X86.ScrubSide
public import VerifiedGarbage.Proof.Framework.X86.Spill

/-!
# Code that leaves `ebp` alone

Code of which no instruction writes `ebp` (`noFp`) returns with the
caller's `ebp` without saving it: `WP.of_fp` gives a proof that fact at the
end, so its invariants need not carry it.
-/

@[expose] public section

namespace VG.X86

/-- No instruction of `c`, or of the functions it calls, writes `ebp`. -/
def noFp (c : Prog isa) : Bool := c.all fun i => !Taint.clobbers i .ebp

/-- `Code.all p` holds of every instruction. -/
private theorem all_instrs {I C : Type} {p : I → Bool} {c : Code I C} (h : c.all p = true) :
    ∀ i ∈ instrs c, p i = true := by
  induction c with
  | block is => simpa [Code.all, instrs, List.all_eq_true] using h
  | seq a b iha ihb | ite _ a b iha ihb =>
    simp only [Code.all, Bool.and_eq_true] at h
    intro i hi
    rcases List.mem_append.mp hi with hi | hi
    exacts [iha h.1 i hi, ihb h.2 i hi]
  | loop b _ ih => exact ih h
  | call _ b ih => exact ih h
  | frame x b y ih =>
    simp only [Code.all, Bool.and_eq_true] at h
    intro i hi
    simp only [instrs, List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil,
      or_false] at hi
    rcases hi with rfl | hi | rfl
    exacts [h.1.1, ih h.1.2 i hi, h.2]
  | icall x _ b n ihb ihn =>
    simp only [Code.all, Bool.and_eq_true] at h
    intro i hi
    simp only [instrs, List.mem_cons, List.mem_append] at hi
    rcases hi with (rfl | hi) | hi
    exacts [h.1.1, ihb h.1.2 i hi, ihn h.2 i hi]

/-! ## Composition -/

theorem noFp_seq {a b : Prog isa} (ha : noFp a = true) (hb : noFp b = true) : noFp (.seq a b) = true := by
  simp only [noFp, Code.all, Bool.and_eq_true] at *; exact ⟨ha, hb⟩

theorem noFp_ite {cnd : Cond} {a b : Prog isa} (ha : noFp a = true) (hb : noFp b = true) :
    noFp (.ite cnd a b) = true := by
  simp only [noFp, Code.all, Bool.and_eq_true] at *; exact ⟨ha, hb⟩

theorem noFp_loop {b : Prog isa} {cnd : Cond} (hb : noFp b = true) : noFp (.loop b cnd) = true := hb

theorem noFp_call {n : String} {c : Prog isa} (hc : noFp c = true) : noFp (.call n c) = true := hc

theorem noFp_frame {i j : Instr} {b : Prog isa} (hi : Taint.clobbers i .ebp = false) (hb : noFp b = true)
    (hj : Taint.clobbers j .ebp = false) : noFp (.frame i b j) = true := by
  show (!Taint.clobbers i .ebp && noFp b && !Taint.clobbers j .ebp) = true
  rw [hi, hb, hj]; rfl

/-- A block, from its instructions. -/
theorem noFp_block {is : List Instr} (h : is.all (fun i => !Taint.clobbers i .ebp) = true) :
    noFp (.block is) = true := h

/-- `Code.all p`, from `p` of every instruction. -/
private theorem all_of_instrs {I C : Type} {p : I → Bool} {c : Code I C} (h : ∀ i ∈ instrs c, p i = true) :
    c.all p = true := by
  induction c with
  | block is => simpa [Code.all, instrs, List.all_eq_true] using h
  | seq a b iha ihb | ite _ a b iha ihb =>
    simp only [Code.all, Bool.and_eq_true]
    exact ⟨iha fun i hi => h i (List.mem_append_left _ hi), ihb fun i hi => h i (List.mem_append_right _ hi)⟩
  | loop b _ ih => exact ih h
  | call _ b ih => exact ih h
  | frame x b y ih =>
    simp only [Code.all, Bool.and_eq_true]
    refine ⟨⟨h x (by simp [instrs]), ih fun i hi => h i (by simp [instrs, hi])⟩, h y (by simp [instrs])⟩
  | icall x _ b n ihb ihn =>
    simp only [Code.all, Bool.and_eq_true]
    refine ⟨⟨h x (by simp [instrs]), ihb fun i hi => h i (by simp [instrs, hi])⟩,
      ihn fun i hi => h i (by simp [instrs, hi])⟩

/-- `noFp`, from every instruction. -/
theorem noFp_of_instrs {c : Prog isa} (h : ∀ i ∈ instrs c, Taint.clobbers i .ebp = false) : noFp c = true :=
  all_of_instrs fun i hi => by rw [h i hi]; rfl

theorem noFp_instrs {c : Prog isa} (hc : noFp c = true) : ∀ i ∈ instrs c, Taint.clobbers i .ebp = false :=
  fun i hi => by simpa using all_instrs hc i hi

theorem Exec.fp {c : Prog isa} (hc : noFp c = true) {s s' : State} {t : List Leak} (h : Exec isa c s t s') :
    s'.gpr .ebp = s.gpr .ebp :=
  Exec.gpr (noFp_instrs hc) h

/-- An instruction that does not write `ebp` leaves the frame pointer as it
was, in a block or as the push or pop of a frame. -/
theorem keepsFp_of {i : Instr} (h : i.leavesFpK = true) : isa.KeepsFp i := by
  have hd := Instr.leavesFpK_dst h
  have hd : Taint.dst i ≠ some .ebp := by
    rw [show Taint.dst i = i.dst by cases i <;> rfl]; exact hd
  have hc : Taint.clobbers i .ebp = false := by
    cases i <;> first | exact beq_eq_false_iff_ne.mpr hd | rfl
  refine ⟨fun _ _ e => congrArg (BitVec.setWidth 64) (exec_gpr hc e), fun _ _ e => ?_, fun _ _ _ e => congrArg (BitVec.setWidth 64) ((pop_eq e).2.2.2.1 .ebp (by decide) hd)⟩
  obtain ⟨_, _, _, _, _, _, _, hg, _⟩ := push_eq e
  exact congrArg (BitVec.setWidth 64) (hg .ebp (by decide) hd)

/-- `Code.fpSafe`, from its test. -/
theorem fpSafe_of_fpOk {c : Prog isa} {first : Bool} (h : fpOk c first = true) :
    c.fpSafe isa.KeepsFp isa.setsFp isa.savesFp first :=
  CodeWalk.fpSafe_of_fpWalk (fun _ => keepsFp_of) h

/-- `FpSafe` of verified code from its instructions alone (`Code.fpSafe`):
it returns with the caller's `ebp`, as the calling convention preserves it. -/
theorem fpSafe_of_verified {c : Prog isa} {k : Contract isa} (hv : Verified target c k)
    (hs : c.fpSafe isa.KeepsFp isa.setsFp isa.savesFp false) : FpSafe isa c k where
  sets := hs
  kept s _ _ hp e := by
    obtain ⟨_, _, e', ha, _⟩ := hv.1 s hp
    obtain ⟨-, rfl⟩ := Exec.det e e'
    exact congrArg (BitVec.setWidth 64) (ha.1 .ebp (by decide))

/-- What code that never writes `ebp` leaves may be shown from `ebp` being as it was. -/
theorem WP.of_fp {c : Prog isa} (hc : noFp c = true) {s : State} {Q : State → Prop}
    (h : WP isa c s fun s' => s'.gpr .ebp = s.gpr .ebp → Q s') : WP isa c s Q :=
  WP.mono (WP.gpr h (noFp_instrs hc)) fun _ ⟨f, e⟩ => f e

/-- The callee-saved registers after restoring all but `esp`, which the code
keeps, and `ebp`, which no instruction writes. -/
theorem Spill.Restored.abiFp {s s' s₀ : State} {l : Spill.Slots} (h : Spill.Restored s s' s₀.gpr l)
    (hcov : ∀ r ∈ calleeSaved, r ∈ l.map Prod.fst ∨ r = .esp ∨ r = .ebp) (hl : .esp ∉ l.map Prod.fst)
    (hesp : s.gpr .esp = s₀.gpr .esp) (hbp : s'.gpr .ebp = s₀.gpr .ebp) :
    ∀ r ∈ calleeSaved, s'.gpr r = s₀.gpr r := by
  intro r hr
  rcases hcov r hr with hr | rfl | rfl
  · exact h.regs r hr
  · rw [h.other _ hl, hesp]
  · exact hbp

end VG.X86
