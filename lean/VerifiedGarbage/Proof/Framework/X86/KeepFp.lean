module

public import VerifiedGarbage.Proof.Framework.X86.Inline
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

theorem noFp_instrs {c : Prog isa} (hc : noFp c = true) : ∀ i ∈ instrs c, Taint.clobbers i .ebp = false :=
  fun i hi => by simpa using all_instrs hc i hi

theorem Exec.fp {c : Prog isa} (hc : noFp c = true) {s s' : State} {t : List Leak} (h : Exec isa c s t s') :
    s'.gpr .ebp = s.gpr .ebp :=
  Exec.gpr (noFp_instrs hc) h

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
