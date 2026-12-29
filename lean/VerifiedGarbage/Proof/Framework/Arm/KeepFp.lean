module

public import VerifiedGarbage.Proof.Framework.Arm.Inline
public import VerifiedGarbage.Proof.Framework.Arm.Spill

/-!
# Code that leaves `r11` alone

Code of which no instruction writes `r11` (`noFp`) returns with the
caller's `r11` without saving it: `WP.of_fp` gives a proof that fact at the
end, so its invariants need not carry it.
-/

@[expose] public section

namespace VG.Arm

/-- No instruction of `c`, or of the functions it calls, writes `r11`. -/
def noFp (c : Prog isa) : Bool := c.all fun i => !clobbers i .r11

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

theorem noFp_frame {i j : Instr} {b : Prog isa} (hi : clobbers i .r11 = false) (hb : noFp b = true)
    (hj : clobbers j .r11 = false) : noFp (.frame i b j) = true := by
  show (!clobbers i .r11 && noFp b && !clobbers j .r11) = true
  rw [hi, hb, hj]; rfl

/-- A block, from its instructions. -/
theorem noFp_block {is : List Instr} (h : is.all (fun i => !clobbers i .r11) = true) :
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
theorem noFp_of_instrs {c : Prog isa} (h : ∀ i ∈ instrs c, clobbers i .r11 = false) : noFp c = true :=
  all_of_instrs fun i hi => by rw [h i hi]; rfl

theorem noFp_instrs {c : Prog isa} (hc : noFp c = true) : ∀ i ∈ instrs c, clobbers i .r11 = false :=
  fun i hi => by simpa using all_instrs hc i hi

theorem Exec.fp {c : Prog isa} (hc : noFp c = true) {s s' : State} {t : List Leak} (h : Exec isa c s t s') :
    s'.gpr .r11 = s.gpr .r11 :=
  Exec.gpr (noFp_instrs hc) h

/-- What code that never writes `r11` leaves may be shown from `r11` being as it was. -/
theorem WP.of_fp {c : Prog isa} (hc : noFp c = true) {s : State} {Q : State → Prop}
    (h : WP isa c s fun s' => s'.gpr .r11 = s.gpr .r11 → Q s') : WP isa c s Q :=
  WP.mono (WP.gpr h (noFp_instrs hc)) fun _ ⟨f, e⟩ => f e

/-- The registers `rs` after code that restores those of `l`, which are all of
them but `r11`, and leaves `r11`. -/
theorem Spill.restored_fp {l : List (Reg × Nat)} {s : State} {g : Reg → BitVec 32}
    (h : ∀ p ∈ l, s.gpr p.1 = g p.1) (hfp : s.gpr .r11 = g .r11)
    {rs : List Reg} (hrs : ∀ r ∈ rs, r ∈ l.map Prod.fst ∨ r = .r11) : ∀ r ∈ rs, s.gpr r = g r := by
  intro r hr
  rcases hrs r hr with hr | rfl
  exacts [restored_reg h hr, hfp]

/-- What a restore that leaves out `r11` shows of `rs`, and `r11`, which no
instruction writes. -/
theorem regs_fp {rs : List Reg} {f g : Reg → BitVec 32} (h : ∀ r ∈ rs, r ≠ .r11 → f r = g r)
    (hfp : f .r11 = g .r11) : ∀ r ∈ rs, f r = g r := by
  intro r hr
  by_cases e : r = .r11
  · rw [e, hfp]
  · exact h r hr e

end VG.Arm
