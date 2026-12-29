module

public import VerifiedGarbage.Proof.Framework.CodeWalk

/-!
# `Code.fpSafe`, as the kernel walks it

`fpWalk` is the test of `Code.fpSafe`, whatever the target, written for the kernel as the checks of
`Proof/Framework/CodeWalk.lean` are: which instructions leave the frame pointer as it was is a test of the
instruction (`keeps`), of which the target proves `ISA.KeepsFp`.
-/

@[expose] public section

namespace VG.CodeWalk

variable {I C : Type}

/-- `Code.fpSafe` of a block, not at the start of a frame that saved the frame pointer (`false`) and at it (`true`). -/
noncomputable def fpBlock (C : Type) (keeps sets : I → Bool) (is : List I) (first : Bool) : Bool :=
  Bool.rec (ask (Code.allInstrs keeps (.block is : Code I C)))
    (List.rec false (fun i is _ => Bool.rec false (Code.allInstrs keeps (.block is : Code I C)) (sets i)) is) first

/-- The test of `Code.fpSafe` by `keeps`, `sets` and `saves`: of code that begins the body of a frame that saved
the frame pointer, given `true`. -/
noncomputable def fpWalk (keeps sets saves : I → Bool) (c : Code I C) : Bool → Bool :=
  Code.rec (motive := fun _ => Bool → Bool) (fun is first => fpBlock C keeps sets is first)
    (fun _ _ a b first => Bool.rec false (b false) (a first))
    (fun _ _ _ t e first => Bool.rec (Bool.rec false (e false) (t false)) false first)
    (fun _ _ b first => Bool.rec (b false) false first)
    (fun _ _ b first => Bool.rec (ask (b false)) false first)
    (fun i _ j b first => Bool.rec (Bool.rec
      (Bool.rec (Bool.rec false (Bool.rec false (b false) (keeps j)) (keeps i)) false (saves j))
      (Bool.rec false (b true) (saves j)) (saves i)) false first)
    (fun _ _ _ _ b nx first => Bool.rec (Bool.rec false (nx false) (b false)) false first) c

variable {keeps sets saves : I → Bool} {f : Bool}

theorem fpWalk_nil : fpWalk keeps sets saves (.block [] : Code I C) f = !f := by cases f <;> rfl

theorem fpWalk_cons {i : I} {is : List I} : fpWalk keeps sets saves (.block (i :: is) : Code I C) f =
    ((if f then sets i else keeps i) && is.all keeps) := by
  have h : ∀ js : List I, Code.allInstrs keeps (.block js : Code I C) = js.all keeps := fun js => Code.allInstrs_eq _ _
  cases f with
  | false => exact (ask_eq _).trans (h _)
  | true => exact (rec_and _ _).trans (congrArg _ (h _))

theorem fpWalk_seq {a b : Code I C} : fpWalk keeps sets saves (.seq a b) f =
    (fpWalk keeps sets saves a f && fpWalk keeps sets saves b false) := rec_and _ _

theorem fpWalk_ite {c : C} {a b : Code I C} : fpWalk keeps sets saves (.ite c a b) f =
    (!f && (fpWalk keeps sets saves a false && fpWalk keeps sets saves b false)) := by
  cases f with
  | false => exact rec_and _ _
  | true => rfl

theorem fpWalk_loop {c : C} {b : Code I C} :
    fpWalk keeps sets saves (.loop b c) f = (!f && fpWalk keeps sets saves b false) := by cases f <;> rfl

theorem fpWalk_call {n : String} {b : Code I C} :
    fpWalk keeps sets saves (.call n b) f = (!f && fpWalk keeps sets saves b false) := by
  cases f with
  | false => exact ask_eq _
  | true => rfl

theorem fpWalk_frame {i j : I} {b : Code I C} : fpWalk keeps sets saves (.frame i b j) f =
    (!f && (saves i == saves j && ((saves i || (keeps i && keeps j)) && fpWalk keeps sets saves b (saves i)))) := by
  cases f with
  | true => rfl
  | false =>
    show (Bool.rec _ _ (saves i) : Bool) = _
    cases saves i <;> cases saves j <;> cases keeps i <;> cases keeps j <;> rfl

theorem fpWalk_icall {i : I} {n : String} {b x : Code I C} : fpWalk keeps sets saves (.icall i n b x) f =
    (!f && (fpWalk keeps sets saves b false && fpWalk keeps sets saves x false)) := by
  cases f with
  | false => exact rec_and _ _
  | true => rfl

/-- A frame that neither saves the frame pointer nor writes it. -/
theorem fpWalk_frame_of {i j : I} {b : Code I C} (h : fpWalk keeps sets saves b false = true)
    (hi : (keeps i && !saves i && (keeps j && !saves j)) = true) : fpWalk keeps sets saves (.frame i b j) false = true := by
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hi
  rw [fpWalk_frame, hi.1.2, hi.2.2, hi.1.1, hi.2.1, h]; rfl

/-- A frame that saves the frame pointer, whose code sets it first. -/
theorem fpWalk_record {i j : I} {b : Code I C} (hi : saves i = true) (hj : saves j = true)
    (h : fpWalk keeps sets saves b true = true) : fpWalk keeps sets saves (.frame i b j) false = true := by
  rw [fpWalk_frame, hi, hj, h]; rfl

/-- The test gives `Code.fpSafe`. -/
theorem fpSafe_of_fpWalk {K : I → Prop} (hk : ∀ i, keeps i = true → K i) {c : Code I C}
    (h : fpWalk keeps sets saves c f = true) : c.fpSafe K sets saves f := by
  induction c generalizing f with
  | block is =>
    cases is with
    | nil => rw [fpWalk_nil] at h; simpa [Code.fpSafe] using h
    | cons i is =>
      rw [fpWalk_cons, Bool.and_eq_true, List.all_eq_true] at h
      refine ⟨?_, fun j hj => hk j (h.2 j hj)⟩
      cases f with
      | false => exact hk i h.1
      | true => exact h.1
  | seq a b iha ihb =>
    rw [fpWalk_seq, Bool.and_eq_true] at h
    exact ⟨iha h.1, ihb h.2⟩
  | ite _ a b iha ihb =>
    simp only [fpWalk_ite, Bool.and_eq_true, Bool.not_eq_true'] at h
    exact ⟨h.1, iha h.2.1, ihb h.2.2⟩
  | loop b _ ih =>
    simp only [fpWalk_loop, Bool.and_eq_true, Bool.not_eq_true'] at h
    exact ⟨h.1, ih h.2⟩
  | call _ b ih =>
    simp only [fpWalk_call, Bool.and_eq_true, Bool.not_eq_true'] at h
    exact ⟨h.1, ih h.2⟩
  | frame i b j ih =>
    simp only [fpWalk_frame, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, Bool.or_eq_true] at h
    refine ⟨h.1, h.2.1, fun hs => ?_, ih h.2.2.2⟩
    rcases h.2.2.1 with h' | h'
    · rw [hs] at h'; cases h'
    · exact ⟨hk i h'.1, hk j h'.2⟩
  | icall _ _ a b iha ihb =>
    simp only [fpWalk_icall, Bool.and_eq_true, Bool.not_eq_true'] at h
    exact ⟨h.1, iha h.2.1, ihb h.2.2⟩

/-- Code of which every instruction keeps the frame pointer and none saves it passes the test. -/
theorem fpWalk_of_instrs {c : Code I C} (h : ∀ i ∈ instrs c, keeps i = true ∧ saves i = false) :
    fpWalk keeps sets saves c false = true := by
  induction c with
  | block is =>
    cases is with
    | nil => rfl
    | cons i is =>
      rw [fpWalk_cons, Bool.and_eq_true, List.all_eq_true]
      exact ⟨(h i List.mem_cons_self).1, fun j hj => (h j (List.mem_cons_of_mem _ hj)).1⟩
  | seq a b iha ihb =>
    rw [fpWalk_seq, iha fun i hi => h i (List.mem_append_left _ hi), ihb fun i hi => h i (List.mem_append_right _ hi)]
    rfl
  | ite _ a b iha ihb =>
    rw [fpWalk_ite, iha fun i hi => h i (List.mem_append_left _ hi), ihb fun i hi => h i (List.mem_append_right _ hi)]
    rfl
  | loop b _ ih => rw [fpWalk_loop, ih h]; rfl
  | call _ b ih => rw [fpWalk_call, ih h]; rfl
  | frame i b j ih =>
    simp only [instrs, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at h
    rw [fpWalk_frame, (h i (by simp)).2, (h j (by simp)).2, (h i (by simp)).1, (h j (by simp)).1,
      ih fun x hx => h x (by simp [hx])]
    rfl
  | icall i _ b n ihb ihn =>
    simp only [instrs, List.mem_cons, List.mem_append] at h
    rw [fpWalk_icall, ihb fun x hx => h x (by simp [hx]), ihn fun x hx => h x (by simp [hx])]
    rfl

/-! ## Together with a test of every instruction

A cleanup also needs that every instruction of its code passes a test `q` and that its indirect calls are
of functions of `N` (`sideAll`). `fpSide` tests the three in one walk, with `both i` for `keeps i && q i`. -/

/-- `fpWalk keeps sets saves c`, and `sideAll q N c`. -/
noncomputable def fpSide (both q sets saves : I → Bool) (N : List String) (c : Code I C) : Bool → Bool :=
  Code.rec (motive := fun _ => Bool → Bool)
    (fun is first => Bool.rec (ask (Code.allInstrs both (.block is : Code I C)))
      (List.rec false (fun i is _ =>
        Bool.rec false (Bool.rec false (Code.allInstrs both (.block is : Code I C)) (q i)) (sets i)) is) first)
    (fun _ _ a b first => Bool.rec false (b false) (a first))
    (fun _ _ _ t e first => Bool.rec (Bool.rec false (e false) (t false)) false first)
    (fun _ _ b first => Bool.rec (b false) false first)
    (fun _ _ b first => Bool.rec (ask (b false)) false first)
    (fun i _ j b first => Bool.rec (Bool.rec
      (Bool.rec (Bool.rec false (Bool.rec false (b false) (both j)) (both i)) false (saves j))
      (Bool.rec false (Bool.rec false (Bool.rec false (b true) (q j)) (q i)) (saves j)) (saves i)) false first)
    (fun i n _ _ b nx first => Bool.rec (Bool.rec false (Bool.rec false (Bool.rec false (nx false) (b false)) (q i))
      (decide (n ∈ N))) false first) c

theorem fpSide_eq {both q : I → Bool} {N : List String} (hb : ∀ i, both i = (keeps i && q i)) (c : Code I C) :
    fpSide both q sets saves N c f = (fpWalk keeps sets saves c f && sideAll q N c) := by
  have hall : ∀ is : List I, Code.allInstrs both (.block is : Code I C) =
      (Code.allInstrs keeps (.block is : Code I C) && Code.allInstrs q (.block is : Code I C)) := fun is => by
    simp only [Code.allInstrs_eq, instrs]
    induction is with
    | nil => rfl
    | cons i is ih => rw [List.all_cons, List.all_cons, List.all_cons, ih, hb]; ac_rfl
  rw [sideAll_eq]
  induction c generalizing f with
  | block is =>
    rw [inames, List.all_nil, Bool.and_true]
    cases f with
    | false => exact (ask_eq _).trans ((hall is).trans (congrArg (· && _) (ask_eq _).symm))
    | true =>
      cases is with
      | nil => rfl
      | cons i is =>
        refine ((rec_and _ _).trans (congrArg _ (rec_and _ _))).trans ?_
        rw [hall, show fpWalk keeps sets saves (.block (i :: is) : Code I C) true =
          (sets i && Code.allInstrs keeps (.block is : Code I C)) from rec_and _ _,
          show Code.allInstrs q (.block (i :: is) : Code I C) = (q i && Code.allInstrs q (.block is : Code I C)) by
            simp only [Code.allInstrs_eq, instrs, List.all_cons]]
        ac_rfl
  | seq a b iha ihb =>
    refine (rec_and _ _).trans ?_
    rw [fpWalk_seq, Code.allInstrs, inames, List.all_append]
    exact (congr (congrArg _ iha) ihb).trans (by ac_rfl)
  | ite _ a b iha ihb =>
    cases f with
    | true => rfl
    | false =>
      refine (rec_and _ _).trans ?_
      rw [fpWalk_ite, Code.allInstrs, inames, List.all_append, Bool.not_false, Bool.true_and]
      exact (congr (congrArg _ iha) ihb).trans (by ac_rfl)
  | loop b _ ih =>
    cases f with
    | true => rfl
    | false => exact ih
  | call _ b ih =>
    cases f with
    | true => rfl
    | false => rw [fpWalk_call]; exact (ask_eq _).trans ih
  | frame i b j ih =>
    cases f with
    | true => rfl
    | false =>
      rw [fpWalk_frame, Code.allInstrs, inames]
      show (Bool.rec _ _ (saves i) : Bool) = _
      cases saves i <;> cases saves j
      · refine ((rec_and _ _).trans (congrArg _ (rec_and _ _))).trans ?_
        rw [hb, hb]
        refine (congrArg _ (congrArg _ ih)).trans ?_
        simp only [Bool.not_false, Bool.true_and, Bool.false_or, beq_self_eq_true]
        ac_rfl
      · simp
      · simp
      · refine ((rec_and _ _).trans (congrArg _ (rec_and _ _))).trans ((congrArg _ (congrArg _ ih)).trans ?_)
        simp only [Bool.not_false, Bool.true_and, Bool.true_or, beq_self_eq_true]
        ac_rfl
  | icall i n b nx ihb ihn =>
    cases f with
    | true => rfl
    | false =>
      refine ((rec_and _ _).trans (congrArg _ ((rec_and _ _).trans (congrArg _ (rec_and _ _))))).trans ?_
      rw [fpWalk_icall, Code.allInstrs, inames, List.cons_append, List.all_cons, List.all_append, Bool.not_false,
        Bool.true_and]
      exact (congrArg _ (congrArg _ (congr (congrArg _ ihb) ihn))).trans (by ac_rfl)

end VG.CodeWalk
