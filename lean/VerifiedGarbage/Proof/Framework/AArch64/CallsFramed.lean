module

public import VerifiedGarbage.TCB.AArch64.Isa
public import VerifiedGarbage.TCB.Registration
public import VerifiedGarbage.Impl.Frame.AArch64
public import VerifiedGarbage.Impl.Frame.AArch64.Go
public import VerifiedGarbage.Impl.Scrub.AArch64.Writes
public import VerifiedGarbage.Impl.Scrub.AArch64.WritesL
public import VerifiedGarbage.Impl.Sha3.AArch64.EntryS
public import VerifiedGarbage.Impl.Sha3.AArch64.ViaD8
public import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.AArch64.GoFn
public import VerifiedGarbage.Proof.Framework.Registration
public meta import VerifiedGarbage.TCB.AArch64.Isa
public meta import VerifiedGarbage.TCB.Registration
public meta import VerifiedGarbage.Impl.Frame.AArch64
public meta import VerifiedGarbage.Impl.Frame.AArch64.Go
public meta import VerifiedGarbage.Impl.Scrub.AArch64.Writes
public meta import VerifiedGarbage.Impl.Scrub.AArch64.WritesL
public meta import VerifiedGarbage.Impl.Sha3.AArch64.EntryS
public meta import VerifiedGarbage.Impl.Sha3.AArch64.ViaD8
public meta import VerifiedGarbage.Proof.Framework.Lit
public meta import Lean.Elab.Tactic.Basic
public meta import Lean.Elab.Tactic.ElabTerm
public meta import Lean
public meta import Lean.Meta.Tactic.Delta

/-!
# Calls are made only in frames that hold a frame record (AArch64)
-/

@[expose] public section

namespace VG

/-- Whether `c`, and the functions it calls, call others only inside an open
frame whose push saved a frame record (`saves`): `inFrame` is whether `c` runs
inside one. A function called is not inside its caller's frame. -/
def Code.callsFramed {I C : Type} (saves : I → Bool) : Bool → Code I C → Bool
  | _, .block _ => true
  | f, .seq a b => a.callsFramed saves f && b.callsFramed saves f
  | f, .ite _ t e => t.callsFramed saves f && e.callsFramed saves f
  | f, .loop b _ => b.callsFramed saves f
  | f, .call _ b => f && b.callsFramed saves false
  | f, .frame i b _ => b.callsFramed saves (f || saves i)
  | f, .icall _ _ b n => f && b.callsFramed saves false && n.callsFramed saves f

namespace AArch64

open VG.Impl.Frame.AArch64

/-- `Code.callsFramed` of a function: what the variants of a function say of
their code, and what generic code that calls them needs. -/
class CallsFramed (c : Prog isa) : Prop where
  ok : c.callsFramed isa.savesFp false = true

namespace CallsFramed

variable {f : Bool} {fr : Impl.Frame.AArch64.Frames} {lf : Bool} {a b c : Prog isa} {i : Instr} {n : String} {F : Nat → Prog isa → Prog isa} {skip : List String} {j : Nat}

abbrev B (f : Bool) (c : Prog isa) : Bool := c.callsFramed isa.savesFp f

abbrev P (f : Bool) (c : Prog isa) : Prop := c.callsFramed isa.savesFp f = true

theorem mono : ∀ {c : Prog isa} {f : Bool}, P false c → P f c
  | _, false, h => h
  | .block _, true, _ => rfl
  | .seq a b, true, h | .ite _ a b, true, h => by
    rw [P, Code.callsFramed, Bool.and_eq_true] at h ⊢; exact ⟨mono h.1, mono h.2⟩
  | .loop b _, true, h => mono (c := b) h
  | .call _ _, true, h | .icall _ _ _ _, true, h => by
    rw [P, Code.callsFramed] at h; cases h
  | .frame i b _, true, h => by
    rw [P, Code.callsFramed] at h ⊢
    cases e : isa.savesFp i <;> rw [e] at h
    · exact mono (f := true) h
    · exact h

theorem block {is : List Instr} : P f (.block is) := rfl

theorem seq (h₁ : P f a) (h₂ : P f b) : P f (.seq a b) := Bool.and_eq_true_iff.mpr ⟨h₁, h₂⟩

theorem ite {x : Cond} (h₁ : P f a) (h₂ : P f b) : P f (.ite x a b) := Bool.and_eq_true_iff.mpr ⟨h₁, h₂⟩

theorem loop {x : Cond} (h : P f a) : P f (.loop a x) := h

theorem call (h : P false b) : P true (.call n b) := h

theorem icall (h₁ : P false a) (h₂ : P true b) : P true (.icall i n a b) := Bool.and_eq_true_iff.mpr ⟨h₁, h₂⟩

theorem frame {k : Instr} (h : P (f || isa.savesFp i) b) : P f (.frame i b k) := h

theorem ifs {p : Prop} [Decidable p] (h₁ : P f a) (h₂ : P f b) : P f (if p then a else b) := by
  split <;> with_reducible assumption

/-- The branch of an `if` whose condition evaluates: the kernel then evaluates the condition
alone, rather than comparing the `if` with the branch. -/
theorem ifs_pos {p : Prop} [Decidable p] (hp : decide p = true) (h : P f a) : P f (if p then a else b) := by
  rw [ite_eq_left (of_decide_eq_true hp)]; exact h

theorem ifs_neg {p : Prop} [Decidable p] (hp : decide p = false) (h : P f b) : P f (if p then a else b) := by
  rw [ite_eq_right (of_decide_eq_false hp)]; exact h

/-- `plain` code that calls a function does not do so in a frame. -/
theorem not_plain : ∀ {c : Prog isa} {fr : Impl.Frame.AArch64.Frames} {lf : Bool}, P false c → calls c = true → plain c fr lf = false
  | .block _, _, _, _, h => by cases h
  | .seq a b, _, _, h, hc | .ite _ a b, _, _, h, hc => by
    rw [P, Code.callsFramed, Bool.and_eq_true] at h
    rw [calls, Bool.or_eq_true] at hc
    rw [plain]
    rcases hc with hc | hc
    · rw [not_plain h.1 hc]; simp only [Bool.and_false, Bool.false_and]
    · rw [not_plain h.2 hc, Bool.and_false]
  | .loop b _, _, _, h, hc => by
    rw [plain, not_plain (c := b) h hc, Bool.and_false]
  | .call _ _, _, _, h, _ | .icall _ _ _ _, _, _, h, _ => by rw [P, Code.callsFramed] at h; cases h
  | .frame .., _, _, _, _ => rfl

theorem recordNone : ∀ {c : Prog isa} {f : Bool} {j : Nat}, P f c → P f (recordNone j c)
  | .block _, _, _, _ => rfl
  | .seq a b, _, _, h | .ite _ a b, _, _, h => by
    rw [P, Code.callsFramed, Bool.and_eq_true] at h
    exact Bool.and_eq_true_iff.mpr ⟨recordNone h.1, recordNone h.2⟩
  | .loop b _, _, _, h => recordNone (c := b) h
  | .call _ b, _, _, h => by
    rw [P, Code.callsFramed, Bool.and_eq_true] at h
    refine Bool.and_eq_true_iff.mpr ⟨h.1, ?_⟩
    split
    · exact h.2
    · exact recordNone h.2
  | .frame _ b _, _, _, h => recordNone (c := b) h
  | .icall _ _ a b, _, _, h => by
    rw [P, Code.callsFramed, Bool.and_eq_true, Bool.and_eq_true] at h
    exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨h.1.1, recordNone h.1.2⟩, recordNone h.2⟩

theorem recordWith : ∀ {c : Prog isa} {f : Bool} {j : Nat}, P f c → P f (recordWith F skip fr lf j c)
  | .block _, _, _, _ => rfl
  | .seq a b, _, _, h | .ite _ a b, _, _, h => by
    rw [P, Code.callsFramed, Bool.and_eq_true] at h
    exact Bool.and_eq_true_iff.mpr ⟨recordWith h.1, recordWith h.2⟩
  | .loop b _, _, _, h => recordWith (c := b) h
  | .call n b, _, _, h => by
    rw [P, Code.callsFramed, Bool.and_eq_true] at h
    refine Bool.and_eq_true_iff.mpr ⟨h.1, ?_⟩
    split
    · exact h.2
    · split
      · rename_i e
        simp only [Bool.and_eq_true] at e
        rw [not_plain h.2 e.1.1.1] at e; cases e.1.1.2
      · exact recordWith h.2
  | .frame _ b _, _, _, h => recordWith (c := b) h
  | .icall _ _ a b, _, _, h => by
    rw [P, Code.callsFramed, Bool.and_eq_true, Bool.and_eq_true] at h
    refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨h.1.1, ?_⟩, recordWith h.2⟩
    split
    · rename_i e
      simp only [Bool.and_eq_true] at e
      rw [not_plain h.1.2 e.1.1.1] at e; cases e.1.1.2
    · exact recordWith h.1.2

/-- What `recordWith` makes of a function called, which is not given a record. -/
theorem called (h : P false b) : P false (if isLeaf b then b else if calls b && plain b fr lf && !skip.contains n && decide (j < 1022)
    then framedAs fr (F (j + 1) b) else Impl.Frame.AArch64.recordWith F skip fr lf j b) :=
  recordWith (c := .call n b) (f := true) h

/-- What `recordWith` makes of a function called that is given a record. -/
theorem recorded {G H : Prog isa} (hc : calls b = true) (hp : plain b fr lf = true) {p q : Bool} (h₁ : p = true) (h₂ : q = true)
    (h : P f G) : P f (if calls b && plain b fr lf && p && q then G else H) := by
  rw [hc, hp, h₁, h₂]; exact h

theorem notRecorded {G H : Prog isa} {k : Bool} (hp : plain b fr lf = false) {p q : Bool} (h : P f H) :
    P f (if k && plain b fr lf && p && q then G else H) := by
  rw [hp, Bool.and_false, Bool.false_and, Bool.false_and]; exact h

theorem recordFrom : ∀ {d : Nat} {c : Prog isa} {f : Bool} {j : Nat}, P f c → P f (recordFrom skip fr lf d j c)
  | 0, _, _, 0, h => h
  | 0, _, _, _ + 1, h => recordNone h
  | _ + 1, _, _, _, h => recordWith h

theorem recordWith_ifs {j : Nat} {p : Prop} [Decidable p] (h₁ : P f (Impl.Frame.AArch64.recordWith F skip fr lf j a))
    (h₂ : P f (Impl.Frame.AArch64.recordWith F skip fr lf j b)) :
    P f (Impl.Frame.AArch64.recordWith F skip fr lf j (if p then a else b)) := by split <;> with_reducible assumption

/-- Of code `c`, `X` makes code that calls functions only in frames that hold a frame record if `c` does. -/
class Of (X : Prog isa) (c : outParam (Prog isa)) : Prop where
  of : ∀ f, P f c → P f X

theorem viaSAt {L : List String} {g : Nat → String → String} : ∀ {c : Prog isa} {f : Bool} {d : Nat}, P f c →
    P f (Impl.Sha3.AArch64.viaSAt L d c g)
  | .block _, _, _, h | .icall .., _, _, h => h
  | .seq a b, _, _, h | .ite _ a b, _, _, h => by
    rw [P, Code.callsFramed, Bool.and_eq_true] at h
    exact Bool.and_eq_true_iff.mpr ⟨viaSAt h.1, viaSAt h.2⟩
  | .loop b _, _, _, h => viaSAt (c := b) h
  | .call n b, _, _, h => by
    rw [P, Code.callsFramed, Bool.and_eq_true] at h
    obtain ⟨h₁, h₂⟩ := h
    unfold Impl.Sha3.AArch64.viaSAt
    split
    · exact seq block (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨h₁, h₂⟩, rfl⟩)
    · exact Bool.and_eq_true_iff.mpr ⟨h₁, viaSAt h₂⟩
  | .frame _ b _, _, _, h => by
    unfold Impl.Sha3.AArch64.viaSAt
    split
    · exact viaSAt (c := b) h
    · exact h

theorem viaDAt {L : List (String × VReg)} : ∀ {c : Prog isa} {f : Bool}, P f c → P f (Impl.Sha3.AArch64.Code.viaDAt L c)
  | .block _, _, h | .icall .., _, h => h
  | .seq a b, _, h | .ite _ a b, _, h => by
    rw [P, Code.callsFramed, Bool.and_eq_true] at h
    exact Bool.and_eq_true_iff.mpr ⟨viaDAt h.1, viaDAt h.2⟩
  | .loop b _, _, h | .frame _ b _, _, h => viaDAt (c := b) h
  | .call n b, _, h => by
    rw [P, Code.callsFramed, Bool.and_eq_true] at h
    obtain ⟨h₁, h₂⟩ := h
    unfold Impl.Sha3.AArch64.Code.viaDAt
    split
    · exact seq block (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨h₁, viaDAt h₂⟩, rfl⟩)
    · exact Bool.and_eq_true_iff.mpr ⟨h₁, viaDAt h₂⟩

theorem goFrame {m : Nat} (h : P true c) : P f (goFrame m c) := by
  show (true && c.callsFramed isa.savesFp (f || false || true)) = true
  rw [Bool.or_true, Bool.true_and]; exact h

theorem of_framed (h : P f (framed c)) : P true c := by
  rw [P, framed, Code.callsFramed, Code.callsFramed, Bool.and_eq_true, show isa.savesFp (.pushPair .x29 .x30 16) = true from rfl,
    Bool.or_true] at h
  exact h.2

theorem of_seq (h : P f (.seq a b)) : P f a ∧ P f b := Bool.and_eq_true_iff.mp h

theorem of_call (h : P f (.call n b)) : f = true ∧ P false b := Bool.and_eq_true_iff.mp h

theorem of_icall (h : P f (.icall i n a b)) : (f = true ∧ P false a) ∧ P f b :=
  ⟨Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1, (Bool.and_eq_true_iff.mp h).2⟩

theorem mk_call (h₁ : f = true) (h₂ : P false b) : P f (.call n b) := Bool.and_eq_true_iff.mpr ⟨h₁, h₂⟩

theorem mk_icall (h₁ : f = true) (h₂ : P false a) (h₃ : P f b) : P f (.icall i n a b) :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨h₁, h₂⟩, h₃⟩

theorem goData {m : Nat} (h : P true c) : P f (goData m c) := goFrame (seq h block)

theorem goLeaf {m : Nat} {is : List Instr} : P f (goLeaf m is) := frame (seq block block)

private theorem goFnFramed (ih : ∀ {c : Prog isa} {k : Nat}, sizeOf c ≤ sizeOf b → P false c → P false (Impl.Frame.AArch64.toGo k c))
    (iht : ∀ {c : Prog isa} {k : Nat}, sizeOf c ≤ sizeOf b → P true c → P true (Impl.Frame.AArch64.toGo k c))
    (h : P false b) : P false (AArch64.goFn b) := by
  unfold AArch64.goFn
  split
  · exact goData (iht (by simp only [Code.frame.sizeOf_spec, Code.seq.sizeOf_spec]; omega) (of_framed (of_framed h)))
  · exact goFrame (iht (by simp only [Code.frame.sizeOf_spec, Code.seq.sizeOf_spec]; omega) (of_framed h))
  · exact goLeaf
  · split
    · exact ih (Nat.le_refl _) h
    · exact ih (Nat.le_refl _) h

theorem toGo : ∀ {c : Prog isa} {k : Nat} {f : Bool}, P f c → P f (toGo k c)
  | .block _, _, _, _ => rfl
  | .seq _ _, _, _, h | .ite _ _ _, _, _, h => seq (toGo (of_seq h).1) (toGo (of_seq h).2)
  | .loop b _, _, _, h => toGo (c := b) h
  | .frame i b j, k, f, h => by
    cases i
    case alloc n =>
      rw [P, Code.callsFramed, show isa.savesFp (.alloc _) = false from rfl, Bool.or_false] at h
      exact toGo (c := b) (k := k - n) h
    all_goals exact h
  | .call n b, k, f, h => by
    rw [toGo_call]
    exact mk_call (of_call h).1 (goFnFramed (fun hs => toGo) (fun hs => toGo) (of_call h).2)
  | .icall i n b nx, k, f, h => by
    rw [toGo_icall]
    exact mk_icall (of_icall h).1.1 (goFnFramed (fun hs => toGo) (fun hs => toGo) (of_icall h).1.2) (toGo (of_icall h).2)
termination_by c => sizeOf c
decreasing_by all_goals (simp only [Code.seq.sizeOf_spec, Code.ite.sizeOf_spec, Code.loop.sizeOf_spec, Code.frame.sizeOf_spec, Code.call.sizeOf_spec, Code.icall.sizeOf_spec]; omega)

instance {L : List String} {d : Nat} {g : Nat → String → String} : Of (Impl.Sha3.AArch64.viaSAt L d c g) c := ⟨fun _ => viaSAt⟩

instance {L : List (String × VReg)} : Of (Impl.Sha3.AArch64.Code.viaDAt L c) c := ⟨fun _ => viaDAt⟩

instance {k : Nat} : Of (Impl.Frame.AArch64.toGo k c) c := ⟨fun _ => toGo⟩

/-- What the variants of a function say of code that may be given a frame record. -/
class Plain (c : Prog isa) (fr : Impl.Frame.AArch64.Frames) (lf : Bool) : Prop where
  ok : plain c fr lf = true

/-- Whether `recordCalls d` makes of `c` code that calls functions only in frames that hold a frame
record: `Code.callsFramed`, where the functions it calls that call others and are `plain` get one,
up to `d` nested in one another. -/
def recFramed (lf : Bool) : Nat → Bool → Prog isa → Bool
  | 0, f, c => B f c
  | _ + 1, _, .block _ => true
  | d + 1, f, .seq a b => recFramed lf (d + 1) f a && recFramed lf (d + 1) f b
  | d + 1, f, .ite _ t e => recFramed lf (d + 1) f t && recFramed lf (d + 1) f e
  | d + 1, f, .loop b _ => recFramed lf (d + 1) f b
  | d + 1, f, .frame i b _ => recFramed lf (d + 1) (f || isa.savesFp i) b
  | d + 1, f, .call _ b => f && (if calls b && plain b .rust lf then recFramed lf d true b else recFramed lf (d + 1) false b)
  | d + 1, f, .icall _ _ b n => (f && (if calls b && plain b .rust lf then recFramed lf d true b else recFramed lf (d + 1) false b)) &&
      recFramed lf (d + 1) f n
termination_by structural _ _ c => c

theorem rec_zero : recFramed lf 0 f c = B f c := by cases c <;> rfl

theorem not_called (h : P false c) : (calls c && plain c .rust lf) = false := by
  cases hc : calls c
  · rfl
  · rw [not_plain h hc]; rfl

theorem rec_of_P : ∀ {c : Prog isa} {d : Nat} {f : Bool}, P f c → recFramed lf d f c = true
  | _, 0, _, h => rec_zero.trans h
  | .block _, _ + 1, _, _ => rfl
  | .seq a b, _ + 1, _, h | .ite _ a b, _ + 1, _, h =>
    Bool.and_eq_true_iff.mpr ⟨rec_of_P (Bool.and_eq_true_iff.mp h).1, rec_of_P (Bool.and_eq_true_iff.mp h).2⟩
  | .loop b _, _ + 1, _, h => rec_of_P (c := b) h
  | .frame _ b _, _ + 1, _, h => rec_of_P (c := b) h
  | .call _ b, _ + 1, _, h => by
    rw [recFramed, not_called (of_call h).2, (of_call h).1]
    exact rec_of_P (of_call h).2
  | .icall _ _ a b, _ + 1, _, h => by
    obtain rfl := (of_icall h).1.1
    rw [recFramed, not_called (of_icall h).1.2]
    exact Bool.and_eq_true_iff.mpr ⟨rec_of_P (of_icall h).1.2, rec_of_P (of_icall h).2⟩

theorem rec_true : ∀ {c : Prog isa} {d : Nat}, recFramed lf d false c = true → recFramed lf d true c = true
  | _, 0, h => rec_zero.trans (mono (rec_zero.symm.trans h))
  | .block _, _ + 1, _ => rfl
  | .seq a b, _ + 1, h | .ite _ a b, _ + 1, h =>
    Bool.and_eq_true_iff.mpr ⟨rec_true (Bool.and_eq_true_iff.mp h).1, rec_true (Bool.and_eq_true_iff.mp h).2⟩
  | .loop b _, _ + 1, h => rec_true (c := b) h
  | .frame i b _, d + 1, h => by
    rw [recFramed] at h ⊢
    cases e : isa.savesFp i <;> rw [e] at h
    · exact rec_true (c := b) h
    · exact h
  | .call _ _, _ + 1, h | .icall _ _ _ _, _ + 1, h => by rw [recFramed] at h; cases h

theorem rec_succ : ∀ {d : Nat} {c : Prog isa} {f : Bool}, recFramed lf d f c = true → recFramed lf (d + 1) f c = true
  | 0, _, _, h => rec_of_P (rec_zero.symm.trans h)
  | _ + 1, .block _, _, _ => rfl
  | _ + 1, .seq a b, _, h | _ + 1, .ite _ a b, _, h =>
    Bool.and_eq_true_iff.mpr ⟨rec_succ (Bool.and_eq_true_iff.mp h).1, rec_succ (Bool.and_eq_true_iff.mp h).2⟩
  | _ + 1, .loop b _, _, h => rec_succ (c := b) h
  | _ + 1, .frame _ b _, _, h => rec_succ (c := b) h
  | d + 1, .call _ b, _, h => by
    rw [recFramed, Bool.and_eq_true] at h ⊢
    refine ⟨h.1, ?_⟩
    have h := h.2
    split at h
    · rename_i e; rw [ite_eq_left e]; exact rec_succ h
    · rename_i e; rw [ite_eq_right e]; exact rec_succ h
  | d + 1, .icall _ _ b n, _, h => by
    rw [recFramed, Bool.and_eq_true, Bool.and_eq_true] at h ⊢
    refine ⟨⟨h.1.1, ?_⟩, rec_succ h.2⟩
    have h := h.1.2
    split at h
    · rename_i e; rw [ite_eq_left e]; exact rec_succ h
    · rename_i e; rw [ite_eq_right e]; exact rec_succ h

theorem rec_le {d e : Nat} (hd : d ≤ e) (h : recFramed lf d f c = true) : recFramed lf e f c = true := by
  induction hd with
  | refl => exact h
  | step _ ih => exact rec_succ ih

/-- What `recordWith` makes of a function called by its address. -/
theorem rec_icalled {d j : Nat} (h : (if calls b && plain b .rust lf then recFramed lf d true b else recFramed lf (d + 1) false b) = true)
    (hj : j < 1022)
    (h₁ : recFramed lf d true b = true → P true (Impl.Frame.AArch64.recordFrom [] .rust lf d (j + 1) b))
    (h₂ : recFramed lf (d + 1) false b = true → P false (Impl.Frame.AArch64.recordFrom [] .rust lf (d + 1) j b)) :
    P false (if calls b && plain b .rust lf && !([] : List String).contains n && decide (j < 1022)
      then framedAs .rust (Impl.Frame.AArch64.recordFrom [] .rust lf d (j + 1) b)
      else Impl.Frame.AArch64.recordWith (Impl.Frame.AArch64.recordFrom [] .rust lf d) [] .rust lf j b) := by
  cases e : (calls b && plain b .rust lf) <;> rw [e] at h
  · exact h₂ h
  · rw [decide_eq_true hj]
    exact frame (seq block (h₁ h))

/-- What `recordWith` makes of a function called. -/
theorem rec_called {d j : Nat} (h : (if calls b && plain b .rust lf then recFramed lf d true b else recFramed lf (d + 1) false b) = true)
    (hj : j < 1022)
    (h₁ : recFramed lf d true b = true → P true (Impl.Frame.AArch64.recordFrom [] .rust lf d (j + 1) b))
    (h₂ : recFramed lf (d + 1) false b = true → P false (Impl.Frame.AArch64.recordFrom [] .rust lf (d + 1) j b)) :
    P false (if isLeaf b then b else if calls b && plain b .rust lf && !([] : List String).contains n && decide (j < 1022)
      then framedAs .rust (Impl.Frame.AArch64.recordFrom [] .rust lf d (j + 1) b)
      else Impl.Frame.AArch64.recordWith (Impl.Frame.AArch64.recordFrom [] .rust lf d) [] .rust lf j b) := by
  split
  · rename_i hl
    unfold isLeaf at hl
    split at hl
    · rfl
    · cases hl
  · exact rec_icalled h hj h₁ h₂

/-- `recFramed` is what `recordCalls` needs. -/
theorem rec_ok : ∀ {d : Nat} {c : Prog isa} {f : Bool} {j : Nat}, j + d < 1022 → recFramed lf d f c = true →
    P f (Impl.Frame.AArch64.recordFrom [] .rust lf d j c)
  | 0, _, _, _, _, h => recordFrom (rec_zero.symm.trans h)
  | _ + 1, .block _, _, _, _, _ => rfl
  | _ + 1, .seq a b, _, _, hj, h | _ + 1, .ite _ a b, _, _, hj, h =>
    Bool.and_eq_true_iff.mpr ⟨rec_ok hj (Bool.and_eq_true_iff.mp h).1, rec_ok hj (Bool.and_eq_true_iff.mp h).2⟩
  | _ + 1, .loop b _, _, _, hj, h => rec_ok (c := b) hj h
  | _ + 1, .frame _ b _, _, _, hj, h => rec_ok (c := b) hj h
  | d + 1, .call _ b, _, _, hj, h => by
    rw [recFramed, Bool.and_eq_true] at h
    exact mk_call h.1 (rec_called h.2 (by omega) (rec_ok (by omega)) (rec_ok hj))
  | d + 1, .icall _ _ b n, _, _, hj, h => by
    rw [recFramed, Bool.and_eq_true, Bool.and_eq_true] at h
    exact mk_icall h.1.1 (rec_icalled h.1.2 (by omega) (rec_ok (by omega)) (rec_ok hj)) (rec_ok hj h.2)

/-- What the variants of a function say of their code where some call functions without a frame of
their own, and get one, that holds a frame record, from every function that calls them
(`recordCalls`), with up to `d` more nested in it. -/
class Recordable (c : Prog isa) (lf : Bool) (d : outParam Nat) : Prop where
  ok : (if calls c && plain c .rust lf then recFramed lf d true c else recFramed lf (d + 1) false c) = true

theorem recordable_of_P {d : Nat} (h : P false c) : Recordable c lf d := ⟨by rw [not_called h]; exact rec_of_P h⟩

instance [h : CallsFramed c] : Recordable c lf 0 := recordable_of_P h.ok

theorem recordable_of_plain {d : Nat} (h : recFramed lf d true c = true) (hc : calls c = true)
    (hp : plain c .rust lf = true) : Recordable c lf d :=
  ⟨by rw [hc, hp]; exact h⟩

theorem Recordable.le {d e : Nat} (h : Recordable c lf e) (hd : decide (e ≤ d) = true) : Recordable c lf d := by
  have hd := of_decide_eq_true hd
  constructor
  have h := h.ok
  split at h
  · rename_i k; rw [ite_eq_left k]; exact rec_le hd h
  · rename_i k; rw [ite_eq_right k]; exact rec_le (Nat.succ_le_succ hd) h

theorem rec_seq {d : Nat} (h₁ : recFramed lf (d + 1) f a = true) (h₂ : recFramed lf (d + 1) f b = true) :
    recFramed lf (d + 1) f (.seq a b) = true := Bool.and_eq_true_iff.mpr ⟨h₁, h₂⟩

theorem rec_ite {d : Nat} {x : Cond} (h₁ : recFramed lf (d + 1) f a = true) (h₂ : recFramed lf (d + 1) f b = true) :
    recFramed lf (d + 1) f (.ite x a b) = true := Bool.and_eq_true_iff.mpr ⟨h₁, h₂⟩

theorem rec_ifs {d : Nat} {p : Prop} [Decidable p] (h₁ : recFramed lf d f a = true) (h₂ : recFramed lf d f b = true) :
    recFramed lf d f (if p then a else b) = true := by split <;> with_reducible assumption

theorem rec_loop {d : Nat} {x : Cond} (h : recFramed lf (d + 1) f a = true) : recFramed lf (d + 1) f (.loop a x) = true := h

theorem rec_frame {d : Nat} {k : Instr} (h : recFramed lf (d + 1) (f || isa.savesFp i) b = true) :
    recFramed lf (d + 1) f (.frame i b k) = true := h

theorem Recordable.rec_call {d : Nat} (h : Recordable b lf d) : recFramed lf (d + 1) true (.call n b) = true := h.ok

theorem Recordable.rec_icall {d : Nat} (h : Recordable b lf d) (h₂ : recFramed lf (d + 1) true c = true) :
    recFramed lf (d + 1) true (.icall i n b c) = true := Bool.and_eq_true_iff.mpr ⟨h.ok, h₂⟩

/-- What `recordWith` makes of such a function where it is called. -/
theorem Recordable.called {d e : Nat} (h : Recordable b lf e) (hd : decide (e ≤ d) = true)
    (hj : decide (j + (d + 1) < 1022) = true) :
    P false (if isLeaf b then b else if calls b && plain b .rust lf && !([] : List String).contains n && decide (j < 1022)
      then framedAs .rust (Impl.Frame.AArch64.recordFrom [] .rust lf d (j + 1) b)
      else Impl.Frame.AArch64.recordWith (Impl.Frame.AArch64.recordFrom [] .rust lf d) [] .rust lf j b) := by
  have hj := of_decide_eq_true hj
  exact rec_called (h.le hd).ok (by omega) (rec_ok (by omega)) (rec_ok hj)

/-- What the variants of code say of it that is a part of functions that save a frame record: with
the records `recordCalls d` adds, it calls functions only in frames that hold one. -/
class Within (c : Prog isa) (lf : Bool) (d : outParam Nat) : Prop where
  ok : recFramed lf d true c = true

instance {d : Nat} [h : Recordable c lf d] : Within c lf (d + 1) where
  ok := by
    have h := h.ok
    split at h
    · exact rec_succ h
    · exact rec_true h

/-- What `recordWith` makes of such code. -/
theorem Within.recorded {d e : Nat} (h : Within c lf e) (hd : decide (e ≤ d + 1) = true)
    (hj : decide (j + (d + 1) < 1022) = true) :
    P true (Impl.Frame.AArch64.recordWith (Impl.Frame.AArch64.recordFrom [] .rust lf d) [] .rust lf j c) :=
  rec_ok (d := d + 1) (of_decide_eq_true hj) (rec_le (of_decide_eq_true hd) h.ok)

theorem plain_ifs {p : Prop} [Decidable p] (h₁ : plain a fr lf = true) (h₂ : plain b fr lf = true) :
    plain (if p then a else b) fr lf = true := by split <;> with_reducible assumption

/-- What the variants of a function say of a call of it, in code that may be given a frame record. -/
class PlainCall (n : String) (c : Prog isa) (fr : Impl.Frame.AArch64.Frames) (lf : Bool) : Prop where
  ok : plain (.call n c) fr lf = true

/-- Code that a variant may have (`Callee.blocks`) calls functions only in frames that hold a frame record. -/
class SomeFramed (o : Option (String × Prog isa)) : Prop where
  ok : ∀ n c, o = some (n, c) → P false c

/-- Code that a variant may have (`Callee.blocks`) is `plain` where it is called. -/
class SomePlain (o : Option (String × Prog isa)) (fr : Impl.Frame.AArch64.Frames) (lf : Bool) : Prop where
  ok : ∀ n c, o = some (n, c) → ∀ m, plain (.call m c) fr lf = true

theorem someFramed_none : SomeFramed none := ⟨nofun⟩

theorem someFramed_some (h : P false c) : SomeFramed (some (n, c)) :=
  ⟨fun _ _ e => by cases e; exact h⟩

theorem somePlain_none : SomePlain none fr lf := ⟨nofun⟩

theorem somePlain_some (h : ∀ m, plain (.call m c) fr lf = true) : SomePlain (some (n, c)) fr lf :=
  ⟨fun _ _ e m => by cases e; exact h m⟩

theorem calls_left (h : calls a = true) : (calls a || calls b) = true := by rw [h, Bool.true_or]

theorem calls_right (h : calls b = true) : (calls a || calls b) = true := by rw [h, Bool.or_true]

theorem calls_cases {p : Prop} [Decidable p] (h₁ : calls a = true) (h₂ : calls b = true) :
    calls (if p then a else b) = true := by split <;> with_reducible assumption

theorem plain_seq (h₁ : plain a fr lf = true) (h₂ : plain b fr lf = true) : plain (.seq a b) fr lf = true :=
  Bool.and_eq_true_iff.mpr ⟨h₁, h₂⟩

theorem plain_ite {x : Cond} (h : plainC x = true) (h₁ : plain a fr lf = true) (h₂ : plain b fr lf = true) :
    plain (.ite x a b) fr lf = true :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨h, h₁⟩, h₂⟩

theorem plain_loop {x : Cond} (h : plainC x = true) (h₁ : plain a fr lf = true) : plain (.loop a x) fr lf = true :=
  Bool.and_eq_true_iff.mpr ⟨h, h₁⟩

theorem plain_call (h : plain b fr lf = true) : plain (.call n b) fr lf = true := by
  unfold plain
  split <;> rename_i e <;> cases e
  · cases h
  · cases h
  · exact h

theorem plain_icall {i : Instr} (hi : plainT i = true) (h₁ : plain b fr lf = true) (h₂ : plain c fr lf = true) :
    plain (.icall i n b c) fr lf = true := by
  rw [plain.eq_def]
  split <;> simp_all [plain]

theorem plain_icallCall {i : Instr} (hi : plainT i = true) (h₁ : plain (.call n b) fr = true) (h₂ : plain c fr = true) :
    plain (.icall i n b c) fr = true := by
  unfold plain at h₁ ⊢
  split at h₁ <;> rename_i e <;> cases e
  · simp only [hi, h₁, h₂, Bool.and_self]
  · simp only [Bool.and_false, Bool.false_and, Bool.false_eq_true] at h₁
  · split <;> rename_i e <;> cases e
    · rename_i h _; exact absurd rfl (h _)
    · simp only [hi, h₁, h₂, Bool.and_self]

theorem plain_icallFramed {i : Instr} (hi : plainT i = true) (h₁ : plain b .rust lf = true) (h₂ : plain c .rust lf = true) :
    plain (.icall i n (framed b) c) .rust lf = true := by
  rw [framed, plain, hi, h₁, h₂]; rfl

theorem plain_callFramed (h : plain b .rust lf = true) : plain (.call n (framed b)) .rust lf = true := by
  rw [framed, plain, h]; rfl


theorem rec_recorded {d : Nat} (hj : decide (j + (d + 1) < 1022) = true) (h : recFramed lf (d + 1) f c = true) :
    P f (Impl.Frame.AArch64.recordWith (Impl.Frame.AArch64.recordFrom [] .rust lf d) [] .rust lf j c) :=
  rec_ok (d := d + 1) (of_decide_eq_true hj) h

theorem Recordable.icalled {d e : Nat} (h : Recordable b lf e) (hd : decide (e ≤ d) = true)
    (hj : decide (j + (d + 1) < 1022) = true) :
    P false (if calls b && plain b .rust lf && !([] : List String).contains n && decide (j < 1022)
      then framedAs .rust (Impl.Frame.AArch64.recordFrom [] .rust lf d (j + 1) b)
      else Impl.Frame.AArch64.recordWith (Impl.Frame.AArch64.recordFrom [] .rust lf d) [] .rust lf j b) := by
  have hj := of_decide_eq_true hj
  exact rec_icalled (h.le hd).ok (by omega) (rec_ok (by omega)) (rec_ok hj)

theorem notCalled {G H : Prog isa} {x p q : Bool} (hc : calls b = false) (h : P f H) :
    P f (if calls b && x && p && q then G else H) := by
  rw [hc, Bool.false_and, Bool.false_and, Bool.false_and]; exact h

/-- Code that calls no function calls none outside a frame. -/
theorem P_of_noCalls : ∀ {c : Prog isa} {f : Bool}, calls c = false → P f c
  | .block _, _, _ => rfl
  | .seq a b, f, h => by
    rw [calls, Bool.or_eq_false_iff] at h
    exact Bool.and_eq_true_iff.mpr ⟨P_of_noCalls (c := a) (f := f) h.1, P_of_noCalls (c := b) (f := f) h.2⟩
  | .ite _ a b, f, h => by
    rw [calls, Bool.or_eq_false_iff] at h
    exact Bool.and_eq_true_iff.mpr ⟨P_of_noCalls (c := a) (f := f) h.1, P_of_noCalls (c := b) (f := f) h.2⟩
  | .loop b _, f, h => P_of_noCalls (c := b) (f := f) h
  | .frame i b _, f, h => P_of_noCalls (c := b) (f := f || isa.savesFp i) h
  | .call .., _, h | .icall .., _, h => nomatch h

/-- What `recordWith` makes of a function called that is `plain`, whether it calls others (and is
given a record) or not. -/
theorem recordedOrWith {F : Nat → Prog isa → Prog isa} {skip : List String} {G : Prog isa} {p q : Bool}
    (hp : plain b fr lf = true) (h₁ : p = true) (h₂ : q = true) (hG : P f G) :
    P f (if calls b && plain b fr lf && p && q then G else Impl.Frame.AArch64.recordWith F skip fr lf j b) := by
  cases hc : calls b
  · rw [hp, h₁, h₂, Bool.false_and, Bool.false_and, Bool.false_and]
    exact CallsFramed.recordWith (P_of_noCalls hc)
  · rw [hp, h₁, h₂]; exact hG

theorem Within.recF {d e : Nat} (h : Within c lf e) (hd : decide (e ≤ d) = true) : recFramed lf d true c = true :=
  rec_le (of_decide_eq_true hd) h.ok

theorem plain_nil {g : Impl.Frame.AArch64.Frames} {l : Bool} : plain (Code.block [] : Prog isa) g l = true := rfl

theorem plain_frame {i : isa.Instr} {b : Prog isa} {k : isa.Instr} {g : Impl.Frame.AArch64.Frames} {l : Bool} : plain (Code.frame i b k) g l = false := rfl

theorem plain_call_icall {m : String} {fr : Impl.Frame.AArch64.Frames} {b : Prog isa} :
    plain (.call m b) fr false = plain (.icall (.blr .x16) m b (.block [])) fr false := by
  by_cases h1 : ∃ b1, b = .frame (.pushPair .x29 .x30 16) (.seq (.block [.addSp .x29 0]) b1) (.popPair .x29 .x30 16)
  · obtain ⟨b1, rfl⟩ := h1
    rw [plain.eq_5, plain.eq_8]
    simp [plainT, Reg.isFp]
    exact fun _ _ => rfl
  · have h1' := fun b1 h => h1 ⟨b1, h⟩
    by_cases h2 : ∃ n is k, b = .frame (.alloc n) (.block is) (.free k)
    · obtain ⟨n, is, k, rfl⟩ := h2
      rw [plain.eq_6, plain.eq_9 _ _ _ _ _ _ (fun _ h => by cases h), plain.eq_def (Code.frame ..)]
      simp
    · rw [plain.eq_7 _ _ _ _ h1' (fun n is k h => h2 ⟨n, is, k, h⟩), plain.eq_9 _ _ _ _ _ _ h1']
      simp [plainT, Reg.isFp]
      exact fun _ => rfl


abbrev pushS (b1 : Prog isa) : Prog isa :=
  .frame (.pushPair .x29 .x30 16) (.seq (.block [.addSp .x29 0]) b1) (.popPair .x29 .x30 16)

open Impl.Sha3.AArch64 in
theorem viaDAt_block {L : List (String × VReg)} {b : Prog isa} {is} :
    Code.viaDAt L b = .block is ↔ b = .block is := by
  cases b <;> simp [Code.viaDAt]
  split <;> simp [callDV]

open Impl.Sha3.AArch64 in
theorem viaDAt_push {L : List (String × VReg)} {b b1' : Prog isa} :
    Code.viaDAt L b = pushS b1' ↔ ∃ b1, b = pushS b1 ∧ b1' = Code.viaDAt L b1 := by
  cases b with
  | frame i c j =>
    cases c with
    | seq x y =>
      simp only [Code.viaDAt, pushS, Code.frame.injEq, Code.seq.injEq, viaDAt_block (L := L) (b := x)]
      constructor
      · rintro ⟨h1, ⟨h2, h3⟩, h4⟩; exact ⟨y, ⟨h1, ⟨h2, rfl⟩, h4⟩, h3.symm⟩
      · rintro ⟨_, ⟨h1, ⟨h2, rfl⟩, h4⟩, rfl⟩; exact ⟨h1, ⟨h2, rfl⟩, h4⟩
    | call m b => simp [Code.viaDAt]; split <;> simp [callDV]
    | _ => simp [Code.viaDAt]
  | call m b => simp [Code.viaDAt]; split <;> simp [callDV]
  | _ => simp [Code.viaDAt]

open Impl.Sha3.AArch64 in
theorem viaDAt_alloc {L : List (String × VReg)} {b : Prog isa} {n is k} :
    Code.viaDAt L b = .frame (.alloc n) (.block is) (.free k) ↔ b = .frame (.alloc n) (.block is) (.free k) := by
  cases b with
  | frame i c j => simp only [Code.viaDAt, Code.frame.injEq]; rw [viaDAt_block]
  | call m b => simp [Code.viaDAt]; split <;> simp [callDV]
  | _ => simp [Code.viaDAt]


open Impl.Sha3.AArch64 in
theorem plain_viaDAt {L : List (String × VReg)} {fr : Impl.Frame.AArch64.Frames} :
    ∀ {c : Prog isa}, plain (Code.viaDAt L c) fr false = plain c fr false
  | .block _ | .icall .. => rfl
  | .frame _ _ _ => rfl
  | .seq a b => by
    simp only [Code.viaDAt, plain, plain_viaDAt (c := a), plain_viaDAt (c := b)]
  | .ite _ a b => by
    simp only [Code.viaDAt, plain, plain_viaDAt (c := a), plain_viaDAt (c := b)]
  | .loop b _ => by simp only [Code.viaDAt, plain, plain_viaDAt (c := b)]
  | .call m b => by
    have hc : plain (.call m (Code.viaDAt L b)) fr false = plain (.call m b) fr false := by
      by_cases h1 : ∃ b1, b = pushS b1
      · obtain ⟨b1, hb⟩ := h1
        have ih := plain_viaDAt (L := L) (fr := fr) (c := b1)
        subst hb
        simp only [pushS, Code.viaDAt]
        rw [plain.eq_5, plain.eq_5, ih]
      · by_cases h2 : ∃ n is k, b = .frame (.alloc n) (.block is) (.free k)
        · obtain ⟨n, is, k, rfl⟩ := h2
          rfl
        · have h1' := fun b1 h => h1 ⟨b1, h⟩
          have h2' := fun n is k h => h2 ⟨n, is, k, h⟩
          rw [plain.eq_7 _ _ _ _ h1' h2', plain.eq_7, plain_viaDAt (c := b)]
          · intro b1' h; obtain ⟨b1, h', -⟩ := viaDAt_push.mp h; exact h1 ⟨b1, h'⟩
          · intro n is k h; exact h2 ⟨n, is, k, viaDAt_alloc.mp h⟩
    unfold Code.viaDAt
    split
    · rw [callDV, plain, ← plain_call_icall, hc]
      rfl
    · exact hc
termination_by c => sizeOf c
decreasing_by all_goals (simp_wf; (try subst_vars); (try simp only [pushS, Code.frame.sizeOf_spec, Code.seq.sizeOf_spec]); omega)


theorem calls_viaDAt {L : List (String × VReg)} : ∀ {c : Prog isa}, calls (Impl.Sha3.AArch64.Code.viaDAt L c) = calls c
  | .block _ | .icall .. => rfl
  | .seq a b | .ite _ a b => by
    simp only [Impl.Sha3.AArch64.Code.viaDAt, calls, calls_viaDAt (c := a), calls_viaDAt (c := b)]
  | .loop b _ | .frame _ b _ => by simp only [Impl.Sha3.AArch64.Code.viaDAt, calls, calls_viaDAt (c := b)]
  | .call m b => by
    unfold Impl.Sha3.AArch64.Code.viaDAt
    split <;> rfl

open Impl.Sha3.AArch64 in
theorem callsFramed_viaDAt {L : List (String × VReg)} :
    ∀ {c : Prog isa} {f : Bool}, (Code.viaDAt L c).callsFramed isa.savesFp f = c.callsFramed isa.savesFp f
  | .block _, _ | .icall .., _ => rfl
  | .frame _ b _, _ => by simp only [Code.viaDAt, Code.callsFramed, callsFramed_viaDAt (c := b)]
  | .seq a b, _ | .ite _ a b, _ => by
    simp only [Code.viaDAt, Code.callsFramed, callsFramed_viaDAt (c := a), callsFramed_viaDAt (c := b)]
  | .loop b _, _ => by simp only [Code.viaDAt, Code.callsFramed, callsFramed_viaDAt (c := b)]
  | .call m b, f => by
    unfold Code.viaDAt
    split
    · simp only [callDV, Code.callsFramed, callsFramed_viaDAt (c := b), Bool.true_and, Bool.and_true]
    · simp only [Code.callsFramed, callsFramed_viaDAt (c := b)]

open Impl.Sha3.AArch64 in
theorem rec_viaDAt {L : List (String × VReg)} :
    ∀ {c : Prog isa} {d : Nat} {f : Bool}, recFramed false d f (Code.viaDAt L c) = recFramed false d f c
  | c, 0, f => by rw [rec_zero, rec_zero]; exact callsFramed_viaDAt
  | .block _, _ + 1, _ | .icall .., _ + 1, _ => rfl
  | .frame _ b _, _ + 1, _ => by simp only [Code.viaDAt, recFramed, rec_viaDAt (c := b)]
  | .seq a b, _ + 1, _ | .ite _ a b, _ + 1, _ => by
    simp only [Code.viaDAt, recFramed, rec_viaDAt (c := a), rec_viaDAt (c := b)]
  | .loop b _, _ + 1, _ => by simp only [Code.viaDAt, recFramed, rec_viaDAt (c := b)]
  | .call m b, d + 1, f => by
    unfold Code.viaDAt
    split
    · simp only [callDV, recFramed, rec_viaDAt (c := b), calls_viaDAt, plain_viaDAt, Bool.true_and, Bool.and_true]
    · simp only [recFramed, rec_viaDAt (c := b), calls_viaDAt, plain_viaDAt]

theorem Recordable.viaDAt {L : List (String × VReg)} {c : Prog isa} {d : Nat} [h : Recordable c false d] :
    Recordable (Impl.Sha3.AArch64.Code.viaDAt L c) false d :=
  ⟨by rw [calls_viaDAt, plain_viaDAt, rec_viaDAt, rec_viaDAt]; exact h.ok⟩

/-! ## Cleanups -/

section Cleanup

open VG.Impl.Scrub.AArch64

variable {d W rb : Nat} {cl : Clear}

theorem scrubTail_framed : P true (scrubTail W) := by
  unfold scrubTail; split <;> rfl

/-- A cleanup calls functions only in frames that hold a frame record, whatever registers it clears. -/
theorem clearCode_framed {b : Bool} : P true (clearCode b cl) := by
  cases b
  · rfl
  · refine seq block ?_
    split <;> rfl

/-- `X` is the code `c` and its cleanup, whichever registers that clears: where `c`, with the records
`recordCalls` adds, calls functions only in frames that hold a frame record, so does `X`, whatever
those registers are (`Clear.of`, a walk of all of `c` for each register). -/
class Cleanup (X : Prog isa) (c : outParam (Prog isa)) : Prop where
  of : ∀ {skip fr lf d j}, P true (Impl.Frame.AArch64.recordFrom skip fr lf d j c) →
    P true (Impl.Frame.AArch64.recordFrom skip fr lf d j X)

theorem recordFrom_seq {d : Nat} (h₁ : P f (Impl.Frame.AArch64.recordFrom skip fr lf d j a)) (h₂ : P f b) :
    P f (Impl.Frame.AArch64.recordFrom skip fr lf d j (.seq a b)) :=
  match d, j with
  | 0, 0 => seq h₁ h₂
  | 0, _ + 1 => seq h₁ (CallsFramed.recordNone h₂)
  | _ + 1, _ => seq h₁ (CallsFramed.recordWith h₂)

instance : Cleanup (scrubAll W rb cl c) c := ⟨fun h => by
  unfold scrubAll
  split
  · exact recordFrom_seq (recordFrom_seq h block) block
  · exact recordFrom_seq (recordFrom_seq (recordFrom_seq h block) block) scrubTail_framed⟩

instance : Cleanup (scrubAllC W rb cl c) c := ⟨fun h => by
  unfold scrubAllC
  split
  · exact recordFrom_seq (recordFrom_seq h clearCode_framed) block
  · exact recordFrom_seq (recordFrom_seq (recordFrom_seq h clearCode_framed) block) scrubTail_framed⟩

instance : Cleanup (scrubAllL W rb cl c) c :=
  ⟨fun h => recordFrom_seq (recordFrom_seq (recordFrom_seq h block) block) rfl⟩

instance : Cleanup (scrubAllLC W rb cl c) c :=
  ⟨fun h => recordFrom_seq (recordFrom_seq (recordFrom_seq h clearCode_framed) block) rfl⟩

instance : Cleanup (scrubOf W rb c) c := inferInstanceAs (Cleanup (scrubAll ..) c)

instance : Cleanup (scrubOfC W rb c) c := inferInstanceAs (Cleanup (scrubAllC ..) c)

instance : Cleanup (scrubOfL W rb c) c := inferInstanceAs (Cleanup (scrubAllL ..) c)

instance : Cleanup (scrubOfLC W rb c) c := inferInstanceAs (Cleanup (scrubAllLC ..) c)

/-- `recFramed` of closed code is less to evaluate than what `recordCalls` makes of it. -/
theorem recorded_of_rec {d : Nat} (hj : decide (j + d < 1022) = true) (h : recFramed lf d f c = true) :
    P f (Impl.Frame.AArch64.recordFrom [] .rust lf d j c) := rec_ok (of_decide_eq_true hj) h

end Cleanup


end CallsFramed

/-- Code whose calls are all inside frames that saved a frame record makes them
inside a record of its own. -/
theorem callsInRecord_of_callsFramed {I C : Type} {saves : I → Bool} (c : Code I C) :
    c.callsFramed saves false = true → c.callsInRecord saves = true := by
  induction c with
  | block _ => intro _; rfl
  | seq a b iha ihb =>
    intro h
    simp only [Code.callsFramed, Code.callsInRecord, Bool.and_eq_true] at h ⊢
    exact ⟨iha h.1, ihb h.2⟩
  | ite _ a b iha ihb =>
    intro h
    simp only [Code.callsFramed, Code.callsInRecord, Bool.and_eq_true] at h ⊢
    exact ⟨iha h.1, ihb h.2⟩
  | loop b _ ih => exact ih
  | call _ _ _ => intro h; simp [Code.callsFramed] at h
  | icall _ _ _ _ _ _ => intro h; simp [Code.callsFramed] at h
  | frame i b _ ih =>
    intro h
    simp only [Code.callsInRecord]
    cases hs : saves i
    · simp only [Code.callsFramed, hs, Bool.false_or] at h
      simpa using ih h
    · rfl

/-- `Registration.callsInRecord` of code that calls only inside frames with a
record, as every variant's code states (`CallsFramed`). -/
instance {c : Prog isa} [h : CallsFramed c] : InRecordCode c := ⟨callsInRecord_of_callsFramed c h.ok⟩

end AArch64

end VG

end

public meta section

namespace VG.AArch64.CallsFramedTactic

open VG VG.AArch64
open Lean Meta in
def synthI? (t : Expr) : MetaM (Option Expr) := synthInstance? t

open Lean Meta Elab Tactic VG.Impl.Frame.AArch64

structure St where
  cache : Std.HashMap (Bool × Expr) Expr := {}
  plains : Std.HashMap (Expr × Expr × Expr) (Option Expr) := {}
  fails : Array MessageData := #[]
  orig : Expr := mkConst ``Bool
  stack : List String := []
  /-- Closed code too by its shape, where the kernel does not evaluate it whole (a cleanup's
  `Clear.of`, whose `Code.same` goes through a body of core that modules do not see): each closed
  part that reaches no cleanup (`reachesCleanup`) is left to the kernel, the rest split. -/
  strict : Bool := false
  /-- Closed code is evaluated here, not only by the kernel when it checks the proof: where code may
  be proven another way if it does not hold (`proveRec'`'s functions called). -/
  check : Bool := false
  /-- `reachesCleanup`'s cache. -/
  seen : Std.HashMap Name Bool := {}

abbrev M := StateRefT St MetaM

def kwhnf (e : Expr) : MetaM Expr := do
  match Kernel.whnf (← getEnv) (← getLCtx) (← instantiateMVars e) with
  | .ok e => return e
  | .error _ => return e

/-- Whether the kernel finds `e` to be `b`. -/
def kIs (b : Bool) (e : Expr) : MetaM Bool := do
  match Kernel.isDefEq (← getEnv) (← getLCtx) (← instantiateMVars e) (toExpr b) with
  | .ok b => return b
  | .error _ => return false

def kTrue : Expr → MetaM Bool := kIs true

/-- Whether the kernel finds `e` to be `v`. -/
def kIsE (v e : Expr) : MetaM Bool := do
  match Kernel.isDefEq (← getEnv) (← getLCtx) (← instantiateMVars e) v with
  | .ok b => return b
  | .error _ => return false

/-- Whether `e` is a variant, or a field of one. -/
def isField (env : Environment) : Expr → Bool
  | .fvar _ => true
  | .proj _ _ b => isField env b
  | .app (.const n _) b => env.isProjectionFn n && isField env b
  | _ => false

/-- The parts of `e` that are fields of a variant, or functions of one. -/
def Expr.foldSubs (e : Expr) (env : Environment) : Array Expr := Id.run do
  let r ← StateT.run (s := (#[], {})) (go e)
  return r.2.1
where
  go (e : Expr) : StateT (Array Expr × Std.HashSet Expr) Id Unit := do
    if !e.hasFVar || (← get).2.contains e then return
    modify fun (a, s) => (a, s.insert e)
    if let .const n _ := e.getAppFn then
      if (env.isProjectionFn n || (e.getAppNumArgs == 1 && isField env e.appArg!)) && !e.hasLooseBVars then modify fun (a, s) => (a.push e, s)
    match e with
    | .app f x => go f; go x
    | .lam _ t b _ | .forallE _ t b _ => go t; go b
    | .letE _ t v b _ => go t; go v; go b
    | .mdata _ b => go b
    | .proj _ _ b =>
      if !e.hasLooseBVars then modify fun (a, s) => (a.push e, s)
      go b
    | _ => return

/-- `e` with the closed term `x` replaced by a loose bound variable. -/
def absTerm (e x : Expr) : MetaM Expr := do
  let y := mkFVar (← mkFreshFVarId)
  return (e.replace fun t => if t == x then some y else none).abstract #[y]

/-- A part of `e` that is a value of an enumeration (`Bool`, an `inductive` of constructors
without fields), given by a variant. -/
def enum? (e : Expr) : MetaM (Option (Expr × Name × List Name)) := do
  let env ← getEnv
  let cs := (VG.AArch64.CallsFramedTactic.Expr.foldSubs e env).toList
  for x in cs do
    let ty ← try whnf (← inferType x) catch _ => continue
    let .const n _ := ty | continue
    let some (.inductInfo i) := env.find? n | continue
    if i.isRec || i.numIndices > 0 || i.numParams > 0 || i.ctors.length < 2 || i.type.isProp then continue
    unless (← absTerm e x).hasLooseBVars do continue
    if ← i.ctors.allM fun c => return (← getConstInfoCtor c).numFields == 0 then return some (x, n, i.ctors)
  return none

def isCtor (e : Expr) : Bool :=
  match e.getAppFn with
  | .const (.str ``VG.Code _) _ => e.isAppOf ``Code.block || e.isAppOf ``Code.seq || e.isAppOf ``Code.ite || e.isAppOf ``Code.loop ||
      e.isAppOf ``Code.call || e.isAppOf ``Code.icall || e.isAppOf ``Code.frame
  | _ => false

def ty (f : Bool) (X : Expr) : Expr := mkApp2 (mkConst ``CallsFramed.P) (toExpr f) X

def tru : Expr := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)

def fls : Expr := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.false)

/-- `e` with the projections at its head as the functions they are, as instances are stated. -/
partial def refold (e : Expr) : MetaM Expr := do
  match e with
  | .proj S i b =>
    -- The kernel leaves `b` as it is where its value is not a constructor's.
    let b ← refold (← kwhnf b)
    let some f := (getStructureInfo? (← getEnv) S).bind (·.getProjFn? i) | return .proj S i b
    try mkAppM f #[b] catch _ => return .proj S i b
  | .app f b =>
    if e.getAppFn.isProj then
      return mkAppN (← refold e.getAppFn) e.getAppArgs
    let .const n _ := f | return e
    if (← getEnv).isProjectionFn n then return .app f (← refold b) else return e
  | _ => return e

/-- The local hypothesis `o = some (n, X)`, with `o`, `n` and its proof. -/
def someOf? (X : Expr) : MetaM (Option (Expr × Expr × Expr)) := do
  unless X.isFVar do return none
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let t ← instantiateMVars d.type
    let some (_, o, r) := t.eq? | continue
    let r := r.consumeMData
    unless r.isAppOfArity ``Option.some 2 do continue
    let y := r.appArg!
    unless y.isAppOfArity ``Prod.mk 4 && y.appArg! == X do continue
    return some (o, y.getArg! 2, d.toExpr)
  return none

/-- The cleanups that compute from code which registers to clear (`Clear.of`), which the kernel
does not evaluate where the code calls a function twice. -/
def cleanupNames : List Name :=
  [`VG.Impl.Scrub.AArch64.Clear.of, `VG.Impl.Scrub.AArch64.scrubOfC, `VG.Impl.Scrub.AArch64.scrubAllC,
    `VG.Impl.Scrub.AArch64.scrubAllLC, `VG.Impl.Scrub.AArch64.clearCode, `VG.Impl.Scrub.AArch64.clearsCall]

/-- Whether `X` reaches a cleanup (`cleanupNames`), in itself or in the definitions of code
(`VG.Impl`) it names, which `seen` caches. -/
partial def reachesCleanup (env : Environment) (X : Expr) : StateM (Std.HashMap Name Bool) Bool := do
  for n in X.getUsedConstants do
    if cleanupNames.contains n then return true
    unless (`VG.Impl).isPrefixOf n do continue
    if let some b := (← get)[n]? then
      if b then return true
      continue
    modify (·.insert n false)
    let b ← match env.find? n with
      | some (.defnInfo d) => reachesCleanup env d.value
      | _ => pure false
    modify (·.insert n b)
    if b then return true
  return false

/-- An instance's proof. -/
def inst? (X : Expr) : MetaM (Option Expr) := do
  if let some (o, n, h) ← someOf? X then
    if let some i ← (try synthI? (mkApp (mkConst ``CallsFramed.SomeFramed) o) catch _ => pure none) then
      return some (mkAppN (mkConst ``CallsFramed.SomeFramed.ok) #[o, i, n, X, h])
  let some i ← (try synthI? (mkApp (mkConst ``CallsFramed) X) catch _ => pure none) | return none
  return mkApp2 (mkConst ``CallsFramed.ok) X i

/-- Where `C`, or what it unfolds to, is code and its cleanup (`CallsFramed.Cleanup`): that, the
code, and the instance. -/
def cleanup? (C : Expr) : MetaM (Option (Expr × Expr × Expr)) := do
  let mut C := C
  for _ in [0:8] do
    let .const n _ := C.getAppFn | return none
    if (`VG.Impl.Scrub.AArch64).isPrefixOf n then
      let c ← mkFreshExprMVar (← inferType C)
      let some i ← (try synthI? (mkApp2 (mkConst ``CallsFramed.Cleanup) C c) catch _ => pure none) | return none
      return some (C, (← instantiateMVars (← inferType i)).getArg! 1, i)
    let some C' ← withTransparency .all (unfoldDefinition? C) | return none
    C := C'.headBeta
  return none

/-- A proof of `b = true` that `k` gives for `b` with the code in it that has a literal
(`materialize_code`) replaced by it, which the kernel then need not generate again. -/
def withLits (b : Expr) (k : Expr → M (Option Expr)) : M (Option Expr) := do
  let g ← mkFreshExprSyntheticOpaqueMVar (mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool) b (mkConst ``Bool.true))
  let gs ← (Tactic.run g.mvarId! (do evalTactic (← `(tactic| rw_lit)))).run'
  let [g'] := gs | throwError "calls_framed: rw_lit"
  let some (_, b', _) := (← instantiateMVars (← g'.getType)).eq? | throwError "calls_framed: rw_lit"
  let some h ← k b' | return none
  g'.assign h
  return some (← instantiateMVars g)

/-- The arguments `(skip, fr, lf, d, j, c)` of `recordCalls` or `recordFrom`. -/
def recordOf? (X : Expr) : Option (Array Expr) :=
  let A := X.getAppArgs
  if X.isAppOfArity ``recordCalls 6 then some #[A[2]!, A[3]!, A[5]!, A[0]!, A[4]!, A[1]!]
  else if X.isAppOfArity ``recordFrom 6 then some A
  else none

/-- `d`, where these arguments of `recordWith` are `recordFrom [] false false d` and what goes with
it, and a proof that so many records are few. -/
def recorded? (W : Array Expr) : MetaM (Option (Expr × Expr)) := do
  unless W[0]!.isAppOfArity ``recordFrom 4 do return none
  let F := W[0]!.getAppArgs
  let nil := mkApp (mkConst ``List.nil [0]) (mkConst ``String)
  unless (← isDefEq W[1]! nil) && (← isDefEq F[0]! nil) do return none
  for b in [W[2]!, F[1]!] do
    unless ← kIsE (mkConst ``Impl.Frame.AArch64.Frames.rust) b do return none
  unless ← isDefEq W[3]! F[2]! do return none
  let lt := mkApp4 (mkConst ``LT.lt [0]) (mkConst ``Nat) (mkConst ``instLTNat)
    (mkNatAdd W[4]! (mkNatAdd F[3]! (mkNatLit 1))) (mkNatLit 1022)
  let hj ← mkDecide lt
  unless ← kIs true hj do return none
  return some (F[3]!, tru)

/-- An instance of `Recordable c lf`, with its depth. -/
def recordable? (c lf : Expr) : MetaM (Option (Expr × Expr)) := do
  let e ← mkFreshExprMVar (mkConst ``Nat)
  let some i ← (try synthI? (mkApp3 (mkConst ``CallsFramed.Recordable) c lf e) catch _ => pure none) | return none
  return some (i, (← instantiateMVars (← inferType i)).getArg! 2)

/-- A proof of `decide (e ≤ d) = true`, if it holds. -/
def le? (e d : Expr) : MetaM (Option Expr) := do
  let hd ← mkDecide (mkApp4 (mkConst ``LE.le [0]) (mkConst ``Nat) (mkConst ``instLENat) e d)
  return if ← kIs true hd then some tru else none

/-- `e` with its head reduced one step, or none. -/
def step? (e : Expr) : MetaM (Option Expr) := do
  let e₁ ← whnfCore e
  if e₁ != e then return some e₁
  -- `recordFrom` by its equations, as `recordWith` of `recordFrom`: unfolded, smart unfolding
  -- reduces on into the code it applies to (SM4-GCM's `if v.calls.stack + 832 < 4096`, which runs
  -- out of recursion), and its body leaves `Nat.rec` where `recordFrom` was.
  if e.isAppOfArity ``recordFrom 6 then
    let A := e.getAppArgs
    let lit (n : Expr) : MetaM (Option Nat) := do
      if let some k := n.rawNatLit? <|> n.nat? then return some k
      if n.hasFVar || n.hasMVar then return none
      let w ← kwhnf n
      return w.rawNatLit? <|> w.nat?
    if let (some d, some j) := (← lit A[3]!, ← lit A[4]!) then
      let C := A[5]!
      match d, j with
      | 0, 0 => return some C
      | 0, j + 1 => return some (mkApp2 (mkConst ``recordNone) (mkNatLit (j + 1)) C)
      | d + 1, _ =>
        return some (mkAppN (mkConst ``recordWith)
          #[mkAppN (mkConst ``recordFrom) #[A[0]!, A[1]!, A[2]!, mkNatLit d], A[0]!, A[1]!, A[2]!, A[4]!, C])
  withTransparency .all do
    let some e₂ ← unfoldDefinition? e | return none
    return some e₂.headBeta

/-- `e` with its closed arguments of type `Nat` evaluated to literals, if any changes. -/
def natArgs? (e : Expr) : MetaM (Option Expr) := do
  let as := e.getAppArgs
  let mut changed := false
  let mut bs := #[]
  for a in as do
    if !a.hasFVar && !a.hasMVar && a.isApp && a.nat?.isNone then
      if (← try isDefEq (← inferType a) (mkConst ``Nat) catch _ => pure false) then
        let w ← whnf a
        if let some n := w.rawNatLit? <|> w.nat? then
          bs := bs.push (mkNatLit n); changed := true; continue
    bs := bs.push a
  return if changed then some (mkAppN e.getAppFn bs) else none

/-- Whether the condition of `ite` with the instance `i` evaluates. -/
def decided? (i : Expr) : MetaM (Option Bool) := do
  let t ← inferType i
  let b := mkApp2 (mkConst ``Decidable.decide) t.appArg! i
  let b ← instantiateMVars b
  if b.hasFVar && (b.find? (·.isConstOf ``plain)).isSome then return none
  -- Which registers a cleanup clears (`Clear.of`) is not evaluated: both branches hold.
  if (b.find? (·.isConstOf `VG.Impl.Scrub.AArch64.Clear.of)).isSome then return none
  -- One evaluation, rather than one for each value: one that is stuck costs as much as one that ends.
  let r ← kwhnf b
  if r.isConstOf ``Bool.true then return some true
  if r.isConstOf ``Bool.false then return some false
  return none

/-- Whether `e` reduces to `false` by its head, within the recursion limit. -/
def headFalse (e : Expr) : MetaM Bool := do
  let s ← saveState
  try
    tryCatchRuntimeEx (return (← whnfD e).isConstOf ``Bool.false) fun _ => do
      s.restore; return false
  catch _ =>
    s.restore; return false

/-- Where the code is that these make code of. -/
def via? (e : Expr) : Option Nat :=
  if e.isAppOfArity ``Impl.Sha3.AArch64.viaSAt 4 then some 2
  else if e.isAppOfArity ``Impl.Sha3.AArch64.Code.viaDAt 2 then some 1
  else if e.isAppOfArity ``Impl.Frame.AArch64.toGo 2 then some 1
  else none

partial def head (e : Expr) : MetaM Expr := do
  if isCtor e then return e
  if e.isAppOfArity ``ite 5 then
    match ← decided? (e.getArg! 2) with
    | some true => return ← head (e.getArg! 3)
    | some false => return ← head (e.getArg! 4)
    | none => return e
  if e.isAppOfArity ``recordWith 6 && !e.hasFVar then return ← kwhnf e
  -- One step of these, whose recursion the kernel would unfold.
  if let some i := via? e then
    if e.hasFVar then
      let c ← head e.getAppArgs[i]!
      if isCtor c then
        if let some e' ← step? (mkAppN e.getAppFn (e.getAppArgs.set! i c)) then
          if e'.getAppFn != e.getAppFn then return ← head e'
      return e
  let k ← kwhnf e
  if isCtor k then return k
  if let some e ← step? e then return ← head e
  let k ← refold k
  let .const n _ := k.getAppFn | return e
  return if (← getEnv).isProjectionFn n then k else e

mutual

partial def proveP (X fr lf : Expr) : M (Option Expr) := do
  if let some r := (← get).plains[(X, fr, lf)]? then return r
  let r ← provePlain X fr lf
  modify fun s => { s with plains := s.plains.insert (X, fr, lf) r }
  return r

/-- That `X` calls no function. -/
partial def proveNoCalls (X : Expr) : M (Option Expr) := do
  if ← kIs false (mkApp (mkConst ``calls) X) then return some fls
  let some (e, n, cs) ← enum? X | return none
  let b ← absTerm X e
  let mut hs := #[]
  for c in cs do
    let some h ← proveNoCalls (b.instantiate1 (mkConst c)) | return none
    hs := hs.push h
  let m := Expr.lam `x (mkConst n) (mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool) (mkApp (mkConst ``calls) b) (mkConst ``Bool.false)) .default
  return some (mkAppN (mkConst (n ++ `rec) [0]) (#[m] ++ hs ++ #[e]))

/-- That `X` calls a function. -/
partial def proveCalls (X : Expr) : M (Option Expr) := do
  if ← kIs true (mkApp (mkConst ``calls) X) then return some tru
  if let some (e, n, cs) ← enum? X then
    let b ← absTerm X e
    let mut hs := #[]
    for c in cs do
      let some h ← proveCalls (b.instantiate1 (mkConst c)) | return none
      hs := hs.push h
    let m := Expr.lam `x (mkConst n) (mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool) (mkApp (mkConst ``calls) b) (mkConst ``Bool.true)) .default
    return some (mkAppN (mkConst (n ++ `rec) [0]) (#[m] ++ hs ++ #[e]))
  let X ← head X
  let A := X.getAppArgs
  if X.isAppOfArity ``ite 5 then
    let some h₁ ← proveCalls A[3]! | return none
    let some h₂ ← proveCalls A[4]! | return none
    return some (mkAppN (mkConst ``CallsFramed.calls_cases) #[A[3]!, A[4]!, A[1]!, A[2]!, h₁, h₂])
  if X.isAppOf ``Code.loop || X.isAppOf ``Code.frame then return ← proveCalls (if X.isAppOf ``Code.loop then A[2]! else A[3]!)
  if X.isAppOf ``Code.seq || X.isAppOf ``Code.ite then
    let (a, b) := if X.isAppOf ``Code.seq then (A[2]!, A[3]!) else (A[3]!, A[4]!)
    if let some h ← proveCalls a then return some (mkApp3 (mkConst ``CallsFramed.calls_left) a b h)
    if let some h ← proveCalls b then return some (mkApp3 (mkConst ``CallsFramed.calls_right) a b h)
  return none

partial def provePlain (X fr lf : Expr) : M (Option Expr) := do
  let t := mkApp3 (mkConst ``plain) X fr lf
  -- An instance of the code, or of what it unfolds to, before evaluating it.
  if !isCtor X then
    let mut Y := X
    for _ in [0:8] do
      if isCtor Y then break
      if let some i ← (try synthI? (mkApp3 (mkConst ``CallsFramed.Plain) Y fr lf) catch _ => pure none) then
        return some (mkApp4 (mkConst ``CallsFramed.Plain.ok) X fr lf i)
      if let some Yn ← natArgs? Y then
        if let some i ← (try synthI? (mkApp3 (mkConst ``CallsFramed.Plain) Yn fr lf) catch _ => pure none) then
          return some (mkApp4 (mkConst ``CallsFramed.Plain.ok) X fr lf i)
      let some Y' ← step? Y | break
      Y := Y'
  if !X.hasFVar || X.isAppOf ``Code.block then
    if ← kIs true t then return some tru
  if let some i ← (try synthI? (mkApp3 (mkConst ``CallsFramed.Plain) X fr lf) catch _ => pure none) then
    return some (mkApp4 (mkConst ``CallsFramed.Plain.ok) X fr lf i)
  let X₀ := X
  let X ← head X
  let A := X.getAppArgs
  if X != X₀ && (!X.hasFVar || X.isAppOf ``Code.block) then
    if ← kIs true (mkApp3 (mkConst ``plain) X fr lf) then return some tru
  if !isCtor X && X != X₀ then
    if let some i ← (try synthI? (mkApp3 (mkConst ``CallsFramed.Plain) X fr lf) catch _ => pure none) then
      return some (mkApp4 (mkConst ``CallsFramed.Plain.ok) X fr lf i)
  if X.isAppOfArity ``ite 5 && (← enum? X₀).isNone then
    let some h₁ ← proveP A[3]! fr lf | return none
    let some h₂ ← proveP A[4]! fr lf | return none
    return some (mkAppN (mkConst ``CallsFramed.plain_ifs) #[fr, lf, A[3]!, A[4]!, A[1]!, A[2]!, h₁, h₂])
  if !isCtor X || X.isAppOf ``Code.block then
    -- By cases on a field of a variant that is a value of an enumeration.
    let some (e, n, cs) ← enum? X₀ | return none
    let b ← absTerm X₀ e
    let mut hs := #[]
    for c in cs do
      let some h ← proveP (b.instantiate1 (mkConst c)) fr lf | return none
      hs := hs.push h
    let m := Expr.lam `x (mkConst n) (mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool) (mkApp3 (mkConst ``plain) b fr lf) (mkConst ``Bool.true)) .default
    return some (mkAppN (mkConst (n ++ `rec) [0]) (#[m] ++ hs ++ #[e]))
  if X.isAppOf ``Code.seq then
    let some h₁ ← proveP A[2]! fr lf | return none
    let some h₂ ← proveP A[3]! fr lf | return none
    return some (mkAppN (mkConst ``CallsFramed.plain_seq) #[fr, lf, A[2]!, A[3]!, h₁, h₂])
  if X.isAppOf ``Code.ite then
    let some h₁ ← proveP A[3]! fr lf | return none
    let some h₂ ← proveP A[4]! fr lf | return none
    let c := mkApp (mkConst ``plainC) A[2]!
    unless ← kIs true c do return none
    return some (mkAppN (mkConst ``CallsFramed.plain_ite) #[fr, lf, A[3]!, A[4]!, A[2]!, tru, h₁, h₂])
  if X.isAppOf ``Code.loop then
    let some h₁ ← proveP A[2]! fr lf | return none
    let c := mkApp (mkConst ``plainC) A[3]!
    unless ← kIs true c do return none
    return some (mkAppN (mkConst ``CallsFramed.plain_loop) #[fr, lf, A[2]!, A[3]!, tru, h₁])
  if X.isAppOf ``Code.icall then
    unless ← kIs true (mkApp (mkConst ``plainT) A[2]!) do return none
    let y ← mkFreshExprMVar (← inferType A[4]!)
    if ← isDefEq (mkApp (mkConst ``framed) y) A[4]! then
      let y ← instantiateMVars y
      let some h₁ ← proveP y fr lf | return none
      let some h₂ ← proveP A[5]! fr lf | return none
      return some (mkAppN (mkConst ``CallsFramed.plain_icallFramed) #[lf, y, A[5]!, A[3]!, A[2]!, tru, h₁, h₂])
    if ← kIs false lf then
      for b in [A[4]!, ← refold (← kwhnf A[4]!)] do
        if let some i ← (try synthI? (mkApp4 (mkConst ``CallsFramed.PlainCall) A[3]! b fr lf) catch _ => pure none) then
          let some h₂ ← proveP A[5]! fr lf | return none
          return some (mkAppN (mkConst ``CallsFramed.plain_icallCall) #[fr, b, A[5]!, A[3]!, A[2]!, tru,
            mkApp5 (mkConst ``CallsFramed.PlainCall.ok) A[3]! b fr lf i, h₂])
    let some h₁ ← proveP A[4]! fr lf | return none
    let some h₂ ← proveP A[5]! fr lf | return none
    return some (mkAppN (mkConst ``CallsFramed.plain_icall) #[fr, lf, A[4]!, A[5]!, A[3]!, A[2]!, tru, h₁, h₂])
  if X.isAppOf ``Code.call then
    if let some (o, n, h) ← someOf? A[3]! then
      if let some i ← (try synthI? (mkApp3 (mkConst ``CallsFramed.SomePlain) o fr lf) catch _ => pure none) then
        return some (mkAppN (mkConst ``CallsFramed.SomePlain.ok) #[o, fr, lf, i, n, A[3]!, h, A[2]!])
    let y ← mkFreshExprMVar (← inferType A[3]!)
    if ← isDefEq (mkApp (mkConst ``framed) y) A[3]! then
      let some h ← proveP (← instantiateMVars y) fr lf | return none
      return some (mkAppN (mkConst ``CallsFramed.plain_callFramed) #[lf, ← instantiateMVars y, A[2]!, h])
    for b in [A[3]!, ← refold (← kwhnf A[3]!)] do
      if let some i ← (try synthI? (mkApp4 (mkConst ``CallsFramed.PlainCall) A[2]! b fr lf) catch _ => pure none) then
        return some (mkApp5 (mkConst ``CallsFramed.PlainCall.ok) A[2]! b fr lf i)
    let some h ← proveP A[3]! fr lf | return none
    return some (mkAppN (mkConst ``CallsFramed.plain_call) #[fr, lf, A[3]!, A[2]!, h])
  return none

/-- That `recFramed lf d f X`. -/
partial def proveRec (lf d f X : Expr) : M (Option Expr) := do
  let r ← proveRec' lf d f X
  if r.isNone then
    let hyps ← (← getLCtx).foldlM (init := m!"") fun m d => do
      if d.isImplementationDetail then return m else return m ++ m!" [{d.userName} : {d.type}]"
    let m ← addMessageContextFull m!"REC {d} {f} {X} HEAD {← head X} INNER {← head X.appArg!} CTX{hyps}"
    modify fun s => { s with fails := s.fails.push m }
  return r

partial def proveRec' (lf d f X : Expr) : M (Option Expr) := do
  if ← kIs true (mkApp4 (mkConst ``CallsFramed.recFramed) lf d f X) then return some tru
  let some (n + 1) ← (Meta.evalNat d).run | return none
  let d' := mkRawNatLit n
  if ← kIs true f then
    for X in [X, ← refold (← head X)] do
      let e ← mkFreshExprMVar (mkConst ``Nat)
      if let some i ← (try synthI? (mkApp3 (mkConst ``CallsFramed.Within) X lf e) catch _ => pure none) then
        let e := (← instantiateMVars (← inferType i)).getArg! 2
        if let some hd ← le? e d then
          return some (mkAppN (mkConst ``CallsFramed.Within.recF) #[lf, X, d, e, i, hd])
  let X₀ := X
  let X ← head X
  let A := X.getAppArgs
  let pair (a b : Expr) (r : Expr → Expr → Expr) : M (Option Expr) := do
    let some h₁ ← proveRec lf d f a | return none
    let some h₂ ← proveRec lf d f b | return none
    return some (r h₁ h₂)
  if !isCtor X && !X.isAppOfArity ``ite 5 then
    if let some (e, n, cs) ← enum? X₀ then
      let b ← absTerm X₀ e
      let mut hs := #[]
      for c in cs do
        let some h ← proveRec lf d f (b.instantiate1 (mkConst c)) | return none
        hs := hs.push h
      let m := Expr.lam `x (mkConst n) (mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool) (mkApp4 (mkConst ``CallsFramed.recFramed) lf d f b) (mkConst ``Bool.true)) .default
      return some (mkAppN (mkConst (n ++ `rec) [0]) (#[m] ++ hs ++ #[e]))
  if (← matchMatcherApp? X).isSome then
    let t := mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool) (mkApp4 (mkConst ``CallsFramed.recFramed) lf d f X) (mkConst ``Bool.true)
    let g ← mkFreshExprSyntheticOpaqueMVar t
    let some gs ← (try some <$> (Split.splitMatch g.mvarId! X) catch _ => pure none : MetaM _) | return none
    for g in gs do
      let ok ← g.withContext do
        let t ← instantiateMVars (← g.getType)
        let some h ← proveRec lf d f (t.getArg! 1).appArg! | return false
        g.assign (← mkExpectedTypeHint h t)
        return true
      unless ok do return none
    return some (← instantiateMVars g)
  if X.isAppOf ``Code.seq then
    return ← pair A[2]! A[3]! fun h₁ h₂ => mkAppN (mkConst ``CallsFramed.rec_seq) #[f, lf, A[2]!, A[3]!, d', h₁, h₂]
  if X.isAppOf ``Code.ite then
    return ← pair A[3]! A[4]! fun h₁ h₂ => mkAppN (mkConst ``CallsFramed.rec_ite) #[f, lf, A[3]!, A[4]!, d', A[2]!, h₁, h₂]
  if X.isAppOfArity ``ite 5 then
    return ← pair A[3]! A[4]! fun h₁ h₂ => mkAppN (mkConst ``CallsFramed.rec_ifs) #[f, lf, A[3]!, A[4]!, d, A[1]!, A[2]!, h₁, h₂]
  if X.isAppOf ``Code.loop then
    let some h ← proveRec lf d f A[2]! | return none
    return some (mkAppN (mkConst ``CallsFramed.rec_loop) #[f, lf, A[2]!, d', A[3]!, h])
  if X.isAppOf ``Code.frame then
    let f' := mkApp2 (mkConst ``or) f (mkApp2 (mkConst ``ISA.savesFp) (mkConst ``isa) A[2]!)
    let some h ← proveRec lf d f' A[3]! | return none
    return some (mkAppN (mkConst ``CallsFramed.rec_frame) #[f, lf, A[3]!, A[2]!, d', A[4]!, h])
  if X.isAppOf ``Code.call then
    unless ← kIs true f do return none
    let some h ← called A[3]! d' | return none
    return some (mkAppN (mkConst ``CallsFramed.Recordable.rec_call) #[lf, A[3]!, A[2]!, d', h])
  if X.isAppOf ``Code.icall then
    unless ← kIs true f do return none
    let some h ← called A[4]! d' | return none
    let some h₂ ← proveRec lf d f A[5]! | return none
    return some (mkAppN (mkConst ``CallsFramed.Recordable.rec_icall) #[lf, A[4]!, A[5]!, A[2]!, A[3]!, d', h, h₂])
  return none
where
  /-- `Recordable b lf d`. -/
  called (b d : Expr) : M (Option Expr) := do
    if b.isAppOfArity ``Impl.Sha3.AArch64.Code.viaDAt 2 && (← kIs false lf) then
      let some h ← called b.appArg! d | return none
      return some (mkAppN (mkConst ``CallsFramed.Recordable.viaDAt) #[b.appFn!.appArg!, b.appArg!, d, h])
    if let some (o, n, h) ← someOf? b then
      if let some i ← (try synthI? (mkApp (mkConst ``CallsFramed.SomeFramed) o) catch _ => pure none) then
        return some (mkApp4 (mkConst ``CallsFramed.recordable_of_P) lf b d
          (mkAppN (mkConst ``CallsFramed.SomeFramed.ok) #[o, i, n, b, h]))
    for b in [b, ← refold (← kwhnf b), ← head b] do
      if let some (i, e) ← recordable? b lf then
        if let some hd ← le? e d then
          return some (mkAppN (mkConst ``CallsFramed.Recordable.le) #[lf, b, d, e, i, hd])
    let .forallE _ e _ _ ← inferType (mkApp3 (mkConst ``CallsFramed.Recordable.mk) b lf d) | return none
    if ← kIs true (e.getArg! 1) then return some (mkApp4 (mkConst ``CallsFramed.Recordable.mk) b lf d tru)
    let st ← get
    -- Another cache, whose closed code is not evaluated unless `check`.
    set { st with check := true, cache := if st.check then st.cache else {} }
    let h ← prove false b
    if (← get).fails.size == st.fails.size then
      modify fun s => { s with check := st.check, cache := st.cache }
      return some (mkApp4 (mkConst ``CallsFramed.recordable_of_P) lf b d h)
    set st
    let some hc ← proveCalls b | return none
    let some hp ← proveP b (mkConst ``Impl.Frame.AArch64.Frames.rust) lf | return none
    let some h ← proveRec lf d (mkConst ``Bool.true) b | return none
    return some (mkApp6 (mkConst ``CallsFramed.recordable_of_plain) lf b d h hc hp)

partial def prove (f : Bool) (X : Expr) (top := false) : M Expr := do
  if let some r := (← get).cache[(f, X)]? then return r
  -- The options of a variant first, so that what depends on them evaluates.
  if top then
    if let some h ← cases? f X then return h
    -- Options reached through an abbreviation (`fnsOf p T set`, of `T.sha3`).
    let env ← getEnv
    let X' ← Meta.deltaExpand X fun n => (getReducibilityStatusCore env n) matches .reducible
    if X' != X then
      if let some h ← cases? f X' then return ← mkExpectedTypeHint h (ty f X)
  let o := (← get).orig
  let k := (← get).stack
  let tag := s!"{f}:{X.getAppFn.constName?.getD `_}" ++ (if X.isAppOfArity ``ite 5 then s!"[{(X.getArg! 1).getArg! 1 |>.getAppFn.constName?.getD `_}]" else "")
  modify fun s => { s with orig := X, stack := tag :: k }
  let h ← go f X
  modify fun s => { s with orig := o, stack := k }
  let h ← mkExpectedTypeHint h (ty f X)
  modify fun s => { s with cache := s.cache.insert (f, X) h }
  return h
where
  fail (X : Expr) (why : String) : M Expr := do
    let m ← addMessageContextFull m!"{why} f={f}: {(← get).orig} AS {X} PARENTS {(← get).stack}"
    modify fun s => { s with fails := s.fails.push m }
    mkSorry (ty f X) true
  mono (X h : Expr) : Expr := if f then mkApp3 (mkConst ``CallsFramed.mono) X (toExpr f) h else h
  go (f : Bool) (X : Expr) : M Expr := do
    if X.hasFVar then
      if let some h ← inst? X then return mono X h
    if let some h ← cleaned? f X then return h
    -- Code of a variant's own stops the evaluation, which would be done again at every part.
    -- Closed code is left to the kernel's evaluation, once, when it checks the proof: evaluated
    -- here too, each part's callees were evaluated again at every call of them, most of the
    -- time of the proofs of ML-KEM's functions. Where it does not hold, nothing would prove it,
    -- and the kernel rejects the proof.
    unless X.hasFVar || X.hasMVar do
      if (← get).check then
        if ← kIs true (mkApp2 (mkConst ``CallsFramed.B) (toExpr f) X) then return tru
        return ← fail X "closed code"
      if !(← get).strict then return tru
      let (b, seen) := (reachesCleanup (← getEnv) X).run (← get).seen
      modify fun s => { s with seen }
      if !b then
        return (← withLits (mkApp2 (mkConst ``CallsFramed.B) (toExpr f) X) fun _ => return some tru).getD tru
    if top then
      if let some h ← cases? f X then return h
    shape f X
  /-- What `recordCalls` makes of code: by the code before its cleanup, as which registers that
  clears is slow to evaluate, and of closed code by `recFramed`, with its literals. -/
  cleaned? (f : Bool) (X : Expr) : M (Option Expr) := do
    let some R := recordOf? X | return none
    if f then
      if let some (C, c, i) ← cleanup? R[5]! then
        let X' := mkAppN (mkConst ``recordFrom) (R.set! 5 c)
        return some (mkAppN (mkConst ``CallsFramed.Cleanup.of) (#[C, c, i] ++ R[0:5].toArray ++ #[← prove true X']))
    if X.hasFVar || X.hasMVar || (← get).check then return none
    let (b, seen) := (reachesCleanup (← getEnv) R[5]!).run (← get).seen
    modify fun s => { s with seen }
    if b then return none
    unless ← isDefEq R[0]! (mkApp (mkConst ``List.nil [0]) (mkConst ``String)) do return none
    unless ← isDefEq R[1]! (mkConst ``Impl.Frame.AArch64.Frames.rust) do return none
    let hj ← mkDecide (mkApp4 (mkConst ``LT.lt [0]) (mkConst ``Nat) (mkConst ``instLTNat) (mkNatAdd R[4]! R[3]!) (mkNatLit 1022))
    unless ← kIs true hj do return none
    let some h ← withLits (mkApp4 (mkConst ``CallsFramed.recFramed) R[2]! R[3]! (toExpr f) R[5]!) fun _ => return some tru
      | return none
    return some (mkAppN (mkConst ``CallsFramed.recorded_of_rec) #[toExpr f, R[2]!, R[5]!, R[4]!, R[3]!, tru, h])
  shape (f : Bool) (X : Expr) : M Expr := do
    let A := X.getAppArgs
    if X.isAppOf ``Code.block then return mkApp2 (mkConst ``CallsFramed.block) (toExpr f) A[2]!
    if X.isAppOf ``Code.seq then
      return mkAppN (mkConst ``CallsFramed.seq) #[toExpr f, A[2]!, A[3]!, ← prove f A[2]!, ← prove f A[3]!]
    if X.isAppOf ``Code.ite then
      return mkAppN (mkConst ``CallsFramed.ite) #[toExpr f, A[3]!, A[4]!, A[2]!, ← prove f A[3]!, ← prove f A[4]!]
    if X.isAppOf ``Code.loop then
      return mkAppN (mkConst ``CallsFramed.loop) #[toExpr f, A[2]!, A[3]!, ← prove f A[2]!]
    if X.isAppOf ``Code.frame then
      let s := mkApp2 (mkConst ``ISA.savesFp) (mkConst ``isa) A[2]!
      let f' ← if f then pure true else kIs true s
      return mkAppN (mkConst ``CallsFramed.frame) #[toExpr f, A[3]!, A[2]!, A[4]!, ← prove f' A[3]!]
    if X.isAppOf ``Code.call then
      unless f do return ← fail X "call outside a frame"
      return mkAppN (mkConst ``CallsFramed.call) #[A[3]!, A[2]!, ← prove false A[3]!]
    if X.isAppOf ``Code.icall then
      unless f do return ← fail X "call outside a frame"
      return mkAppN (mkConst ``CallsFramed.icall) #[A[4]!, A[5]!, A[2]!, A[3]!, ← prove false A[4]!, ← prove true A[5]!]
    if X.isAppOfArity ``ite 5 then
      match ← decided? A[2]! with
      | some true =>
        return mkAppN (mkConst ``CallsFramed.ifs_pos) #[toExpr f, A[3]!, A[4]!, A[1]!, A[2]!, tru, ← prove f A[3]!]
      | some false =>
        return mkAppN (mkConst ``CallsFramed.ifs_neg) #[toExpr f, A[3]!, A[4]!, A[1]!, A[2]!, fls, ← prove f A[4]!]
      | none =>
        -- A function called, as `recordWith` makes it.
        if A[1]!.isAppOfArity ``Eq 3 then
          let c := A[1]!.getArg! 1
          if c.isAppOfArity ``isLeaf 1 then
            let b := c.appArg!
            let lf := (A[4]!.find? (·.isAppOfArity ``recordWith 6)).elim (mkConst ``Bool.false) (·.getArg! 3)
            let mut found := none
            for b' in [b, ← refold (← kwhnf b), ← head b] do
              if found.isNone then found ← recordable? b' lf
            if let some (i, e) := found then
              let r := A[4]!
              if r.isAppOfArity ``ite 5 then
                let w := r.getArg! 4
                if w.isAppOfArity ``recordWith 6 then
                  let W := w.getAppArgs
                  let n ← nameOf (r.getArg! 1)
                  if let some (d, hj) ← recorded? W then
                    if let some hd ← le? e d then
                      return mono X (mkAppN (mkConst ``CallsFramed.Recordable.called) #[W[3]!, b, n, W[4]!, d, e, i, hd, hj])
            if let some h ← inst? c.appArg! then
              let r := A[4]!
              if r.isAppOfArity ``ite 5 then
                let w := r.getArg! 4
                if w.isAppOfArity ``recordWith 6 then
                  let W := w.getAppArgs
                  let n ← nameOf (r.getArg! 1)
                  return mono X (mkAppN (mkConst ``CallsFramed.called) #[W[2]!, W[3]!, c.appArg!, n, W[0]!, W[1]!, W[4]!, h])
          if c.isAppOfArity ``and 2 && (c.getArg! 0).isAppOfArity ``and 2 && ((c.getArg! 0).getArg! 0).isAppOfArity ``and 2 then
            let q := c.getArg! 1
            let p := (c.getArg! 0).getArg! 1
            let k := (c.getArg! 0).getArg! 0
            if (k.getArg! 0).isAppOfArity ``calls 1 && (k.getArg! 1).isAppOfArity ``plain 3 then
              let P := (k.getArg! 1).getAppArgs
              let w := A[4]!
              if !f && w.isAppOfArity ``recordWith 6 then
                let W := w.getAppArgs
                if let some (d, hj) ← recorded? W then
                  for b in [P[0]!, ← refold (← kwhnf P[0]!), ← head P[0]!] do
                    if let some (i, e) ← recordable? b W[3]! then
                      if let some hd ← le? e d then
                        let n ← nameOf A[1]!
                        return mkAppN (mkConst ``CallsFramed.Recordable.icalled) #[W[3]!, P[0]!, n, W[4]!, d, e, i, hd, hj]
              if let some hc ← proveNoCalls P[0]! then
                return mkAppN (mkConst ``CallsFramed.notCalled)
                  #[toExpr f, P[0]!, A[3]!, A[4]!, k.getArg! 1, p, q, hc, ← prove f A[4]!]
              let pl ← instantiateMVars (k.getArg! 1)
              -- A callee generic over variants that opens a frame of its own (`Search.code`) is not
              -- `plain`, whatever its variants: its head says so. Where reducing it does not end
              -- within the recursion limit (SLH-DSA's tree code), the head did not say so.
              if ← (if pl.hasFVar then headFalse pl else kIs false pl) then
                return mkAppN (mkConst ``CallsFramed.notRecorded)
                  #[toExpr f, P[1]!, P[2]!, P[0]!, A[3]!, A[4]!, k.getArg! 0, fls, p, q, ← prove f A[4]!]
              if (← kIs true p) && (← kIs true q) then
                if let some hc ← proveCalls P[0]! then
                 if let some hp ← proveP P[0]! P[1]! P[2]! then
                  return mkAppN (mkConst ``CallsFramed.recorded) #[toExpr f, P[1]!, P[2]!, P[0]!, A[3]!, A[4]!, hc, hp, p, q, tru, tru, ← prove f A[3]!]
                if A[4]!.isAppOfArity ``recordWith 6 && A[4]!.appArg! == P[0]! then
                 if let some hp ← proveP P[0]! P[1]! P[2]! then
                  let W := A[4]!.getAppArgs
                  return mkAppN (mkConst ``CallsFramed.recordedOrWith)
                    #[toExpr f, P[1]!, P[2]!, P[0]!, W[4]!, W[0]!, W[1]!, A[3]!, p, q, hp, tru, tru, ← prove f A[3]!]

        if let some h ← cases? f X then return h
        return mkAppN (mkConst ``CallsFramed.ifs) #[toExpr f, A[3]!, A[4]!, A[1]!, A[2]!, ← prove f A[3]!, ← prove f A[4]!]
    if X.isAppOfArity ``recordWith 6 || X.isAppOfArity ``recordNone 2 then
      let c ← head X.appArg!
      if !isCtor c then
        if c.isAppOfArity ``ite 5 then
          if let some h ← cases? f X then return h
          if X.isAppOfArity ``recordWith 6 then
            let W := X.getAppArgs
            let C := c.getAppArgs
            return mkAppN (mkConst ``CallsFramed.recordWith_ifs) #[toExpr f, W[2]!, W[3]!, C[3]!, C[4]!, W[0]!, W[1]!, W[4]!, C[1]!, C[2]!,
              ← prove f (mkApp X.appFn! C[3]!), ← prove f (mkApp X.appFn! C[4]!)]
        if X.isAppOfArity ``recordWith 6 && X.hasFVar then
          let W := X.getAppArgs
          if let some (d, hj) ← recorded? W then
            if let some h ← proveRec W[3]! (mkNatAdd d (mkNatLit 1)) (toExpr f) W[5]! then
              return mkAppN (mkConst ``CallsFramed.rec_recorded) #[toExpr f, W[3]!, W[5]!, W[4]!, d, hj, h]
        if f && X.isAppOfArity ``recordWith 6 then
          let W := X.getAppArgs
          if let some (d, hj) ← recorded? W then
            for c in [W[5]!, c] do
              let e ← mkFreshExprMVar (mkConst ``Nat)
              if let some i ← (try synthI? (mkApp3 (mkConst ``CallsFramed.Within) c W[3]! e) catch _ => pure none) then
                let e := (← instantiateMVars (← inferType i)).getArg! 2
                let hd ← mkDecide (mkApp4 (mkConst ``LE.le [0]) (mkConst ``Nat) (mkConst ``instLENat) e (mkNatAdd d (mkNatLit 1)))
                if ← kIs true hd then
                  return mkAppN (mkConst ``CallsFramed.Within.recorded) #[W[3]!, c, W[4]!, d, e, i, tru, hj]
        let h ← prove f X.appArg!
        let W := X.getAppArgs
        return if W.size == 6 then
          mkAppN (mkConst ``CallsFramed.recordWith) #[W[2]!, W[3]!, W[0]!, W[1]!, W[5]!, toExpr f, W[4]!, h]
          else mkAppN (mkConst ``CallsFramed.recordNone) #[W[1]!, toExpr f, W[0]!, h]
      let X' := mkApp X.appFn! c
      if let some X'' ← step? X' then return ← shape f X''
      return ← fail X "stuck record"
    if let some h ← inst? X then return mono X h
    if let some h ← of? f X then return h
    if let some X' ← step? X then return ← shape f X'
    let X' ← head X
    if isCtor X' then return ← shape f X'
    if let some h ← inst? X' then return mono X' h
    if let some h ← cases? f X then return h
    if let some h ← split? f X then return h
    fail X "stuck"
  /-- By what `X` is made from. -/
  of? (f : Bool) (X : Expr) : M (Option Expr) := do
    let c ← mkFreshExprMVar (← inferType X)
    let some i ← (try synthI? (mkApp2 (mkConst ``CallsFramed.Of) X c) catch _ => pure none) | return none
    let c := ((← instantiateMVars (← inferType i)).getArg! 1)
    return some (mkApp5 (mkConst ``CallsFramed.Of.of) X c i (toExpr f) (← prove f c))
  /-- By cases on a field of a variant that is a value of an enumeration. -/
  cases? (f : Bool) (X : Expr) : M (Option Expr) := do
    unless (← get).fails.isEmpty do return none
    let some (e, n, cs) ← enum? X | return none
    let b ← absTerm X e
    let hs ← cs.mapM fun c => prove f (b.instantiate1 (mkConst c)) top
    let m := Expr.lam `x (mkConst n) (ty f b) .default
    return some (mkAppN (mkConst (n ++ `rec) [0]) (#[m] ++ hs.toArray ++ #[e]))
  /-- By cases on what `X` matches on. -/
  split? (f : Bool) (X : Expr) : M (Option Expr) := do
    unless (← matchMatcherApp? X).isSome do return none
    let g ← mkFreshExprSyntheticOpaqueMVar (ty f X)
    let some gs ← (try some <$> (Split.splitMatch g.mvarId! X) catch _ => pure none : MetaM _) | return none
    for g in gs do
      g.withContext do
        let t ← instantiateMVars (← g.getType)
        let some h ← (do pure (some (← prove f t.appArg!)) : M (Option Expr)) | return
        g.assign (← mkExpectedTypeHint h t)
    return some (← instantiateMVars g)
  nameOf (c : Expr) : MetaM Expr := do
    -- `(((calls b && plain b fr lf) && !skip.contains n) && decide _) = true`
    let e := (((c.getArg! 1).getArg! 0).getArg! 1).appArg!
    return e.appArg!

end

/-- Proves that code calls others only inside frames that saved a frame record (`CallsFramed`), and
the facts about variants that generic code that calls them needs (`Recordable`, `PlainCall`, …),
which give the instances of `InRecordCode` that `calls_in_record` uses. -/
syntax (name := callsFramedTac) "calls_framed" : tactic

/-- Closes `CallsFramed c`, `Plain c fr lf`, `PlainCall n c fr lf`, or `SomeFramed` or `SomePlain` of an
option that evaluates, and equations that say the same: by evaluation, where `c` is closed, else by
the shape of the code and the instances for the variants it is made from. -/
syntax "calls_framed_shape" : tactic

macro_rules
  | `(tactic| calls_framed) => `(tactic| calls_framed_shape)

elab_rules : tactic
  | `(tactic| calls_framed_shape) => do
    let g ← getMainGoal
    g.withContext do
      let t ← instantiateMVars (← g.getType)
      let run (x : M (Option Expr)) : MetaM Expr := do
        let (h, s) ← x.run {}
        let some h := h | throwError "calls_framed: not proven: {t}"
        if h.hasSorry || !s.fails.isEmpty then throwError "calls_framed: {MessageData.joinSep s.fails.toList "\n"}"
        return h
      let framed (c : Expr) := run (some <$> prove false c true)
      let plain (n c fr lf : Expr) (called : Bool) : MetaM Expr := do
        let x := if called then mkAppN (mkConst ``Code.call) #[mkConst ``Instr, mkConst ``Cond, n, c] else c
        run (provePlain x (← whnf fr) lf)
      let some' (o : Expr) : MetaM (Option (Expr × Expr)) := do
        let o ← whnf o
        if o.isAppOfArity ``Option.none 1 then return none
        let q ← whnf o.appArg!
        return some (q.getArg! 2, q.appArg!)
      let A := t.getAppArgs
      let h ←
        if t.isAppOfArity ``CallsFramed 1 then pure (mkApp2 (mkConst ``CallsFramed.mk) A[0]! (← framed A[0]!))
        else if t.isAppOfArity ``CallsFramed.Plain 3 then
          pure (mkApp4 (mkConst ``CallsFramed.Plain.mk) A[0]! A[1]! A[2]! (← plain A[0]! A[0]! A[1]! A[2]! false))
        else if t.isAppOfArity ``CallsFramed.Recordable 3 then
          let (c, lf, d) := (A[0]!, A[1]!, A[2]!)
          let ok (h : Expr) := mkApp4 (mkConst ``CallsFramed.Recordable.mk) c lf d h
          let ev ← if c.hasFVar then pure false else
            let .forallE _ e _ _ ← inferType (mkApp3 (mkConst ``CallsFramed.Recordable.mk) c lf d) | throwError "calls_framed"
            kTrue (e.getArg! 1)
          if ev then pure (ok tru)
          else (do
            let c' ← refold (← kwhnf c)
            let some (i, e) ← recordable? c' lf | throwError "calls_framed: no instance"
            let some hd ← le? e d | throwError "calls_framed: more records nested"
            pure (mkAppN (mkConst ``CallsFramed.Recordable.le) #[lf, c', d, e, i, hd]))
          <|> (do pure (mkApp4 (mkConst ``CallsFramed.recordable_of_P) lf c d (← framed c))) <|> do
            pure (mkApp6 (mkConst ``CallsFramed.recordable_of_plain) lf c d (← run (proveRec lf d (mkConst ``Bool.true) c))
              (← run (proveCalls c)) (← plain c c (mkConst ``Impl.Frame.AArch64.Frames.rust) lf false))
        else if t.isAppOfArity ``CallsFramed.Within 3 then
          pure (mkApp4 (mkConst ``CallsFramed.Within.mk) A[0]! A[1]! A[2]! (← run (proveRec A[1]! A[2]! (mkConst ``Bool.true) A[0]!)))
        else if t.isAppOfArity ``CallsFramed.PlainCall 4 then
          pure (mkApp5 (mkConst ``CallsFramed.PlainCall.mk) A[0]! A[1]! A[2]! A[3]! (← plain A[0]! A[1]! A[2]! A[3]! true))
        else if t.isAppOfArity ``CallsFramed.SomeFramed 1 then
          match ← some' A[0]! with
          | none => pure (mkConst ``CallsFramed.someFramed_none)
          | some (n, c) => pure (mkApp3 (mkConst ``CallsFramed.someFramed_some) c n (← framed c))
        else if t.isAppOfArity ``CallsFramed.SomePlain 3 then
          match ← some' A[0]! with
          | none => pure (mkApp2 (mkConst ``CallsFramed.somePlain_none) A[1]! A[2]!)
          | some (n, c) =>
            let h ← withLocalDeclD `m (mkConst ``String) fun m => do mkLambdaFVars #[m] (← plain m c A[1]! A[2]! true)
            pure (mkAppN (mkConst ``CallsFramed.somePlain_some) #[A[1]!, A[2]!, c, n, h])
        else
          let some (_, l, _) := t.eq? | throwError "calls_framed: {t}"
          framed l.appArg!
      g.assign (← mkExpectedTypeHint h t)

end VG.AArch64.CallsFramedTactic

end
