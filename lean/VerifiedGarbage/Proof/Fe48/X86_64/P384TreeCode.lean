module

public import VerifiedGarbage.Proof.Fe48.X86_64.P384Tree
public import VerifiedGarbage.Proof.Fe48.X86_64.LinLoop
public import VerifiedGarbage.Proof.Fe48.X86_64.P384Loop

/-!
# The P-384 comb step's code computes its statements

The program of slots made from the comb step's statements (`slotProg`, `Impl/Fe48/X86_64/P384Tree.lean`) is checked
step by step against them: each slot is labelled with the variable it holds, and each step's operands are
the slots of its statement's variables. Then the slots hold what `run` gives those variables.
-/

@[expose] public section

namespace VG.Proof.Fe48.X86_64.P384Tree

open VG.Impl.Fe48.X86_64.P384Tree
open VG.Proof.Fe48.X86_64 (LTm PStep SumC pCode pVals evSF vals_mul vals_sqr)

/-! ## The program of slots -/

open VG.Impl.Fe48.X86_64 in
/-- A step of the generated program, as a step of `LinLoop`. -/
def toL (t : SlotProg.Tm) : LTm := ⟨t.i, t.j, t.c, t.s⟩

open VG.Impl.Fe48.X86_64 in
def toP : SlotProg.Step → PStep
  | .mul a b o => .mul a b o
  | .sqr a o => .sqr a o
  | .sum c => .sum ⟨c.ins, c.out, c.r, c.spec.map (·.map toL), c.is, c.ub⟩

open VG.Impl.Fe48.X86_64 in
theorem toP_code (al pS : Nat) (sq ml : List VG.X86_64.Instr) (s : SlotProg.Step) :
    (toP s).code al pS sq ml = s.code al pS sq ml := by
  cases s <;> rfl

/-! ## The check of the program against the statements -/

/-- A statement reads lanes below four of variables below `n`. -/
def stReads (n : Nat) : CSt → Bool
  | .lanes _ ls => ls.all fun l => l.all fun t => decide (t.1 < n) && decide (t.2.1 < 4)
  | .mul _ a b => decide (a < n) && decide (b < n)
  | .sqr _ a => decide (a < n)

/-- A lane's terms over the inputs of a sum are the statement's terms, over the variables that `L` labels its input
slots with. -/
def tmsOk (L : List (Option Nat)) (ins : List Nat) : List LTm → Sc → Bool
  | [], [] => true
  | a :: l, (v, j, c) :: l' => decide (a.i < ins.length) && L.getD (ins.getD a.i 0) none == some v && a.j == j &&
      a.c == c.natAbs && a.s == decide (c < 0) && tmsOk L ins l l'
  | _, _ => false

section
variable {m : Nat} [NeZero m]

/-- The slots labelled hold their variables' values after the statements `l`, variables before `n`. -/
def Inv (E₀ : Nat → Nat → Fin m) (n : Nat) (l : List CSt) (L : List (Option Nat)) (x : Nat → Nat → Fin m) : Prop :=
  ∀ q v, L.getD q none = some v → v < n ∧ ∀ k < 4, x q k = run E₀ l v k

theorem getD_set_opt {L : List (Option Nat)} {o : Nat} (ho : o < L.length) (y : Option Nat) (q : Nat) :
    (L.set o y).getD q none = if q = o then y else L.getD q none := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_set, List.getD_eq_getElem?_getD]
  by_cases e : q = o
  · subst e; rw [ite_eq_left rfl, ite_eq_left ho, ite_eq_left rfl]; rfl
  · rw [ite_eq_right (Ne.symm e), ite_eq_right e]

theorem evSF_tms (E : Nat → Nat → Fin m) (L : List (Option Nat)) (ins : List Nat) (x : Nat → Nat → Fin m)
    (hx : ∀ q v, L.getD q none = some v → ∀ k < 4, x q k = E v k) :
    ∀ (a : List LTm) (b : Sc), tmsOk L ins a b = true → (∀ t ∈ b, t.2.1 < 4) →
      evSF (fun i jj => x (ins.getD i 0) jj) a = scV E b
  | [], [], _, _ => rfl
  | t :: a, (v, j, c) :: b, h, hb => by
    simp only [tmsOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨-, hv⟩, hj⟩, hc⟩, hs⟩, h⟩ := h
    have hj4 : j < 4 := hb (v, j, c) List.mem_cons_self
    simp only [evSF, scV, icf, evSF_tms E L ins x hx a b h fun t ht => hb t (List.mem_cons_of_mem _ ht), hs, hc,
      hj, hx _ _ hv j hj4]
    cases decide (c < 0) <;> simp only [Bool.cond_false, Bool.cond_true] <;> grind
  | [], _ :: _, h, _ => by simp [tmsOk] at h
  | _ :: _, [], h, _ => by simp [tmsOk] at h

end

end VG.Proof.Fe48.X86_64.P384Tree
