module

public import VerifiedGarbage.Proof.Framework.UnfoldStep
public meta import VerifiedGarbage.Proof.Framework.UnfoldStep
public import Lean.Elab.Tactic.Location
public meta import Lean.Elab.Tactic.Location

/-!
# Proofs about every instruction

A proof about every instruction of a target (`cases i <;> …`) runs its tactics once for each, so they must be cheap.

* `unfold_step f g at h ⊢` unfolds functions with a case for each instruction. `simp only [f]` tries the equation
  lemma of every case, at every instruction; `unfold_step` unfolds `f` and `g` where the arguments they match on are
  constructors, by reduction (`unfoldStep?`), and looks at each subterm once. It needs nothing declared for `f`, so that
  the file that defines `f` can use it, unlike a `dsimproc`.
* `Ends R (exec i s)` says that the state after an instruction, if it does not fault, satisfies `R`. The tactic `ends`
  reduces it to `R` of the state each path ends in, by the shape of the model's term (`if`, `Option.bind`, …),
  without splitting or rewriting hypotheses.
-/

public meta section

namespace VG

open Lean Meta Elab Tactic

/-- `e` with the applications of the definitions `fs` in it unfolded, where the first `match` of each, if any,
reduces; again in what they unfold to. -/
def unfoldSteps (fs : Array Name) (e : Expr) : MetaM Expr :=
  Meta.transform e (skipConstInApp := true) (pre := fun e => do
    let .const c _ := e.getAppFn | return .continue
    unless fs.contains c do return .continue
    let some e' ← withTransparency .all <| unfoldDefinition? e | return .continue
    match ← withTransparency .all <| reduceMatcher? e'.headBeta with
    | .reduced e'' => return .visit e''.headBeta
    | .notMatcher => return .visit e'.headBeta
    | _ => return .continue)

/-- `unfold_step f g at h ⊢` unfolds the definitions `f` and `g` on constructors (see above). It never fails. -/
elab "unfold_step" fs:(ppSpace colGt ident)* loc:(Parser.Tactic.location)? : tactic => do
  let fs ← fs.mapM fun f => do
    match f with
    | `($id:ident) => realizeGlobalConstNoOverloadWithInfo id
    | _ => throwUnsupportedSyntax
  withLocation (expandOptLocation (mkOptionalNode loc))
    (fun h => do
      let g ← getMainGoal
      g.withContext do
        let ty ← instantiateMVars (← h.getType)
        let ty' ← unfoldSteps fs ty
        unless ty' == ty do replaceMainGoal [← g.replaceLocalDeclDefEq h ty'])
    (do
      let g ← getMainGoal
      g.withContext do
        let ty ← instantiateMVars (← g.getType)
        let ty' ← unfoldSteps fs ty
        unless ty' == ty do replaceMainGoal [← g.replaceTargetDefEq ty'])
    (fun _ => pure ())

end VG

end

@[expose] public section

namespace VG

variable {S α : Type} {R : S → Prop}

/-- The state `o`, if there is one, satisfies `R`. -/
def Ends (R : S → Prop) (o : Option S) : Prop := ∀ s, o = some s → R s

namespace Ends

theorem ret {s : S} (h : R s) : Ends R (some s) := fun _ e => by cases e; exact h
theorem none : Ends R none := fun _ e => nomatch e
theorem ite {c : Prop} [Decidable c] {a b : Option S} (ha : c → Ends R a) (hb : ¬c → Ends R b) :
    Ends R (if c then a else b) := by
  split
  · exact ha ‹_›
  · exact hb ‹_›
/-- One state after another: the second is reached from one that satisfies `R`. -/
theorem seq {o : Option S} {f : S → Option S} (ho : Ends R o) (h : ∀ s, R s → Ends R (f s)) : Ends R (o.bind f) :=
  fun s' e => by obtain ⟨s, hs, e⟩ := Option.bind_eq_some_iff.mp e; exact h s (ho s hs) s' e
theorem mapSeq {o : Option S} {f : S → S} (ho : Ends R o) (h : ∀ s, R s → R (f s)) : Ends R (o.map f) :=
  fun s' e => by obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.mp e; exact h s (ho s hs)
theorem bind {o : Option α} {f : α → Option S} (h : ∀ x, Ends R (f x)) : Ends R (o.bind f) :=
  fun s' e => by obtain ⟨x, _, e⟩ := Option.bind_eq_some_iff.mp e; exact h x s' e
theorem map {o : Option α} {f : α → S} (h : ∀ x, R (f x)) : Ends R (o.map f) :=
  fun s' e => by obtain ⟨x, _, rfl⟩ := Option.map_eq_some_iff.mp e; exact h x

end Ends

/-- Reduces `Ends R o` to `R` of each state that `o` may be. -/
macro "ends" : tactic => `(tactic| repeat' first
  | with_reducible exact Ends.none
  | with_reducible refine Ends.ret ?_
  | with_reducible refine Ends.ite (fun _ => ?_) (fun _ => ?_)
  | with_reducible refine Ends.mapSeq ?_ (fun _ _ => ?_)
  | with_reducible refine Ends.seq ?_ (fun _ _ => ?_)
  | with_reducible refine Ends.map (fun _ => ?_)
  | with_reducible refine Ends.bind (fun _ => ?_))

end VG
