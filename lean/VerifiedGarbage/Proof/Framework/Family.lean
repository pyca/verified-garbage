module

public meta import Lean.Elab.Tactic.Basic

/-!
# One check of every member of a family

The functions of a family (the parameter sets of ML-DSA, a loop's steps, the variants a
flag chooses) share most of their code. The kernel evaluates what they share once if one
goal states the fact of them all, and once for each member if each has a goal of its own,
as in `rcases h with rfl | rfl | rfl <;> lit_decide`.
-/

public meta section

namespace VG.Family

open Lean Meta Elab Tactic

/-- `family_decide (cases a <;> cases b) => lit_decide` proves the goals that the first
tactic leaves by one call of the second, on their conjunction. No goal may
mention a variable. -/
syntax (name := familyDecide) "family_decide " "(" tacticSeq ")" " => " tactic : tactic

/-- `p₁ ∧ … ∧ pₙ`, and the proofs of each `pᵢ` from one of it. -/
def conj : List Expr → Expr × (Expr → List Expr)
  | [] => (mkConst ``True, fun _ => [])
  | [p] => (p, fun h => [h])
  | p :: ps =>
    let (q, f) := conj ps
    (mkAnd p q, fun h => mkApp3 (mkConst ``And.left) p q h :: f (mkApp3 (mkConst ``And.right) p q h))

@[tactic familyDecide] def evalFamilyDecide : Tactic := fun stx => do
  let g ← getMainGoal
  let gs ← evalTacticAt stx[2] g
  let ps ← gs.mapM fun g => do
    let p ← instantiateMVars (← g.getType)
    if p.hasFVar || p.hasMVar then throwError "family_decide: the goal mentions a variable: {p}"
    return p.consumeMData
  let ds := ps.eraseDups
  let (q, f) := conj ds
  let h ← withLCtx {} {} (mkFreshExprSyntheticOpaqueMVar q)
  let rest ← evalTacticAt stx[5] h.mvarId!
  unless rest.isEmpty do throwError "family_decide: goals are left: {goalsToMessageData rest}"
  let hs := f (← instantiateMVars h)
  for (g, p) in gs.zip ps do
    g.assign hs[ds.idxOf p]!
  replaceMainGoal []

end VG.Family

end
