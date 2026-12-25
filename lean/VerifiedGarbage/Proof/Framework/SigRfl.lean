module

public import VerifiedGarbage.Proof.Framework.Registration
public meta import VerifiedGarbage.Proof.Framework.Registration
public meta import Lean

-- separate module: in `Proof/Framework/Registration.lean`, which almost every proof imports, it would rebuild them all

/-! # `sig_rfl`: a contract equal to its `Sig.contract` -/

public meta section

namespace VG.RegistrationTactics

open Lean Meta Elab Tactic

/-- Proves `c = Sig.contract …`, whose right-hand side may hold
metavariables, by unfolding the head of `c` until it is an application of
`Sig.contract` (as `of_sig` does), then `rfl`. -/
syntax (name := sigRfl) "sig_rfl" : tactic

elab_rules : tactic
  | `(tactic| sig_rfl) => do
    let g ← getMainGoal
    let ty ← instantiateMVars (← g.getType)
    let some (_, c, _) := ty.eq? | throwError "sig_rfl: the goal is not an equation: {ty}"
    let c' ← toSigContract c
    setGoals [← g.replaceTargetDefEq (ty.replace fun e => if e == c then some c' else none)]
    evalTactic (← `(tactic| exact rfl))

end VG.RegistrationTactics
