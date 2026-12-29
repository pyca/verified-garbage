module

public import VerifiedGarbage.TCB.Artifact
public meta import VerifiedGarbage.TCB.Artifact
public meta import Lean.Elab.Tactic.Basic

/-!
# The integer arguments that a contract's precondition holds of

For the tactics that prove `∃ s, k.pre s` by a state built from the integer
arguments (`x86_frame_sat`, `frame_sat`, `ppc_frame_sat`): of the candidates for
them, those not worth trying are dropped by evaluating the precondition alone, in
less than a millisecond each, where trying one elaborates a proof. The proof is
still the tactic's, which the kernel checks.
-/

public meta section

namespace VG.SatCands

open Lean Meta

/-- The words of the evaluated list `ws` of `ArgWord`s. -/
partial def words (ws : Expr) (out : Array Expr := #[]) : MetaM (Array Expr) := do
  match (← whnf ws).getAppFnArgs with
  | (``List.cons, #[_, w, ws]) => words ws (out.push (← whnf w))
  | _ => return out

/-- `p`, its head unfolded until it has a `Decidable` instance, and that. -/
def decidable? (p : Expr) : MetaM (Option Expr) := do
  let mut p := p
  for _ in [0:16] do
    p ← whnfCore p
    if let .some i ← trySynthInstance (mkApp (mkConst ``Decidable) p) then
      return some (mkApp2 (mkConst ``Decidable.decide) p i)
    let some p' ← unfoldDefinition? p | return none
    p := p'
  return none

/-- The candidates for the integers among the arguments (one for each argument
word, that of a pointer unused): none set, or one of them to a value that
preconditions fix (a key length, a number of rounds or a count), without those that
the precondition of the contract in `goal`, an application of `Sig.contract`, does
not hold of. -/
partial def candidates (goal : Expr) : MetaM (List (List Nat)) := do
  let some k := goal.find? (·.isAppOfArity ``Sig.contract 8) | throwError "no contract in {goal}"
  let args := k.getAppArgs
  let ws ← words (mkApp2 (mkConst ``Sig.words) args[2]! (← mkAppM ``Abi.ptrBits #[args[1]!]))
  let isInt := ws.map (·.isAppOf ``ArgWord.int)
  let cands := [] :: (List.range ws.size).flatMap fun p =>
    if isInt[p]! then [16, 10, 18, 12, 1, 32, 14, 24, 64].map fun v => List.replicate p 0 ++ [v] else []
  -- The precondition of any arguments and memory. One that reads memory is not evaluated.
  let rec go (i : Nat) (f : Expr) (xs : Array Expr) : MetaM (List (List Nat)) := do
    if i ≤ ws.size then
      let .forallE n t _ _ ← whnf (← inferType f) | return cands
      withLocalDeclD n t fun x => go (i + 1) (mkApp f x) (xs.push x)
    else
      let some d ← decidable? f.headBeta | return cands
      if d.containsFVar xs.back!.fvarId! then return cands
      cands.filterM fun c => do
        let vs := (ws.zipIdx.zip xs).map fun ((w, i), x) =>
          if isInt[i]! then mkApp2 (mkConst ``ArgWord.ofRaw) w
            (mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (mkNatLit (c.getD i 0)))
          else x
        return !(← withAtLeastTransparency .default <| whnf (d.replaceFVars (xs.extract 0 ws.size) vs)).isConstOf ``Bool.false
  go 0 args[3]! #[]

end VG.SatCands

end
