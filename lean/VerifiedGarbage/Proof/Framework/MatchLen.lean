module

public meta import Lean.Elab.Tactic.Basic
public meta import Lean.Elab.Tactic.ElabTerm
public meta import Lean.Meta.Tactic.Revert

/-!
# Naming the elements of a list of known length

A contract speaks of a list `vs` of argument words and of its length, and a
proof about one function names the words. `match vs, hlen with | [a, b, c], _ => …`
does it by a match as deep as the list is long, which Lean compiles anew at
every use: 0.15 s for eight arguments. `match_len vs, hlen with | [a, b, c], _ => …`
is an application of one theorem.
-/

@[expose] public section

namespace VG

universe u

/-- `p` of every list of length `n`, as a statement about its elements. -/
def EachLen {α : Type u} : Nat → (List α → Prop) → Prop
  | 0, p => p []
  | n + 1, p => ∀ a, EachLen n fun l => p (a :: l)

theorem EachLen.elim {α : Type u} : ∀ {n : Nat} {p : List α → Prop} (l : List α),
    l.length = n → EachLen n p → p l
  | 0, _, [], _, h => h
  | _ + 1, _, a :: l, e, h => EachLen.elim l (Nat.succ.inj e) (h a)

end VG

end

public meta section

namespace VG

open Lean Meta Elab Tactic

/-- `match_len l, h with | [a, b, c], _ => tac`: `tac` with the list variable `l`, whose length
`h : l.length = 3` gives, replaced by `[a, b, c]`. -/
syntax (name := matchLen) "match_len " ident ", " ident " with" ppDedent(ppLine) "| " "["
  (ident <|> hole),* "]" ", " "_" " => " tacticSeq : tactic

@[tactic matchLen] def evalMatchLen : Tactic := fun stx => do
  let `(tactic| match_len $l:ident, $h:ident with | [$xs,*], _ => $tac) := stx
    | throwUnsupportedSyntax
  let xs := xs.getElems
  let names := xs.toList.map fun x => if x.raw.isIdent then x.raw.getId else `x
  let g ← getMainGoal
  let rest ← getUnsolvedGoals
  let (new, deps) ← g.withContext do
    let lv ← getFVarId l
    let hv ← getFVarId h
    let ty ← whnfR (← lv.getType)
    let .app (.const ``List [u]) α := ty | throwErrorAt l "not a list"
    -- what mentions the list, but its length, is generalized with the goal
    let deps := (← collectForwardDeps #[.fvar lv] (preserveOrder := true)).filter fun d =>
      d != .fvar lv && d != .fvar hv
    let body ← mkForallFVars deps (← instantiateMVars (← g.getType))
    let len := mkApp2 (.const ``List.length [u]) α (.fvar lv)
    let n := mkNatLit names.length
    unless ← isDefEq (← hv.getType) (← mkEq len n) do
      throwErrorAt h "the length is not {names.length}"
    let nil := mkApp (.const ``List.nil [u]) α
    let ty ← withLocalDeclsD (names.toArray.map fun x => (x, fun _ => pure α)) fun as => do
      let xs := as.foldr (init := nil) fun a l => mkApp3 (.const ``List.cons [u]) α a l
      mkForallFVars as (body.replaceFVar (.fvar lv) xs)
    let m ← mkFreshExprSyntheticOpaqueMVar ty (← g.getTag)
    let p ← mkLambdaFVars #[.fvar lv] body
    g.assign (mkAppN (mkAppN (.const ``EachLen.elim [u]) #[α, n, p, .fvar lv, .fvar hv, m]) deps)
    let old := #[lv, hv] ++ deps.map (·.fvarId!)
    pure (← m.mvarId!.tryClearMany old, ← deps.mapM (·.fvarId!.getUserName))
  let g ← new.withContext do
    let (_, g) ← new.introN names.length names
    return (← g.introN deps.size deps.toList).2
  setGoals [g]
  closeUsingOrAdmit (evalTactic tac)
  setGoals (rest.drop 1)

end VG

end
