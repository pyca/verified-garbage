module

public import VerifiedGarbage.Proof.Framework.X86_64.SlotCalls
public meta import VerifiedGarbage.Proof.Framework.X86_64.SlotCalls
public meta import Lean.Elab.Tactic.Basic

/-!
# Proving `Slotted` by walking the two codes (x86-64)

`slotted` proves `Slotted slots off c c'` for code `c'` that is `c` with
some of its direct calls made through slots, where both are terms of the
same shape: the same definitions applied to different callees (a function
generic over a multiplication, applied to one that calls it directly and to
one that calls it through a slot). Where the two terms are the same it
closes the goal by `Slotted.refl`; elsewhere it reduces both to their head
constructors and applies the constructor of `Slotted` that matches, a call
of `c` made through a slot `c'` by `Slotted.slot` with the first slot of the
function's name whose offset is the instruction's. Nothing it does is
trusted: the kernel checks the proof it builds, of constructors of
`Slotted` whose indices reduce to the goal's codes.
-/

public meta section

namespace VG.X86_64.SlottedTac

open Lean Meta Elab Tactic

/-- The elements of the list `e`, reduced. -/
partial def listElems (e : Expr) : MetaM (Array Expr) := do
  match (← whnf e).getAppFnArgs with
  | (``List.cons, #[_, a, as]) => return #[a] ++ (← listElems as)
  | (``List.nil, _) => return #[]
  | _ => throwError "slotted: not a list of known length:{indentExpr e}"

/-- A proof of `x ∈ l`, the list `l` having `x` at index `i`. -/
def memAt (x l : Expr) (i : Nat) : MetaM Expr := do
  let ty ← mkAppM ``Membership.mem #[l, x]
  let m ← mkFreshExprSyntheticOpaqueMVar ty
  let mut g := m.mvarId!
  for _ in [0:i] do
    let gs ← g.apply (← mkConstWithFreshMVarLevels ``List.Mem.tail)
    let some g' := gs.find? (fun _ => true) | throwError "slotted: List.Mem.tail"
    g := g'
  let gs ← g.apply (← mkConstWithFreshMVarLevels ``List.Mem.head)
  unless gs.isEmpty do throwError "slotted: List.Mem.head"
  instantiateMVars m

/-- Proves the goal `g`, `Slotted slots off c c'`. -/
partial def go (g : MVarId) : MetaM Unit := g.withContext do
  let ty ← instantiateMVars (← g.getType)
  let (``Slotted, #[slots, off, c, c']) := ty.getAppFnArgs
    | throwError "slotted: not a Slotted goal:{indentExpr ty}"
  -- The type of `e` is the goal's but for codes reduced to their heads: the
  -- kernel checks that, once; unified here, codes would be unfolded again at
  -- every node above them.
  let close (e : Expr) : MetaM Unit := g.assign e
  if c == c' then
    close (← mkAppOptM ``Slotted.refl #[slots, off, c])
    return
  let rc ← whnf c
  let rc' ← whnf c'
  if rc == rc' then
    close (← mkAppOptM ``Slotted.refl #[slots, off, c])
    return
  let sub (a a' : Expr) (o : Expr := off) : MetaM Expr := do
    let m ← mkFreshExprSyntheticOpaqueMVar (mkApp4 (mkConst ``Slotted) slots o a a')
    go m.mvarId!
    instantiateMVars m
  match rc.getAppFnArgs, rc'.getAppFnArgs with
  | (``VG.Code.seq, #[_, _, a, b]), (``VG.Code.seq, #[_, _, a', b']) =>
    close (← mkAppM ``Slotted.seq #[← sub a a', ← sub b b'])
  | (``VG.Code.ite, #[_, _, k, t, e]), (``VG.Code.ite, #[_, _, _, t', e']) =>
    close (← mkAppM ``Slotted.ite #[k, ← sub t t', ← sub e e'])
  | (``VG.Code.loop, #[_, _, b, k]), (``VG.Code.loop, #[_, _, b', _]) =>
    close (← mkAppM ``Slotted.loop #[k, ← sub b b'])
  | (``VG.Code.call, #[_, _, n, b]), (``VG.Code.call, #[_, _, n', b']) =>
    close (← mkAppM ``Slotted.call #[n, n', ← sub b b' (← mkAppM ``HAdd.hAdd #[off, mkNatLit 8])])
  | (``VG.Code.frame, #[_, _, i, b, j]), (``VG.Code.frame, #[_, _, _, b', _]) =>
    let o ← mkAppM ``HAdd.hAdd #[off, ← mkAppM ``VG.X86_64.Instr.frameBytes #[i]]
    -- `Slotted` keeps only frames of a size known when emitted (`dynFrame` false).
    let hi ← mkEqRefl (mkConst ``Bool.false)
    close (← mkAppM ``Slotted.frame #[i, j, ← sub b b' o, hi])
  | (``VG.Code.call, #[_, _, n, b]), (``VG.Code.icall, #[_, _, _, _, _, _]) =>
    let es ← listElems slots
    for h : i in [0:es.size] do
      let p ← whnf es[i]
      let (``Prod.mk, #[_, _, j, nm]) := p.getAppFnArgs | continue
      unless ← isDefEq nm n do continue
      let mem ← memAt (← mkAppM ``Prod.mk #[j, n]) slots i
      let e ← mkAppOptM ``Slotted.slot #[slots, off, j, n, b, mem]
      if ← isDefEq (← inferType e) ty then
        g.assign e
        return
    throwError "slotted: no slot for the call of{indentExpr n}\nin{indentExpr rc'}"
  | _, _ => throwError "slotted: the codes differ:{indentExpr rc}\nand{indentExpr rc'}"

/-- Proves `Slotted slots off c c'`, `c'` being `c` with some direct calls made
through `slots`, both terms of the same shape (see the module docs). -/
elab "slotted" : tactic => liftMetaFinishingTactic go

end VG.X86_64.SlottedTac
