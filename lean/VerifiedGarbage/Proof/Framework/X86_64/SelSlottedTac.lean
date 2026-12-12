module

public import VerifiedGarbage.Proof.Framework.X86_64.SelCalls
public meta import VerifiedGarbage.Proof.Framework.X86_64.SelCalls
public meta import Lean.Elab.Tactic.Basic
public meta import Lean.Elab.Tactic.ElabTerm

/-!
# Proving `SelSlotted` by walking the codes (x86-64)

`selSlotted using h₁, …, hₙ` proves `SelSlotted slots N off c c' c''`, as
`slotted` (`SlottedTac.lean`) proves `Slotted`: `c'` is `c` with some of its
calls made through selectors of slots, both terms of the same shape (a
function generic over its callees applied to the direct callees and to the
calls through the slots), and `c''`, the pruned code, may be left for the
tactic to find (a metavariable), which it then is: `c'` with each selector's
code `codeAt` replaced by `codeAtP`. Where `c` and `c'` are the same it closes
the goal by `SelSlotted.refl`; elsewhere it reduces both to their head
constructors and applies the constructor of `SelSlotted` that matches. A call
of `c` whose code is `prefixed n fs k b`, where `c'` loads a slot into `r11`
and calls a selector, is closed by `SelSlotted.sel` with the first slot of
`n`'s name whose offset is the load's, `fs[k]? = some (n, b)` by `rfl`, and
the facts `SelNames N fs` and `∀ q ∈ fs, q.2.all (!writesSp)` taken from the
terms `h₁, …, hₙ` (one of each for every list of candidates the code calls
through), so that the kernel checks each once, not at every call site.
Nothing it does is trusted: the kernel checks the proof it builds.
-/

public meta section

namespace VG.X86_64.SelSlottedTac

open Lean Meta Elab Tactic

/-- The elements of the list `e`, reduced. -/
partial def listElems (e : Expr) : MetaM (Array Expr) := do
  match (← whnf e).getAppFnArgs with
  | (``List.cons, #[_, a, as]) => return #[a] ++ (← listElems as)
  | (``List.nil, _) => return #[]
  | _ => throwError "selSlotted: not a list of known length:{indentExpr e}"

/-- A proof of `x ∈ l`, the list `l` having `x` at index `i`. -/
def memAt (x l : Expr) (i : Nat) : MetaM Expr := do
  let ty ← mkAppM ``Membership.mem #[l, x]
  let m ← mkFreshExprSyntheticOpaqueMVar ty
  let mut g := m.mvarId!
  for _ in [0:i] do
    let gs ← g.apply (← mkConstWithFreshMVarLevels ``List.Mem.tail)
    let some g' := gs.find? (fun _ => true) | throwError "selSlotted: List.Mem.tail"
    g := g'
  let gs ← g.apply (← mkConstWithFreshMVarLevels ``List.Mem.head)
  unless gs.isEmpty do throwError "selSlotted: List.Mem.head"
  instantiateMVars m

/-- The first of the facts `hs` whose type is `ty`. -/
def findFact (hs : Array Expr) (ty : Expr) (what : String) : MetaM Expr := do
  for h in hs do
    if ← isDefEq (← inferType h) ty then return h
  throwError "selSlotted: no fact given of {what}:{indentExpr ty}"

/-- The arguments `n`, `fs`, `k`, `b` of `prefixed n fs k b`, if `e` is one. -/
def prefixedArgs? (e : Expr) : MetaM (Option (Expr × Expr × Expr × Expr)) := do
  let e ← instantiateMVars e
  match e.getAppFnArgs with
  | (``VG.Impl.Select.X86_64.prefixed, #[n, fs, k, b]) => return some (n, fs, k, b)
  | _ =>
    -- A definition that unfolds to one, at its head.
    match ← unfoldDefinition? e with
    | some e' => match e'.getAppFnArgs with
      | (``VG.Impl.Select.X86_64.prefixed, #[n, fs, k, b]) => return some (n, fs, k, b)
      | _ => return none
    | none => return none

/-- Proves the goal `g`, `SelSlotted slots N off c c' c''`. -/
partial def go (hs : Array Expr) (g : MVarId) : MetaM Unit := g.withContext do
  let ty ← instantiateMVars (← g.getType)
  let (``VG.X86_64.SelSlotted, #[slots, N, off, c, c', _]) := ty.getAppFnArgs
    | throwError "selSlotted: not a SelSlotted goal:{indentExpr ty}"
  let close (e : Expr) : MetaM Unit := do
    unless ← isDefEq (← inferType e) ty do throwError "selSlotted: no match for{indentExpr ty}"
    g.assign e
  if c == c' then
    close (← mkAppOptM ``SelSlotted.refl #[slots, N, off, c])
    return
  let rc ← whnf c
  let rc' ← whnf c'
  if rc == rc' then
    close (← mkAppOptM ``SelSlotted.refl #[slots, N, off, c])
    return
  let sub (a a' : Expr) (o : Expr := off) : MetaM Expr := do
    let a'' ← mkFreshExprMVar (← inferType a)
    let m ← mkFreshExprSyntheticOpaqueMVar
      (mkAppN (mkConst ``VG.X86_64.SelSlotted) #[slots, N, o, a, a', a''])
    go hs m.mvarId!
    instantiateMVars m
  match rc.getAppFnArgs, rc'.getAppFnArgs with
  | (``VG.Code.call, #[_, _, n, body]), (``VG.Code.seq, #[_, _, _, cl]) =>
    -- A call through the selector of a slot.
    let some (n₀, fs, k, b) ← prefixedArgs? body
      | throwError "selSlotted: a call whose code is not `prefixed`, against a slot's call:{indentExpr rc}"
    unless ← isDefEq n n₀ do throwError "selSlotted: `prefixed` of another name in the call of{indentExpr n}"
    let (``VG.Code.call, #[_, _, sel, _]) := (← whnf cl).getAppFnArgs
      | throwError "selSlotted: no call of a selector in{indentExpr rc'}"
    let hk ← mkEqRefl (← mkAppM ``GetElem?.getElem? #[fs, k])
    let hnames ← findFact hs (← mkAppM ``VG.X86_64.SelNames #[N, fs]) "SelNames"
    let es ← listElems slots
    for h : i in [0:es.size] do
      let p ← whnf es[i]
      let (``Prod.mk, #[_, _, j, nm]) := p.getAppFnArgs | continue
      unless ← isDefEq nm n do continue
      let mem ← memAt (← mkAppM ``Prod.mk #[j, n]) slots i
      -- The fact about the candidates' stack-pointer writes, by its type.
      let spTy ← do
        let e ← mkAppOptM ``SelSlotted.sel #[slots, N, off, j, k, n, sel, fs, b, mem, hk, hnames]
        let .forallE _ t _ _ ← whnf (← inferType e) | throwError "selSlotted: SelSlotted.sel's type"
        pure t
      let hsp ← findFact hs spTy "the candidates' stack-pointer writes"
      let e ← mkAppOptM ``SelSlotted.sel #[slots, N, off, j, k, n, sel, fs, b, mem, hk, hnames, hsp]
      if ← isDefEq (← inferType e) ty then
        g.assign e
        return
    throwError "selSlotted: no slot for the call of{indentExpr n}\nin{indentExpr rc'}"
  | (``VG.Code.seq, #[_, _, a, b]), (``VG.Code.seq, #[_, _, a', b']) =>
    close (← mkAppM ``SelSlotted.seq #[← sub a a', ← sub b b'])
  | (``VG.Code.ite, #[_, _, k, t, e]), (``VG.Code.ite, #[_, _, _, t', e']) =>
    close (← mkAppM ``SelSlotted.ite #[k, ← sub t t', ← sub e e'])
  | (``VG.Code.loop, #[_, _, b, k]), (``VG.Code.loop, #[_, _, b', _]) =>
    close (← mkAppM ``SelSlotted.loop #[k, ← sub b b'])
  | (``VG.Code.call, #[_, _, n, b]), (``VG.Code.call, #[_, _, n', b']) =>
    close (← mkAppM ``SelSlotted.call #[n, n', ← sub b b' (← mkAppM ``HAdd.hAdd #[off, mkNatLit 8])])
  | (``VG.Code.frame, #[_, _, i, b, j]), (``VG.Code.frame, #[_, _, _, b', _]) =>
    let o ← mkAppM ``HAdd.hAdd #[off, ← mkAppM ``VG.X86_64.Instr.frameBytes #[i]]
    close (← mkAppM ``SelSlotted.frame #[i, j, ← sub b b' o])
  | _, _ => throwError "selSlotted: the codes differ:{indentExpr rc}\nand{indentExpr rc'}"

/-- Proves `SelSlotted slots N off c c' c''`, `c'` being `c` with some calls
made through selectors of `slots` (see the module docs), with the facts
`h₁, …` of each list of candidates. -/
elab "selSlotted" " using " hs:term,* : tactic => do
  let hs ← hs.getElems.mapM fun h => Tactic.elabTerm h none
  liftMetaFinishingTactic (go hs)

end VG.X86_64.SelSlottedTac
