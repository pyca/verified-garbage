module

public import VerifiedGarbage.Proof.Framework.TaintSum
public meta import VerifiedGarbage.Proof.Framework.TaintSum
public meta import Lean.Elab.Tactic.Basic
public meta import Lean.Meta.Eval

/-!
# `taint_decide`, for code that has the same function several times

`taint_decide_shared` proves what `taint_decide` does, with a hint that enters the code that the program
has more than once (a function that it calls, or the code of one inlined) with the same taint each time,
where the analysis still succeeds: the kernel then analyses that code once, and looks the result up after.
The search costs a few more passes of compiled code, so it is only for checks where that wins (15
products in a P-384 signature).
-/

@[expose] public section

namespace VG

namespace Taint

variable {M : ISA} (A : Taint M)

/-- How many instructions `c` has. -/
def codeSize : Prog M → Nat
  | .block is => is.length
  | .seq a b | .ite _ a b | .icall _ _ a b => codeSize a + codeSize b
  | .loop b _ | .call _ b | .frame _ b _ => codeSize b

/-- The parts of `c` of at least 64 instructions that a `mid` of its hint comes before: those that start at the
second part of a `seq` (`top`: whether `c` does). -/
def sharedParts : Bool → Prog M → List (Prog M × Nat) → List (Prog M × Nat)
  | top, c, acc =>
    let n := codeSize c
    if n < 64 then acc else
    let acc := if top then (c, n) :: acc else acc
    match c with
    | .seq a b => sharedParts top a (sharedParts true b acc)
    | .ite _ a b => sharedParts false a (sharedParts false b acc)
    | .loop b _ | .call _ b | .frame _ b _ => sharedParts false b acc
    | _ => acc

/-- The code that a hint enters with shared taints: its size, and the taint for each loop it is in (one for all
would forget, in a loop, what is public only there). -/
abbrev Shares := List (Prog M × Nat × List (Nat × A.T))

/-- The code that `c` has more than once (by `same`), what costs most first, but what is only inside
such code, and what is little of `c`. -/
def sharesOf (same : Prog M → Prog M → Bool) (c : Prog M) : Shares A :=
  let groups := (sharedParts true c []).foldl (init := ([] : List (Prog M × Nat × Nat))) fun r (c, n) =>
    match r.findIdx? fun (c', n', _) => n' == n && same c c' with
    | some i => r.modify i fun (c, n, k) => (c, n, k + 1)
    | none => (c, n, 1) :: r
  let cost := fun (g : Prog M × Nat × Nat) => g.2.1 * (g.2.2 - 1)
  let groups := (groups.filter fun g => codeSize c < 30 * cost g).mergeSort fun a b => cost b ≤ cost a
  let groups := groups.foldl (init := []) fun ks g =>
    if ks.any fun (k : Prog M × Nat × Nat) =>
      g.2.2 ≤ k.2.2 * ((sharedParts false k.1 []).filter fun p => p.2 == g.2.1 && same g.1 p.1).length then ks else ks ++ [g]
  groups.map fun g => (g.1, g.2.1, [])

/-- The search's state: the taints to enter shared code with, those found by this pass, and whether one of the first
did not hold where the code is entered. -/
structure ShareState where
  old : Shares A
  new : Shares A
  miss : Bool := false

/-- `τs`, with what is public in `τ` too for the loop `l`. -/
def meetAt (l : Nat) (τ : A.T) : List (Nat × A.T) → List (Nat × A.T)
  | [] => [(l, τ)]
  | (k, σ) :: r => if k == l then (k, A.meet σ τ) :: r else (k, σ) :: meetAt l τ r

/-- The first shared code that `c` starts with, `c` itself first. -/
def shareIdx? (same : Prog M → Prog M → Bool) (t : Shares A) : Prog M → Option Nat
  | .seq a b => at' (.seq a b) <|> shareIdx? same t a
  | c => at' c
where
  at' (c : Prog M) : Option Nat :=
    let n := codeSize c
    t.findIdx? fun (c', n', _) => n' == n && same c c'

/-- The taint to enter `c` with, in the loop `l`, from `τ`. -/
def shareAt (same : Prog M → Prog M → Bool) (l : Nat) (τ : A.T) (c : Prog M) : StateM (ShareState A) A.T := do
  let s ← get
  let some i := shareIdx? A same s.old c | return τ
  let σ := s.old[i]?.bind fun (_, _, r) => r.lookup l
  let hit := σ.any (A.le · τ)
  let τ' := if hit then σ.getD τ else τ
  set { s with new := s.new.modify i fun (c, n, r) => (c, n, meetAt A l τ' r), miss := s.miss || !hit }
  return τ'

/-- `hintFrom`, entering shared code with the taints of the state (`l`: the loop that the code is in, `p`: where in
the program it is). -/
def hintShare (same : Prog M → Prog M → Bool) (chunkSize l p : Nat) :
    Option (Hint A.T) → A.T → Prog M → StateM (ShareState A) (Option (A.T × Hint A.T))
  | _, τ, .block is => return (blockHint A chunkSize τ is is.length).map fun (τ', ms) => (τ', .block ms chunkSize)
  | g, τ, .seq c₁ c₂ => do
    let some (τ₁, h₁) ← hintShare same chunkSize l (3 * p) (Hint.kid₁ g) τ c₁ | return none
    let τ₁ ← shareAt A same l τ₁ c₂
    let some (τ₂, h₂) ← hintShare same chunkSize l (3 * p + 1) (Hint.kid₂ g) τ₁ c₂ | return none
    return some (τ₂, .seq τ₁ h₁ h₂)
  | g, τ, .ite _ t e => do
    let some (τ₁, h₁) ← hintShare same chunkSize l (3 * p) (Hint.kid₁ g) τ t | return none
    let some (τ₂, h₂) ← hintShare same chunkSize l (3 * p + 1) (Hint.kid₂ g) τ e | return none
    return some (A.meet τ₁ τ₂, .ite h₁ h₂)
  | g, τ, .loop body c =>
    go c (hintShare same chunkSize p (3 * p + 2) · · body) (2 * loopFuel) (Hint.kid₁ g) (Hint.start A.meet τ g)
  | g, τ, .call _ body => do
    let some τ₁ := A.call τ | return none
    let some (τ₂, h) ← hintShare same chunkSize l (3 * p + 2) (Hint.kid₁ g) τ₁ body | return none
    return (A.ret τ₂).map (·, .call h)
  | g, τ, .frame i body j => do
    let some τ₁ := A.push τ i | return none
    let some (τ₂, h) ← hintShare same chunkSize l (3 * p + 2) (Hint.kid₁ g) τ₁ body | return none
    return (A.pop τ₂ j).map (·, .frame h)
  | _, _, .icall .. => return none
where
  go (c : M.Cond) (body : Option (Hint A.T) → A.T → StateM (ShareState A) (Option (A.T × Hint A.T))) :
      Nat → Option (Hint A.T) → A.T → StateM (ShareState A) (Option (A.T × Hint A.T))
    | 0, _, _ => return none
    | n + 1, g, σ => do
      let s ← get
      let some (σ', h) ← body g σ | return none
      if A.le σ σ' && A.condPub σ' c then return some (σ', .loop σ h)
      set s
      go c body n (some h) (A.meet σ σ')

/-- The hint of a pass that enters shared code with the taints the last one found, repeated (at most `n`
times) while one of them does not hold, if it ends with as much public as `τ'`. -/
def shareLoop (same : Prog M → Prog M → Bool) (chunkSize : Nat) (τ τ' : A.T) (c : Prog M) :
    Nat → Shares A → Option (Hint A.T)
  | 0, _ => none
  | n + 1, t =>
    let (r, s) := (hintShare A same chunkSize 0 1 none τ c).run ⟨t, t, false⟩
    match r with
    | none => none
    | some (τ₁, h) => if A.le τ' τ₁ then (if s.miss then (shareLoop same chunkSize τ τ' c n s.new).getD h else h) else none

/-- `hintOfSize`, entering code that `c` has more than once with the same taint where it can. -/
@[nospecialize] def hintSharedOfSize (same : Prog M → Prog M → Bool) (chunkSize : Nat) (τ : A.T) (c : Prog M) : Hint A.T :=
  let t := sharesOf A same c
  let (r, s) := (hintShare A same chunkSize 0 1 none τ c).run ⟨t, t, false⟩
  match r with
  | none => hintOfSize A chunkSize τ c
  | some (τ', h) => if t.isEmpty then h else (shareLoop A same chunkSize τ τ' c 3 s.new).getD h

end Taint

public meta section

open Lean Meta Elab Tactic in
/-- `taint_decide_shared`, with a hint for blocks of `chunkSize` instructions. -/
def taintDecideSharedAt (chunkSize : Expr) : TacticM Unit := do
  let g ← getMainGoal
  let some (_, lhs, _) := (← instantiateMVars (← g.getType)).eq?
    | throwError "taint_decide_shared: the goal is not an equation about `Taint.check A τ c h`"
  let some chk := lhs.find? (·.isAppOfArity ``Taint.check 5)
    | throwError "taint_decide_shared: the goal is not an equation about `Taint.check A τ c h`"
  let args := chk.getAppArgs
  let (m, a, τ, c, h) := (args[0]!, args[1]!, args[2]!, args[3]!, args[4]!)
  unless h.isMVar do throwError "taint_decide_shared: the hint is already given"
  let tT ← whnfD (mkApp2 (mkConst ``Taint.T) m a)
  let hint := mkAppN (mkConst ``Taint.hintSharedOfSize)
    #[← Taint.compiled m, a, ← TaintSum.bodyFn m, chunkSize, τ, c]
  let instT ← synthInstance (mkApp (mkConst ``ToExpr [0]) tT)
  h.mvarId!.assign (← unsafe VG.Lit.evalOnce Expr (mkConst ``Expr)
    (mkApp3 (mkConst ``Taint.Hint.toExprNS) tT instT hint))
  evalTactic (← `(tactic| lit_decide))

open Lean Elab Tactic in
/-- `taint_decide`, with a hint that enters code that the program has more than once with the same taint
each time, so that the kernel analyses it once (see the top of this file). -/
elab "taint_decide_shared" : tactic => do
  let saved ← saveState
  try taintDecideSharedAt (mkNatLit 1024)
  catch _ =>
    saved.restore
    taintDecideSharedAt (mkConst ``Taint.chunk)

end

end VG
