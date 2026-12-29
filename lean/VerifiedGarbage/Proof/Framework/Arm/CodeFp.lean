module

public import VerifiedGarbage.Proof.Framework.Arm.FpSafe
public import VerifiedGarbage.Proof.Framework.Arm.KeepFp
public import VerifiedGarbage.Proof.Framework.Lit
public meta import VerifiedGarbage.Proof.Framework.Lit
public import VerifiedGarbage.Impl.ICall
public meta import Lean

/-!
# `noFp` of code generic over functions it calls, and `fpOk` of a generic block (ARMv7)

`code_fp` proves that code does not write `r11` (`noFp`) from its shape and
from hypotheses that the functions it is generic over do not, a table's
functions among them: what depends on no variable is evaluated, and none of
the variables' code is.
-/

-- separate module: the tactic, for the proofs over tables of functions.

@[expose] public section

namespace VG.Arm

theorem noFp_icalls {i : Instr} (hi : clobbers i .r11 = false) :
    ∀ {ts : List (String × Prog isa)}, (∀ p ∈ ts, noFp p.2 = true) → noFp (Code.icalls i ts) = true
  | [], _ => rfl
  | (f, b) :: ts, h => by
    show ((!clobbers i .r11 && noFp b) && noFp (Code.icalls i ts)) = true
    rw [hi, h _ List.mem_cons_self, noFp_icalls hi fun p hp => h p (List.mem_cons_of_mem _ hp)]; rfl

theorem noFp_icall {i : Instr} {f : String} {b n : Prog isa} (hi : clobbers i .r11 = false)
    (hb : noFp b = true) (hn : noFp n = true) : noFp (.icall i f b n) = true := by
  show ((!clobbers i .r11 && noFp b) && noFp n) = true
  rw [hi, hb, hn]; rfl

theorem all_append {p : Instr → Bool} {a b : List Instr} (ha : a.all p = true) (hb : b.all p = true) :
    (a ++ b).all p = true := by rw [List.all_append, ha, hb]; rfl

theorem all_cons {p : Instr → Bool} {i : Instr} {is : List Instr} (hi : p i = true) (hs : is.all p = true) :
    (i :: is).all p = true := by rw [List.all_cons, hi, hs]; rfl

theorem all_flatMap {α : Type} {p : Instr → Bool} {l : List α} {f : α → List Instr}
    (h : ∀ x, (f x).all p = true) : (l.flatMap f).all p = true := by
  rw [List.all_flatMap]; exact List.all_eq_true.mpr fun x _ => h x

theorem all_flatMap_cons {α : Type} {p : Instr → Bool} {x : α} {l : List α} {f : α → List Instr}
    (hx : (f x).all p = true) (hl : (l.flatMap f).all p = true) : ((x :: l).flatMap f).all p = true := by
  rw [List.flatMap_cons]; exact all_append hx hl

theorem all_map {α : Type} {p : Instr → Bool} {l : List α} {f : α → Instr} (h : ∀ x, p (f x) = true) :
    (l.map f).all p = true := by
  rw [List.all_map]; exact List.all_eq_true.mpr fun x _ => h x

theorem all_map_cons {α : Type} {p : Instr → Bool} {x : α} {l : List α} {f : α → Instr}
    (hx : p (f x) = true) (hl : (l.map f).all p = true) : ((x :: l).map f).all p = true := by
  rw [List.map_cons]; exact all_cons hx hl

theorem noFp_if {c : Prop} [Decidable c] {a b : Prog isa} (ha : noFp a = true) (hb : noFp b = true) :
    noFp (if c then a else b) = true := by split <;> with_reducible assumption

theorem all_ite {p : Instr → Bool} {c : Prop} [Decidable c] {a b : List Instr} (ha : a.all p = true)
    (hb : b.all p = true) : (if c then a else b).all p = true := by split <;> with_reducible assumption

open Lean Meta in
/-- The code `c` with its definitions unfolded until its head is one of
`Code`'s constructors, `Code.icalls`, one of `stop` or a variable. -/
meta partial def codeHead (c : Expr) (stop : List Name := []) : MetaM Expr := do
  let c := (← instantiateMVars c).headBeta
  let f := c.getAppFn
  if f.isFVar || c.isAppOf ``Code.icalls then return c
  if let some n := f.constName? then
    if n == ``Code.block || n == ``Code.seq || n == ``Code.ite || n == ``Code.loop ||
        n == ``Code.call || n == ``Code.frame || n == ``Code.icall || n == ``ite || stop.contains n then return c
  match ← unfoldDefinition? c with
  | some c' => codeHead c' stop
  | none =>
    let c' ← whnfCore c
    if c' == c then return c else codeHead c' stop

open Lean Meta in
/-- The instructions `c` with their definitions unfolded until their head is
one that a lemma above is about. -/
meta partial def blockHead (c : Expr) : MetaM Expr := do
  let c := (← instantiateMVars c).headBeta
  if let some n := c.getAppFn.constName? then
    if [``List.cons, ``List.nil, ``HAppend.hAppend, ``List.flatMap, ``List.map, ``ite].contains n then return c
  match ← unfoldDefinition? c with
  | some c' => blockHead c'
  | none =>
    let c' ← whnfCore c
    if c' == c then return c else blockHead c'

open Lean Meta in
/-- The constant at the head of the code or instructions that the equation `e` is about. -/
meta def subject? (e : Expr) : Option Name := do
  let (_, l, _) ← e.cleanupAnnotations.eq?
  guard l.isApp
  (if l.isAppOfArity ``List.all 3 then l.appFn!.appArg! else l.appArg!).getAppFn.constName?

open Lean Meta in
/-- Closes `g` with a hypothesis, or with one that holds for any parameters
and is about the same definition as `g`. -/
meta def byHyp (g : MVarId) : MetaM Bool := g.withContext do
  if (← observing? (withReducible g.assumption)).isSome then return true
  let some n := subject? (← instantiateMVars (← g.getType)) | return false
  for d in ← getLCtx do
    let t ← instantiateMVars d.type
    if !d.isImplementationDetail && t.isForall && subject? t.getForallBody == some n then
      if (← observing? (do unless (← g.apply d.toExpr).isEmpty do failure)).isSome then return true
  return false

open Lean Meta Elab Tactic in
/-- Proves `is.all p = true` by the shape of the instructions `is`: a variable's are a hypothesis. -/
meta partial def blockFp (g : MVarId) : TacticM Unit := do
  let (_, g) ← g.intros
  g.withContext do
  let run (g : MVarId) (stx : TacticM Syntax) : TacticM (List MVarId) := do
    setGoals [g]; evalTactic (← stx); getGoals
  let tgt := (← instantiateMVars (← g.getType)).cleanupAnnotations
  let some (_, l, r) := tgt.eq? | throwTacticEx `code_fp g
  if ← byHyp g then return
  unless l.isAppOfArity ``List.all 3 do
    let _ ← run g `(tactic| exact rfl)
    return
  let c ← blockHead l.appFn!.appArg!
  let g ← g.replaceTargetDefEq (← mkEq (mkApp (mkApp l.appFn!.appFn! c) l.appArg!) r)
  let gs ← match c.getAppFn.constName? with
    | some ``List.nil => run g `(tactic| exact rfl)
    | some ``List.cons => run g `(tactic| apply all_cons)
    | some ``HAppend.hAppend => run g `(tactic| apply all_append)
    -- For every element if that will do, else for each element of the list.
    | some ``List.flatMap =>
      if (← observing? (do for g in ← run g `(tactic| apply all_flatMap) do blockFp g)).isSome then return
      run g `(tactic| first | exact rfl | apply all_flatMap_cons)
    | some ``List.map =>
      if (← observing? (do for g in ← run g `(tactic| apply all_map) do blockFp g)).isSome then return
      run g `(tactic| first | exact rfl | apply all_map_cons)
    | some ``ite => run g `(tactic| apply all_ite)
    | _ => run g `(tactic| split)
  for g in gs do blockFp g

/-- Code that leaves the frame pointer to frame records does not write `r11`. -/
theorem noFp_of_fpOk {c : Prog isa} (h : fpOk c = true) : noFp c = true := by
  rw [fpOk, Code.allInstrs_eq, List.all_eq_true] at h
  exact noFp_of_instrs fun i hi => Instr.leavesFpK_clobbers (h i hi)

/-- `fpOk` of a block, by the shape of its instructions. -/
theorem fpOk_of_all {is : List Instr} (h : is.all Instr.leavesFpK = true) : fpOk (.block is) = true :=
  fpOk_block (List.all_eq_true.mp h)

/-- Proves `fpOk (.block is) = true`: by evaluation, or by the shape of `is` if it depends on variables. -/
elab "block_fp" : tactic => do
  let g ← Lean.Elab.Tactic.getMainGoal
  let t ← Lean.instantiateMVars (← g.getType)
  unless t.hasFVar || t.hasMVar do
    Lean.Elab.Tactic.evalTactic (← `(tactic| lit_decide))
    return
  for g in ← g.apply (Lean.mkConst ``fpOk_of_all) do blockFp g
  Lean.Elab.Tactic.setGoals []

open Lean Meta Elab Tactic in
/-- One step of a proof of `pred c = true` by `c`'s shape, on the goal `g`: the goals it leaves. The lemma about
each of `Code`'s constructors is named after `pred` (`pred_seq`). -/
meta def shapeStep (pred : Name) (g : MVarId) : TacticM (List MVarId) := g.withContext do
  let tgt := (← instantiateMVars (← g.getType)).cleanupAnnotations
  let some (_, l, _) := tgt.eq? | return [g]
  unless l.isAppOfArity pred 1 do return [g]
  let c := l.appArg!
  let run (stx : TacticM Syntax) : TacticM (List MVarId) := do
    setGoals [g]; evalTactic (← stx); getGoals
  if ← byHyp g then return []
  unless c.hasFVar || c.hasMVar do return ← run `(tactic| lit_decide)
  let c ← codeHead c
  let g' ← g.replaceTargetDefEq (← mkEq (mkApp (mkConst pred) c) (mkConst ``Bool.true))
  let run (stx : TacticM Syntax) : TacticM (List MVarId) := do
    setGoals [g']; evalTactic (← stx); getGoals
  let lem (k : String) := mkIdent (pred.appendAfter ("_" ++ k))
  if c.isAppOf ``Code.icalls then
    return ← run `(tactic| first
      | exact noFp_icalls rfl (by with_reducible assumption)
      | refine noFp_icalls rfl (List.forall_mem_singleton.2 ?_))
  match c.getAppFn.constName? with
  | some ``Code.block => do
      for g in ← run `(tactic| apply $(lem "block")) do blockFp g
      return []
  | some ``Code.seq => run `(tactic| apply $(lem "seq"))
  | some ``Code.ite => run `(tactic| apply $(lem "ite"))
  | some ``Code.loop => run `(tactic| apply $(lem "loop"))
  | some ``Code.call => run `(tactic| apply $(lem "call"))
  | some ``Code.frame => run `(tactic| refine $(lem "frame") rfl ?_ rfl)
  | some ``ite => run `(tactic| apply $(lem "if"))
  | some ``Code.icall => run `(tactic| refine noFp_icall rfl ?_ ?_)
  | _ => run `(tactic| with_reducible assumption)

open Lean Meta Elab Tactic in
/-- Proves every goal `pred c = true` by `shapeStep`. -/
meta def shapeTac (pred : Name) : TacticM Unit := do
  let mut todo ← getGoals
  let mut rest := []
  while !todo.isEmpty do
    let g := todo.head!
    todo := todo.tail!
    let gs ← shapeStep pred g
    if gs == [g] then rest := rest ++ [g] else todo := gs ++ todo
  setGoals rest

/-- Proves `noFp c = true` by `c`'s shape: a part that depends on no variable
is evaluated, code that is a variable (or a field of one) is a hypothesis
`noFp _ = true`, for any parameters, and an indirect call of a table's functions `ts` a
hypothesis `∀ p ∈ ts, noFp p.2 = true` (or of its one function's code). -/
elab "code_fp" : tactic => shapeTac ``noFp

end VG.Arm
