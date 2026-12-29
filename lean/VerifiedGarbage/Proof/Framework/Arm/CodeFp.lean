module

public import VerifiedGarbage.Proof.Framework.Arm.KeepFp
public import VerifiedGarbage.Proof.Framework.Lit
public meta import VerifiedGarbage.Proof.Framework.Lit
public import VerifiedGarbage.Impl.ICall
public meta import Lean

/-!
# `noFp` of code generic over functions it calls (ARMv7)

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

open Lean Meta Elab Tactic in
/-- Proves `is.all p = true` by the shape of the instructions `is`. -/
meta partial def blockFp (g : MVarId) : TacticM Unit := do
  let (_, g) ← g.intros
  g.withContext do
  let run (g : MVarId) (stx : TacticM Syntax) : TacticM (List MVarId) := do
    setGoals [g]; evalTactic (← stx); getGoals
  let tgt := (← instantiateMVars (← g.getType)).cleanupAnnotations
  let some (_, l, r) := tgt.eq? | throwTacticEx `code_fp g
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

open Lean Meta Elab Tactic in
/-- One step of `code_fp` on the goal `g`: the goals it leaves. -/
meta def codeFpStep (g : MVarId) : TacticM (List MVarId) := g.withContext do
  let tgt := (← instantiateMVars (← g.getType)).cleanupAnnotations
  let some (_, l, _) := tgt.eq? | return [g]
  unless l.isAppOfArity ``noFp 1 do return [g]
  let c := l.appArg!
  let run (stx : TacticM Syntax) : TacticM (List MVarId) := do
    setGoals [g]; evalTactic (← stx); getGoals
  if (← observing? (withReducible g.assumption)).isSome then return []
  unless c.hasFVar || c.hasMVar do return ← run `(tactic| lit_decide)
  let c ← codeHead c
  let g' ← g.replaceTargetDefEq (← mkEq (mkApp (mkConst ``noFp) c) (mkConst ``Bool.true))
  let run (stx : TacticM Syntax) : TacticM (List MVarId) := do
    setGoals [g']; evalTactic (← stx); getGoals
  if c.isAppOf ``Code.icalls then
    return ← run `(tactic| first
      | exact noFp_icalls rfl (by with_reducible assumption)
      | refine noFp_icalls rfl (List.forall_mem_singleton.2 ?_))
  match c.getAppFn.constName? with
  | some ``Code.block => do
      for g in ← run `(tactic| apply noFp_block) do blockFp g
      return []
  | some ``Code.seq => run `(tactic| apply noFp_seq)
  | some ``Code.ite => run `(tactic| apply noFp_ite)
  | some ``Code.loop => run `(tactic| apply noFp_loop)
  | some ``Code.call => run `(tactic| apply noFp_call)
  | some ``Code.frame => run `(tactic| refine noFp_frame rfl ?_ rfl)
  | some ``ite => run `(tactic| apply noFp_if)
  | some ``Code.icall => run `(tactic| refine noFp_icall rfl ?_ ?_)
  | _ => run `(tactic| with_reducible assumption)

/-- Proves `noFp c = true` by `c`'s shape: a part that depends on no variable
is evaluated, code that is a variable (or a field of one) is a hypothesis
`noFp _ = true`, and an indirect call of a table's functions `ts` a
hypothesis `∀ p ∈ ts, noFp p.2 = true` (or of its one function's code). -/
elab "code_fp" : tactic => do
  let mut todo ← Lean.Elab.Tactic.getGoals
  let mut rest := []
  while !todo.isEmpty do
    let g := todo.head!
    todo := todo.tail!
    let gs ← codeFpStep g
    if gs == [g] then rest := rest ++ [g] else todo := gs ++ todo
  Lean.Elab.Tactic.setGoals rest

end VG.Arm
