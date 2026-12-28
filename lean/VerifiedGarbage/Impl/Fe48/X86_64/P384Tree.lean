module

public import VerifiedGarbage.Impl.Fe48.X86_64.Lanes

/-!
# Formulas of trees of additions as programs of vectors

The formulas of crypto-notes' combs (note 2) on four lanes: each lane sums entries of the tables by a tree of chords over
common denominators (`levelF`, `chord`), and `others` brings the lanes' sums to one scale. Written as statements on vectors
of four field elements (`CSt`): linear combinations of at most three variables' lanes, and products and squares of
variables. The statements are listed latest first.

Nothing here is trusted: what the statements compute is proved from `run` (`Proof/Fe48/X86_64/P384Tree.lean`).
-/

@[expose] public section

namespace VG.Impl.Fe48.X86_64.P384Tree

open VG.Impl.Fe48.X86_64.Lanes (VE)

/-- A lane of a linear combination: terms (variable, lane, coefficient). -/
abbrev Sc := List (Nat × Nat × Int)

/-- A statement into variable `d`: lane `k` of `d` is the combination `ls[k]`; or the product of `a` and `b`; or the
square of `a`. -/
inductive CSt where
  | lanes (d : Nat) (ls : List Sc)
  | mul (d a b : Nat)
  | sqr (d a : Nat)
  deriving Repr, Inhabited

def CSt.d : CSt → Nat
  | .lanes d _ | .mul d .. | .sqr d _ => d

structure BS where
  next : Nat := 32
  body : List CSt := []

abbrev B := StateM BS

/-- A statement into a new variable. -/
def newSt (f : Nat → CSt) : B Nat := fun s => (s.next, { next := s.next + 1, body := f s.next :: s.body })

/-- The variables of a combination. -/
def varsOf (ls : List Sc) : List Nat := (ls.flatMap fun l => l.map (·.1)).eraseDups

/-- A combination into a new variable, of at most three variables: the first two variables' terms go into a variable
of their own first, while `f` lasts. -/
def lanesN : Nat → List Sc → B Nat
  | 0, ls => newSt (.lanes · ls)
  | f + 1, ls =>
    let vs := varsOf ls
    if vs.length ≤ 3 then newSt (.lanes · ls)
    else do
      let two := vs.take 2
      let t ← lanesN f (ls.map fun l => l.filter fun x => two.contains x.1)
      lanesN f ((List.range 4).map fun k =>
        let l := ls.getD k []
        (if l.any (fun x => two.contains x.1) then [(t, k, 1)] else []) ++ l.filter fun x => !two.contains x.1)

/-- `t` added to the combination: to the term of the same lane of the same variable, if any. -/
def addTm (t : Nat × Nat × Int) : Sc → Sc
  | [] => [t]
  | u :: l => if u.1 = t.1 ∧ u.2.1 = t.2.1 then (u.1, u.2.1, u.2.2 + t.2.2) :: l else u :: addTm t l

/-- A combination with one term for each lane of a variable, and none with a coefficient zero. -/
def merge (l : Sc) : Sc := (l.foldr addTm []).filter (·.2.2 != 0)

def lanes (ls : List Sc) : B Nat := lanesN 8 ((List.range 4).map fun k => merge (ls.getD k []))

/-- The lanes of a vector combination. -/
def perLane (ts : List (VE × Int)) : List Sc :=
  (List.range 4).map fun k => ts.filterMap fun (e, c) => (e.lane k).map fun (v, j) => (v, j, c)

def lin (ts : List (VE × Int)) : B Nat := lanes (perLane ts)

/-- A vector as a variable: a variable itself, or a combination made into one. -/
def asV (ts : List (VE × Int)) : B Nat :=
  match ts with
  | [(.var v, 1)] => pure v
  | _ => lin ts

def mul (a b : List (VE × Int)) : B Nat := do
  let x ← asV a; let y ← asV b; newSt (.mul · x y)
def sqr (a : List (VE × Int)) : B Nat := do
  let x ← asV a; newSt (.sqr · x)
def mulE (a b : VE) : B Nat := mul [(a, 1)] [(b, 1)]

def V (v : Nat) : List (VE × Int) := [(.var v, 1)]
def sc (k : Int) (a : List (VE × Int)) : List (VE × Int) := a.map fun (e, c) => (e, k * c)

structure Pt where
  x : Nat
  n : Nat
  deriving Inhabited

def xApart (a b : Pt) : List (VE × Int) := [(.var b.x, 1), (.var a.x, -1)]

/-- The rise, times `l` if any. -/
def riseBy (rise : List (VE × Int)) : Option Nat → B Nat
  | some l => mul rise (V l)
  | none => lin rise

/-- −(a + b) at the new scale. -/
def chord (a b : Pt) (l : Option Nat) (q2 q3 : Nat) : B Pt := do
  let w ← mul [(.var a.x, 1), (.var b.x, 1)] (V q2)
  let s ← riseBy [(.var b.n, 1), (.var a.n, -1)] l
  let ss ← sqr (V s)
  let X ← lin [(.var ss, 1), (.var w, -1)]
  let st ← mul (V s) [(.var X, 2), (.var w, -1)]
  let nq ← mul [(.var a.n, 1), (.var b.n, 1)] (V q3)
  let N ← lin [(.var st, 1), (.var nq, 1)]
  return ⟨X, N⟩

/-- The products `h i * prev` for `c` successive `i` from `i`, each the next one's `prev`. -/
def prefixes (h : Nat → List (VE × Int)) : Nat → Nat → Nat → B (List Nat)
  | 0, _, _ => pure []
  | c + 1, i, prev => do
    let v ← mul (h i) (V prev)
    let r ← prefixes h c (i + 1) v
    pure (v :: r)

/-- The chords of pairs `i + 1` down to `0`: the factor of each is `after` (the product of the differences
above it) times the product of those below it, `before[i]`. -/
def mids (chd : Nat → Option Nat → B Pt) (h : Nat → List (VE × Int)) (more : List (VE × Int) → B Nat)
    (before : List Nat) : Nat → Nat → B (List Pt)
  | 0, after => do
    let l ← more (V after)
    let c ← chd 0 (some l)
    pure [c]
  | i + 1, after => do
    let l ← mul (V after) (V (before.getD i 0))
    let a' ← mul (h (i + 1)) (V after)
    let c ← chd (i + 1) (some l)
    let r ← mids chd h more before i a'
    pure (c :: r)

/-- The differences of `x` in a level times `b`, if any. -/
def moreBy (by_ : Option Nat) (x : List (VE × Int)) : B Nat := match by_ with
  | none => asV x
  | some b => mul x (V b)

/-- A level of sums of neighbours (at least two pairs), its factor `Q`, and the variables of the squares and cubes
of the new scale over the old (`q2`, `q3`), which a point carried past the level is multiplied by. -/
def levelF (p : List Pt) (leaves : Bool) (by_ : Option Nat := none) : B (List Pt × Nat × Nat × Nat) := do
  let n := p.length / 2
  let h (i : Nat) := xApart (p.getD (2 * i) ⟨0, 0⟩) (p.getD (2 * i + 1) ⟨0, 0⟩)
  let b0 ← moreBy by_ (h 0)
  let bs ← prefixes h (n - 1) 1 b0
  let before := b0 :: bs
  let q := before.getD (n - 1) 0
  let q2 ← sqr (if leaves then V q else sc 2 (V q))
  let q3 ← mul (V q2) (V q)
  let after ← lin (h (n - 1))
  let chd (i : Nat) (l : Option Nat) := chord (p.getD (2 * i) ⟨0, 0⟩) (p.getD (2 * i + 1) ⟨0, 0⟩) l q2 q3
  let top ← chd (n - 1) (some (before.getD (n - 2) 0))
  let rest ← mids chd h (moreBy by_) before (n - 2) after
  return ((top :: rest).reverse, q, q2, q3)

/-- The product of the other lanes' scales, and of all. -/
def others (s : Nat) : B (Nat × Nat) := do
  let b ← mulE (.var s) (.perm (.var s) 1 0 3 2)
  let l ← mulE (.perm (.var s) 1 0 3 2) (.perm (.var b) 2 3 0 1)
  let all ← mulE (.var s) (.var l)
  return (l, all)

/-- Lane `j` of a variable. -/
def S (v j : Nat) : Sc := [(v, j, 1)]

end VG.Impl.Fe48.X86_64.P384Tree
