module

public import VerifiedGarbage.Impl.Fe48.X86_64.Lanes
public import VerifiedGarbage.Impl.Fe48.X86_64.SlotProg
public import VerifiedGarbage.Impl.Fe48.X86_64.P384CombSel

/-!
# The P-384 comb's step as a program of vectors

The comb of crypto-notes' note 2 (`comb384`), on four lanes: each lane sums 16 entries of the tables by a tree of
chords over common denominators (`level`, `chord`, `alone`), the lanes' sums are brought to one scale (`others`), lanes
`k` and `k + 2` are joined by a chord, and one quad-add step joins lanes 1 and 0, `−(4 R + T)` (`quad`). Written as
statements on vectors of four field elements (`CSt`): linear combinations of at most three variables' lanes, and
products and squares of variables, which are what the program of slots runs (`Proof/Fe48/X86_64/LinLoop.lean`). The
statements are listed latest first.

Nothing here is trusted: what the statements compute is proved from `run` (`Proof/`), and the code made from them is
checked against them.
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

/-- A level of sums of neighbours (at least two pairs), and its factor `Q`. -/
def level (p : List Pt) (leaves : Bool) (by_ : Option Nat := none) : B (List Pt × Nat) := do
  let (r, q, _, _) ← levelF p leaves by_
  return (r, q)

def alone (a b : Pt) (l : Nat) : B Pt := do
  let q ← mul (xApart a b) (V l)
  let q2 ← sqr (sc 2 (V q))
  let q3 ← mul (V q2) (V q)
  chord a b (some l) q2 q3

/-- The product of the other lanes' scales, and of all. -/
def others (s : Nat) : B (Nat × Nat) := do
  let b ← mulE (.var s) (.perm (.var s) 1 0 3 2)
  let l ← mulE (.perm (.var s) 1 0 3 2) (.perm (.var b) 2 3 0 1)
  let all ← mulE (.var s) (.var l)
  return (l, all)

/-! The quad-add rounds: four scalar products in the lanes of one product. -/

def S (v j : Nat) : Sc := [(v, j, 1)]
def ssc (k : Int) (a : Sc) : Sc := a.map fun (v, j, c) => (v, j, k * c)

/-- One round: lanes `i` of the product are `ps[i].1 * ps[i].2`. Returns the product's lanes, and the factors. -/
def round (ps : List (Sc × Sc)) : B (List Sc × Nat) := do
  let a ← lanes (ps.map (·.1))
  let b ← lanes (ps.map (·.2))
  let p ← mulE (.var a) (.var b)
  return ((List.range ps.length).map fun i => S p i, p)

structure QR where
  X : Sc
  N : Sc
  z : Sc
  e : Sc
  C : Sc

/-- −(4R + T) for `T = (x, n)`. -/
def quad (R : QR) (x n zwSel : Sc) (last : Bool) (c cube : Sc) (unit : Bool) : B QR := do
  -- round 1
  let (r1, _) ← round ([(R.X ++ ssc (-1) R.C, R.X ++ R.C), (R.N, R.N)] ++ if unit then [] else [(R.N, R.e), (x, R.z)])
  let l := r1[0]!; let g := r1[1]!
  let q := if unit then R.N else r1[2]!
  let xz := if unit then x else r1[3]!
  let L := ssc 3 l
  let (r2, _) ← round [(L, L), (ssc (-1) R.X, g), (q, g), (xz, g)]
  let LL := r2[0]!; let b := r2[1]!; let gq := r2[2]!; let U := r2[3]!
  let M := ssc 2 b ++ LL; let D := M ++ b; let h := M ++ ssc (-1) U
  let (r3, _) ← round [(L, D), (g, g), (h, h), (gq, n)]
  let H := ssc 2 r3[0]! ++ r3[1]!; let s := H ++ r3[3]!; let I := ssc 4 r3[2]!
  let zw := if last then R.C else R.z
  let _ := zwSel
  let (r4, _) ← round [(s, s), (g, zw), (h, ssc 2 H), (ssc 2 M ++ U, I)]
  let w := if unit && !last then g else r4[1]!; let v := r4[2]!
  let E := r4[0]! ++ ssc (-1) r4[3]!
  let (r5, _) ← round [(E, s), (E, E), (E, gq), (v, I)]
  let sE := r5[0]!; let F := r5[1]!; let gqE := r5[2]!; let Iv := r5[3]!
  let j := sE ++ Iv
  let (r6, _) ← round [(ssc 2 H, j), (U, F), (gqE, F), (w, F)]
  let H2j := r6[0]!; let UF := r6[1]!; let e' := r6[2]!; let z' := r6[3]!
  let k := j ++ sE
  let zc := if last then e' else z'
  let by_ := if last then cube else c
  let (r7, _) ← round [(H2j ++ ssc (-1) F, k), (v, k), (e', n), (zc, by_)]
  return ⟨UF ++ r7[1]!, r7[0]! ++ r7[2]!, z', e', r7[3]!⟩

/-- The comb, from the leaves (leaf `i`: x in variable `2i`, y in `2i + 1`). Gives the variable whose lanes 0 to 2
are X, Y, Z. -/
def comb : B Nat := do
  let leaf : List Pt := (List.range 16).map fun i => ⟨2 * i, 2 * i + 1⟩
  let (row1, f1) ← level (leaf.drop 8) true
  let (row1, g1) ← level row1 false
  let (row0, f0) ← level (leaf.take 8) true
  let a01 ← mul (xApart row0[0]! row0[1]!) (xApart row0[2]! row0[3]!)
  let A ← alone row1[0]! row1[1]! (← mul (V f0) (V a01))
  let by0 ← mul (xApart row1[0]! row1[1]!) (V (← mul (V f1) (sc 2 (V g1))))
  let (UV, g0) ← level row0 false (some by0)
  let (last, h) ← level [A, UV[0]!, A, UV[1]!] false
  let sc1 ← mul (V f0) (sc 2 (V g0))
  let sc2 ← mul (V sc1) (sc 2 (V h))
  let scale ← mul (xApart last[0]! last[1]!) (V sc2)
  let (l, half) ← others scale
  let Bp ← alone last[0]! last[1]! l
  -- Lanes `k` and `k + 2` joined at the scale every lane shares: `M = −(B + B')` for `B'` with its lanes swapped, each
  -- lane's chord times the other's difference `l2`, so that lanes 0 and 1 share the new scale.
  let bx ← lin [(.perm (.var Bp.x) 2 3 0 1, 1)]
  let bn ← lin [(.perm (.var Bp.n) 2 3 0 1, 1)]
  let d ← lin (xApart Bp ⟨bx, bn⟩)
  let l2 ← lin [(.perm (.var d) 1 0 3 2, 1)]
  let q ← mul (V d) (V l2)
  let q2 ← sqr (sc 2 (V q))
  let q3 ← mul (V q2) (V q)
  let M ← chord Bp ⟨bx, bn⟩ (some l2) q2 q3
  let half2 ← mul (V half) (sc 2 (V q))
  let h2 ← lin (sc 2 (V half2))
  let c ← mul (V h2) (V h2)
  let cube ← mul (V c) (V half2)
  -- −(4 M₁ + M₀), the first join and the last
  let R ← quad ⟨S M.x 1, S M.n 1, [], [], S c 0⟩ (S M.x 0) (S M.n 0) [] true (S c 0) (S cube 0) true
  -- (4C·X, N·z, 4C·z)
  let (_, fin) ← round [(R.X, ssc 4 R.C), (R.N, R.z), (R.z, ssc 4 R.C)]
  return fin


/-- The comb's statements, latest first, and the variable of its result. -/
def prog : List CSt × Nat := ((comb.run {}).2.body, (comb.run {}).1)

/-! ## The program of slots -/

section Slots
open VG VG.X86_64 VG.Impl.Fe48.X86_64 VG.Impl.Fe48.X86_64.Lanes VG.Impl.Fe48.X86_64.SlotProg
open VG.Impl.Rsa.X86_64.CrtIfma (at_)

/-- The bound of a product's factors' limbs. -/
def prodB : Nat := 41

/-- A combination's variables renamed to their index among `vs`. -/
def canon (vs : List Nat) (ls : List Sc) : List Sc :=
  (List.range 4).map fun k => (ls.getD k []).map fun (v, j, c) => (vs.idxOf v, j, c)

/-- Each lane's terms. -/
def specOf (ls : List Sc) : List (List Tm) := ls.map fun l => l.map fun (t, j, c) => ⟨t, j, c.natAbs, decide (c < 0)⟩

/-- The bound of a lane's combination, from the inputs' bounds `U`. -/
def sbound (U : Nat → Nat) : List Tm → Nat
  | [] => 0
  | t :: l => sbound U l + t.c * U t.i

/-- A limb's combination of `k` inputs loaded through `rbx`, `rdx`, `rcx` into registers 16 on: its code and the
register of the result. -/
def iterCode (ls : List Sc) (k : Nat) : Except String (List Instr × Nat) := do
  let g : Geo := { n := 8, p0 := 32, ns := 0, tmps := (List.range (16 - k)).map (16 + k + ·) }
  let loc (v : Nat) : Option Nat := if v < k then some (16 + v) else none
  let cs : CS := { free := g.tmps }
  let (r, cs) ← (evalLin g 0 0 [] loc (layers ls)).run cs
  return ((List.range k).map (fun t => Instr.evLoad (v (16 + t)) (at_ (sumPs.getD t .rbx) 0)) ++ cs.code.toList, r)

/-- The generator's state: the live variables with their slots and bounds, the free slots, the number of slots, and
the steps, latest first. Lists and plain recursion, so that the kernel evaluates it quickly. -/
structure G where
  live : List (Nat × Nat × List Nat) := []
  free : List Nat := []
  ns : Nat := 0
  steps : List Step := []

/-- A live variable's slot and bounds. -/
def G.find (g : G) (v : Nat) : Option (Nat × List Nat) := (g.live.find? (·.1 == v)).map (·.2)

def G.slot (g : G) (v : Nat) : Except String Nat :=
  match g.find v with
  | some (f, _) => .ok f
  | none => .error s!"variable {v} has no slot"

def G.bnd (g : G) (v : Nat) : List Nat := ((g.find v).map (·.2)).getD [1, 1, 1, 1]

/-- Variable `v`'s slot freed. -/
def G.kill (g : G) (v : Nat) : G :=
  match g.find v with
  | some (f, _) => { g with live := g.live.filter (·.1 != v), free := f :: g.free }
  | none => g

/-- A slot for variable `v`, of bounds `b`. -/
def G.alloc (g : G) (v : Nat) (b : List Nat) : G × Nat :=
  match g.free with
  | f :: fs => ({ g with free := fs, live := (v, f, b) :: g.live }, f)
  | [] => ({ g with ns := g.ns + 1, live := (v, g.ns, b) :: g.live }, g.ns)

/-- The variables a statement reads. -/
def CSt.uses : CSt → List Nat
  | .lanes _ ls => varsOf ls
  | .mul _ a b => [a, b].eraseDups
  | .sqr _ a => [a]

/-- For statements latest first, the variables each reads last, latest first: those not in the mask `seen` of
variables read later. -/
def deaths (seen : Nat) : List CSt → List (List Nat)
  | [] => []
  | st :: l => st.uses.filter (fun v => !Nat.testBit seen v) :: deaths (st.uses.foldl (fun m v => m ||| 1 <<< v) seen) l

/-- A statement's step, after which the variables `dead` are no longer read. -/
def genStep (g : G) (st : CSt) (dead : List Nat) : Except String G :=
  match st with
  | .lanes d ls => do
    let vs := varsOf ls
    let c := canon vs ls
    let ub := vs.map fun v => (g.bnd v).foldl max 0
    let (is, r) ← iterCode c vs.length
    let sl ← vs.mapM g.slot
    let sp := specOf c
    let ob := (List.range 4).map fun k => sbound (fun t => ub.getD t 0) (sp.getD k [])
    let (g, o) := (dead.foldl G.kill g).alloc d ob
    return { g with steps := .sum ⟨sl, o, r, sp, is, ub⟩ :: g.steps }
  | .mul d a b => do
    let sa ← g.slot a
    let sb ← g.slot b
    if (g.bnd a).any (· > prodB) || (g.bnd b).any (· > prodB) then throw s!"product into {d}: factors too large"
    let (g, o) := (dead.foldl G.kill g).alloc d [1, 1, 1, 1]
    return { g with steps := .mul sa sb o :: g.steps }
  | .sqr d a => do
    let sa ← g.slot a
    if (g.bnd a).any (· > prodB) then throw s!"square into {d}: factor too large"
    let (g, o) := (dead.foldl G.kill g).alloc d [1, 1, 1, 1]
    return { g with steps := .sqr sa o :: g.steps }

def genAll : G → List (CSt × List Nat) → Except String G
  | g, [] => .ok g
  | g, (st, d) :: l => match genStep g st d with
    | .ok g' => genAll g' l
    | .error e => .error e

/-- The steps of the statements `body` (latest first), from `nin` inputs in the slots `0` to `nin - 1`, each of bounds
one, with the result `fin`. -/
def genSlots (nin : Nat) (body : List CSt) (fin : Nat) : Except String G :=
  genAll { live := (List.range nin).map fun v => (v, v, [1, 1, 1, 1]), ns := nin }
    (body.reverse.zip (deaths (1 <<< fin) body).reverse)

/-- The comb step's program of slots, from its 32 inputs: its steps, its number of slots, and the slot of its result. -/
def slotProg : List Step × Nat × Nat :=
  match genSlots 32 prog.1 prog.2 with
  | .ok g => (g.steps.reverse, g.ns, ((g.find prog.2).map (·.1)).getD 0)
  | .error _ => ([], 0, 0)

/-- A step of the comb step's program: a leaf's coordinate (input `v`) selected from the tables into slot `s`, a
step of slots, or two products at once. -/
inductive Item where
  | sel (v s : Nat)
  | step (st : Step)
  | two (x y : Step)
  deriving Inhabited

/-! ### Pairs of products

The products of the comb step take most of its time, and two at once, one in each half of the `zmm` registers, take
about as long as one. So the statements run in an order of their own, each product held back until another is ready to
run with it: earliest first, units of a statement or of two independent products. -/

def CSt.isProd : CSt → Bool
  | .mul .. | .sqr .. => true
  | .lanes .. => false

/-- A statement whose variables are all inputs or in the mask `done`. -/
def CSt.ready (done : Nat) (st : CSt) : Bool := st.uses.all fun v => decide (v < 32) || Nat.testBit done v

/-- The first statement that `f` accepts, and the others. -/
def pick (f : CSt → Bool) : List CSt → Option (CSt × List CSt)
  | [] => none
  | x :: l => if f x then some (x, l) else (pick f l).map fun r => (r.1, x :: r.2)

/-- The units of the statements `rem` (earliest first), with fuel, the variables run so far in `done`, and a product
waiting for another in `pend`; the units so far latest first in `acc`. -/
def units : Nat → Nat → Option CSt → List CSt → List (List CSt) → List (List CSt)
  | 0, _, _, _, acc => acc.reverse
  | f + 1, done, pend, rem, acc =>
    match pick (CSt.ready done) rem with
    | some (st, rem') =>
      if st.isProd then
        match pend with
        | none => units f done (some st) rem' acc
        | some p => units f (done ||| 1 <<< p.d ||| 1 <<< st.d) none rem' ([p, st] :: acc)
      else units f (done ||| 1 <<< st.d) pend rem' ([st] :: acc)
    | none =>
      match pend with
      | some p => units f (done ||| 1 <<< p.d) none rem ([p] :: acc)
      | none => acc.reverse

/-- The comb step's units, and its statements in the order they run (earliest first). -/
def combUnits : List (List CSt) := units (2 * prog.1.length + 2) 0 none prog.1.reverse []
def order : List CSt := combUnits.flatten

/-- The generator's state, with the items, latest first. -/
structure GI where
  g : G := {}
  items : List Item := []

/-- The inputs a statement reads selected into slots, if they are not in one. -/
def GI.need (gi : GI) (st : CSt) : GI :=
  (st.uses.filter fun v => v < 32 && (gi.g.find v).isNone).foldl
    (fun gi v => let (g, s) := gi.g.alloc v [1, 1, 1, 1]; ⟨g, .sel v s :: gi.items⟩) gi

/-- A product's step, into slot `o`. -/
def prodStep (g : G) (st : CSt) (o : Nat) : Except String Step :=
  match st with
  | .mul _ a b => do
    if (g.bnd a).any (· > prodB) || (g.bnd b).any (· > prodB) then throw s!"product into {st.d}: factors too large"
    return .mul (← g.slot a) (← g.slot b) o
  | .sqr _ a => do
    if (g.bnd a).any (· > prodB) then throw s!"square into {st.d}: factor too large"
    return .sqr (← g.slot a) o
  | .lanes .. => throw "not a product"

/-- The items of the units, each input selected into a slot just before its first reader; with the variables each
statement reads last. -/
def genItems : GI → List (List CSt) → List (List Nat) → Except String GI
  | gi, [], _ => .ok gi
  | gi, [st] :: l, d :: ds => do
    let gi := gi.need st
    let g' ← genStep gi.g st d
    genItems ⟨g', (g'.steps.take 1).map .step ++ gi.items⟩ l ds
  | gi, [p, q] :: l, d :: d' :: ds => do
    let gi := (gi.need p).need q
    let (g, o) := ((d ++ d').foldl G.kill gi.g).alloc p.d [1, 1, 1, 1]
    let (g, o') := g.alloc q.d [1, 1, 1, 1]
    let x ← prodStep gi.g p o
    let y ← prodStep gi.g q o'
    genItems ⟨g, .two x y :: gi.items⟩ l ds
  | _, _, _ => .error "bad units"

/-- The comb step's program of items, the inputs selected as needed: its items, its number of slots, and the slot of
its result. -/
def slotItems : List Item × Nat × Nat :=
  match genItems {} combUnits (deaths (1 <<< prog.2) order.reverse).reverse with
  | .ok gi => (gi.items.reverse, gi.g.ns, ((gi.g.find prog.2).map (·.1)).getD 0)
  | .error _ => ([], 0, 0)

/-- An item's code: the selection's (`CombSel.selProg`), the step's, or the pair's, with the code `mz` of a product in
each half of the `zmm` registers. -/
def Item.code (al pS : Nat) (sq ml mz : List Instr) : Item → Prog isa
  | .sel v s => P384.CombSel.selProg (fun a h => .block (P384.CombSel.selBody a h)) al pS v s
  | .step st => st.code al pS sq ml
  | .two x y => pairCode al pS (.block (pairBody mz)) x y

def itemsCode (al pS : Nat) (sq ml mz : List Instr) : List Item → Prog isa
  | [] => .block []
  | [c] => c.code al pS sq ml mz
  | c :: l => .seq (c.code al pS sq ml mz) (itemsCode al pS sq ml mz l)

/-- `Item.code`, with the squares, the products, the selections and the sums' loops as programs (`mzP`: `pairBody`'s, `selP a h`:
`selBody a h`'s). -/
def Item.codeP (al pS : Nat) (sqP mlP mzP : Prog isa) (selP : Nat → Nat → Prog isa) (sumP : SlotProg.Sum → Prog isa) :
    Item → Prog isa
  | .sel v s => P384.CombSel.selProg selP al pS v s
  | .step st => st.codeP al pS sqP mlP sumP
  | .two x y => pairCode al pS mzP x y

/-- `itemsCode`, with the squares and the products as programs. -/
def itemsCodeP (al pS : Nat) (sqP mlP mzP : Prog isa) (selP : Nat → Nat → Prog isa) (sumP : SlotProg.Sum → Prog isa) :
    List Item → Prog isa
  | [] => .block []
  | [c] => c.codeP al pS sqP mlP mzP selP sumP
  | c :: l => .seq (c.codeP al pS sqP mlP mzP selP sumP) (itemsCodeP al pS sqP mlP mzP selP sumP l)

end Slots

end VG.Impl.Fe48.X86_64.P384Tree
