module

public import VerifiedGarbage.Impl.Fe48.X86_64.P384Tree

/-!
# Statements on four lanes for P-521's comb of Hamburg's signed tables

The parts that `P521Tree8.lean` builds `[k]G` from (`VG_P521_HCOMB64`: 22 combs of 6 teeth, four rounds): a level of
trees by chords over common denominators (`levelR`, over `P384Tree.levelF`), a round's last point carried past a level
where it has no pair (`carry`), a point brought to another scale (`lift`), lanes gathered (`gather`) and joined
(`joinAll`, `joinPair`, `pairOne`), and a doubling (`dbl`).

Written as statements on vectors of four field elements (`P384Tree.CSt`), which is what the program of slots runs.
Nothing here is trusted: what the statements compute is proved from `P384Tree.run` (`Proof/`).
-/

@[expose] public section

namespace VG.Impl.Fe48.X86_64.P521Tree

open VG.Impl.Fe48.X86_64.Lanes (VE)
open VG.Impl.Fe48.X86_64.P384Tree

/-- Leaf `i < 22` of every lane: `x` in variable `2 i`, `y` in `2 i + 1`; leaves `11 r + t` are half `r`'s, digit
`l + 4 t` in lane `l`. -/
def leaf (i : Nat) : Pt := ⟨2 * i, 2 * i + 1⟩

/-- `a` carried past a level whose squares and cubes of the new scale over the old are `q2` and `q3`: at the new
scale, and negated, as the level's sums are. -/
def carry (a : Pt) (q2 q3 : Nat) : B Pt := do
  let x ← mul (V a.x) (V q2)
  let n ← mul (sc (-2) (V a.n)) (V q3)
  return ⟨x, n⟩

/-- The points of a list that have a pair: all but the last of an odd number. -/
def paired (r : List Pt) : List Pt := r.take (2 * (r.length / 2))

/-- A round's carried point, if it has one. -/
def carryOf (r : List Pt) (q2 q3 : Nat) : B (List Pt) :=
  if r.length % 2 = 1 then do
    let c ← carry (r.getD (r.length - 1) ⟨0, 0⟩) q2 q3
    return [c]
  else return []

/-- A level of both rounds' points: the pairs of both, at one scale (at least two pairs in all), and each round's
point without a pair carried. Gives each round's points after it and the level's factor. -/
def levelR (r0 r1 : List Pt) (leaves : Bool) : B (List Pt × List Pt × Nat) := do
  let (s, q, q2, q3) ← levelF (paired r0 ++ paired r1) leaves
  let c0 ← carryOf r0 q2 q3
  let c1 ← carryOf r1 q2 q3
  return (s.take (r0.length / 2) ++ c0, s.drop (r0.length / 2) ++ c1, q)

/-- `a` at the scale `l` times its own. -/
def lift (a : Pt) (l : Nat) : B Pt := do
  let l2 ← sqr (V l)
  let l3 ← mul (V l2) (V l)
  let x ← mul (V a.x) (V l2)
  let n ← mul (V a.n) (V l3)
  return ⟨x, n⟩

/-- Minus `a + b`, of one scale, and the factor of the new scale over the old: of lane `k`'s own. -/
def pairOne (a b : Pt) : B (Pt × Nat) := do
  let q ← lin (xApart a b)
  let q2 ← sqr (sc 2 (V q))
  let q3 ← mul (V q2) (V q)
  let r ← chord a b none q2 q3
  return (r, q)

/-- Minus `a + b`, of one scale, and the factor of the new scale over the old, which every lane shares: the product
of every lane's difference of `x`. -/
def joinAll (a b : Pt) : B (Pt × Nat) := do
  let d ← lin (xApart a b)
  let (l, q) ← others d
  let q2 ← sqr (sc 2 (V q))
  let q3 ← mul (V q2) (V q)
  let r ← chord a b (some l) q2 q3
  return (r, q)

/-- Minus `a + b`, of one scale, and the factor of the new scale over the old, which lanes `k` and `k + 1` share for
even `k`: the product of their differences of `x`. -/
def joinPair (a b : Pt) : B (Pt × Nat) := do
  let d ← lin (xApart a b)
  let l ← lin [(.perm (.var d) 1 0 3 2, 1)]
  let q ← mul (V d) (V l)
  let q2 ← sqr (sc 2 (V q))
  let q3 ← mul (V q2) (V q)
  let r ← chord a b (some l) q2 q3
  return (r, q)

/-- Lanes `ks` of `a`'s and `b`'s `x` and `n`, as two points of a vector each. -/
def gather (a b : Pt) (ka kb : List Nat) : B (Pt × Pt) := do
  let sel (v w : Nat) (ks : List Nat) : List Sc := (List.range 4).map fun k =>
    [(if k < 2 then v else w, ks.getD (k % 2) 0, 1)]
  let ax ← P384Tree.lanes (sel a.x b.x ka)
  let an ← P384Tree.lanes (sel a.n b.n ka)
  let bx ← P384Tree.lanes (sel a.x b.x kb)
  let bn ← P384Tree.lanes (sel a.n b.n kb)
  return (⟨ax, an⟩, ⟨bx, bn⟩)

/-- The double of `a` (curve coefficient `-3`), whose scale's square is `c`: at that scale times `a`'s `n`. -/
def dbl (a : Pt) (c : Nat) : B Pt := do
  let t ← mul [(.var a.x, 1), (.var c, -1)] [(.var a.x, 1), (.var c, 1)]
  let mm ← sqr (sc 3 (V t))
  let n2 ← sqr (V a.n)
  let nx ← mul (V n2) (V a.x)
  let X ← lin [(.var mm, 1), (.var nx, -2)]
  let n4 ← sqr (V n2)
  let u ← lin [(.var mm, 1), (.var nx, -3)]
  let mu ← mul (sc 3 (V t)) (V u)
  let N ← lin [(.var n4, -1), (.var mu, -2)]
  return ⟨X, N⟩

end VG.Impl.Fe48.X86_64.P521Tree
