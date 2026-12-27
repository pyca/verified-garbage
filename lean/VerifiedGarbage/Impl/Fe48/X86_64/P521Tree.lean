module

public import VerifiedGarbage.Impl.Fe48.X86_64.P384Tree

/-!
# The P-521 comb of four lanes as statements on vectors

`[k]G` from Hamburg's signed comb's table (`VG_P521_HCOMB6`: 44 combs of 6 teeth, two rounds), on four lanes: lane
`l` sums the entries of the combs `l + 4 t` (`t < 11`) of each round, both rounds' trees in the same levels, by
chords over common denominators (`P384Tree.levelF`), a round's last point carried past a level where it has no pair
(`carry`). The lanes' sums are brought to one scale (`P384Tree.others`), then, for both rounds at once, lanes `0` and
`1` joined and `2` and `3`, and those two sums joined (`pairOne`), which leaves the rounds' sums `A₀` and `A₁` in lanes
`0` and `1`; the result is `2 A₁ + A₀`, by a doubling (`dbl`) and a chord.

Written as statements on vectors of four field elements (`P384Tree.CSt`), which is what the program of slots runs.
Nothing here is trusted: what the statements compute is proved from `P384Tree.run` (`Proof/`).
-/

@[expose] public section

namespace VG.Impl.Fe48.X86_64.P521Tree

open VG.Impl.Fe48.X86_64.Lanes (VE)
open VG.Impl.Fe48.X86_64.P384Tree

/-- Leaf `i < 22` of every lane: `x` in variable `2 i`, `y` in `2 i + 1`; leaves `11 r + t` are round `r`'s, comb
`l + 4 t` in lane `l`. -/
def leaf (i : Nat) : Pt := ⟨2 * i, 2 * i + 1⟩

/-- The statements' first variable, after the leaves. -/
def first : Nat := 44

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

/-- The two rounds' trees of every lane: each round's sum, and the lane's scale over the leaves'. -/
def trees : B (Pt × Pt × Nat) := do
  let r0 := (List.range 11).map leaf
  let r1 := (List.range 11).map fun t => leaf (11 + t)
  let (a0, a1, f1) ← levelR r0 r1 true
  let (b0, b1, f2) ← levelR a0 a1 false
  let (c0, c1, f3) ← levelR b0 b1 false
  let (d0, d1, f4) ← levelR c0 c1 false
  let g2 ← mul (V f1) (sc 2 (V f2))
  let g3 ← mul (V g2) (sc 2 (V f3))
  let g4 ← mul (V g3) (sc 2 (V f4))
  return (d0.getD 0 ⟨0, 0⟩, d1.getD 0 ⟨0, 0⟩, g4)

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

/-- The comb: the variable whose lanes 0 to 2 are `x Z`, `y` and `Z³` of `[k]G` for some `Z ≠ 0`. -/
def comb : B Nat := do
  let (a0, a1, f) ← trees
  -- one scale: each lane times the product of the others' scales
  let (l, all) ← others f
  let a0 ← lift a0 l
  let a1 ← lift a1 l
  -- lanes `0 + 1` and `2 + 3` of both rounds, then their sums: `A₀`, `A₁`, `A₀`, `A₁`
  let (u, v) ← gather a0 a1 [0, 2] [1, 3]
  let (s, h1) ← joinAll u v
  let (u, v) ← gather s s [0, 2] [1, 3]
  let (w, h2) ← joinPair u v
  -- the scale `F`, its square, and `2 A₁ + A₀`: lane `0` of `−(2 A₁' + A₀')` for `A'` the sums negated
  let g1 ← mul (V all) (sc 2 (V h1))
  let g2 ← mul (V g1) (sc 2 (V h2))
  let c ← sqr (V g2)
  let wx ← lin [(.perm (.var w.x) 1 0 3 2, 1)]
  let wn ← lin [(.perm (.var w.n) 1 0 3 2, 1)]
  let d ← dbl ⟨wx, wn⟩ c
  let gn ← mul (V g2) (V wn)
  let t ← lift w wn
  let (r, h3) ← pairOne d t
  let g3 ← mul (V gn) (sc 2 (V h3))
  -- `r` is minus the sum at the scale `g3`: `(2 X g3, −N, 2 g3³)`
  let g3b ← sqr (V g3)
  let g3c ← mul (V g3b) (V g3)
  let xz ← mul (V r.x) (V g3)
  P384Tree.lanes [[(xz, 0, 2)], [(r.n, 0, -1)], [(g3c, 0, 2)], []]

/-- The comb's statements, latest first, and the variable of its result. -/
def prog : List CSt × Nat := ((comb.run { next := first }).2.body, (comb.run { next := first }).1)

end VG.Impl.Fe48.X86_64.P521Tree
