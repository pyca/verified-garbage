module

public import VerifiedGarbage.Impl.Fe48.X86_64.P521Tree

/-!
# The P-521 comb of eight lanes as statements on vectors

`P521Tree.comb`'s sums on eight lanes: the two halves of 512-bit vectors run the same statements
(`half`): lane `l` of half `r` sums the entries of the combs `l / 2 + 2 t` (`t < 11`) of round `r + 2 (l % 2)`, by
chords over common denominators (`P384Tree.levelF`), a level of one pair by a chord alone (`levelH`). Then, on four
lanes (`tail`), the sums of rounds 2 and 3 are taken four times, and all are brought to one scale and joined.

Written as statements on vectors of four field elements (`P384Tree.CSt`), which is what the programs of slots run.
Nothing here is trusted: what the statements compute is proved from `P384Tree.run` (`Proof/`).
-/

@[expose] public section

namespace VG.Impl.Fe48.X86_64.P521Tree8

open VG.Impl.Fe48.X86_64.Lanes (VE)
open VG.Impl.Fe48.X86_64.P384Tree
open VG.Impl.Fe48.X86_64.P521Tree (leaf carry carryOf levelR lift gather joinAll joinPair dbl pairOne)

/-- A level of one round's points: by `levelR` where it has two pairs or more, else its one pair by a chord with no
factor, a last point without a pair carried. Gives the points after it and the level's factor. -/
def levelH (r : List Pt) (leaves : Bool) : B (List Pt × Nat) :=
  if 4 ≤ r.length then do
    let (s, _, q) ← levelR r [] leaves
    return (s, q)
  else do
    let a := r.getD 0 ⟨0, 0⟩
    let b := r.getD 1 ⟨0, 0⟩
    let q ← lin (xApart a b)
    let q2 ← sqr (if leaves then V q else sc 2 (V q))
    let q3 ← mul (V q2) (V q)
    let s ← chord a b none q2 q3
    let c ← carryOf r q2 q3
    return (s :: c, q)

/-- The first level of one round's leaves `leaf t` (`t < 11`), in two parts, so that fewer leaves are needed at once:
the first three pairs over their own common denominator, then the other two over theirs times the first's (`levelF`'s
`by_`), and the first part's chords brought to that scale (`lift`) by the product of the second's differences of `x`.
Gives what `levelH` gives of all eleven leaves at once. -/
def level1 : B (List Pt × Nat) := do
  let (sa, qa, _, _) ← levelF ((List.range 6).map leaf) true
  let (sb, qb, q2, q3) ← levelF ((List.range 4).map fun t => leaf (6 + t)) true (some qa)
  let c ← carry (leaf 10) q2 q3
  let h0 ← lin (xApart (leaf 6) (leaf 7))
  let hb ← mul (V h0) (xApart (leaf 8) (leaf 9))
  let a0 ← lift (sa.getD 0 ⟨0, 0⟩) hb
  let a1 ← lift (sa.getD 1 ⟨0, 0⟩) hb
  let a2 ← lift (sa.getD 2 ⟨0, 0⟩) hb
  return ([a0, a1, a2] ++ sb ++ [c], qb)

/-- One round's tree, from the leaves `leaf t` (`t < 11`): its sum, and the lane's scale over the leaves'. -/
def half : B (Pt × Nat) := do
  let (a, f1) ← level1
  let (b, f2) ← levelH a false
  let (c, f3) ← levelH b false
  let (d, f4) ← levelH c false
  let g2 ← mul (V f1) (sc 2 (V f2))
  let g3 ← mul (V g2) (sc 2 (V f3))
  let g4 ← mul (V g3) (sc 2 (V f4))
  return (d.getD 0 ⟨0, 0⟩, g4)

/-- The halves' statements, latest first, and the variables of their sum and scale. -/
def halfProg : List CSt × Pt × Nat := ((half.run { next := 22 }).2.body, (half.run { next := 22 }).1)

/-- Four times `a`, whose scale is `z`, and its scale. -/
def quad (a : Pt) (z : Nat) : B (Pt × Nat) := do
  let c ← sqr (V z)
  let d ← dbl a c
  let z1 ← mul (V z) (V a.n)
  let c1 ← sqr (V z1)
  let e ← dbl d c1
  let z2 ← mul (V z1) (V d.n)
  return (e, z2)

/-- The halves' sums, `x` and `n` in the variables `0`, `1` (half 0) and `3`, `4` (half 1), at the scales in `2` and
`5`: the variable whose lanes 0 to 2 are `x Z`, `y` and `Z³` of the comb's sum. Lanes 1 and 3 of each half are of
rounds two above lanes 0 and 2, so they count four times. -/
def tail : B Nat := do
  let (u, v) ← gather ⟨0, 1⟩ ⟨3, 4⟩ [0, 2] [1, 3]
  let (zu, zv) ← gather ⟨2, 2⟩ ⟨5, 5⟩ [0, 2] [1, 3]
  let (v, zv) ← quad v zv.x
  -- one scale: each sum times the other's scale and the product of the other lanes'
  let p ← mul (V zu.x) (V zv)
  let (l, all) ← others p
  let l0 ← mul (V l) (V zv)
  let l1 ← mul (V l) (V zu.x)
  let u ← lift u l0
  let v ← lift v l1
  let (s, h1) ← joinAll u v
  let (u, v) ← gather s s [0, 2] [1, 3]
  let (w, h2) ← joinPair u v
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
  let g3b ← sqr (V g3)
  let g3c ← mul (V g3b) (V g3)
  let xz ← mul (V r.x) (V g3)
  P384Tree.lanes [[(xz, 0, 2)], [(r.n, 0, -1)], [(g3c, 0, 2)], []]

/-- The tail's statements, latest first, and the variable of its result. -/
def tailProg : List CSt × Nat := ((tail.run { next := 6 }).2.body, (tail.run { next := 6 }).1)

end VG.Impl.Fe48.X86_64.P521Tree8
