module

public import VerifiedGarbage.Impl.P384.AArch64.Field

/-!
# P-384 on AArch64: multiples of the generator by sums in trees

The comb of 4 combs of 8 teeth in 12 columns (`Proof/P384/AArch64/TreeTerms.lean`), each column's four entries summed
by a tree of chords over a common scale, with the result so far (`Proof/P384/AArch64/TreeCol.lean`). A column is
steps of the field's operations on slots (`Step`): the entries' halves `(x / 2, y / 2)` in slots 0 to 7 (`x` of
entry `i` in slot `i`, `y` in slot `4 + i`), the result `(X, Y)` over its scale `W` in slots 10 to 12, which the
column replaces.
-/

@[expose] public section

namespace VG.Impl.P384.AArch64.Tree

open VG VG.AArch64

/-- The first column. -/
def firstSteps : List Step := [
  ⟨.sub, 13, 1, 0⟩,
  ⟨.sub, 14, 3, 2⟩,
  ⟨.sub, 15, 5, 4⟩,
  ⟨.sub, 16, 7, 6⟩,
  ⟨.mul, 17, 13, 14⟩,
  ⟨.mul, 18, 15, 14⟩,
  ⟨.mul, 19, 16, 13⟩,
  ⟨.sqr, 15, 17, 0⟩,
  ⟨.mul, 14, 15, 17⟩,
  ⟨.add, 16, 0, 1⟩,
  ⟨.muln, 13, 15, 16⟩,
  ⟨.add, 0, 4, 5⟩,
  ⟨.wmul, 8, 14, 0⟩,
  ⟨.sqr2, 1, 18, 13⟩,
  ⟨.add, 16, 1, 13⟩,
  ⟨.mulw, 4, 18, 16⟩,
  ⟨.add, 5, 2, 3⟩,
  ⟨.muln, 0, 15, 5⟩,
  ⟨.add, 13, 6, 7⟩,
  ⟨.wmul, 8, 14, 13⟩,
  ⟨.sqr2, 18, 19, 0⟩,
  ⟨.add, 16, 18, 0⟩,
  ⟨.mulw, 2, 19, 16⟩,
  ⟨.sub, 3, 18, 1⟩,
  ⟨.sub, 15, 2, 4⟩,
  ⟨.add, 5, 15, 15⟩,
  ⟨.sqr, 6, 3, 0⟩,
  ⟨.mul, 7, 6, 3⟩,
  ⟨.add, 14, 3, 3⟩,
  ⟨.mul, 12, 17, 14⟩,
  ⟨.add, 13, 1, 18⟩,
  ⟨.add, 13, 13, 13⟩,
  ⟨.muln, 0, 6, 13⟩,
  ⟨.add, 19, 4, 2⟩,
  ⟨.add, 19, 19, 19⟩,
  ⟨.add, 19, 19, 19⟩,
  ⟨.wmul, 8, 7, 19⟩,
  ⟨.sqr2, 10, 5, 0⟩,
  ⟨.add, 16, 10, 0⟩,
  ⟨.mulw, 11, 5, 16⟩]

/-- Every other column. -/
def colSteps : List Step := [
  ⟨.sub, 13, 1, 0⟩,
  ⟨.sub, 14, 3, 2⟩,
  ⟨.sub, 15, 5, 4⟩,
  ⟨.sub, 16, 7, 6⟩,
  ⟨.mul, 17, 13, 14⟩,
  ⟨.mul, 18, 12, 14⟩,
  ⟨.mul, 19, 12, 13⟩,
  ⟨.mul, 14, 18, 13⟩,
  ⟨.mul, 13, 15, 18⟩,
  ⟨.mul, 15, 16, 19⟩,
  ⟨.sqr, 18, 14, 0⟩,
  ⟨.mul, 16, 18, 14⟩,
  ⟨.sqr, 19, 17, 0⟩,
  ⟨.mul, 17, 19, 17⟩,
  ⟨.mul, 19, 10, 19⟩,
  ⟨.mul, 17, 11, 17⟩,
  ⟨.add, 0, 0, 1⟩,
  ⟨.muln, 1, 18, 0⟩,
  ⟨.add, 0, 4, 5⟩,
  ⟨.wmul, 8, 16, 0⟩,
  ⟨.sqr2, 4, 13, 1⟩,
  ⟨.add, 5, 4, 1⟩,
  ⟨.mulw, 0, 13, 5⟩,
  ⟨.add, 1, 2, 3⟩,
  ⟨.muln, 13, 18, 1⟩,
  ⟨.add, 5, 6, 7⟩,
  ⟨.wmul, 8, 16, 5⟩,
  ⟨.sqr2, 2, 15, 13⟩,
  ⟨.add, 3, 2, 13⟩,
  ⟨.mulw, 18, 15, 3⟩,
  ⟨.sub, 1, 4, 19⟩,
  ⟨.sub, 6, 2, 19⟩,
  ⟨.sub, 7, 0, 17⟩,
  ⟨.sub, 16, 18, 17⟩,
  ⟨.mul, 5, 1, 6⟩,
  ⟨.add, 13, 1, 1⟩,
  ⟨.add, 15, 6, 6⟩,
  ⟨.mul, 3, 7, 15⟩,
  ⟨.mul, 1, 16, 13⟩,
  ⟨.sqr, 6, 5, 0⟩,
  ⟨.mul, 7, 6, 5⟩,
  ⟨.add, 15, 5, 5⟩,
  ⟨.mul, 16, 14, 15⟩,
  ⟨.add, 13, 19, 4⟩,
  ⟨.add, 13, 13, 13⟩,
  ⟨.muln, 5, 6, 13⟩,
  ⟨.add, 14, 17, 0⟩,
  ⟨.add, 14, 14, 14⟩,
  ⟨.add, 14, 14, 14⟩,
  ⟨.wmul, 8, 7, 14⟩,
  ⟨.sqr2, 15, 3, 5⟩,
  ⟨.add, 4, 15, 5⟩,
  ⟨.mulw, 13, 3, 4⟩,
  ⟨.add, 0, 19, 2⟩,
  ⟨.add, 0, 0, 0⟩,
  ⟨.muln, 14, 6, 0⟩,
  ⟨.add, 5, 17, 18⟩,
  ⟨.add, 5, 5, 5⟩,
  ⟨.add, 5, 5, 5⟩,
  ⟨.wmul, 8, 7, 5⟩,
  ⟨.sqr2, 3, 1, 14⟩,
  ⟨.add, 4, 3, 14⟩,
  ⟨.mulw, 19, 1, 4⟩,
  ⟨.sub, 2, 3, 15⟩,
  ⟨.sub, 6, 19, 13⟩,
  ⟨.add, 0, 6, 6⟩,
  ⟨.sqr, 17, 2, 0⟩,
  ⟨.mul, 18, 17, 2⟩,
  ⟨.add, 7, 2, 2⟩,
  ⟨.mul, 12, 16, 7⟩,
  ⟨.add, 5, 15, 3⟩,
  ⟨.add, 5, 5, 5⟩,
  ⟨.muln, 14, 17, 5⟩,
  ⟨.add, 1, 13, 19⟩,
  ⟨.add, 1, 1, 1⟩,
  ⟨.add, 1, 1, 1⟩,
  ⟨.wmul, 8, 18, 1⟩,
  ⟨.sqr2, 10, 0, 14⟩,
  ⟨.add, 4, 10, 14⟩,
  ⟨.mulw, 11, 0, 4⟩]

end VG.Impl.P384.AArch64.Tree
