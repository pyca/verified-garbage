module

public import VerifiedGarbage.Impl.Fe48.X86_64.P521C6

/-!
# The P-521 comb's last four-lane statements as steps

The statements of `P521Tree8.tail` (`P521Tree8.lean`), which join the two halves' results, as steps of the six-base
comb's kind (`P521C6.Step`, `P521C6.steps`) in the 24 KiB working space of the four-lane comb. The halves' results
start in the slots at `inAt` (round 0's `x`, `n` and scale, then round 1's); the result is left in the slot at `resAt`.
Generated.

Nothing here is trusted or proved.
-/

@[expose] public section

namespace VG.Impl.Fe48.X86_64.P521Tail

open VG.Impl.Fe48.X86_64

/-- Where the inputs and the result are. -/
def inAt : List Nat := [3680, 4032, 4384, 5536, 5888, 6240]
def resAt : Nat := 3680

def stepsT : List P521C6.Step := [
  .mul false false 4384 6240 6592,
  .lin [238]
    [⟨249, [[⟨0, 1, 1, false⟩], [⟨0, 0, 1, false⟩], [⟨0, 3, 1, false⟩], [⟨0, 2, 1, false⟩]]⟩],
  .mul false false 6592 6944 6944,
  .lin [238]
    [⟨260, [[⟨0, 1, 1, false⟩], [⟨0, 0, 1, false⟩], [⟨0, 3, 1, false⟩], [⟨0, 2, 1, false⟩]]⟩],
  .lin [249]
    [⟨249, [[⟨0, 2, 1, false⟩], [⟨0, 3, 1, false⟩], [⟨0, 0, 1, false⟩], [⟨0, 1, 1, false⟩]]⟩],
  .mul false false 7296 6944 7296,
  .mul false false 6592 7296 6592,
  .mul false false 7296 6240 6240,
  .mul false false 7296 4384 7296,
  .mul false false 6240 6240 4384,
  .mul false false 4384 6240 6240,
  .mul false false 4384 3680 4384,
  .mul false false 6240 4032 6240,
  .mul false false 7296 7296 3680,
  .mul false false 3680 7296 7296,
  .mul false false 3680 5536 3680,
  .mul false false 7296 5888 7296,
  .lin [169, 147]
    [⟨158, [[⟨0, 0, 1, false⟩], [⟨0, 2, 1, false⟩], [⟨1, 0, 1, false⟩], [⟨1, 2, 1, false⟩]]⟩],
  .lin [227, 260]
    [⟨205, [[⟨0, 0, 1, false⟩], [⟨0, 2, 1, false⟩], [⟨1, 0, 1, false⟩], [⟨1, 2, 1, false⟩]]⟩],
  .lin [169, 147]
    [⟨169, [[⟨0, 1, 1, false⟩], [⟨0, 3, 1, false⟩], [⟨1, 1, 1, false⟩], [⟨1, 3, 1, false⟩]]⟩],
  .lin [227, 260]
    [⟨227, [[⟨0, 1, 1, false⟩], [⟨0, 3, 1, false⟩], [⟨1, 1, 1, false⟩], [⟨1, 3, 1, false⟩]]⟩],
  .sum .sub 2 4032 4384 3680,
  .lin [147]
    [⟨216, [[⟨0, 1, 1, false⟩], [⟨0, 0, 1, false⟩], [⟨0, 3, 1, false⟩], [⟨0, 2, 1, false⟩]]⟩],
  .mul true false 3680 5888 5888,
  .lin [147]
    [⟨249, [[⟨0, 1, 1, false⟩], [⟨0, 0, 1, false⟩], [⟨0, 3, 1, false⟩], [⟨0, 2, 1, false⟩]]⟩],
  .lin [216]
    [⟨216, [[⟨0, 2, 1, false⟩], [⟨0, 3, 1, false⟩], [⟨0, 0, 1, false⟩], [⟨0, 1, 1, false⟩]]⟩],
  .mul false false 5888 6944 5888,
  .mul false false 5888 3680 3680,
  .sum .add 0 3680 3680 6944,
  .mul true false 6944 6944 6944,
  .mul false false 6944 3680 7296,
  .sum .add 0 4032 4384 4032,
  .mul false false 6944 4032 6944,
  .sum .sub 2 5536 6240 4032,
  .mul false false 5888 4032 5888,
  .mul false false 5888 5888 4032,
  .sum .sub 2 6944 4032 4032,
  .sum .dsub 0 6944 4032 6944,
  .mul false true 5888 6944 5888,
  .sum .add 0 5536 6240 5536,
  .mul false false 7296 5536 7296,
  .sum .add 0 5888 7296 5888,
  .lin [158]
    [⟨169, [[⟨0, 0, 1, false⟩], [⟨0, 2, 1, false⟩], [⟨0, 0, 1, false⟩], [⟨0, 2, 1, false⟩]]⟩],
  .lin [216]
    [⟨205, [[⟨0, 0, 1, false⟩], [⟨0, 2, 1, false⟩], [⟨0, 0, 1, false⟩], [⟨0, 2, 1, false⟩]]⟩],
  .lin [158]
    [⟨158, [[⟨0, 1, 1, false⟩], [⟨0, 3, 1, false⟩], [⟨0, 1, 1, false⟩], [⟨0, 3, 1, false⟩]]⟩],
  .lin [216]
    [⟨216, [[⟨0, 1, 1, false⟩], [⟨0, 3, 1, false⟩], [⟨0, 1, 1, false⟩], [⟨0, 3, 1, false⟩]]⟩],
  .sum .sub 3 4384 4032 6240,
  .lin [227]
    [⟨249, [[⟨0, 1, 1, false⟩], [⟨0, 0, 1, false⟩], [⟨0, 3, 1, false⟩], [⟨0, 2, 1, false⟩]]⟩],
  .mul true true 6240 6944 6240,
  .sum .add 0 6240 6240 7296,
  .mul true false 7296 7296 7296,
  .mul false false 7296 6240 8192,
  .sum .add 0 4384 4032 4384,
  .mul true false 4384 7296 4384,
  .sum .sub 3 5536 5888 4032,
  .mul true true 4032 6944 4032,
  .mul false false 4032 4032 6944,
  .sum .sub 2 4384 6944 6944,
  .sum .dsub 0 4384 6944 4384,
  .mul false true 4032 4384 4032,
  .sum .add 0 5536 5888 5536,
  .mul true false 5536 8192 5536,
  .sum .add 0 4032 5536 4032,
  .sum .add 0 3680 3680 3680,
  .mul false false 6592 3680 6592,
  .sum .add 0 6240 6240 6240,
  .mul false false 6592 6240 6592,
  .mul false false 6592 6592 3680,
  .lin [249]
    [⟨169, [[⟨0, 1, 1, false⟩], [⟨0, 0, 1, false⟩], [⟨0, 3, 1, false⟩], [⟨0, 2, 1, false⟩]]⟩],
  .lin [158]
    [⟨205, [[⟨0, 1, 1, false⟩], [⟨0, 0, 1, false⟩], [⟨0, 3, 1, false⟩], [⟨0, 2, 1, false⟩]]⟩],
  .sum .sub 2 3680 4384 5888,
  .sum .add 0 3680 4384 3680,
  .mul true true 5888 3680 5888,
  .lin [216]
    [⟨147, [[⟨0, 0, 3, false⟩], [⟨0, 1, 3, false⟩], [⟨0, 2, 3, false⟩], [⟨0, 3, 3, false⟩]]⟩],
  .mul true false 3680 3680 3680,
  .mul true false 5536 5536 6240,
  .mul false false 6240 4384 4384,
  .lin [147, 169, 136]
    [⟨260, [[⟨1, 0, 2, true⟩, ⟨0, 0, 1, false⟩, ⟨2, 0, 3, false⟩], [⟨1, 1, 2, true⟩, ⟨0, 1, 1, false⟩, ⟨2, 0, 3, false⟩], [⟨1, 2, 2, true⟩, ⟨0, 2, 1, false⟩, ⟨2, 0, 3, false⟩], [⟨1, 3, 2, true⟩, ⟨0, 3, 1, false⟩, ⟨2, 0, 3, false⟩]]⟩],
  .mul false false 6240 6240 6240,
  .lin [147, 169, 136]
    [⟨147, [[⟨1, 0, 3, true⟩, ⟨0, 0, 1, false⟩, ⟨2, 0, 4, false⟩], [⟨1, 1, 3, true⟩, ⟨0, 1, 1, false⟩, ⟨2, 0, 4, false⟩], [⟨1, 2, 3, true⟩, ⟨0, 2, 1, false⟩, ⟨2, 0, 4, false⟩], [⟨1, 3, 3, true⟩, ⟨0, 3, 1, false⟩, ⟨2, 0, 4, false⟩]]⟩],
  .lin [216]
    [⟨216, [[⟨0, 0, 3, false⟩], [⟨0, 1, 3, false⟩], [⟨0, 2, 3, false⟩], [⟨0, 3, 3, false⟩]]⟩],
  .mul true false 3680 5888 3680,
  .lin [227, 147, 136]
    [⟨227, [[⟨1, 0, 2, true⟩, ⟨0, 0, 1, true⟩, ⟨2, 0, 4, false⟩], [⟨1, 1, 2, true⟩, ⟨0, 1, 1, true⟩, ⟨2, 0, 4, false⟩], [⟨1, 2, 2, true⟩, ⟨0, 2, 1, true⟩, ⟨2, 0, 4, false⟩], [⟨1, 3, 2, true⟩, ⟨0, 3, 1, true⟩, ⟨2, 0, 4, false⟩]]⟩],
  .mul false false 6592 5536 6592,
  .mul true false 5536 5536 3680,
  .mul false false 3680 5536 5536,
  .mul false false 3680 6944 3680,
  .mul false false 5536 4032 5536,
  .lin [260, 147, 136]
    [⟨158, [[⟨0, 0, 1, true⟩, ⟨1, 0, 1, false⟩, ⟨2, 0, 5, false⟩], [⟨0, 1, 1, true⟩, ⟨1, 1, 1, false⟩, ⟨2, 0, 5, false⟩], [⟨0, 2, 1, true⟩, ⟨1, 2, 1, false⟩, ⟨2, 0, 5, false⟩], [⟨0, 3, 1, true⟩, ⟨1, 3, 1, false⟩, ⟨2, 0, 5, false⟩]]⟩],
  .sum .add 0 4032 4032 4384,
  .mul true true 4384 4384 4384,
  .mul false true 4384 4032 5888,
  .sum .add 0 7296 3680 7296,
  .mul true false 7296 4384 7296,
  .lin [227, 205, 136]
    [⟨147, [[⟨0, 0, 1, true⟩, ⟨1, 0, 1, false⟩, ⟨2, 0, 5, false⟩], [⟨0, 1, 1, true⟩, ⟨1, 1, 1, false⟩, ⟨2, 0, 5, false⟩], [⟨0, 2, 1, true⟩, ⟨1, 2, 1, false⟩, ⟨2, 0, 5, false⟩], [⟨0, 3, 1, true⟩, ⟨1, 3, 1, false⟩, ⟨2, 0, 5, false⟩]]⟩],
  .mul true true 3680 3680 4384,
  .sum .sub 2 7296 4384 4384,
  .sum .dsub 0 7296 4384 7296,
  .mul true true 3680 7296 3680,
  .sum .add 0 6240 5536 6240,
  .mul true false 6240 5888 6240,
  .sum .add 0 3680 6240 3680,
  .sum .add 0 4032 4032 4032,
  .mul false true 6592 4032 6592,
  .mul false false 6592 6592 4032,
  .mul false false 4032 6592 4032,
  .mul false false 6592 4384 6592,
  .lin [147, 158, 238, 136]
    [⟨147, [[⟨2, 0, 2, false⟩], [⟨0, 0, 1, true⟩, ⟨3, 0, 3, false⟩], [⟨1, 0, 2, false⟩], []]⟩]
]

end VG.Impl.Fe48.X86_64.P521Tail
