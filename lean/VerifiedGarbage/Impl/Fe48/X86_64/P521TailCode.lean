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
def inAt : List Nat := [3680, 4032, 4384, 6848, 7200, 8192]
def resAt : Nat := 3680

def stepsT : List P521C6.Step := [
  .lin [147, 246]
    [⟨147, [[⟨0, 0, 1, false⟩], [⟨0, 2, 1, false⟩], [⟨1, 0, 1, false⟩], [⟨1, 2, 1, false⟩]]⟩,
    ⟨246, [[⟨0, 1, 1, false⟩], [⟨0, 3, 1, false⟩], [⟨1, 1, 1, false⟩], [⟨1, 3, 1, false⟩]]⟩],
  .lin [158, 257]
    [⟨158, [[⟨0, 0, 1, false⟩], [⟨0, 2, 1, false⟩], [⟨1, 0, 1, false⟩], [⟨1, 2, 1, false⟩]]⟩,
    ⟨257, [[⟨0, 1, 1, false⟩], [⟨0, 3, 1, false⟩], [⟨1, 1, 1, false⟩], [⟨1, 3, 1, false⟩]]⟩],
  .lin [169, 288]
    [⟨169, [[⟨0, 0, 1, false⟩], [⟨0, 2, 1, false⟩], [⟨1, 0, 1, false⟩], [⟨1, 2, 1, false⟩]]⟩,
    ⟨288, [[⟨0, 1, 1, false⟩], [⟨0, 3, 1, false⟩], [⟨1, 1, 1, false⟩], [⟨1, 3, 1, false⟩]]⟩],
  .mul false false 8192 8192 8544,
  .sum .sub 2 8544 6848 8896,
  .sum .add 0 8544 6848 8544,
  .mul true true 8896 8544 8896,
  .lin [310]
    [⟨299, [[⟨0, 0, 3, false⟩], [⟨0, 1, 3, false⟩], [⟨0, 2, 3, false⟩], [⟨0, 3, 3, false⟩]]⟩],
  .mul true false 8544 8544 8544,
  .mul false false 8192 7200 8192,
  .mul true false 7200 7200 9248,
  .mul false false 9248 6848 6848,
  .lin [299, 246, 136]
    [⟨257, [[⟨1, 0, 2, true⟩, ⟨0, 0, 1, false⟩, ⟨2, 0, 3, false⟩], [⟨1, 1, 2, true⟩, ⟨0, 1, 1, false⟩, ⟨2, 0, 3, false⟩], [⟨1, 2, 2, true⟩, ⟨0, 2, 1, false⟩, ⟨2, 0, 3, false⟩], [⟨1, 3, 2, true⟩, ⟨0, 3, 1, false⟩, ⟨2, 0, 3, false⟩]]⟩],
  .mul false false 9248 9248 9248,
  .lin [299, 246, 136]
    [⟨299, [[⟨1, 0, 3, true⟩, ⟨0, 0, 1, false⟩, ⟨2, 0, 4, false⟩], [⟨1, 1, 3, true⟩, ⟨0, 1, 1, false⟩, ⟨2, 0, 4, false⟩], [⟨1, 2, 3, true⟩, ⟨0, 2, 1, false⟩, ⟨2, 0, 4, false⟩], [⟨1, 3, 3, true⟩, ⟨0, 3, 1, false⟩, ⟨2, 0, 4, false⟩]]⟩],
  .lin [310]
    [⟨310, [[⟨0, 0, 3, false⟩], [⟨0, 1, 3, false⟩], [⟨0, 2, 3, false⟩], [⟨0, 3, 3, false⟩]]⟩],
  .mul true false 8544 8896 8544,
  .lin [321, 299, 136]
    [⟨321, [[⟨1, 0, 2, true⟩, ⟨0, 0, 1, true⟩, ⟨2, 0, 4, false⟩], [⟨1, 1, 2, true⟩, ⟨0, 1, 1, true⟩, ⟨2, 0, 4, false⟩], [⟨1, 2, 2, true⟩, ⟨0, 2, 1, true⟩, ⟨2, 0, 4, false⟩], [⟨1, 3, 2, true⟩, ⟨0, 3, 1, true⟩, ⟨2, 0, 4, false⟩]]⟩],
  .mul false false 8192 8192 8544,
  .sum .sub 2 8544 7200 8896,
  .sum .add 0 8544 7200 8544,
  .mul true true 8896 8544 8896,
  .lin [310]
    [⟨299, [[⟨0, 0, 3, false⟩], [⟨0, 1, 3, false⟩], [⟨0, 2, 3, false⟩], [⟨0, 3, 3, false⟩]]⟩],
  .mul true false 8544 8544 8544,
  .mul false false 8192 9248 8192,
  .mul true false 9248 9248 9248,
  .mul false true 9248 7200 7200,
  .lin [299, 257, 136]
    [⟨246, [[⟨1, 0, 2, true⟩, ⟨0, 0, 1, false⟩, ⟨2, 0, 3, false⟩], [⟨1, 1, 2, true⟩, ⟨0, 1, 1, false⟩, ⟨2, 0, 3, false⟩], [⟨1, 2, 2, true⟩, ⟨0, 2, 1, false⟩, ⟨2, 0, 3, false⟩], [⟨1, 3, 2, true⟩, ⟨0, 3, 1, false⟩, ⟨2, 0, 3, false⟩]]⟩],
  .mul false false 9248 9248 9248,
  .lin [299, 257, 136]
    [⟨299, [[⟨1, 0, 3, true⟩, ⟨0, 0, 1, false⟩, ⟨2, 0, 4, false⟩], [⟨1, 1, 3, true⟩, ⟨0, 1, 1, false⟩, ⟨2, 0, 4, false⟩], [⟨1, 2, 3, true⟩, ⟨0, 2, 1, false⟩, ⟨2, 0, 4, false⟩], [⟨1, 3, 3, true⟩, ⟨0, 3, 1, false⟩, ⟨2, 0, 4, false⟩]]⟩],
  .lin [310]
    [⟨310, [[⟨0, 0, 3, false⟩], [⟨0, 1, 3, false⟩], [⟨0, 2, 3, false⟩], [⟨0, 3, 3, false⟩]]⟩],
  .mul true false 8544 8896 8544,
  .lin [321, 299, 136]
    [⟨321, [[⟨1, 0, 2, true⟩, ⟨0, 0, 1, true⟩, ⟨2, 0, 4, false⟩], [⟨1, 1, 2, true⟩, ⟨0, 1, 1, true⟩, ⟨2, 0, 4, false⟩], [⟨1, 2, 2, true⟩, ⟨0, 2, 1, true⟩, ⟨2, 0, 4, false⟩], [⟨1, 3, 2, true⟩, ⟨0, 3, 1, true⟩, ⟨2, 0, 4, false⟩]]⟩],
  .mul false false 4384 8192 8544,
  .lin [299]
    [⟨310, [[⟨0, 1, 1, false⟩], [⟨0, 0, 1, false⟩], [⟨0, 3, 1, false⟩], [⟨0, 2, 1, false⟩]]⟩],
  .mul false false 8544 8896 8896,
  .lin [299]
    [⟨257, [[⟨0, 1, 1, false⟩], [⟨0, 0, 1, false⟩], [⟨0, 3, 1, false⟩], [⟨0, 2, 1, false⟩]]⟩],
  .lin [310]
    [⟨310, [[⟨0, 2, 1, false⟩], [⟨0, 3, 1, false⟩], [⟨0, 0, 1, false⟩], [⟨0, 1, 1, false⟩]]⟩],
  .mul false false 7200 8896 7200,
  .mul false false 8544 7200 8544,
  .mul false false 7200 8192 8192,
  .mul false false 7200 4384 7200,
  .mul false false 7200 7200 8896,
  .mul false false 8896 7200 7200,
  .mul false true 8896 6848 4384,
  .mul false false 8192 8192 8896,
  .mul false false 8896 8192 8192,
  .mul false false 8192 4032 6848,
  .mul false false 8896 3680 4032,
  .mul false false 7200 9248 8192,
  .sum .sub 2 4032 4384 3680,
  .lin [147]
    [⟨257, [[⟨0, 1, 1, false⟩], [⟨0, 0, 1, false⟩], [⟨0, 3, 1, false⟩], [⟨0, 2, 1, false⟩]]⟩],
  .mul true false 3680 7200 7200,
  .lin [147]
    [⟨310, [[⟨0, 1, 1, false⟩], [⟨0, 0, 1, false⟩], [⟨0, 3, 1, false⟩], [⟨0, 2, 1, false⟩]]⟩],
  .lin [257]
    [⟨257, [[⟨0, 2, 1, false⟩], [⟨0, 3, 1, false⟩], [⟨0, 0, 1, false⟩], [⟨0, 1, 1, false⟩]]⟩],
  .mul false false 7200 8896 7200,
  .mul false false 7200 3680 3680,
  .sum .add 0 3680 3680 8896,
  .mul true false 8896 8896 8896,
  .mul false false 8896 3680 9248,
  .sum .add 0 4032 4384 4032,
  .mul false false 8896 4032 8896,
  .sum .sub 2 6848 8192 4032,
  .mul false false 7200 4032 7200,
  .mul false false 7200 7200 4032,
  .sum .sub 2 8896 4032 4032,
  .sum .dsub 0 8896 4032 8896,
  .mul false true 7200 8896 7200,
  .sum .add 0 6848 8192 6848,
  .mul false false 9248 6848 9248,
  .sum .add 0 7200 9248 7200,
  .lin [158]
    [⟨169, [[⟨0, 0, 1, false⟩], [⟨0, 2, 1, false⟩], [⟨0, 0, 1, false⟩], [⟨0, 2, 1, false⟩]]⟩],
  .lin [257]
    [⟨246, [[⟨0, 0, 1, false⟩], [⟨0, 2, 1, false⟩], [⟨0, 0, 1, false⟩], [⟨0, 2, 1, false⟩]]⟩],
  .lin [158]
    [⟨158, [[⟨0, 1, 1, false⟩], [⟨0, 3, 1, false⟩], [⟨0, 1, 1, false⟩], [⟨0, 3, 1, false⟩]]⟩],
  .lin [257]
    [⟨257, [[⟨0, 1, 1, false⟩], [⟨0, 3, 1, false⟩], [⟨0, 1, 1, false⟩], [⟨0, 3, 1, false⟩]]⟩],
  .sum .sub 3 4384 4032 8192,
  .lin [288]
    [⟨310, [[⟨0, 1, 1, false⟩], [⟨0, 0, 1, false⟩], [⟨0, 3, 1, false⟩], [⟨0, 2, 1, false⟩]]⟩],
  .mul true true 8192 8896 8192,
  .sum .add 0 8192 8192 9248,
  .mul true false 9248 9248 9248,
  .mul false false 9248 8192 9600,
  .sum .add 0 4384 4032 4384,
  .mul true false 4384 9248 4384,
  .sum .sub 3 6848 7200 4032,
  .mul true true 4032 8896 4032,
  .mul false false 4032 4032 8896,
  .sum .sub 2 4384 8896 8896,
  .sum .dsub 0 4384 8896 4384,
  .mul false true 4032 4384 4032,
  .sum .add 0 6848 7200 6848,
  .mul true false 6848 9600 6848,
  .sum .add 0 4032 6848 4032,
  .sum .add 0 3680 3680 3680,
  .mul false false 8544 3680 8544,
  .sum .add 0 8192 8192 8192,
  .mul false false 8544 8192 8544,
  .mul false false 8544 8544 3680,
  .lin [310]
    [⟨169, [[⟨0, 1, 1, false⟩], [⟨0, 0, 1, false⟩], [⟨0, 3, 1, false⟩], [⟨0, 2, 1, false⟩]]⟩],
  .lin [158]
    [⟨246, [[⟨0, 1, 1, false⟩], [⟨0, 0, 1, false⟩], [⟨0, 3, 1, false⟩], [⟨0, 2, 1, false⟩]]⟩],
  .sum .sub 2 3680 4384 7200,
  .sum .add 0 3680 4384 3680,
  .mul true true 7200 3680 7200,
  .lin [257]
    [⟨147, [[⟨0, 0, 3, false⟩], [⟨0, 1, 3, false⟩], [⟨0, 2, 3, false⟩], [⟨0, 3, 3, false⟩]]⟩],
  .mul true false 3680 3680 3680,
  .mul true false 6848 6848 8192,
  .mul false false 8192 4384 4384,
  .lin [147, 169, 136]
    [⟨321, [[⟨1, 0, 2, true⟩, ⟨0, 0, 1, false⟩, ⟨2, 0, 3, false⟩], [⟨1, 1, 2, true⟩, ⟨0, 1, 1, false⟩, ⟨2, 0, 3, false⟩], [⟨1, 2, 2, true⟩, ⟨0, 2, 1, false⟩, ⟨2, 0, 3, false⟩], [⟨1, 3, 2, true⟩, ⟨0, 3, 1, false⟩, ⟨2, 0, 3, false⟩]]⟩],
  .mul false false 8192 8192 8192,
  .lin [147, 169, 136]
    [⟨147, [[⟨1, 0, 3, true⟩, ⟨0, 0, 1, false⟩, ⟨2, 0, 4, false⟩], [⟨1, 1, 3, true⟩, ⟨0, 1, 1, false⟩, ⟨2, 0, 4, false⟩], [⟨1, 2, 3, true⟩, ⟨0, 2, 1, false⟩, ⟨2, 0, 4, false⟩], [⟨1, 3, 3, true⟩, ⟨0, 3, 1, false⟩, ⟨2, 0, 4, false⟩]]⟩],
  .lin [257]
    [⟨257, [[⟨0, 0, 3, false⟩], [⟨0, 1, 3, false⟩], [⟨0, 2, 3, false⟩], [⟨0, 3, 3, false⟩]]⟩],
  .mul true false 3680 7200 3680,
  .lin [288, 147, 136]
    [⟨288, [[⟨1, 0, 2, true⟩, ⟨0, 0, 1, true⟩, ⟨2, 0, 4, false⟩], [⟨1, 1, 2, true⟩, ⟨0, 1, 1, true⟩, ⟨2, 0, 4, false⟩], [⟨1, 2, 2, true⟩, ⟨0, 2, 1, true⟩, ⟨2, 0, 4, false⟩], [⟨1, 3, 2, true⟩, ⟨0, 3, 1, true⟩, ⟨2, 0, 4, false⟩]]⟩],
  .mul false false 8544 6848 8544,
  .mul true false 6848 6848 3680,
  .mul false false 3680 6848 6848,
  .mul false false 3680 8896 3680,
  .mul false false 6848 4032 6848,
  .lin [321, 147, 136]
    [⟨158, [[⟨0, 0, 1, true⟩, ⟨1, 0, 1, false⟩, ⟨2, 0, 5, false⟩], [⟨0, 1, 1, true⟩, ⟨1, 1, 1, false⟩, ⟨2, 0, 5, false⟩], [⟨0, 2, 1, true⟩, ⟨1, 2, 1, false⟩, ⟨2, 0, 5, false⟩], [⟨0, 3, 1, true⟩, ⟨1, 3, 1, false⟩, ⟨2, 0, 5, false⟩]]⟩],
  .sum .add 0 4032 4032 4384,
  .mul true true 4384 4384 4384,
  .mul false true 4384 4032 7200,
  .sum .add 0 9248 3680 9248,
  .mul true false 9248 4384 9248,
  .lin [288, 246, 136]
    [⟨147, [[⟨0, 0, 1, true⟩, ⟨1, 0, 1, false⟩, ⟨2, 0, 5, false⟩], [⟨0, 1, 1, true⟩, ⟨1, 1, 1, false⟩, ⟨2, 0, 5, false⟩], [⟨0, 2, 1, true⟩, ⟨1, 2, 1, false⟩, ⟨2, 0, 5, false⟩], [⟨0, 3, 1, true⟩, ⟨1, 3, 1, false⟩, ⟨2, 0, 5, false⟩]]⟩],
  .mul true true 3680 3680 4384,
  .sum .sub 2 9248 4384 4384,
  .sum .dsub 0 9248 4384 9248,
  .mul true true 3680 9248 3680,
  .sum .add 0 8192 6848 8192,
  .mul true false 8192 7200 8192,
  .sum .add 0 3680 8192 3680,
  .sum .add 0 4032 4032 4032,
  .mul false true 8544 4032 8544,
  .mul false false 8544 8544 4032,
  .mul false false 4032 8544 4032,
  .mul false false 8544 4384 8544,
  .lin [147, 158, 299, 136]
    [⟨147, [[⟨2, 0, 2, false⟩], [⟨0, 0, 1, true⟩, ⟨3, 0, 3, false⟩], [⟨1, 0, 2, false⟩], []]⟩],
  .car 3680 0
]

end VG.Impl.Fe48.X86_64.P521Tail
