module

public import VerifiedGarbage.Impl.Fe48.X86_64.P521Half

/-!
# The P-521 comb's tree in each half of eight lanes: its statements as steps

The statements of `P521Tree8.half` (`P521Tree8.lean`) as steps of the six-base comb's kind (`P521C6.Step`), for
`P521Half.steps`: limb loops of linear combinations, products and sums through 352-byte slots of a half of the working
space, as offsets in that half. Leaf `t`'s `x` is in the slot at `leafAt (2 t)` and its `y` at `leafAt (2 t + 1)`;
the bias is at `CS`, the products' constants at `KT` and their spills from 4736. The result's `x`, `n` and scale are
left in the slots at `resAt`. Leaves 0 to 8 are looked up before `stepsH0`, leaf 9 between it and `stepsH1`, and leaf 10
between that and `stepsH2`, so that fewer slots are live at once. Offsets below 1664 (the first 3328 bytes of the working
space) and in [3616, 3904) (where the lookups keep entries) are not used. Generated.

Nothing here is trusted or proved.
-/

@[expose] public section

namespace VG.Impl.Fe48.X86_64.P521Half

open VG.Impl.Fe48.X86_64

/-- Where the bias, the products' constants, the leaves and the results are. -/
def CS : Nat := 4384
def KT : Nat := 3904
def leafAt : List Nat := [1664, 2016, 2368, 2720, 5568, 5920, 6272, 6624, 6976, 7328, 7680, 8032, 8384, 8736, 9088, 9440, 9792, 10144, 5568, 5920, 11552, 11904]
def resAt : List Nat := [5568, 3072, 2720]

def stepsH0 : List P521C6.Step := [
  .sum .sub 2 1664 2368 3072,
  .sum .sub 2 5568 6272 10496,
  .mul true false 10496 3072 10496,
  .sum .sub 2 6976 7680 10848,
  .mul false false 10496 10848 10848,
  .mul false false 10848 10848 11200,
  .mul false false 11200 10848 11552,
  .sum .sub 2 6976 7680 11904,
  .sum .add 0 6976 7680 6976,
  .mul false false 11200 6976 6976,
  .sum .sub 3 7328 8032 7680,
  .mul true false 7680 10496 7680,
  .mul false false 7680 7680 10496,
  .sum .sub 2 6976 10496 10496,
  .sum .dsub 0 6976 10496 6976,
  .mul false true 7680 6976 7680,
  .sum .add 3 7328 8032 7328,
  .mul true false 7328 11552 7328,
  .sum .add 0 7680 7328 7680,
  .mul true false 11904 3072 3072,
  .sum .sub 2 5568 6272 6976,
  .mul true false 6976 11904 6976,
  .sum .add 0 5568 6272 5568,
  .mul false false 11200 5568 5568,
  .sum .sub 3 5920 6624 6272,
  .mul true false 6272 3072 6272,
  .mul false false 6272 6272 3072,
  .sum .sub 2 5568 3072 3072,
  .sum .dsub 0 5568 3072 5568,
  .mul false true 6272 5568 6272,
  .sum .add 3 5920 6624 5920,
  .mul true false 5920 11552 5920,
  .sum .add 0 6272 5920 6272,
  .sum .add 0 1664 2368 1664,
  .mul false false 11200 1664 11200,
  .sum .sub 3 2016 2720 1664,
  .mul true false 1664 6976 1664,
  .mul false false 1664 1664 2368,
  .sum .sub 2 11200 2368 2368,
  .sum .dsub 0 11200 2368 11200,
  .mul false true 1664 11200 1664,
  .sum .add 3 2016 2720 2016,
  .mul true false 2016 11552 2016,
  .sum .add 0 1664 2016 1664,
  .sum .sub 2 8384 9088 2016,
  .mul false false 10848 2016 2016]

def stepsH1 : List P521C6.Step := [
  .sum .sub 2 9792 5568 2720,
  .mul false false 2016 2720 2720,
  .mul false false 2720 2720 6624,
  .mul false false 6624 2720 6976,
  .sum .sub 2 9792 5568 7328,
  .sum .add 0 9792 5568 8032,
  .mul false false 6624 8032 8032,
  .sum .sub 3 10144 5920 11200,
  .mul true false 11200 2016 11200,
  .mul false false 11200 11200 2016,
  .sum .sub 2 8032 2016 2016,
  .sum .dsub 0 8032 2016 8032,
  .mul false true 11200 8032 11200,
  .sum .add 3 10144 5920 10144,
  .mul true false 10144 6976 10144,
  .sum .add 0 11200 10144 11200,
  .mul false false 10848 7328 10848,
  .sum .add 0 8384 9088 5920,
  .mul false false 6624 5920 5920,
  .sum .sub 3 8736 9440 7328,
  .mul true false 7328 10848 7328,
  .mul false false 7328 7328 8032,
  .sum .sub 2 5920 8032 8032,
  .sum .dsub 0 5920 8032 5920,
  .mul false true 7328 5920 7328,
  .sum .add 3 8736 9440 8736,
  .mul true false 8736 6976 8736,
  .sum .add 0 7328 8736 7328]

def stepsH2 : List P521C6.Step := [
  .mul false false 11552 6624 11552,
  .lin [404, 169]
    [⟨404, [[⟨0, 0, 2, true⟩, ⟨1, 0, 3, false⟩], [⟨0, 1, 2, true⟩, ⟨1, 0, 3, false⟩], [⟨0, 2, 2, true⟩, ⟨1, 0, 3, false⟩], [⟨0, 3, 2, true⟩, ⟨1, 0, 3, false⟩]]⟩],
  .mul true false 11904 6976 11904,
  .sum .sub 2 8384 9088 8384,
  .sum .sub 2 9792 5568 9792,
  .mul true false 8384 9792 8384,
  .mul false false 8384 8384 5568,
  .mul false false 5568 8384 5920,
  .mul false false 5568 2368 5568,
  .mul false false 5920 1664 5920,
  .mul false false 8384 8384 1664,
  .mul false false 1664 8384 2368,
  .mul false false 1664 3072 1664,
  .mul false false 2368 6272 2368,
  .mul false false 8384 8384 3072,
  .mul false false 3072 8384 8384,
  .mul false false 3072 10496 3072,
  .mul false false 8384 7680 8384,
  .sum .sub 2 5568 1664 6272,
  .sum .sub 2 3072 8032 6624,
  .mul true false 6624 6272 6624,
  .lin [95, 393, 169]
    [⟨250, [[⟨0, 0, 1, true⟩, ⟨1, 0, 1, false⟩, ⟨2, 0, 4, false⟩], [⟨0, 1, 1, true⟩, ⟨1, 1, 1, false⟩, ⟨2, 0, 4, false⟩], [⟨0, 2, 1, true⟩, ⟨1, 2, 1, false⟩, ⟨2, 0, 4, false⟩], [⟨0, 3, 1, true⟩, ⟨1, 3, 1, false⟩, ⟨2, 0, 4, false⟩]]⟩],
  .mul true false 6976 6624 6976,
  .sum .add 0 6976 6976 7680,
  .mul true false 7680 7680 7680,
  .mul false false 7680 6976 8736,
  .lin [95, 393, 169]
    [⟨316, [[⟨0, 0, 1, true⟩, ⟨1, 0, 1, false⟩, ⟨2, 0, 4, false⟩], [⟨0, 1, 1, true⟩, ⟨1, 1, 1, false⟩, ⟨2, 0, 4, false⟩], [⟨0, 2, 1, true⟩, ⟨1, 2, 1, false⟩, ⟨2, 0, 4, false⟩], [⟨0, 3, 1, true⟩, ⟨1, 3, 1, false⟩, ⟨2, 0, 4, false⟩]]⟩],
  .sum .add 0 2016 11552 2016,
  .mul true false 2016 7680 2016,
  .sum .sub 3 11200 11904 9440,
  .mul true false 9440 6624 9440,
  .mul false false 9440 9440 6624,
  .sum .sub 2 2016 6624 6624,
  .sum .dsub 0 2016 6624 2016,
  .mul false true 9440 2016 9440,
  .sum .add 0 11200 11904 11200,
  .mul false false 8736 11200 11200,
  .sum .add 0 9440 11200 9440,
  .mul true false 9088 6272 6272,
  .sum .sub 2 3072 8032 2016,
  .mul true true 2016 9088 2016,
  .sum .add 0 8032 3072 8032,
  .mul true false 8032 7680 8032,
  .sum .sub 2 8384 7328 3072,
  .mul true false 3072 6272 3072,
  .mul false false 3072 3072 6272,
  .sum .sub 2 8032 6272 6272,
  .sum .dsub 0 8032 6272 8032,
  .mul false true 3072 8032 3072,
  .sum .add 0 7328 8384 7328,
  .mul false false 8736 7328 7328,
  .sum .add 0 3072 7328 3072,
  .sum .add 0 5568 1664 5568,
  .mul false false 7680 5568 7680,
  .sum .sub 2 5920 2368 1664,
  .mul false false 2016 1664 2016,
  .mul false false 2016 2016 1664,
  .sum .sub 2 7680 1664 1664,
  .sum .dsub 0 7680 1664 7680,
  .mul false true 2016 7680 2016,
  .sum .add 0 5920 2368 5920,
  .mul false false 8736 5920 8736,
  .sum .add 0 2016 8736 2016,
  .sum .sub 3 1664 6272 2368,
  .sum .add 0 2368 2368 5568,
  .mul true true 5568 5568 5568,
  .mul false true 5568 2368 5920,
  .sum .add 0 6272 1664 6272,
  .mul true false 6272 5568 6272,
  .sum .sub 3 2016 3072 1664,
  .mul true true 1664 1664 7328,
  .sum .sub 2 6272 7328 7328,
  .sum .dsub 0 6272 7328 6272,
  .mul true true 1664 6272 1664,
  .sum .add 0 3072 2016 3072,
  .mul true false 3072 5920 3072,
  .sum .add 0 1664 3072 1664,
  .mul false false 5568 6624 5568,
  .lin [327, 169]
    [⟨327, [[⟨0, 0, 2, true⟩, ⟨1, 0, 5, false⟩], [⟨0, 1, 2, true⟩, ⟨1, 0, 5, false⟩], [⟨0, 2, 2, true⟩, ⟨1, 0, 5, false⟩], [⟨0, 3, 2, true⟩, ⟨1, 0, 5, false⟩]]⟩],
  .mul true false 9440 5920 9440,
  .lin [261, 206, 169]
    [⟨95, [[⟨0, 0, 1, true⟩, ⟨1, 0, 1, false⟩, ⟨2, 0, 4, false⟩], [⟨0, 1, 1, true⟩, ⟨1, 1, 1, false⟩, ⟨2, 0, 4, false⟩], [⟨0, 2, 1, true⟩, ⟨1, 2, 1, false⟩, ⟨2, 0, 4, false⟩], [⟨0, 3, 1, true⟩, ⟨1, 3, 1, false⟩, ⟨2, 0, 4, false⟩]]⟩],
  .sum .add 0 2016 2016 3072,
  .mul true true 3072 3072 3072,
  .mul false true 3072 2016 5920,
  .sum .add 0 7328 5568 7328,
  .mul true false 7328 3072 7328,
  .sum .sub 3 1664 9440 3072,
  .mul true true 3072 3072 5568,
  .sum .sub 2 7328 5568 5568,
  .sum .dsub 0 7328 5568 7328,
  .mul true true 3072 7328 3072,
  .sum .add 0 1664 9440 1664,
  .mul false false 5920 1664 5920,
  .sum .add 0 3072 5920 3072,
  .sum .add 0 6976 6976 6976,
  .mul false false 2720 6976 2720,
  .sum .add 0 2368 2368 2368,
  .mul false true 2720 2368 2720,
  .sum .add 0 2016 2016 2016,
  .mul false true 2720 2016 2720]

end VG.Impl.Fe48.X86_64.P521Half
