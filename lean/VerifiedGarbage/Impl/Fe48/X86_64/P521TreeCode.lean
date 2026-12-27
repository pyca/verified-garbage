module

public import VerifiedGarbage.Impl.Fe48.X86_64.P521C6

/-!
# The P-521 comb of four lanes: its statements as steps of the six-base comb's kind

The statements of `P521Tree.comb` (`P521Tree.lean`), as the steps of the six-base comb (`P521C6.Step`: limb loops of
linear combinations, products and carries through 352-byte slots), before (`stepsA`) and after (`stepsB`) the leaves
`10` and `21` of every lane are selected: the other leaves are in the slots from `LX` on, leaf `11 r + t`'s `x` at
`LX + 704 (10 r + t)` and its `y` 352 bytes on; the late leaves' `x` at `LY0` (round 0) and `LY1` (round 1), their `y`
352 bytes on; the constants (biases) at `CS`. The result is left in `ymm0`–`ymm10`. Generated.

Nothing here is trusted or proved.
-/

@[expose] public section

namespace VG.Impl.Fe48.X86_64.P521Tree

open VG.Impl.Fe48.X86_64

/-- Where the leaves are, the late leaves, and the constants. -/
def LX : Nat := 8192
def LY0 : Nat := 8544
def LY1 : Nat := 9952
def CS : Nat := 3328

def stepsA : List P521C6.Step := [
  .lin [288, 310, 136, 332, 354]
    [⟨147, [[⟨0, 0, 1, true⟩, ⟨1, 0, 1, false⟩, ⟨2, 0, 2, false⟩], [⟨0, 1, 1, true⟩, ⟨1, 1, 1, false⟩, ⟨2, 0, 2, false⟩], [⟨0, 2, 1, true⟩, ⟨1, 2, 1, false⟩, ⟨2, 0, 2, false⟩], [⟨0, 3, 1, true⟩, ⟨1, 3, 1, false⟩, ⟨2, 0, 2, false⟩]]⟩,
    ⟨158, [[⟨3, 0, 1, true⟩, ⟨4, 0, 1, false⟩, ⟨2, 0, 2, false⟩], [⟨3, 1, 1, true⟩, ⟨4, 1, 1, false⟩, ⟨2, 0, 2, false⟩], [⟨3, 2, 1, true⟩, ⟨4, 2, 1, false⟩, ⟨2, 0, 2, false⟩], [⟨3, 3, 1, true⟩, ⟨4, 3, 1, false⟩, ⟨2, 0, 2, false⟩]]⟩],
  .mul true false 4032 3680 4032,
  .lin [376, 398, 136]
    [⟨169, [[⟨0, 0, 1, true⟩, ⟨1, 0, 1, false⟩, ⟨2, 0, 2, false⟩], [⟨0, 1, 1, true⟩, ⟨1, 1, 1, false⟩, ⟨2, 0, 2, false⟩], [⟨0, 2, 1, true⟩, ⟨1, 2, 1, false⟩, ⟨2, 0, 2, false⟩], [⟨0, 3, 1, true⟩, ⟨1, 3, 1, false⟩, ⟨2, 0, 2, false⟩]]⟩],
  .mul false false 4032 4384 4384,
  .lin [420, 442, 136]
    [⟨205, [[⟨0, 0, 1, true⟩, ⟨1, 0, 1, false⟩, ⟨2, 0, 2, false⟩], [⟨0, 1, 1, true⟩, ⟨1, 1, 1, false⟩, ⟨2, 0, 2, false⟩], [⟨0, 2, 1, true⟩, ⟨1, 2, 1, false⟩, ⟨2, 0, 2, false⟩], [⟨0, 3, 1, true⟩, ⟨1, 3, 1, false⟩, ⟨2, 0, 2, false⟩]]⟩],
  .mul false false 4384 5536 5536,
  .lin [464, 486, 136]
    [⟨216, [[⟨0, 0, 1, true⟩, ⟨1, 0, 1, false⟩, ⟨2, 0, 2, false⟩], [⟨0, 1, 1, true⟩, ⟨1, 1, 1, false⟩, ⟨2, 0, 2, false⟩], [⟨0, 2, 1, true⟩, ⟨1, 2, 1, false⟩, ⟨2, 0, 2, false⟩], [⟨0, 3, 1, true⟩, ⟨1, 3, 1, false⟩, ⟨2, 0, 2, false⟩]]⟩],
  .mul false false 5536 5888 5888,
  .lin [508, 530, 136]
    [⟨227, [[⟨0, 0, 1, true⟩, ⟨1, 0, 1, false⟩, ⟨2, 0, 2, false⟩], [⟨0, 1, 1, true⟩, ⟨1, 1, 1, false⟩, ⟨2, 0, 2, false⟩], [⟨0, 2, 1, true⟩, ⟨1, 2, 1, false⟩, ⟨2, 0, 2, false⟩], [⟨0, 3, 1, true⟩, ⟨1, 3, 1, false⟩, ⟨2, 0, 2, false⟩]]⟩],
  .mul false false 5888 6240 6240,
  .lin [552, 574, 136]
    [⟨238, [[⟨0, 0, 1, true⟩, ⟨1, 0, 1, false⟩, ⟨2, 0, 2, false⟩], [⟨0, 1, 1, true⟩, ⟨1, 1, 1, false⟩, ⟨2, 0, 2, false⟩], [⟨0, 2, 1, true⟩, ⟨1, 2, 1, false⟩, ⟨2, 0, 2, false⟩], [⟨0, 3, 1, true⟩, ⟨1, 3, 1, false⟩, ⟨2, 0, 2, false⟩]]⟩],
  .mul false false 6240 6592 6592,
  .lin [596, 618, 136]
    [⟨249, [[⟨0, 0, 1, true⟩, ⟨1, 0, 1, false⟩, ⟨2, 0, 2, false⟩], [⟨0, 1, 1, true⟩, ⟨1, 1, 1, false⟩, ⟨2, 0, 2, false⟩], [⟨0, 2, 1, true⟩, ⟨1, 2, 1, false⟩, ⟨2, 0, 2, false⟩], [⟨0, 3, 1, true⟩, ⟨1, 3, 1, false⟩, ⟨2, 0, 2, false⟩]]⟩],
  .mul false false 6592 6944 6944,
  .lin [640, 662, 136]
    [⟨260, [[⟨0, 0, 1, true⟩, ⟨1, 0, 1, false⟩, ⟨2, 0, 2, false⟩], [⟨0, 1, 1, true⟩, ⟨1, 1, 1, false⟩, ⟨2, 0, 2, false⟩], [⟨0, 2, 1, true⟩, ⟨1, 2, 1, false⟩, ⟨2, 0, 2, false⟩], [⟨0, 3, 1, true⟩, ⟨1, 3, 1, false⟩, ⟨2, 0, 2, false⟩]]⟩],
  .mul false false 6944 7296 7296,
  .lin [684, 706, 136]
    [⟨728, [[⟨0, 0, 1, true⟩, ⟨1, 0, 1, false⟩, ⟨2, 0, 2, false⟩], [⟨0, 1, 1, true⟩, ⟨1, 1, 1, false⟩, ⟨2, 0, 2, false⟩], [⟨0, 2, 1, true⟩, ⟨1, 2, 1, false⟩, ⟨2, 0, 2, false⟩], [⟨0, 3, 1, true⟩, ⟨1, 3, 1, false⟩, ⟨2, 0, 2, false⟩]]⟩],
  .mul false false 7296 22272 22272,
  .mul false false 22272 22272 22624,
  .mul false false 22624 22272 22976,
  .lin [684, 706, 136]
    [⟨761, [[⟨0, 0, 1, true⟩, ⟨1, 0, 1, false⟩, ⟨2, 0, 2, false⟩], [⟨0, 1, 1, true⟩, ⟨1, 1, 1, false⟩, ⟨2, 0, 2, false⟩], [⟨0, 2, 1, true⟩, ⟨1, 2, 1, false⟩, ⟨2, 0, 2, false⟩], [⟨0, 3, 1, true⟩, ⟨1, 3, 1, false⟩, ⟨2, 0, 2, false⟩]]⟩,
    ⟨772, [[⟨1, 0, 1, false⟩, ⟨0, 0, 1, false⟩], [⟨1, 1, 1, false⟩, ⟨0, 1, 1, false⟩], [⟨1, 2, 1, false⟩, ⟨0, 2, 1, false⟩], [⟨1, 3, 1, false⟩, ⟨0, 3, 1, false⟩]]⟩],
  .mul false false 22624 23680 23680,
  .lin [695, 717, 136]
    [⟨684, [[⟨0, 0, 1, true⟩, ⟨1, 0, 1, false⟩, ⟨2, 0, 2, false⟩], [⟨0, 1, 1, true⟩, ⟨1, 1, 1, false⟩, ⟨2, 0, 2, false⟩], [⟨0, 2, 1, true⟩, ⟨1, 2, 1, false⟩, ⟨2, 0, 2, false⟩], [⟨0, 3, 1, true⟩, ⟨1, 3, 1, false⟩, ⟨2, 0, 2, false⟩]]⟩],
  .mul false false 7296 20864 20864,
  .mul false false 20864 20864 7296,
  .lin [772, 260, 136]
    [⟨706, [[⟨0, 0, 1, true⟩, ⟨1, 0, 1, false⟩, ⟨2, 0, 2, false⟩], [⟨0, 1, 1, true⟩, ⟨1, 1, 1, false⟩, ⟨2, 0, 2, false⟩], [⟨0, 2, 1, true⟩, ⟨1, 2, 1, false⟩, ⟨2, 0, 2, false⟩], [⟨0, 3, 1, true⟩, ⟨1, 3, 1, false⟩, ⟨2, 0, 2, false⟩]]⟩],
  .lin [772, 706]
    [⟨260, [[⟨0, 0, 1, true⟩, ⟨1, 0, 2, false⟩], [⟨0, 1, 1, true⟩, ⟨1, 1, 2, false⟩], [⟨0, 2, 1, true⟩, ⟨1, 2, 2, false⟩], [⟨0, 3, 1, true⟩, ⟨1, 3, 2, false⟩]]⟩],
  .mul false true 20864 7296 7296,
  .lin [717, 695]
    [⟨684, [[⟨0, 0, 1, false⟩, ⟨1, 0, 1, false⟩], [⟨0, 1, 1, false⟩, ⟨1, 1, 1, false⟩], [⟨0, 2, 1, false⟩, ⟨1, 2, 1, false⟩], [⟨0, 3, 1, false⟩, ⟨1, 3, 1, false⟩]]⟩],
  .mul false false 22976 20864 20864,
  .lin [684, 260]
    [⟨695, [[⟨0, 0, 1, false⟩, ⟨1, 0, 1, false⟩], [⟨0, 1, 1, false⟩, ⟨1, 1, 1, false⟩], [⟨0, 2, 1, false⟩, ⟨1, 2, 1, false⟩], [⟨0, 3, 1, false⟩, ⟨1, 3, 1, false⟩]]⟩],
  .mul false false 6944 23328 6944,
  .lin [640, 662, 136]
    [⟨260, [[⟨0, 0, 1, true⟩, ⟨1, 0, 1, false⟩, ⟨2, 0, 2, false⟩], [⟨0, 1, 1, true⟩, ⟨1, 1, 1, false⟩, ⟨2, 0, 2, false⟩], [⟨0, 2, 1, true⟩, ⟨1, 2, 1, false⟩, ⟨2, 0, 2, false⟩], [⟨0, 3, 1, true⟩, ⟨1, 3, 1, false⟩, ⟨2, 0, 2, false⟩]]⟩],
  .mul true false 7296 23328 23328,
  .lin [662, 640]
    [⟨260, [[⟨0, 0, 1, false⟩, ⟨1, 0, 1, false⟩], [⟨0, 1, 1, false⟩, ⟨1, 1, 1, false⟩], [⟨0, 2, 1, false⟩, ⟨1, 2, 1, false⟩], [⟨0, 3, 1, false⟩, ⟨1, 3, 1, false⟩]]⟩],
  .mul false false 22624 7296 7296,
  .lin [651, 673, 136]
    [⟨640, [[⟨0, 0, 1, true⟩, ⟨1, 0, 1, false⟩, ⟨2, 0, 2, false⟩], [⟨0, 1, 1, true⟩, ⟨1, 1, 1, false⟩, ⟨2, 0, 2, false⟩], [⟨0, 2, 1, true⟩, ⟨1, 2, 1, false⟩, ⟨2, 0, 2, false⟩], [⟨0, 3, 1, true⟩, ⟨1, 3, 1, false⟩, ⟨2, 0, 2, false⟩]]⟩],
  .mul false false 6944 19456 19456,
  .mul false false 19456 19456 6944,
  .lin [260, 249, 136]
    [⟨662, [[⟨0, 0, 1, true⟩, ⟨1, 0, 1, false⟩, ⟨2, 0, 2, false⟩], [⟨0, 1, 1, true⟩, ⟨1, 1, 1, false⟩, ⟨2, 0, 2, false⟩], [⟨0, 2, 1, true⟩, ⟨1, 2, 1, false⟩, ⟨2, 0, 2, false⟩], [⟨0, 3, 1, true⟩, ⟨1, 3, 1, false⟩, ⟨2, 0, 2, false⟩]]⟩],
  .lin [260, 662]
    [⟨249, [[⟨0, 0, 1, true⟩, ⟨1, 0, 2, false⟩], [⟨0, 1, 1, true⟩, ⟨1, 1, 2, false⟩], [⟨0, 2, 1, true⟩, ⟨1, 2, 2, false⟩], [⟨0, 3, 1, true⟩, ⟨1, 3, 2, false⟩]]⟩],
  .mul false true 19456 6944 19456,
  .lin [673, 651]
    [⟨249, [[⟨0, 0, 1, false⟩, ⟨1, 0, 1, false⟩], [⟨0, 1, 1, false⟩, ⟨1, 1, 1, false⟩], [⟨0, 2, 1, false⟩, ⟨1, 2, 1, false⟩], [⟨0, 3, 1, false⟩, ⟨1, 3, 1, false⟩]]⟩],
  .mul false false 22976 6944 6944,
  .lin [249, 640]
    [⟨260, [[⟨0, 0, 1, false⟩, ⟨1, 0, 1, false⟩], [⟨0, 1, 1, false⟩, ⟨1, 1, 1, false⟩], [⟨0, 2, 1, false⟩, ⟨1, 2, 1, false⟩], [⟨0, 3, 1, false⟩, ⟨1, 3, 1, false⟩]]⟩],
  .mul false false 23328 6592 6592,
  .lin [596, 618, 136]
    [⟨249, [[⟨0, 0, 1, true⟩, ⟨1, 0, 1, false⟩, ⟨2, 0, 2, false⟩], [⟨0, 1, 1, true⟩, ⟨1, 1, 1, false⟩, ⟨2, 0, 2, false⟩], [⟨0, 2, 1, true⟩, ⟨1, 2, 1, false⟩, ⟨2, 0, 2, false⟩], [⟨0, 3, 1, true⟩, ⟨1, 3, 1, false⟩, ⟨2, 0, 2, false⟩]]⟩],
  .mul false false 23328 6944 23328,
  .lin [618, 596]
    [⟨249, [[⟨0, 0, 1, false⟩, ⟨1, 0, 1, false⟩], [⟨0, 1, 1, false⟩, ⟨1, 1, 1, false⟩], [⟨0, 2, 1, false⟩, ⟨1, 2, 1, false⟩], [⟨0, 3, 1, false⟩, ⟨1, 3, 1, false⟩]]⟩],
  .mul false false 22624 6944 6944,
  .lin [607, 629, 136]
    [⟨596, [[⟨0, 0, 1, true⟩, ⟨1, 0, 1, false⟩, ⟨2, 0, 2, false⟩], [⟨0, 1, 1, true⟩, ⟨1, 1, 1, false⟩, ⟨2, 0, 2, false⟩], [⟨0, 2, 1, true⟩, ⟨1, 2, 1, false⟩, ⟨2, 0, 2, false⟩], [⟨0, 3, 1, true⟩, ⟨1, 3, 1, false⟩, ⟨2, 0, 2, false⟩]]⟩],
  .mul false false 6592 18048 18048,
  .mul false false 18048 18048 6592,
  .lin [249, 238, 136]
    [⟨618, [[⟨0, 0, 1, true⟩, ⟨1, 0, 1, false⟩, ⟨2, 0, 2, false⟩], [⟨0, 1, 1, true⟩, ⟨1, 1, 1, false⟩, ⟨2, 0, 2, false⟩], [⟨0, 2, 1, true⟩, ⟨1, 2, 1, false⟩, ⟨2, 0, 2, false⟩], [⟨0, 3, 1, true⟩, ⟨1, 3, 1, false⟩, ⟨2, 0, 2, false⟩]]⟩],
  .lin [249, 618]
    [⟨238, [[⟨0, 0, 1, true⟩, ⟨1, 0, 2, false⟩], [⟨0, 1, 1, true⟩, ⟨1, 1, 2, false⟩], [⟨0, 2, 1, true⟩, ⟨1, 2, 2, false⟩], [⟨0, 3, 1, true⟩, ⟨1, 3, 2, false⟩]]⟩],
  .mul false true 18048 6592 18048,
  .lin [629, 607]
    [⟨238, [[⟨0, 0, 1, false⟩, ⟨1, 0, 1, false⟩], [⟨0, 1, 1, false⟩, ⟨1, 1, 1, false⟩], [⟨0, 2, 1, false⟩, ⟨1, 2, 1, false⟩], [⟨0, 3, 1, false⟩, ⟨1, 3, 1, false⟩]]⟩],
  .mul false false 22976 6592 6592,
  .lin [238, 596]
    [⟨249, [[⟨0, 0, 1, false⟩, ⟨1, 0, 1, false⟩], [⟨0, 1, 1, false⟩, ⟨1, 1, 1, false⟩], [⟨0, 2, 1, false⟩, ⟨1, 2, 1, false⟩], [⟨0, 3, 1, false⟩, ⟨1, 3, 1, false⟩]]⟩],
  .mul false false 23328 6240 6240,
  .lin [552, 574, 136]
    [⟨238, [[⟨0, 0, 1, true⟩, ⟨1, 0, 1, false⟩, ⟨2, 0, 2, false⟩], [⟨0, 1, 1, true⟩, ⟨1, 1, 1, false⟩, ⟨2, 0, 2, false⟩], [⟨0, 2, 1, true⟩, ⟨1, 2, 1, false⟩, ⟨2, 0, 2, false⟩], [⟨0, 3, 1, true⟩, ⟨1, 3, 1, false⟩, ⟨2, 0, 2, false⟩]]⟩],
  .mul false false 23328 6592 6592,
  .lin [574, 552]
    [⟨596, [[⟨0, 0, 1, false⟩, ⟨1, 0, 1, false⟩], [⟨0, 1, 1, false⟩, ⟨1, 1, 1, false⟩], [⟨0, 2, 1, false⟩, ⟨1, 2, 1, false⟩], [⟨0, 3, 1, false⟩, ⟨1, 3, 1, false⟩]]⟩],
  .mul false false 22624 18048 18048,
  .lin [563, 585, 136]
    [⟨552, [[⟨0, 0, 1, true⟩, ⟨1, 0, 1, false⟩, ⟨2, 0, 2, false⟩], [⟨0, 1, 1, true⟩, ⟨1, 1, 1, false⟩, ⟨2, 0, 2, false⟩], [⟨0, 2, 1, true⟩, ⟨1, 2, 1, false⟩, ⟨2, 0, 2, false⟩], [⟨0, 3, 1, true⟩, ⟨1, 3, 1, false⟩, ⟨2, 0, 2, false⟩]]⟩],
  .mul false false 6240 16640 6240,
  .mul false false 6240 6240 16640,
  .lin [596, 552, 136]
    [⟨574, [[⟨0, 0, 1, true⟩, ⟨1, 0, 1, false⟩, ⟨2, 0, 2, false⟩], [⟨0, 1, 1, true⟩, ⟨1, 1, 1, false⟩, ⟨2, 0, 2, false⟩], [⟨0, 2, 1, true⟩, ⟨1, 2, 1, false⟩, ⟨2, 0, 2, false⟩], [⟨0, 3, 1, true⟩, ⟨1, 3, 1, false⟩, ⟨2, 0, 2, false⟩]]⟩],
  .lin [596, 574]
    [⟨552, [[⟨0, 0, 1, true⟩, ⟨1, 0, 2, false⟩], [⟨0, 1, 1, true⟩, ⟨1, 1, 2, false⟩], [⟨0, 2, 1, true⟩, ⟨1, 2, 2, false⟩], [⟨0, 3, 1, true⟩, ⟨1, 3, 2, false⟩]]⟩],
  .mul false true 6240 16640 6240,
  .lin [585, 563]
    [⟨552, [[⟨0, 0, 1, false⟩, ⟨1, 0, 1, false⟩], [⟨0, 1, 1, false⟩, ⟨1, 1, 1, false⟩], [⟨0, 2, 1, false⟩, ⟨1, 2, 1, false⟩], [⟨0, 3, 1, false⟩, ⟨1, 3, 1, false⟩]]⟩],
  .mul false false 22976 16640 16640,
  .lin [552, 227]
    [⟨563, [[⟨0, 0, 1, false⟩, ⟨1, 0, 1, false⟩], [⟨0, 1, 1, false⟩, ⟨1, 1, 1, false⟩], [⟨0, 2, 1, false⟩, ⟨1, 2, 1, false⟩], [⟨0, 3, 1, false⟩, ⟨1, 3, 1, false⟩]]⟩],
  .mul false false 6592 5888 5888,
  .lin [508, 530, 136]
    [⟨227, [[⟨0, 0, 1, true⟩, ⟨1, 0, 1, false⟩, ⟨2, 0, 2, false⟩], [⟨0, 1, 1, true⟩, ⟨1, 1, 1, false⟩, ⟨2, 0, 2, false⟩], [⟨0, 2, 1, true⟩, ⟨1, 2, 1, false⟩, ⟨2, 0, 2, false⟩], [⟨0, 3, 1, true⟩, ⟨1, 3, 1, false⟩, ⟨2, 0, 2, false⟩]]⟩],
  .mul false false 6592 6240 6240,
  .lin [530, 508]
    [⟨238, [[⟨0, 0, 1, false⟩, ⟨1, 0, 1, false⟩], [⟨0, 1, 1, false⟩, ⟨1, 1, 1, false⟩], [⟨0, 2, 1, false⟩, ⟨1, 2, 1, false⟩], [⟨0, 3, 1, false⟩, ⟨1, 3, 1, false⟩]]⟩],
  .mul false false 22624 6592 6592,
  .lin [519, 541, 136]
    [⟨508, [[⟨0, 0, 1, true⟩, ⟨1, 0, 1, false⟩, ⟨2, 0, 2, false⟩], [⟨0, 1, 1, true⟩, ⟨1, 1, 1, false⟩, ⟨2, 0, 2, false⟩], [⟨0, 2, 1, true⟩, ⟨1, 2, 1, false⟩, ⟨2, 0, 2, false⟩], [⟨0, 3, 1, true⟩, ⟨1, 3, 1, false⟩, ⟨2, 0, 2, false⟩]]⟩],
  .mul false false 5888 15232 5888,
  .mul false false 5888 5888 15232,
  .lin [238, 508, 136]
    [⟨530, [[⟨0, 0, 1, true⟩, ⟨1, 0, 1, false⟩, ⟨2, 0, 2, false⟩], [⟨0, 1, 1, true⟩, ⟨1, 1, 1, false⟩, ⟨2, 0, 2, false⟩], [⟨0, 2, 1, true⟩, ⟨1, 2, 1, false⟩, ⟨2, 0, 2, false⟩], [⟨0, 3, 1, true⟩, ⟨1, 3, 1, false⟩, ⟨2, 0, 2, false⟩]]⟩],
  .lin [238, 530]
    [⟨508, [[⟨0, 0, 1, true⟩, ⟨1, 0, 2, false⟩], [⟨0, 1, 1, true⟩, ⟨1, 1, 2, false⟩], [⟨0, 2, 1, true⟩, ⟨1, 2, 2, false⟩], [⟨0, 3, 1, true⟩, ⟨1, 3, 2, false⟩]]⟩],
  .mul false true 5888 15232 15232,
  .lin [541, 519]
    [⟨216, [[⟨0, 0, 1, false⟩, ⟨1, 0, 1, false⟩], [⟨0, 1, 1, false⟩, ⟨1, 1, 1, false⟩], [⟨0, 2, 1, false⟩, ⟨1, 2, 1, false⟩], [⟨0, 3, 1, false⟩, ⟨1, 3, 1, false⟩]]⟩],
  .mul false false 22976 5888 5888,
  .lin [216, 508]
    [⟨238, [[⟨0, 0, 1, false⟩, ⟨1, 0, 1, false⟩], [⟨0, 1, 1, false⟩, ⟨1, 1, 1, false⟩], [⟨0, 2, 1, false⟩, ⟨1, 2, 1, false⟩], [⟨0, 3, 1, false⟩, ⟨1, 3, 1, false⟩]]⟩],
  .mul false false 6240 5536 5536,
  .lin [464, 486, 136]
    [⟨216, [[⟨0, 0, 1, true⟩, ⟨1, 0, 1, false⟩, ⟨2, 0, 2, false⟩], [⟨0, 1, 1, true⟩, ⟨1, 1, 1, false⟩, ⟨2, 0, 2, false⟩], [⟨0, 2, 1, true⟩, ⟨1, 2, 1, false⟩, ⟨2, 0, 2, false⟩], [⟨0, 3, 1, true⟩, ⟨1, 3, 1, false⟩, ⟨2, 0, 2, false⟩]]⟩],
  .mul false false 6240 5888 6240,
  .lin [486, 464]
    [⟨216, [[⟨0, 0, 1, false⟩, ⟨1, 0, 1, false⟩], [⟨0, 1, 1, false⟩, ⟨1, 1, 1, false⟩], [⟨0, 2, 1, false⟩, ⟨1, 2, 1, false⟩], [⟨0, 3, 1, false⟩, ⟨1, 3, 1, false⟩]]⟩],
  .mul false false 22624 5888 5888,
  .lin [475, 497, 136]
    [⟨464, [[⟨0, 0, 1, true⟩, ⟨1, 0, 1, false⟩, ⟨2, 0, 2, false⟩], [⟨0, 1, 1, true⟩, ⟨1, 1, 1, false⟩, ⟨2, 0, 2, false⟩], [⟨0, 2, 1, true⟩, ⟨1, 2, 1, false⟩, ⟨2, 0, 2, false⟩], [⟨0, 3, 1, true⟩, ⟨1, 3, 1, false⟩, ⟨2, 0, 2, false⟩]]⟩],
  .mul false false 5536 13824 13824,
  .mul false false 13824 13824 5536,
  .lin [216, 205, 136]
    [⟨486, [[⟨0, 0, 1, true⟩, ⟨1, 0, 1, false⟩, ⟨2, 0, 2, false⟩], [⟨0, 1, 1, true⟩, ⟨1, 1, 1, false⟩, ⟨2, 0, 2, false⟩], [⟨0, 2, 1, true⟩, ⟨1, 2, 1, false⟩, ⟨2, 0, 2, false⟩], [⟨0, 3, 1, true⟩, ⟨1, 3, 1, false⟩, ⟨2, 0, 2, false⟩]]⟩],
  .lin [216, 486]
    [⟨205, [[⟨0, 0, 1, true⟩, ⟨1, 0, 2, false⟩], [⟨0, 1, 1, true⟩, ⟨1, 1, 2, false⟩], [⟨0, 2, 1, true⟩, ⟨1, 2, 2, false⟩], [⟨0, 3, 1, true⟩, ⟨1, 3, 2, false⟩]]⟩],
  .mul false true 13824 5536 13824,
  .lin [497, 475]
    [⟨205, [[⟨0, 0, 1, false⟩, ⟨1, 0, 1, false⟩], [⟨0, 1, 1, false⟩, ⟨1, 1, 1, false⟩], [⟨0, 2, 1, false⟩, ⟨1, 2, 1, false⟩], [⟨0, 3, 1, false⟩, ⟨1, 3, 1, false⟩]]⟩],
  .mul false false 22976 5536 5536,
  .lin [205, 464]
    [⟨216, [[⟨0, 0, 1, false⟩, ⟨1, 0, 1, false⟩], [⟨0, 1, 1, false⟩, ⟨1, 1, 1, false⟩], [⟨0, 2, 1, false⟩, ⟨1, 2, 1, false⟩], [⟨0, 3, 1, false⟩, ⟨1, 3, 1, false⟩]]⟩],
  .mul false false 6240 4384 4384,
  .lin [420, 442, 136]
    [⟨205, [[⟨0, 0, 1, true⟩, ⟨1, 0, 1, false⟩, ⟨2, 0, 2, false⟩], [⟨0, 1, 1, true⟩, ⟨1, 1, 1, false⟩, ⟨2, 0, 2, false⟩], [⟨0, 2, 1, true⟩, ⟨1, 2, 1, false⟩, ⟨2, 0, 2, false⟩], [⟨0, 3, 1, true⟩, ⟨1, 3, 1, false⟩, ⟨2, 0, 2, false⟩]]⟩],
  .mul false false 6240 5536 6240,
  .lin [442, 420]
    [⟨205, [[⟨0, 0, 1, false⟩, ⟨1, 0, 1, false⟩], [⟨0, 1, 1, false⟩, ⟨1, 1, 1, false⟩], [⟨0, 2, 1, false⟩, ⟨1, 2, 1, false⟩], [⟨0, 3, 1, false⟩, ⟨1, 3, 1, false⟩]]⟩],
  .mul false false 22624 5536 5536,
  .lin [431, 453, 136]
    [⟨420, [[⟨0, 0, 1, true⟩, ⟨1, 0, 1, false⟩, ⟨2, 0, 2, false⟩], [⟨0, 1, 1, true⟩, ⟨1, 1, 1, false⟩, ⟨2, 0, 2, false⟩], [⟨0, 2, 1, true⟩, ⟨1, 2, 1, false⟩, ⟨2, 0, 2, false⟩], [⟨0, 3, 1, true⟩, ⟨1, 3, 1, false⟩, ⟨2, 0, 2, false⟩]]⟩],
  .mul false false 4384 12416 12416,
  .mul false false 12416 12416 4384,
  .lin [205, 169, 136]
    [⟨442, [[⟨0, 0, 1, true⟩, ⟨1, 0, 1, false⟩, ⟨2, 0, 2, false⟩], [⟨0, 1, 1, true⟩, ⟨1, 1, 1, false⟩, ⟨2, 0, 2, false⟩], [⟨0, 2, 1, true⟩, ⟨1, 2, 1, false⟩, ⟨2, 0, 2, false⟩], [⟨0, 3, 1, true⟩, ⟨1, 3, 1, false⟩, ⟨2, 0, 2, false⟩]]⟩],
  .lin [205, 442]
    [⟨169, [[⟨0, 0, 1, true⟩, ⟨1, 0, 2, false⟩], [⟨0, 1, 1, true⟩, ⟨1, 1, 2, false⟩], [⟨0, 2, 1, true⟩, ⟨1, 2, 2, false⟩], [⟨0, 3, 1, true⟩, ⟨1, 3, 2, false⟩]]⟩],
  .mul false true 12416 4384 12416,
  .lin [453, 431]
    [⟨169, [[⟨0, 0, 1, false⟩, ⟨1, 0, 1, false⟩], [⟨0, 1, 1, false⟩, ⟨1, 1, 1, false⟩], [⟨0, 2, 1, false⟩, ⟨1, 2, 1, false⟩], [⟨0, 3, 1, false⟩, ⟨1, 3, 1, false⟩]]⟩],
  .mul false false 22976 4384 4384,
  .lin [169, 420]
    [⟨205, [[⟨0, 0, 1, false⟩, ⟨1, 0, 1, false⟩], [⟨0, 1, 1, false⟩, ⟨1, 1, 1, false⟩], [⟨0, 2, 1, false⟩, ⟨1, 2, 1, false⟩], [⟨0, 3, 1, false⟩, ⟨1, 3, 1, false⟩]]⟩],
  .mul false false 6240 4032 4032,
  .lin [376, 398, 136]
    [⟨169, [[⟨0, 0, 1, true⟩, ⟨1, 0, 1, false⟩, ⟨2, 0, 2, false⟩], [⟨0, 1, 1, true⟩, ⟨1, 1, 1, false⟩, ⟨2, 0, 2, false⟩], [⟨0, 2, 1, true⟩, ⟨1, 2, 1, false⟩, ⟨2, 0, 2, false⟩], [⟨0, 3, 1, true⟩, ⟨1, 3, 1, false⟩, ⟨2, 0, 2, false⟩]]⟩],
  .mul false false 6240 4384 4384,
  .lin [398, 376]
    [⟨227, [[⟨0, 0, 1, false⟩, ⟨1, 0, 1, false⟩], [⟨0, 1, 1, false⟩, ⟨1, 1, 1, false⟩], [⟨0, 2, 1, false⟩, ⟨1, 2, 1, false⟩], [⟨0, 3, 1, false⟩, ⟨1, 3, 1, false⟩]]⟩],
  .mul false false 22624 6240 6240,
  .lin [387, 409, 136]
    [⟨376, [[⟨0, 0, 1, true⟩, ⟨1, 0, 1, false⟩, ⟨2, 0, 2, false⟩], [⟨0, 1, 1, true⟩, ⟨1, 1, 1, false⟩, ⟨2, 0, 2, false⟩], [⟨0, 2, 1, true⟩, ⟨1, 2, 1, false⟩, ⟨2, 0, 2, false⟩], [⟨0, 3, 1, true⟩, ⟨1, 3, 1, false⟩, ⟨2, 0, 2, false⟩]]⟩],
  .mul false false 4032 11008 4032,
  .mul false false 4032 4032 11008,
  .lin [227, 376, 136]
    [⟨398, [[⟨0, 0, 1, true⟩, ⟨1, 0, 1, false⟩, ⟨2, 0, 2, false⟩], [⟨0, 1, 1, true⟩, ⟨1, 1, 1, false⟩, ⟨2, 0, 2, false⟩], [⟨0, 2, 1, true⟩, ⟨1, 2, 1, false⟩, ⟨2, 0, 2, false⟩], [⟨0, 3, 1, true⟩, ⟨1, 3, 1, false⟩, ⟨2, 0, 2, false⟩]]⟩],
  .lin [227, 398]
    [⟨376, [[⟨0, 0, 1, true⟩, ⟨1, 0, 2, false⟩], [⟨0, 1, 1, true⟩, ⟨1, 1, 2, false⟩], [⟨0, 2, 1, true⟩, ⟨1, 2, 2, false⟩], [⟨0, 3, 1, true⟩, ⟨1, 3, 2, false⟩]]⟩],
  .mul false true 4032 11008 4032,
  .lin [409, 387]
    [⟨227, [[⟨0, 0, 1, false⟩, ⟨1, 0, 1, false⟩], [⟨0, 1, 1, false⟩, ⟨1, 1, 1, false⟩], [⟨0, 2, 1, false⟩, ⟨1, 2, 1, false⟩], [⟨0, 3, 1, false⟩, ⟨1, 3, 1, false⟩]]⟩],
  .mul false false 22976 6240 6240,
  .lin [227, 158]
    [⟨376, [[⟨0, 0, 1, false⟩, ⟨1, 0, 1, false⟩], [⟨0, 1, 1, false⟩, ⟨1, 1, 1, false⟩], [⟨0, 2, 1, false⟩, ⟨1, 2, 1, false⟩], [⟨0, 3, 1, false⟩, ⟨1, 3, 1, false⟩]]⟩],
  .mul false false 4384 3680 3680,
  .lin [332, 354, 136]
    [⟨158, [[⟨0, 0, 1, true⟩, ⟨1, 0, 1, false⟩, ⟨2, 0, 2, false⟩], [⟨0, 1, 1, true⟩, ⟨1, 1, 1, false⟩, ⟨2, 0, 2, false⟩], [⟨0, 2, 1, true⟩, ⟨1, 2, 1, false⟩, ⟨2, 0, 2, false⟩], [⟨0, 3, 1, true⟩, ⟨1, 3, 1, false⟩, ⟨2, 0, 2, false⟩]]⟩],
  .mul false false 4384 4032 4032,
  .lin [354, 332]
    [⟨169, [[⟨0, 0, 1, false⟩, ⟨1, 0, 1, false⟩], [⟨0, 1, 1, false⟩, ⟨1, 1, 1, false⟩], [⟨0, 2, 1, false⟩, ⟨1, 2, 1, false⟩], [⟨0, 3, 1, false⟩, ⟨1, 3, 1, false⟩]]⟩],
  .mul false false 22624 4384 4384,
  .lin [343, 365, 136]
    [⟨227, [[⟨0, 0, 1, true⟩, ⟨1, 0, 1, false⟩, ⟨2, 0, 2, false⟩], [⟨0, 1, 1, true⟩, ⟨1, 1, 1, false⟩, ⟨2, 0, 2, false⟩], [⟨0, 2, 1, true⟩, ⟨1, 2, 1, false⟩, ⟨2, 0, 2, false⟩], [⟨0, 3, 1, true⟩, ⟨1, 3, 1, false⟩, ⟨2, 0, 2, false⟩]]⟩],
  .mul false false 3680 6240 3680,
  .mul false false 3680 3680 6240,
  .lin [169, 227, 136]
    [⟨332, [[⟨0, 0, 1, true⟩, ⟨1, 0, 1, false⟩, ⟨2, 0, 2, false⟩], [⟨0, 1, 1, true⟩, ⟨1, 1, 1, false⟩, ⟨2, 0, 2, false⟩], [⟨0, 2, 1, true⟩, ⟨1, 2, 1, false⟩, ⟨2, 0, 2, false⟩], [⟨0, 3, 1, true⟩, ⟨1, 3, 1, false⟩, ⟨2, 0, 2, false⟩]]⟩],
  .lin [169, 332]
    [⟨227, [[⟨0, 0, 1, true⟩, ⟨1, 0, 2, false⟩], [⟨0, 1, 1, true⟩, ⟨1, 1, 2, false⟩], [⟨0, 2, 1, true⟩, ⟨1, 2, 2, false⟩], [⟨0, 3, 1, true⟩, ⟨1, 3, 2, false⟩]]⟩],
  .mul false true 3680 6240 6240,
  .lin [365, 343]
    [⟨147, [[⟨0, 0, 1, false⟩, ⟨1, 0, 1, false⟩], [⟨0, 1, 1, false⟩, ⟨1, 1, 1, false⟩], [⟨0, 2, 1, false⟩, ⟨1, 2, 1, false⟩], [⟨0, 3, 1, false⟩, ⟨1, 3, 1, false⟩]]⟩],
  .mul false false 22976 3680 3680,
  .lin [147, 227, 310, 288]
    [⟨169, [[⟨0, 0, 1, false⟩, ⟨1, 0, 1, false⟩], [⟨0, 1, 1, false⟩, ⟨1, 1, 1, false⟩], [⟨0, 2, 1, false⟩, ⟨1, 2, 1, false⟩], [⟨0, 3, 1, false⟩, ⟨1, 3, 1, false⟩]]⟩,
    ⟨147, [[⟨2, 0, 1, false⟩, ⟨3, 0, 1, false⟩], [⟨2, 1, 1, false⟩, ⟨3, 1, 1, false⟩], [⟨2, 2, 1, false⟩, ⟨3, 2, 1, false⟩], [⟨2, 3, 1, false⟩, ⟨3, 3, 1, false⟩]]⟩],
  .mul false false 22624 3680 3680,
  .lin [299, 321, 136]
    [⟨227, [[⟨0, 0, 1, true⟩, ⟨1, 0, 1, false⟩, ⟨2, 0, 2, false⟩], [⟨0, 1, 1, true⟩, ⟨1, 1, 1, false⟩, ⟨2, 0, 2, false⟩], [⟨0, 2, 1, true⟩, ⟨1, 2, 1, false⟩, ⟨2, 0, 2, false⟩], [⟨0, 3, 1, true⟩, ⟨1, 3, 1, false⟩, ⟨2, 0, 2, false⟩]]⟩],
  .mul false false 4032 6240 6240,
  .mul false false 6240 6240 4032,
  .lin [147, 158, 136]
    [⟨288, [[⟨0, 0, 1, true⟩, ⟨1, 0, 1, false⟩, ⟨2, 0, 2, false⟩], [⟨0, 1, 1, true⟩, ⟨1, 1, 1, false⟩, ⟨2, 0, 2, false⟩], [⟨0, 2, 1, true⟩, ⟨1, 2, 1, false⟩, ⟨2, 0, 2, false⟩], [⟨0, 3, 1, true⟩, ⟨1, 3, 1, false⟩, ⟨2, 0, 2, false⟩]]⟩],
  .lin [147, 288]
    [⟨158, [[⟨0, 0, 1, true⟩, ⟨1, 0, 2, false⟩], [⟨0, 1, 1, true⟩, ⟨1, 1, 2, false⟩], [⟨0, 2, 1, true⟩, ⟨1, 2, 2, false⟩], [⟨0, 3, 1, true⟩, ⟨1, 3, 2, false⟩]]⟩],
  .mul false true 6240 4032 6240,
  .lin [321, 299]
    [⟨147, [[⟨0, 0, 1, false⟩, ⟨1, 0, 1, false⟩], [⟨0, 1, 1, false⟩, ⟨1, 1, 1, false⟩], [⟨0, 2, 1, false⟩, ⟨1, 2, 1, false⟩], [⟨0, 3, 1, false⟩, ⟨1, 3, 1, false⟩]]⟩],
  .mul false false 22976 3680 3680,
  .lin [147, 227]
    [⟨158, [[⟨0, 0, 1, false⟩, ⟨1, 0, 1, false⟩], [⟨0, 1, 1, false⟩, ⟨1, 1, 1, false⟩], [⟨0, 2, 1, false⟩, ⟨1, 2, 1, false⟩], [⟨0, 3, 1, false⟩, ⟨1, 3, 1, false⟩]]⟩]]

def stepsB : List P521C6.Step := [
  .mul false false 8544 22624 8544,
  .lin [310, 136]
    [⟨147, [[⟨0, 0, 2, true⟩, ⟨1, 0, 3, false⟩], [⟨0, 1, 2, true⟩, ⟨1, 0, 3, false⟩], [⟨0, 2, 2, true⟩, ⟨1, 0, 3, false⟩], [⟨0, 3, 2, true⟩, ⟨1, 0, 3, false⟩]]⟩],
  .mul false false 22976 3680 3680,
  .mul false false 9952 22624 22624,
  .lin [354, 136]
    [⟨227, [[⟨0, 0, 2, true⟩, ⟨1, 0, 3, false⟩], [⟨0, 1, 2, true⟩, ⟨1, 0, 3, false⟩], [⟨0, 2, 2, true⟩, ⟨1, 0, 3, false⟩], [⟨0, 3, 2, true⟩, ⟨1, 0, 3, false⟩]]⟩],
  .mul false false 22976 6240 22976,
  .lin [288, 332, 136, 398, 442]
    [⟨227, [[⟨0, 0, 1, true⟩, ⟨1, 0, 1, false⟩, ⟨2, 0, 3, false⟩], [⟨0, 1, 1, true⟩, ⟨1, 1, 1, false⟩, ⟨2, 0, 3, false⟩], [⟨0, 2, 1, true⟩, ⟨1, 2, 1, false⟩, ⟨2, 0, 3, false⟩], [⟨0, 3, 1, true⟩, ⟨1, 3, 1, false⟩, ⟨2, 0, 3, false⟩]]⟩,
    ⟨310, [[⟨3, 0, 1, true⟩, ⟨4, 0, 1, false⟩, ⟨2, 0, 3, false⟩], [⟨3, 1, 1, true⟩, ⟨4, 1, 1, false⟩, ⟨2, 0, 3, false⟩], [⟨3, 2, 1, true⟩, ⟨4, 2, 1, false⟩, ⟨2, 0, 3, false⟩], [⟨3, 3, 1, true⟩, ⟨4, 3, 1, false⟩, ⟨2, 0, 3, false⟩]]⟩],
  .mul true true 8896 6240 8896,
  .lin [486, 299, 136]
    [⟨321, [[⟨0, 0, 1, true⟩, ⟨1, 0, 1, false⟩, ⟨2, 0, 4, false⟩], [⟨0, 1, 1, true⟩, ⟨1, 1, 1, false⟩, ⟨2, 0, 4, false⟩], [⟨0, 2, 1, true⟩, ⟨1, 2, 1, false⟩, ⟨2, 0, 4, false⟩], [⟨0, 3, 1, true⟩, ⟨1, 3, 1, false⟩, ⟨2, 0, 4, false⟩]]⟩],
  .mul false true 8896 9248 9248,
  .lin [530, 574, 136]
    [⟨343, [[⟨0, 0, 1, true⟩, ⟨1, 0, 1, false⟩, ⟨2, 0, 3, false⟩], [⟨0, 1, 1, true⟩, ⟨1, 1, 1, false⟩, ⟨2, 0, 3, false⟩], [⟨0, 2, 1, true⟩, ⟨1, 2, 1, false⟩, ⟨2, 0, 3, false⟩], [⟨0, 3, 1, true⟩, ⟨1, 3, 1, false⟩, ⟨2, 0, 3, false⟩]]⟩],
  .mul false true 9248 9952 9952,
  .lin [618, 662, 136]
    [⟨354, [[⟨0, 0, 1, true⟩, ⟨1, 0, 1, false⟩, ⟨2, 0, 3, false⟩], [⟨0, 1, 1, true⟩, ⟨1, 1, 1, false⟩, ⟨2, 0, 3, false⟩], [⟨0, 2, 1, true⟩, ⟨1, 2, 1, false⟩, ⟨2, 0, 3, false⟩], [⟨0, 3, 1, true⟩, ⟨1, 3, 1, false⟩, ⟨2, 0, 3, false⟩]]⟩],
  .mul false true 9952 10304 10304,
  .lin [706, 739, 136]
    [⟨365, [[⟨0, 0, 1, true⟩, ⟨1, 0, 1, false⟩, ⟨2, 0, 4, false⟩], [⟨0, 1, 1, true⟩, ⟨1, 1, 1, false⟩, ⟨2, 0, 4, false⟩], [⟨0, 2, 1, true⟩, ⟨1, 2, 1, false⟩, ⟨2, 0, 4, false⟩], [⟨0, 3, 1, true⟩, ⟨1, 3, 1, false⟩, ⟨2, 0, 4, false⟩]]⟩],
  .mul false true 10304 10656 10656,
  .lin [365]
    [⟨387, [[⟨0, 0, 2, false⟩], [⟨0, 1, 2, false⟩], [⟨0, 2, 2, false⟩], [⟨0, 3, 2, false⟩]]⟩],
  .mul true false 11360 11360 11360,
  .mul false false 11360 10656 12064,
  .lin [706, 739, 136]
    [⟨420, [[⟨0, 0, 1, true⟩, ⟨1, 0, 1, false⟩, ⟨2, 0, 4, false⟩], [⟨0, 1, 1, true⟩, ⟨1, 1, 1, false⟩, ⟨2, 0, 4, false⟩], [⟨0, 2, 1, true⟩, ⟨1, 2, 1, false⟩, ⟨2, 0, 4, false⟩], [⟨0, 3, 1, true⟩, ⟨1, 3, 1, false⟩, ⟨2, 0, 4, false⟩]]⟩,
    ⟨431, [[⟨1, 0, 1, false⟩, ⟨0, 0, 1, false⟩], [⟨1, 1, 1, false⟩, ⟨0, 1, 1, false⟩], [⟨1, 2, 1, false⟩, ⟨0, 2, 1, false⟩], [⟨1, 3, 1, false⟩, ⟨0, 3, 1, false⟩]]⟩],
  .mul false true 11360 12768 12768,
  .lin [695, 750, 136]
    [⟨453, [[⟨0, 0, 1, true⟩, ⟨1, 0, 1, false⟩, ⟨2, 0, 3, false⟩], [⟨0, 1, 1, true⟩, ⟨1, 1, 1, false⟩, ⟨2, 0, 3, false⟩], [⟨0, 2, 1, true⟩, ⟨1, 2, 1, false⟩, ⟨2, 0, 3, false⟩], [⟨0, 3, 1, true⟩, ⟨1, 3, 1, false⟩, ⟨2, 0, 3, false⟩]]⟩],
  .mul false true 10304 13472 13472,
  .mul false false 13472 13472 10304,
  .lin [431, 354, 136]
    [⟨464, [[⟨0, 0, 1, true⟩, ⟨1, 0, 1, false⟩, ⟨2, 0, 2, false⟩], [⟨0, 1, 1, true⟩, ⟨1, 1, 1, false⟩, ⟨2, 0, 2, false⟩], [⟨0, 2, 1, true⟩, ⟨1, 2, 1, false⟩, ⟨2, 0, 2, false⟩], [⟨0, 3, 1, true⟩, ⟨1, 3, 1, false⟩, ⟨2, 0, 2, false⟩]]⟩],
  .lin [431, 464]
    [⟨354, [[⟨0, 0, 1, true⟩, ⟨1, 0, 2, false⟩], [⟨0, 1, 1, true⟩, ⟨1, 1, 2, false⟩], [⟨0, 2, 1, true⟩, ⟨1, 2, 2, false⟩], [⟨0, 3, 1, true⟩, ⟨1, 3, 2, false⟩]]⟩],
  .mul false true 13472 10304 13472,
  .lin [750, 695]
    [⟨354, [[⟨0, 0, 1, false⟩, ⟨1, 0, 1, false⟩], [⟨0, 1, 1, false⟩, ⟨1, 1, 1, false⟩], [⟨0, 2, 1, false⟩, ⟨1, 2, 1, false⟩], [⟨0, 3, 1, false⟩, ⟨1, 3, 1, false⟩]]⟩],
  .mul false false 12064 10304 10304,
  .lin [354, 453]
    [⟨431, [[⟨0, 0, 1, false⟩, ⟨1, 0, 1, false⟩], [⟨0, 1, 1, false⟩, ⟨1, 1, 1, false⟩], [⟨0, 2, 1, false⟩, ⟨1, 2, 1, false⟩], [⟨0, 3, 1, false⟩, ⟨1, 3, 1, false⟩]]⟩],
  .mul false true 9952 12416 9952,
  .lin [618, 662, 136]
    [⟨354, [[⟨0, 0, 1, true⟩, ⟨1, 0, 1, false⟩, ⟨2, 0, 3, false⟩], [⟨0, 1, 1, true⟩, ⟨1, 1, 1, false⟩, ⟨2, 0, 3, false⟩], [⟨0, 2, 1, true⟩, ⟨1, 2, 1, false⟩, ⟨2, 0, 3, false⟩], [⟨0, 3, 1, true⟩, ⟨1, 3, 1, false⟩, ⟨2, 0, 3, false⟩]]⟩],
  .mul true true 12416 10304 10304,
  .lin [662, 618]
    [⟨420, [[⟨0, 0, 1, false⟩, ⟨1, 0, 1, false⟩], [⟨0, 1, 1, false⟩, ⟨1, 1, 1, false⟩], [⟨0, 2, 1, false⟩, ⟨1, 2, 1, false⟩], [⟨0, 3, 1, false⟩, ⟨1, 3, 1, false⟩]]⟩],
  .mul false true 11360 12416 12416,
  .lin [249, 260, 136]
    [⟨453, [[⟨0, 0, 1, true⟩, ⟨1, 0, 1, false⟩, ⟨2, 0, 3, false⟩], [⟨0, 1, 1, true⟩, ⟨1, 1, 1, false⟩, ⟨2, 0, 3, false⟩], [⟨0, 2, 1, true⟩, ⟨1, 2, 1, false⟩, ⟨2, 0, 3, false⟩], [⟨0, 3, 1, true⟩, ⟨1, 3, 1, false⟩, ⟨2, 0, 3, false⟩]]⟩],
  .mul false true 9952 13472 9952,
  .mul false false 9952 9952 13472,
  .lin [420, 453, 136]
    [⟨475, [[⟨0, 0, 1, true⟩, ⟨1, 0, 1, false⟩, ⟨2, 0, 2, false⟩], [⟨0, 1, 1, true⟩, ⟨1, 1, 1, false⟩, ⟨2, 0, 2, false⟩], [⟨0, 2, 1, true⟩, ⟨1, 2, 1, false⟩, ⟨2, 0, 2, false⟩], [⟨0, 3, 1, true⟩, ⟨1, 3, 1, false⟩, ⟨2, 0, 2, false⟩]]⟩],
  .lin [420, 475]
    [⟨453, [[⟨0, 0, 1, true⟩, ⟨1, 0, 2, false⟩], [⟨0, 1, 1, true⟩, ⟨1, 1, 2, false⟩], [⟨0, 2, 1, true⟩, ⟨1, 2, 2, false⟩], [⟨0, 3, 1, true⟩, ⟨1, 3, 2, false⟩]]⟩],
  .mul false true 9952 13472 13472,
  .lin [260, 249]
    [⟨343, [[⟨0, 0, 1, false⟩, ⟨1, 0, 1, false⟩], [⟨0, 1, 1, false⟩, ⟨1, 1, 1, false⟩], [⟨0, 2, 1, false⟩, ⟨1, 2, 1, false⟩], [⟨0, 3, 1, false⟩, ⟨1, 3, 1, false⟩]]⟩],
  .mul false true 12064 9952 9952,
  .lin [343, 453]
    [⟨249, [[⟨0, 0, 1, false⟩, ⟨1, 0, 1, false⟩], [⟨0, 1, 1, false⟩, ⟨1, 1, 1, false⟩], [⟨0, 2, 1, false⟩, ⟨1, 2, 1, false⟩], [⟨0, 3, 1, false⟩, ⟨1, 3, 1, false⟩]]⟩],
  .mul false false 10304 9248 9248,
  .lin [530, 574, 136]
    [⟨260, [[⟨0, 0, 1, true⟩, ⟨1, 0, 1, false⟩, ⟨2, 0, 3, false⟩], [⟨0, 1, 1, true⟩, ⟨1, 1, 1, false⟩, ⟨2, 0, 3, false⟩], [⟨0, 2, 1, true⟩, ⟨1, 2, 1, false⟩, ⟨2, 0, 3, false⟩], [⟨0, 3, 1, true⟩, ⟨1, 3, 1, false⟩, ⟨2, 0, 3, false⟩]]⟩],
  .mul false true 10304 7296 7296,
  .lin [574, 530]
    [⟨343, [[⟨0, 0, 1, false⟩, ⟨1, 0, 1, false⟩], [⟨0, 1, 1, false⟩, ⟨1, 1, 1, false⟩], [⟨0, 2, 1, false⟩, ⟨1, 2, 1, false⟩], [⟨0, 3, 1, false⟩, ⟨1, 3, 1, false⟩]]⟩],
  .mul false true 11360 9952 9952,
  .lin [238, 563, 136]
    [⟨354, [[⟨0, 0, 1, true⟩, ⟨1, 0, 1, false⟩, ⟨2, 0, 3, false⟩], [⟨0, 1, 1, true⟩, ⟨1, 1, 1, false⟩, ⟨2, 0, 3, false⟩], [⟨0, 2, 1, true⟩, ⟨1, 2, 1, false⟩, ⟨2, 0, 3, false⟩], [⟨0, 3, 1, true⟩, ⟨1, 3, 1, false⟩, ⟨2, 0, 3, false⟩]]⟩],
  .mul false true 9248 10304 10304,
  .mul false false 10304 10304 9248,
  .lin [343, 321, 136]
    [⟨420, [[⟨0, 0, 1, true⟩, ⟨1, 0, 1, false⟩, ⟨2, 0, 2, false⟩], [⟨0, 1, 1, true⟩, ⟨1, 1, 1, false⟩, ⟨2, 0, 2, false⟩], [⟨0, 2, 1, true⟩, ⟨1, 2, 1, false⟩, ⟨2, 0, 2, false⟩], [⟨0, 3, 1, true⟩, ⟨1, 3, 1, false⟩, ⟨2, 0, 2, false⟩]]⟩],
  .lin [343, 420]
    [⟨321, [[⟨0, 0, 1, true⟩, ⟨1, 0, 2, false⟩], [⟨0, 1, 1, true⟩, ⟨1, 1, 2, false⟩], [⟨0, 2, 1, true⟩, ⟨1, 2, 2, false⟩], [⟨0, 3, 1, true⟩, ⟨1, 3, 2, false⟩]]⟩],
  .mul false true 10304 9248 9248,
  .lin [563, 238]
    [⟨343, [[⟨0, 0, 1, false⟩, ⟨1, 0, 1, false⟩], [⟨0, 1, 1, false⟩, ⟨1, 1, 1, false⟩], [⟨0, 2, 1, false⟩, ⟨1, 2, 1, false⟩], [⟨0, 3, 1, false⟩, ⟨1, 3, 1, false⟩]]⟩],
  .mul false true 12064 9952 9952,
  .lin [343, 321]
    [⟨238, [[⟨0, 0, 1, false⟩, ⟨1, 0, 1, false⟩], [⟨0, 1, 1, false⟩, ⟨1, 1, 1, false⟩], [⟨0, 2, 1, false⟩, ⟨1, 2, 1, false⟩], [⟨0, 3, 1, false⟩, ⟨1, 3, 1, false⟩]]⟩],
  .mul false false 7296 8896 8896,
  .lin [486, 299, 136]
    [⟨321, [[⟨0, 0, 1, true⟩, ⟨1, 0, 1, false⟩, ⟨2, 0, 4, false⟩], [⟨0, 1, 1, true⟩, ⟨1, 1, 1, false⟩, ⟨2, 0, 4, false⟩], [⟨0, 2, 1, true⟩, ⟨1, 2, 1, false⟩, ⟨2, 0, 4, false⟩], [⟨0, 3, 1, true⟩, ⟨1, 3, 1, false⟩, ⟨2, 0, 4, false⟩]]⟩],
  .mul false true 7296 9248 7296,
  .lin [299, 486]
    [⟨321, [[⟨0, 0, 1, false⟩, ⟨1, 0, 1, false⟩], [⟨0, 1, 1, false⟩, ⟨1, 1, 1, false⟩], [⟨0, 2, 1, false⟩, ⟨1, 2, 1, false⟩], [⟨0, 3, 1, false⟩, ⟨1, 3, 1, false⟩]]⟩],
  .mul false true 11360 9248 9248,
  .lin [216, 147, 136]
    [⟨299, [[⟨0, 0, 1, true⟩, ⟨1, 0, 1, false⟩, ⟨2, 0, 3, false⟩], [⟨0, 1, 1, true⟩, ⟨1, 1, 1, false⟩, ⟨2, 0, 3, false⟩], [⟨0, 2, 1, true⟩, ⟨1, 2, 1, false⟩, ⟨2, 0, 3, false⟩], [⟨0, 3, 1, true⟩, ⟨1, 3, 1, false⟩, ⟨2, 0, 3, false⟩]]⟩],
  .mul false true 8896 8544 8544,
  .mul false false 8544 8544 8896,
  .lin [321, 310, 136]
    [⟨343, [[⟨0, 0, 1, true⟩, ⟨1, 0, 1, false⟩, ⟨2, 0, 2, false⟩], [⟨0, 1, 1, true⟩, ⟨1, 1, 1, false⟩, ⟨2, 0, 2, false⟩], [⟨0, 2, 1, true⟩, ⟨1, 2, 1, false⟩, ⟨2, 0, 2, false⟩], [⟨0, 3, 1, true⟩, ⟨1, 3, 1, false⟩, ⟨2, 0, 2, false⟩]]⟩],
  .lin [321, 343]
    [⟨310, [[⟨0, 0, 1, true⟩, ⟨1, 0, 2, false⟩], [⟨0, 1, 1, true⟩, ⟨1, 1, 2, false⟩], [⟨0, 2, 1, true⟩, ⟨1, 2, 2, false⟩], [⟨0, 3, 1, true⟩, ⟨1, 3, 2, false⟩]]⟩],
  .mul false true 8544 8896 8544,
  .lin [147, 216]
    [⟨310, [[⟨0, 0, 1, false⟩, ⟨1, 0, 1, false⟩], [⟨0, 1, 1, false⟩, ⟨1, 1, 1, false⟩], [⟨0, 2, 1, false⟩, ⟨1, 2, 1, false⟩], [⟨0, 3, 1, false⟩, ⟨1, 3, 1, false⟩]]⟩],
  .mul false false 12064 8896 8896,
  .lin [310, 299]
    [⟨147, [[⟨0, 0, 1, false⟩, ⟨1, 0, 1, false⟩], [⟨0, 1, 1, false⟩, ⟨1, 1, 1, false⟩], [⟨0, 2, 1, false⟩, ⟨1, 2, 1, false⟩], [⟨0, 3, 1, false⟩, ⟨1, 3, 1, false⟩]]⟩],
  .mul false true 7296 6240 6240,
  .lin [398, 442, 136]
    [⟨216, [[⟨0, 0, 1, true⟩, ⟨1, 0, 1, false⟩, ⟨2, 0, 3, false⟩], [⟨0, 1, 1, true⟩, ⟨1, 1, 1, false⟩, ⟨2, 0, 3, false⟩], [⟨0, 2, 1, true⟩, ⟨1, 2, 1, false⟩, ⟨2, 0, 3, false⟩], [⟨0, 3, 1, true⟩, ⟨1, 3, 1, false⟩, ⟨2, 0, 3, false⟩]]⟩],
  .mul false true 7296 5888 5888,
  .lin [442, 398]
    [⟨260, [[⟨0, 0, 1, false⟩, ⟨1, 0, 1, false⟩], [⟨0, 1, 1, false⟩, ⟨1, 1, 1, false⟩], [⟨0, 2, 1, false⟩, ⟨1, 2, 1, false⟩], [⟨0, 3, 1, false⟩, ⟨1, 3, 1, false⟩]]⟩],
  .mul false true 11360 7296 7296,
  .lin [376, 205, 136]
    [⟨299, [[⟨0, 0, 1, true⟩, ⟨1, 0, 1, false⟩, ⟨2, 0, 3, false⟩], [⟨0, 1, 1, true⟩, ⟨1, 1, 1, false⟩, ⟨2, 0, 3, false⟩], [⟨0, 2, 1, true⟩, ⟨1, 2, 1, false⟩, ⟨2, 0, 3, false⟩], [⟨0, 3, 1, true⟩, ⟨1, 3, 1, false⟩, ⟨2, 0, 3, false⟩]]⟩],
  .mul false true 6240 8544 8544,
  .mul false false 8544 8544 6240,
  .lin [260, 227, 136]
    [⟨310, [[⟨0, 0, 1, true⟩, ⟨1, 0, 1, false⟩, ⟨2, 0, 2, false⟩], [⟨0, 1, 1, true⟩, ⟨1, 1, 1, false⟩, ⟨2, 0, 2, false⟩], [⟨0, 2, 1, true⟩, ⟨1, 2, 1, false⟩, ⟨2, 0, 2, false⟩], [⟨0, 3, 1, true⟩, ⟨1, 3, 1, false⟩, ⟨2, 0, 2, false⟩]]⟩],
  .lin [260, 310]
    [⟨227, [[⟨0, 0, 1, true⟩, ⟨1, 0, 2, false⟩], [⟨0, 1, 1, true⟩, ⟨1, 1, 2, false⟩], [⟨0, 2, 1, true⟩, ⟨1, 2, 2, false⟩], [⟨0, 3, 1, true⟩, ⟨1, 3, 2, false⟩]]⟩],
  .mul false true 8544 6240 8544,
  .lin [205, 376]
    [⟨227, [[⟨0, 0, 1, false⟩, ⟨1, 0, 1, false⟩], [⟨0, 1, 1, false⟩, ⟨1, 1, 1, false⟩], [⟨0, 2, 1, false⟩, ⟨1, 2, 1, false⟩], [⟨0, 3, 1, false⟩, ⟨1, 3, 1, false⟩]]⟩],
  .mul false true 12064 6240 6240,
  .lin [227, 299, 332, 288]
    [⟨205, [[⟨0, 0, 1, false⟩, ⟨1, 0, 1, false⟩], [⟨0, 1, 1, false⟩, ⟨1, 1, 1, false⟩], [⟨0, 2, 1, false⟩, ⟨1, 2, 1, false⟩], [⟨0, 3, 1, false⟩, ⟨1, 3, 1, false⟩]]⟩,
    ⟨227, [[⟨2, 0, 1, false⟩, ⟨3, 0, 1, false⟩], [⟨2, 1, 1, false⟩, ⟨3, 1, 1, false⟩], [⟨2, 2, 1, false⟩, ⟨3, 2, 1, false⟩], [⟨2, 3, 1, false⟩, ⟨3, 3, 1, false⟩]]⟩],
  .mul false true 11360 6240 6240,
  .lin [158, 169, 136]
    [⟨260, [[⟨0, 0, 1, true⟩, ⟨1, 0, 1, false⟩, ⟨2, 0, 3, false⟩], [⟨0, 1, 1, true⟩, ⟨1, 1, 1, false⟩, ⟨2, 0, 3, false⟩], [⟨0, 2, 1, true⟩, ⟨1, 2, 1, false⟩, ⟨2, 0, 3, false⟩], [⟨0, 3, 1, true⟩, ⟨1, 3, 1, false⟩, ⟨2, 0, 3, false⟩]]⟩],
  .mul false true 5888 7296 7296,
  .mul false false 7296 7296 5888,
  .lin [227, 216, 136]
    [⟨288, [[⟨0, 0, 1, true⟩, ⟨1, 0, 1, false⟩, ⟨2, 0, 2, false⟩], [⟨0, 1, 1, true⟩, ⟨1, 1, 1, false⟩, ⟨2, 0, 2, false⟩], [⟨0, 2, 1, true⟩, ⟨1, 2, 1, false⟩, ⟨2, 0, 2, false⟩], [⟨0, 3, 1, true⟩, ⟨1, 3, 1, false⟩, ⟨2, 0, 2, false⟩]]⟩],
  .lin [227, 288]
    [⟨216, [[⟨0, 0, 1, true⟩, ⟨1, 0, 2, false⟩], [⟨0, 1, 1, true⟩, ⟨1, 1, 2, false⟩], [⟨0, 2, 1, true⟩, ⟨1, 2, 2, false⟩], [⟨0, 3, 1, true⟩, ⟨1, 3, 2, false⟩]]⟩],
  .mul false true 7296 5888 7296,
  .lin [169, 158]
    [⟨216, [[⟨0, 0, 1, false⟩, ⟨1, 0, 1, false⟩], [⟨0, 1, 1, false⟩, ⟨1, 1, 1, false⟩], [⟨0, 2, 1, false⟩, ⟨1, 2, 1, false⟩], [⟨0, 3, 1, false⟩, ⟨1, 3, 1, false⟩]]⟩],
  .mul false true 12064 5888 5888,
  .lin [216, 260, 288, 310, 136, 420, 475]
    [⟨158, [[⟨0, 0, 1, false⟩, ⟨1, 0, 1, false⟩], [⟨0, 1, 1, false⟩, ⟨1, 1, 1, false⟩], [⟨0, 2, 1, false⟩, ⟨1, 2, 1, false⟩], [⟨0, 3, 1, false⟩, ⟨1, 3, 1, false⟩]]⟩,
    ⟨169, [[⟨2, 0, 1, true⟩, ⟨3, 0, 1, false⟩, ⟨4, 0, 3, false⟩], [⟨2, 1, 1, true⟩, ⟨3, 1, 1, false⟩, ⟨4, 0, 3, false⟩], [⟨2, 2, 1, true⟩, ⟨3, 2, 1, false⟩, ⟨4, 0, 3, false⟩], [⟨2, 3, 1, true⟩, ⟨3, 3, 1, false⟩, ⟨4, 0, 3, false⟩]]⟩,
    ⟨216, [[⟨5, 0, 1, true⟩, ⟨6, 0, 1, false⟩, ⟨4, 0, 3, false⟩], [⟨5, 1, 1, true⟩, ⟨6, 1, 1, false⟩, ⟨4, 0, 3, false⟩], [⟨5, 2, 1, true⟩, ⟨6, 2, 1, false⟩, ⟨4, 0, 3, false⟩], [⟨5, 3, 1, true⟩, ⟨6, 3, 1, false⟩, ⟨4, 0, 3, false⟩]]⟩],
  .mul true true 5888 4384 5888,
  .lin [216]
    [⟨227, [[⟨0, 0, 2, false⟩], [⟨0, 1, 2, false⟩], [⟨0, 2, 2, false⟩], [⟨0, 3, 2, false⟩]]⟩],
  .mul true false 6240 6240 6240,
  .mul false false 6240 5888 7296,
  .lin [420, 475, 136]
    [⟨299, [[⟨0, 0, 1, true⟩, ⟨1, 0, 1, false⟩, ⟨2, 0, 3, false⟩], [⟨0, 1, 1, true⟩, ⟨1, 1, 1, false⟩, ⟨2, 0, 3, false⟩], [⟨0, 2, 1, true⟩, ⟨1, 2, 1, false⟩, ⟨2, 0, 3, false⟩], [⟨0, 3, 1, true⟩, ⟨1, 3, 1, false⟩, ⟨2, 0, 3, false⟩]]⟩,
    ⟨321, [[⟨1, 0, 1, false⟩, ⟨0, 0, 1, false⟩], [⟨1, 1, 1, false⟩, ⟨0, 1, 1, false⟩], [⟨1, 2, 1, false⟩, ⟨0, 2, 1, false⟩], [⟨1, 3, 1, false⟩, ⟨0, 3, 1, false⟩]]⟩],
  .mul false true 6240 9248 9248,
  .lin [238, 249, 136]
    [⟨332, [[⟨0, 0, 1, true⟩, ⟨1, 0, 1, false⟩, ⟨2, 0, 3, false⟩], [⟨0, 1, 1, true⟩, ⟨1, 1, 1, false⟩, ⟨2, 0, 3, false⟩], [⟨0, 2, 1, true⟩, ⟨1, 2, 1, false⟩, ⟨2, 0, 3, false⟩], [⟨0, 3, 1, true⟩, ⟨1, 3, 1, false⟩, ⟨2, 0, 3, false⟩]]⟩],
  .mul true true 9600 4384 4384,
  .mul false false 4384 4384 9600,
  .lin [321, 332, 136]
    [⟨354, [[⟨0, 0, 1, true⟩, ⟨1, 0, 1, false⟩, ⟨2, 0, 2, false⟩], [⟨0, 1, 1, true⟩, ⟨1, 1, 1, false⟩, ⟨2, 0, 2, false⟩], [⟨0, 2, 1, true⟩, ⟨1, 2, 1, false⟩, ⟨2, 0, 2, false⟩], [⟨0, 3, 1, true⟩, ⟨1, 3, 1, false⟩, ⟨2, 0, 2, false⟩]]⟩],
  .lin [321, 354]
    [⟨332, [[⟨0, 0, 1, true⟩, ⟨1, 0, 2, false⟩], [⟨0, 1, 1, true⟩, ⟨1, 1, 2, false⟩], [⟨0, 2, 1, true⟩, ⟨1, 2, 2, false⟩], [⟨0, 3, 1, true⟩, ⟨1, 3, 2, false⟩]]⟩],
  .mul false true 4384 9600 9600,
  .lin [249, 238]
    [⟨169, [[⟨0, 0, 1, false⟩, ⟨1, 0, 1, false⟩], [⟨0, 1, 1, false⟩, ⟨1, 1, 1, false⟩], [⟨0, 2, 1, false⟩, ⟨1, 2, 1, false⟩], [⟨0, 3, 1, false⟩, ⟨1, 3, 1, false⟩]]⟩],
  .mul false true 7296 4384 4384,
  .lin [169, 332, 310, 288]
    [⟨238, [[⟨0, 0, 1, false⟩, ⟨1, 0, 1, false⟩], [⟨0, 1, 1, false⟩, ⟨1, 1, 1, false⟩], [⟨0, 2, 1, false⟩, ⟨1, 2, 1, false⟩], [⟨0, 3, 1, false⟩, ⟨1, 3, 1, false⟩]]⟩,
    ⟨169, [[⟨2, 0, 1, false⟩, ⟨3, 0, 1, false⟩], [⟨2, 1, 1, false⟩, ⟨3, 1, 1, false⟩], [⟨2, 2, 1, false⟩, ⟨3, 2, 1, false⟩], [⟨2, 3, 1, false⟩, ⟨3, 3, 1, false⟩]]⟩],
  .mul false true 6240 4384 4384,
  .lin [158, 205, 136]
    [⟨249, [[⟨0, 0, 1, true⟩, ⟨1, 0, 1, false⟩, ⟨2, 0, 3, false⟩], [⟨0, 1, 1, true⟩, ⟨1, 1, 1, false⟩, ⟨2, 0, 3, false⟩], [⟨0, 2, 1, true⟩, ⟨1, 2, 1, false⟩, ⟨2, 0, 3, false⟩], [⟨0, 3, 1, true⟩, ⟨1, 3, 1, false⟩, ⟨2, 0, 3, false⟩]]⟩],
  .mul true true 6944 8544 6944,
  .mul false false 6944 6944 8192,
  .lin [169, 288, 136]
    [⟨299, [[⟨0, 0, 1, true⟩, ⟨1, 0, 1, false⟩, ⟨2, 0, 2, false⟩], [⟨0, 1, 1, true⟩, ⟨1, 1, 1, false⟩, ⟨2, 0, 2, false⟩], [⟨0, 2, 1, true⟩, ⟨1, 2, 1, false⟩, ⟨2, 0, 2, false⟩], [⟨0, 3, 1, true⟩, ⟨1, 3, 1, false⟩, ⟨2, 0, 2, false⟩]]⟩],
  .lin [169, 299]
    [⟨288, [[⟨0, 0, 1, true⟩, ⟨1, 0, 2, false⟩], [⟨0, 1, 1, true⟩, ⟨1, 1, 2, false⟩], [⟨0, 2, 1, true⟩, ⟨1, 2, 2, false⟩], [⟨0, 3, 1, true⟩, ⟨1, 3, 2, false⟩]]⟩],
  .mul false true 6944 8192 6944,
  .lin [205, 158]
    [⟨169, [[⟨0, 0, 1, false⟩, ⟨1, 0, 1, false⟩], [⟨0, 1, 1, false⟩, ⟨1, 1, 1, false⟩], [⟨0, 2, 1, false⟩, ⟨1, 2, 1, false⟩], [⟨0, 3, 1, false⟩, ⟨1, 3, 1, false⟩]]⟩],
  .mul false true 7296 4384 4384,
  .lin [169, 249]
    [⟨158, [[⟨0, 0, 1, false⟩, ⟨1, 0, 1, false⟩], [⟨0, 1, 1, false⟩, ⟨1, 1, 1, false⟩], [⟨0, 2, 1, false⟩, ⟨1, 2, 1, false⟩], [⟨0, 3, 1, false⟩, ⟨1, 3, 1, false⟩]]⟩],
  .mul false false 6240 9952 9952,
  .lin [147, 136]
    [⟨169, [[⟨0, 0, 2, true⟩, ⟨1, 0, 5, false⟩], [⟨0, 1, 2, true⟩, ⟨1, 0, 5, false⟩], [⟨0, 2, 2, true⟩, ⟨1, 0, 5, false⟩], [⟨0, 3, 2, true⟩, ⟨1, 0, 5, false⟩]]⟩],
  .mul false true 7296 4384 4384,
  .mul false false 6240 13824 6240,
  .lin [431, 136]
    [⟨147, [[⟨0, 0, 2, true⟩, ⟨1, 0, 5, false⟩], [⟨0, 1, 2, true⟩, ⟨1, 0, 5, false⟩], [⟨0, 2, 2, true⟩, ⟨1, 0, 5, false⟩], [⟨0, 3, 2, true⟩, ⟨1, 0, 5, false⟩]]⟩],
  .mul false true 7296 3680 7296,
  .lin [299, 343, 136, 354, 227]
    [⟨147, [[⟨0, 0, 1, true⟩, ⟨1, 0, 1, false⟩, ⟨2, 0, 4, false⟩], [⟨0, 1, 1, true⟩, ⟨1, 1, 1, false⟩, ⟨2, 0, 4, false⟩], [⟨0, 2, 1, true⟩, ⟨1, 2, 1, false⟩, ⟨2, 0, 4, false⟩], [⟨0, 3, 1, true⟩, ⟨1, 3, 1, false⟩, ⟨2, 0, 4, false⟩]]⟩,
    ⟨205, [[⟨3, 0, 1, true⟩, ⟨4, 0, 1, false⟩, ⟨2, 0, 4, false⟩], [⟨3, 1, 1, true⟩, ⟨4, 1, 1, false⟩, ⟨2, 0, 4, false⟩], [⟨3, 2, 1, true⟩, ⟨4, 2, 1, false⟩, ⟨2, 0, 4, false⟩], [⟨3, 3, 1, true⟩, ⟨4, 3, 1, false⟩, ⟨2, 0, 4, false⟩]]⟩],
  .mul true true 5536 3680 5536,
  .lin [205]
    [⟨249, [[⟨0, 0, 2, false⟩], [⟨0, 1, 2, false⟩], [⟨0, 2, 2, false⟩], [⟨0, 3, 2, false⟩]]⟩],
  .mul true false 6944 6944 6944,
  .mul false false 6944 5536 8192,
  .lin [354, 227, 136]
    [⟨310, [[⟨0, 0, 1, true⟩, ⟨1, 0, 1, false⟩, ⟨2, 0, 4, false⟩], [⟨0, 1, 1, true⟩, ⟨1, 1, 1, false⟩, ⟨2, 0, 4, false⟩], [⟨0, 2, 1, true⟩, ⟨1, 2, 1, false⟩, ⟨2, 0, 4, false⟩], [⟨0, 3, 1, true⟩, ⟨1, 3, 1, false⟩, ⟨2, 0, 4, false⟩]]⟩,
    ⟨321, [[⟨1, 0, 1, false⟩, ⟨0, 0, 1, false⟩], [⟨1, 1, 1, false⟩, ⟨0, 1, 1, false⟩], [⟨1, 2, 1, false⟩, ⟨0, 2, 1, false⟩], [⟨1, 3, 1, false⟩, ⟨0, 3, 1, false⟩]]⟩],
  .mul false true 6944 9248 9248,
  .lin [238, 260, 136]
    [⟨227, [[⟨0, 0, 1, true⟩, ⟨1, 0, 1, false⟩, ⟨2, 0, 3, false⟩], [⟨0, 1, 1, true⟩, ⟨1, 1, 1, false⟩, ⟨2, 0, 3, false⟩], [⟨0, 2, 1, true⟩, ⟨1, 2, 1, false⟩, ⟨2, 0, 3, false⟩], [⟨0, 3, 1, true⟩, ⟨1, 3, 1, false⟩, ⟨2, 0, 3, false⟩]]⟩],
  .mul true true 6240 3680 6240,
  .mul false false 6240 6240 3680,
  .lin [321, 147, 136]
    [⟨332, [[⟨0, 0, 1, true⟩, ⟨1, 0, 1, false⟩, ⟨2, 0, 2, false⟩], [⟨0, 1, 1, true⟩, ⟨1, 1, 1, false⟩, ⟨2, 0, 2, false⟩], [⟨0, 2, 1, true⟩, ⟨1, 2, 1, false⟩, ⟨2, 0, 2, false⟩], [⟨0, 3, 1, true⟩, ⟨1, 3, 1, false⟩, ⟨2, 0, 2, false⟩]]⟩],
  .lin [321, 332]
    [⟨147, [[⟨0, 0, 1, true⟩, ⟨1, 0, 2, false⟩], [⟨0, 1, 1, true⟩, ⟨1, 1, 2, false⟩], [⟨0, 2, 1, true⟩, ⟨1, 2, 2, false⟩], [⟨0, 3, 1, true⟩, ⟨1, 3, 2, false⟩]]⟩],
  .mul false true 6240 3680 6240,
  .lin [260, 238]
    [⟨147, [[⟨0, 0, 1, false⟩, ⟨1, 0, 1, false⟩], [⟨0, 1, 1, false⟩, ⟨1, 1, 1, false⟩], [⟨0, 2, 1, false⟩, ⟨1, 2, 1, false⟩], [⟨0, 3, 1, false⟩, ⟨1, 3, 1, false⟩]]⟩],
  .mul false false 8192 3680 3680,
  .lin [147, 227, 343, 299]
    [⟨238, [[⟨0, 0, 1, false⟩, ⟨1, 0, 1, false⟩], [⟨0, 1, 1, false⟩, ⟨1, 1, 1, false⟩], [⟨0, 2, 1, false⟩, ⟨1, 2, 1, false⟩], [⟨0, 3, 1, false⟩, ⟨1, 3, 1, false⟩]]⟩,
    ⟨147, [[⟨2, 0, 1, false⟩, ⟨3, 0, 1, false⟩], [⟨2, 1, 1, false⟩, ⟨3, 1, 1, false⟩], [⟨2, 2, 1, false⟩, ⟨3, 2, 1, false⟩], [⟨2, 3, 1, false⟩, ⟨3, 3, 1, false⟩]]⟩],
  .mul false true 6944 3680 3680,
  .lin [158, 169, 136]
    [⟨227, [[⟨0, 0, 1, true⟩, ⟨1, 0, 1, false⟩, ⟨2, 0, 3, false⟩], [⟨0, 1, 1, true⟩, ⟨1, 1, 1, false⟩, ⟨2, 0, 3, false⟩], [⟨0, 2, 1, true⟩, ⟨1, 2, 1, false⟩, ⟨2, 0, 3, false⟩], [⟨0, 3, 1, true⟩, ⟨1, 3, 1, false⟩, ⟨2, 0, 3, false⟩]]⟩],
  .mul true true 6240 8896 6240,
  .mul false false 6240 6240 6944,
  .lin [147, 249, 136]
    [⟨260, [[⟨0, 0, 1, true⟩, ⟨1, 0, 1, false⟩, ⟨2, 0, 2, false⟩], [⟨0, 1, 1, true⟩, ⟨1, 1, 1, false⟩, ⟨2, 0, 2, false⟩], [⟨0, 2, 1, true⟩, ⟨1, 2, 1, false⟩, ⟨2, 0, 2, false⟩], [⟨0, 3, 1, true⟩, ⟨1, 3, 1, false⟩, ⟨2, 0, 2, false⟩]]⟩],
  .lin [147, 260]
    [⟨249, [[⟨0, 0, 1, true⟩, ⟨1, 0, 2, false⟩], [⟨0, 1, 1, true⟩, ⟨1, 1, 2, false⟩], [⟨0, 2, 1, true⟩, ⟨1, 2, 2, false⟩], [⟨0, 3, 1, true⟩, ⟨1, 3, 2, false⟩]]⟩],
  .mul false true 6240 6944 6240,
  .lin [169, 158]
    [⟨147, [[⟨0, 0, 1, false⟩, ⟨1, 0, 1, false⟩], [⟨0, 1, 1, false⟩, ⟨1, 1, 1, false⟩], [⟨0, 2, 1, false⟩, ⟨1, 2, 1, false⟩], [⟨0, 3, 1, false⟩, ⟨1, 3, 1, false⟩]]⟩],
  .mul false false 8192 3680 3680,
  .lin [147, 227, 365]
    [⟨158, [[⟨0, 0, 1, false⟩, ⟨1, 0, 1, false⟩], [⟨0, 1, 1, false⟩, ⟨1, 1, 1, false⟩], [⟨0, 2, 1, false⟩, ⟨1, 2, 1, false⟩], [⟨0, 3, 1, false⟩, ⟨1, 3, 1, false⟩]]⟩,
    ⟨147, [[⟨2, 0, 2, false⟩], [⟨2, 1, 2, false⟩], [⟨2, 2, 2, false⟩], [⟨2, 3, 2, false⟩]]⟩],
  .mul false false 22272 3680 3680,
  .lin [216]
    [⟨169, [[⟨0, 0, 2, false⟩], [⟨0, 1, 2, false⟩], [⟨0, 2, 2, false⟩], [⟨0, 3, 2, false⟩]]⟩],
  .mul false false 3680 4384 3680,
  .lin [205]
    [⟨169, [[⟨0, 0, 2, false⟩], [⟨0, 1, 2, false⟩], [⟨0, 2, 2, false⟩], [⟨0, 3, 2, false⟩]]⟩],
  .mul false false 3680 4384 4384,
  .lin [169]
    [⟨147, [[⟨0, 1, 1, false⟩], [⟨0, 0, 1, false⟩], [⟨0, 3, 1, false⟩], [⟨0, 2, 1, false⟩]]⟩],
  .mul false false 4384 3680 3680,
  .lin [169, 147]
    [⟨205, [[⟨0, 1, 1, false⟩], [⟨0, 0, 1, false⟩], [⟨0, 3, 1, false⟩], [⟨0, 2, 1, false⟩]]⟩,
    ⟨216, [[⟨1, 2, 1, false⟩], [⟨1, 3, 1, false⟩], [⟨1, 0, 1, false⟩], [⟨1, 1, 1, false⟩]]⟩],
  .mul false false 5536 5888 5536,
  .mul false false 4384 5536 4384,
  .mul false false 5536 5536 3680,
  .mul false false 3680 5536 5888,
  .mul false false 3680 7296 3680,
  .mul false false 5888 4032 5888,
  .mul false false 5536 5536 4032,
  .mul false false 4032 5536 5536,
  .mul false false 4032 9600 9600,
  .mul false false 5536 6592 6592,
  .lin [147, 332, 216, 238]
    [⟨158, [[⟨0, 0, 1, false⟩], [⟨0, 2, 1, false⟩], [⟨1, 0, 1, false⟩], [⟨1, 2, 1, false⟩]]⟩,
    ⟨205, [[⟨2, 0, 1, false⟩], [⟨2, 2, 1, false⟩], [⟨3, 0, 1, false⟩], [⟨3, 2, 1, false⟩]]⟩,
    ⟨227, [[⟨0, 1, 1, false⟩], [⟨0, 3, 1, false⟩], [⟨1, 1, 1, false⟩], [⟨1, 3, 1, false⟩]]⟩,
    ⟨147, [[⟨2, 1, 1, false⟩], [⟨2, 3, 1, false⟩], [⟨3, 1, 1, false⟩], [⟨3, 3, 1, false⟩]]⟩],
  .lin [158, 227, 136]
    [⟨216, [[⟨0, 0, 1, true⟩, ⟨1, 0, 1, false⟩, ⟨2, 0, 2, false⟩], [⟨0, 1, 1, true⟩, ⟨1, 1, 1, false⟩, ⟨2, 0, 2, false⟩], [⟨0, 2, 1, true⟩, ⟨1, 2, 1, false⟩, ⟨2, 0, 2, false⟩], [⟨0, 3, 1, true⟩, ⟨1, 3, 1, false⟩, ⟨2, 0, 2, false⟩]]⟩],
  .lin [216]
    [⟨238, [[⟨0, 1, 1, false⟩], [⟨0, 0, 1, false⟩], [⟨0, 3, 1, false⟩], [⟨0, 2, 1, false⟩]]⟩],
  .mul true false 5888 6592 6592,
  .lin [216, 238]
    [⟨249, [[⟨0, 1, 1, false⟩], [⟨0, 0, 1, false⟩], [⟨0, 3, 1, false⟩], [⟨0, 2, 1, false⟩]]⟩,
    ⟨260, [[⟨1, 2, 1, false⟩], [⟨1, 3, 1, false⟩], [⟨1, 0, 1, false⟩], [⟨1, 1, 1, false⟩]]⟩],
  .mul false false 7296 6944 7296,
  .mul false false 7296 5888 5888,
  .lin [216]
    [⟨238, [[⟨0, 0, 2, false⟩], [⟨0, 1, 2, false⟩], [⟨0, 2, 2, false⟩], [⟨0, 3, 2, false⟩]]⟩],
  .mul true false 6592 6592 6592,
  .mul false false 6592 5888 6944,
  .lin [227, 158]
    [⟨288, [[⟨0, 0, 1, false⟩, ⟨1, 0, 1, false⟩], [⟨0, 1, 1, false⟩, ⟨1, 1, 1, false⟩], [⟨0, 2, 1, false⟩, ⟨1, 2, 1, false⟩], [⟨0, 3, 1, false⟩, ⟨1, 3, 1, false⟩]]⟩],
  .mul false false 6592 8192 6592,
  .lin [205, 147, 136]
    [⟨158, [[⟨0, 0, 1, true⟩, ⟨1, 0, 1, false⟩, ⟨2, 0, 2, false⟩], [⟨0, 1, 1, true⟩, ⟨1, 1, 1, false⟩, ⟨2, 0, 2, false⟩], [⟨0, 2, 1, true⟩, ⟨1, 2, 1, false⟩, ⟨2, 0, 2, false⟩], [⟨0, 3, 1, true⟩, ⟨1, 3, 1, false⟩, ⟨2, 0, 2, false⟩]]⟩],
  .mul false false 7296 4032 4032,
  .mul false false 4032 4032 6240,
  .lin [238, 227, 136]
    [⟨260, [[⟨0, 0, 1, true⟩, ⟨1, 0, 1, false⟩, ⟨2, 0, 2, false⟩], [⟨0, 1, 1, true⟩, ⟨1, 1, 1, false⟩, ⟨2, 0, 2, false⟩], [⟨0, 2, 1, true⟩, ⟨1, 2, 1, false⟩, ⟨2, 0, 2, false⟩], [⟨0, 3, 1, true⟩, ⟨1, 3, 1, false⟩, ⟨2, 0, 2, false⟩]]⟩],
  .lin [238, 260]
    [⟨227, [[⟨0, 0, 1, true⟩, ⟨1, 0, 2, false⟩], [⟨0, 1, 1, true⟩, ⟨1, 1, 2, false⟩], [⟨0, 2, 1, true⟩, ⟨1, 2, 2, false⟩], [⟨0, 3, 1, true⟩, ⟨1, 3, 2, false⟩]]⟩],
  .mul false true 4032 6240 4032,
  .lin [147, 205]
    [⟨227, [[⟨0, 0, 1, false⟩, ⟨1, 0, 1, false⟩], [⟨0, 1, 1, false⟩, ⟨1, 1, 1, false⟩], [⟨0, 2, 1, false⟩, ⟨1, 2, 1, false⟩], [⟨0, 3, 1, false⟩, ⟨1, 3, 1, false⟩]]⟩],
  .mul false false 6944 6240 6944,
  .lin [249, 158, 260]
    [⟨147, [[⟨0, 0, 1, false⟩, ⟨1, 0, 1, false⟩], [⟨0, 1, 1, false⟩, ⟨1, 1, 1, false⟩], [⟨0, 2, 1, false⟩, ⟨1, 2, 1, false⟩], [⟨0, 3, 1, false⟩, ⟨1, 3, 1, false⟩]]⟩,
    ⟨158, [[⟨2, 0, 1, false⟩], [⟨2, 2, 1, false⟩], [⟨2, 0, 1, false⟩], [⟨2, 2, 1, false⟩]]⟩],
  .lin [147, 260]
    [⟨205, [[⟨0, 0, 1, false⟩], [⟨0, 2, 1, false⟩], [⟨0, 0, 1, false⟩], [⟨0, 2, 1, false⟩]]⟩,
    ⟨227, [[⟨1, 1, 1, false⟩], [⟨1, 3, 1, false⟩], [⟨1, 1, 1, false⟩], [⟨1, 3, 1, false⟩]]⟩,
    ⟨238, [[⟨0, 1, 1, false⟩], [⟨0, 3, 1, false⟩], [⟨0, 1, 1, false⟩], [⟨0, 3, 1, false⟩]]⟩],
  .lin [158, 227, 136]
    [⟨147, [[⟨0, 0, 1, true⟩, ⟨1, 0, 1, false⟩, ⟨2, 0, 3, false⟩], [⟨0, 1, 1, true⟩, ⟨1, 1, 1, false⟩, ⟨2, 0, 3, false⟩], [⟨0, 2, 1, true⟩, ⟨1, 2, 1, false⟩, ⟨2, 0, 3, false⟩], [⟨0, 3, 1, true⟩, ⟨1, 3, 1, false⟩, ⟨2, 0, 3, false⟩]]⟩],
  .lin [147]
    [⟨249, [[⟨0, 1, 1, false⟩], [⟨0, 0, 1, false⟩], [⟨0, 3, 1, false⟩], [⟨0, 2, 1, false⟩]]⟩],
  .mul true true 3680 6944 3680,
  .lin [147]
    [⟨260, [[⟨0, 0, 2, false⟩], [⟨0, 1, 2, false⟩], [⟨0, 2, 2, false⟩], [⟨0, 3, 2, false⟩]]⟩],
  .mul true false 7296 7296 7296,
  .mul false false 7296 3680 8192,
  .lin [227, 158]
    [⟨299, [[⟨0, 0, 1, false⟩, ⟨1, 0, 1, false⟩], [⟨0, 1, 1, false⟩, ⟨1, 1, 1, false⟩], [⟨0, 2, 1, false⟩, ⟨1, 2, 1, false⟩], [⟨0, 3, 1, false⟩, ⟨1, 3, 1, false⟩]]⟩],
  .mul false true 7296 8544 7296,
  .lin [205, 238, 136]
    [⟨158, [[⟨0, 0, 1, true⟩, ⟨1, 0, 1, false⟩, ⟨2, 0, 3, false⟩], [⟨0, 1, 1, true⟩, ⟨1, 1, 1, false⟩, ⟨2, 0, 3, false⟩], [⟨0, 2, 1, true⟩, ⟨1, 2, 1, false⟩, ⟨2, 0, 3, false⟩], [⟨0, 3, 1, true⟩, ⟨1, 3, 1, false⟩, ⟨2, 0, 3, false⟩]]⟩],
  .mul true true 4032 6944 4032,
  .mul false false 4032 4032 6240,
  .lin [260, 227, 136]
    [⟨249, [[⟨0, 0, 1, true⟩, ⟨1, 0, 1, false⟩, ⟨2, 0, 2, false⟩], [⟨0, 1, 1, true⟩, ⟨1, 1, 1, false⟩, ⟨2, 0, 2, false⟩], [⟨0, 2, 1, true⟩, ⟨1, 2, 1, false⟩, ⟨2, 0, 2, false⟩], [⟨0, 3, 1, true⟩, ⟨1, 3, 1, false⟩, ⟨2, 0, 2, false⟩]]⟩],
  .lin [260, 249]
    [⟨227, [[⟨0, 0, 1, true⟩, ⟨1, 0, 2, false⟩], [⟨0, 1, 1, true⟩, ⟨1, 1, 2, false⟩], [⟨0, 2, 1, true⟩, ⟨1, 2, 2, false⟩], [⟨0, 3, 1, true⟩, ⟨1, 3, 2, false⟩]]⟩],
  .mul false true 4032 6240 6240,
  .lin [238, 205]
    [⟨158, [[⟨0, 0, 1, false⟩, ⟨1, 0, 1, false⟩], [⟨0, 1, 1, false⟩, ⟨1, 1, 1, false⟩], [⟨0, 2, 1, false⟩, ⟨1, 2, 1, false⟩], [⟨0, 3, 1, false⟩, ⟨1, 3, 1, false⟩]]⟩],
  .mul false true 8192 4032 8192,
  .lin [288, 227, 216]
    [⟨158, [[⟨0, 0, 1, false⟩, ⟨1, 0, 1, false⟩], [⟨0, 1, 1, false⟩, ⟨1, 1, 1, false⟩], [⟨0, 2, 1, false⟩, ⟨1, 2, 1, false⟩], [⟨0, 3, 1, false⟩, ⟨1, 3, 1, false⟩]]⟩,
    ⟨205, [[⟨2, 0, 2, false⟩], [⟨2, 1, 2, false⟩], [⟨2, 2, 2, false⟩], [⟨2, 3, 2, false⟩]]⟩],
  .mul false false 4384 5536 5536,
  .lin [147]
    [⟨169, [[⟨0, 0, 2, false⟩], [⟨0, 1, 2, false⟩], [⟨0, 2, 2, false⟩], [⟨0, 3, 2, false⟩]]⟩],
  .mul false false 5536 4384 4384,
  .mul false false 4384 4384 3680,
  .lin [249, 158]
    [⟨205, [[⟨0, 1, 1, false⟩], [⟨0, 0, 1, false⟩], [⟨0, 3, 1, false⟩], [⟨0, 2, 1, false⟩]]⟩,
    ⟨216, [[⟨1, 1, 1, false⟩], [⟨1, 0, 1, false⟩], [⟨1, 3, 1, false⟩], [⟨1, 2, 1, false⟩]]⟩],
  .lin [147, 205, 136]
    [⟨227, [[⟨0, 0, 1, true⟩, ⟨1, 0, 1, false⟩, ⟨2, 0, 1, false⟩], [⟨0, 1, 1, true⟩, ⟨1, 1, 1, false⟩, ⟨2, 0, 1, false⟩], [⟨0, 2, 1, true⟩, ⟨1, 2, 1, false⟩, ⟨2, 0, 1, false⟩], [⟨0, 3, 1, true⟩, ⟨1, 3, 1, false⟩, ⟨2, 0, 1, false⟩]]⟩,
    ⟨238, [[⟨0, 0, 1, false⟩, ⟨1, 0, 1, false⟩], [⟨0, 1, 1, false⟩, ⟨1, 1, 1, false⟩], [⟨0, 2, 1, false⟩, ⟨1, 2, 1, false⟩], [⟨0, 3, 1, false⟩, ⟨1, 3, 1, false⟩]]⟩],
  .mul true true 6240 6592 6240,
  .lin [227]
    [⟨147, [[⟨0, 0, 3, false⟩], [⟨0, 1, 3, false⟩], [⟨0, 2, 3, false⟩], [⟨0, 3, 3, false⟩]]⟩],
  .mul true false 3680 3680 3680,
  .mul true false 5888 5888 6592,
  .mul false false 6592 5536 5536,
  .lin [205, 147, 136]
    [⟨260, [[⟨0, 0, 2, true⟩, ⟨1, 0, 1, false⟩, ⟨2, 0, 3, false⟩], [⟨0, 1, 2, true⟩, ⟨1, 1, 1, false⟩, ⟨2, 0, 3, false⟩], [⟨0, 2, 2, true⟩, ⟨1, 2, 1, false⟩, ⟨2, 0, 3, false⟩], [⟨0, 3, 2, true⟩, ⟨1, 3, 1, false⟩, ⟨2, 0, 3, false⟩]]⟩],
  .mul false false 6592 6592 6592,
  .lin [205, 147, 136, 227]
    [⟨288, [[⟨0, 0, 3, true⟩, ⟨1, 0, 1, false⟩, ⟨2, 0, 4, false⟩], [⟨0, 1, 3, true⟩, ⟨1, 1, 1, false⟩, ⟨2, 0, 4, false⟩], [⟨0, 2, 3, true⟩, ⟨1, 2, 1, false⟩, ⟨2, 0, 4, false⟩], [⟨0, 3, 3, true⟩, ⟨1, 3, 1, false⟩, ⟨2, 0, 4, false⟩]]⟩,
    ⟨147, [[⟨3, 0, 3, false⟩], [⟨3, 1, 3, false⟩], [⟨3, 2, 3, false⟩], [⟨3, 3, 3, false⟩]]⟩],
  .mul true true 3680 8192 8192,
  .lin [288, 238, 136]
    [⟨147, [[⟨0, 0, 2, true⟩, ⟨1, 0, 1, true⟩, ⟨2, 0, 4, false⟩], [⟨0, 1, 2, true⟩, ⟨1, 1, 1, true⟩, ⟨2, 0, 4, false⟩], [⟨0, 2, 2, true⟩, ⟨1, 2, 1, true⟩, ⟨2, 0, 4, false⟩], [⟨0, 3, 2, true⟩, ⟨1, 3, 1, true⟩, ⟨2, 0, 4, false⟩]]⟩],
  .mul false false 4384 5888 4384,
  .mul true false 5888 5888 5536,
  .mul false false 5536 5888 5888,
  .mul false false 5536 6944 6944,
  .mul false false 5888 4032 5888,
  .lin [260, 249, 136]
    [⟨158, [[⟨0, 0, 1, true⟩, ⟨1, 0, 1, false⟩, ⟨2, 0, 5, false⟩], [⟨0, 1, 1, true⟩, ⟨1, 1, 1, false⟩, ⟨2, 0, 5, false⟩], [⟨0, 2, 1, true⟩, ⟨1, 2, 1, false⟩, ⟨2, 0, 5, false⟩], [⟨0, 3, 1, true⟩, ⟨1, 3, 1, false⟩, ⟨2, 0, 5, false⟩]]⟩],
  .lin [158]
    [⟨205, [[⟨0, 0, 2, false⟩], [⟨0, 1, 2, false⟩], [⟨0, 2, 2, false⟩], [⟨0, 3, 2, false⟩]]⟩],
  .mul true true 5536 5536 5536,
  .mul false true 5536 4032 6240,
  .lin [249, 260]
    [⟨238, [[⟨0, 0, 1, false⟩, ⟨1, 0, 1, false⟩], [⟨0, 1, 1, false⟩, ⟨1, 1, 1, false⟩], [⟨0, 2, 1, false⟩, ⟨1, 2, 1, false⟩], [⟨0, 3, 1, false⟩, ⟨1, 3, 1, false⟩]]⟩],
  .mul false true 5536 6592 5536,
  .lin [147, 216, 136]
    [⟨238, [[⟨0, 0, 1, true⟩, ⟨1, 0, 1, false⟩, ⟨2, 0, 5, false⟩], [⟨0, 1, 1, true⟩, ⟨1, 1, 1, false⟩, ⟨2, 0, 5, false⟩], [⟨0, 2, 1, true⟩, ⟨1, 2, 1, false⟩, ⟨2, 0, 5, false⟩], [⟨0, 3, 1, true⟩, ⟨1, 3, 1, false⟩, ⟨2, 0, 5, false⟩]]⟩],
  .mul true true 6592 6592 6944,
  .lin [205, 249, 136]
    [⟨260, [[⟨0, 0, 1, true⟩, ⟨1, 0, 1, false⟩, ⟨2, 0, 2, false⟩], [⟨0, 1, 1, true⟩, ⟨1, 1, 1, false⟩, ⟨2, 0, 2, false⟩], [⟨0, 2, 1, true⟩, ⟨1, 2, 1, false⟩, ⟨2, 0, 2, false⟩], [⟨0, 3, 1, true⟩, ⟨1, 3, 1, false⟩, ⟨2, 0, 2, false⟩]]⟩],
  .lin [205, 260]
    [⟨249, [[⟨0, 0, 1, true⟩, ⟨1, 0, 2, false⟩], [⟨0, 1, 1, true⟩, ⟨1, 1, 2, false⟩], [⟨0, 2, 1, true⟩, ⟨1, 2, 2, false⟩], [⟨0, 3, 1, true⟩, ⟨1, 3, 2, false⟩]]⟩],
  .mul true true 6592 6944 6944,
  .lin [216, 147]
    [⟨205, [[⟨0, 0, 1, false⟩, ⟨1, 0, 1, false⟩], [⟨0, 1, 1, false⟩, ⟨1, 1, 1, false⟩], [⟨0, 2, 1, false⟩, ⟨1, 2, 1, false⟩], [⟨0, 3, 1, false⟩, ⟨1, 3, 1, false⟩]]⟩],
  .mul false true 6240 5536 5536,
  .lin [205, 249, 158]
    [⟨147, [[⟨0, 0, 1, false⟩, ⟨1, 0, 1, false⟩], [⟨0, 1, 1, false⟩, ⟨1, 1, 1, false⟩], [⟨0, 2, 1, false⟩, ⟨1, 2, 1, false⟩], [⟨0, 3, 1, false⟩, ⟨1, 3, 1, false⟩]]⟩,
    ⟨205, [[⟨2, 0, 2, false⟩], [⟨2, 1, 2, false⟩], [⟨2, 2, 2, false⟩], [⟨2, 3, 2, false⟩]]⟩],
  .mul false true 4384 5536 4384,
  .mul false false 4384 4384 4032,
  .mul false false 4032 4384 4032,
  .mul false false 4384 7296 4384,
  .lin [169, 147, 136, 158]
    [⟨205, [[⟨0, 0, 2, false⟩], [⟨1, 0, 1, true⟩, ⟨2, 0, 3, false⟩], [⟨3, 0, 2, false⟩], []]⟩],
  .car 5536 0]

end VG.Impl.Fe48.X86_64.P521Tree
