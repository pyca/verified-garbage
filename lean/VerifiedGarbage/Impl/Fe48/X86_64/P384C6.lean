module

public import VerifiedGarbage.Impl.Fe48.X86_64.P384Odd
public import VerifiedGarbage.Impl.Fe48.X86_64.P384Ecdh
public import VerifiedGarbage.Impl.Fe48.X86_64.P384EcdhWin

/-!
# P-384 on x86-64 with AVX512_IFMA: `[k]P` by the six-base comb

The bases `P_v = 2^(64 v) P` (`v < 6`) from 320 doublings in the slope plane, one table of the 32 points
`P_5 ± P_4 ± … ± P_0` (as `x` and `2 y` at a common scale), and a chain of 64 steps `R ← 2 R + T_c` from `R = 2 P`,
each column's entry chosen by its six bits of `u = (m + 2^384 - 1 - 2^65) / 2` (`m` the odd scalar). Every block of
linear combinations is a loop over the limbs (`LanesK.loopLin`), every product one of the slot products
(`P384Odd.prodX`); the steps are the generator's (`tblSteps`, `initSteps`, `bodySteps`, `finSteps`). The digits are
computed first, from the window's table of bits, into a byte a column at `MK`; the lookup reads the table's 16
elements with masks of the digit's one-hot word.

Nothing here is trusted or proved.
-/

@[expose] public section

namespace VG.Impl.Fe48.X86_64.P384C6

open VG VG.X86_64 VG.Impl.Weierstrass.X86_64
open VG.Impl.Rsa.X86_64.CrtIfma (at_ vreg)

/-- A step of the comb: a linear block (its input places and outputs), a product or a square of slots (bytes). -/
inductive Step
  | lin (ins : List Nat) (outs : List Lanes.OutV)
  | mul (a b o : Nat)
  | sqr (a o : Nat)

/-- Its code: a block is a loop over the limbs; a product is one of the slot products, after an empty block (where
the proof reorders what it knows, at no cost in code). -/
def Step.progs : Step → List (Prog isa)
  | .lin ins outs => [LanesK.loopLin 0 0 0 ins outs]
  | .mul a b o => [.block [], P384Odd.prodX false a b o]
  | .sqr a o => [.block [], P384Odd.prodX true a a o]

/-- Programs one after the other. -/
def seqP : List (Prog isa) → Prog isa
  | [] => .block []
  | [p] => p
  | p :: r => .seq p (seqP r)

/-- Steps in order. -/
def steps (l : List Step) : Prog isa := seqP (l.flatMap Step.progs)

/-! ## The generator's steps -/

def tblSteps : List Step := [
  .lin [102, 118, 126, 135]
    [⟨52, [[⟨0, 0, 1, false⟩], [⟨1, 0, 1, false⟩], [⟨2, 0, 1, false⟩], [⟨3, 0, 1, false⟩]]⟩,
    ⟨68, [[⟨0, 1, 1, false⟩], [⟨1, 1, 1, false⟩], [⟨2, 1, 1, false⟩], [⟨3, 1, 1, false⟩]]⟩,
    ⟨84, [[⟨0, 2, 1, false⟩], [⟨1, 2, 1, false⟩], [⟨2, 2, 1, false⟩], [⟨3, 2, 1, false⟩]]⟩,
    ⟨92, [[⟨0, 3, 1, false⟩], [⟨1, 3, 1, false⟩], [⟨2, 3, 1, false⟩], [⟨3, 3, 1, false⟩]]⟩],
  .lin [92, 84]
    [⟨159, [[⟨0, 0, 1, false⟩, ⟨1, 0, 1, false⟩], [⟨0, 1, 1, false⟩, ⟨1, 1, 1, false⟩], [⟨0, 2, 1, false⟩, ⟨1, 2, 1, false⟩], [⟨0, 3, 1, false⟩, ⟨1, 3, 1, false⟩]]⟩,
    ⟨167, [[⟨1, 0, 3, false⟩], [⟨1, 1, 3, false⟩], [⟨1, 2, 3, false⟩], [⟨1, 3, 3, false⟩]]⟩,
    ⟨175, [[⟨0, 0, 2, false⟩, ⟨1, 0, 2, false⟩], [⟨0, 1, 2, false⟩, ⟨1, 1, 2, false⟩], [⟨0, 2, 2, false⟩, ⟨1, 2, 2, false⟩], [⟨0, 3, 2, false⟩, ⟨1, 3, 2, false⟩]]⟩],
  .mul 4320 1920 4320,
  .sqr 4064 4064,
  .mul 640 1664 1664,
  .sqr 1152 4832,
  .mul 4832 1152 4832,
  .mul 4832 640 4832,
  .mul 4320 640 4320,
  .lin [159, 84]
    [⟨191, [[⟨0, 0, 1, false⟩, ⟨1, 0, 4, false⟩], [⟨0, 1, 1, false⟩, ⟨1, 1, 4, false⟩], [⟨0, 2, 1, false⟩, ⟨1, 2, 4, false⟩], [⟨0, 3, 1, false⟩, ⟨1, 3, 4, false⟩]]⟩],
  .sqr 5088 5344,
  .mul 4576 4320 4576,
  .lin [199, 175, 60]
    [⟨207, [[⟨0, 0, 1, false⟩, ⟨1, 0, 4, true⟩, ⟨2, 1, 1, false⟩], [⟨0, 1, 1, false⟩, ⟨1, 1, 4, true⟩, ⟨2, 1, 1, false⟩], [⟨0, 2, 1, false⟩, ⟨1, 2, 4, true⟩, ⟨2, 1, 1, false⟩], [⟨0, 3, 1, false⟩, ⟨1, 3, 4, true⟩, ⟨2, 1, 1, false⟩]]⟩],
  .sqr 4832 5856,
  .mul 5856 4832 4832,
  .lin [143, 151, 110]
    [⟨223, [[⟨0, 0, 1, false⟩], [⟨1, 0, 1, false⟩], [⟨2, 0, 1, false⟩], [⟨2, 0, 1, false⟩]]⟩,
    ⟨231, [[⟨0, 1, 1, false⟩], [⟨1, 1, 1, false⟩], [⟨2, 1, 1, false⟩], [⟨2, 1, 1, false⟩]]⟩,
    ⟨239, [[⟨0, 2, 1, false⟩], [⟨1, 2, 1, false⟩], [⟨2, 2, 1, false⟩], [⟨2, 2, 1, false⟩]]⟩,
    ⟨247, [[⟨0, 3, 1, false⟩], [⟨1, 3, 1, false⟩], [⟨2, 3, 1, false⟩], [⟨2, 3, 1, false⟩]]⟩],
  .lin [247, 239]
    [⟨255, [[⟨0, 0, 1, false⟩, ⟨1, 0, 1, false⟩], [⟨0, 1, 1, false⟩, ⟨1, 1, 1, false⟩], [⟨0, 2, 1, false⟩, ⟨1, 2, 1, false⟩], [⟨0, 3, 1, false⟩, ⟨1, 3, 1, false⟩]]⟩,
    ⟨263, [[⟨1, 0, 3, false⟩], [⟨1, 1, 3, false⟩], [⟨1, 2, 3, false⟩], [⟨1, 3, 3, false⟩]]⟩,
    ⟨271, [[⟨0, 0, 2, false⟩, ⟨1, 0, 2, false⟩], [⟨0, 1, 2, false⟩, ⟨1, 1, 2, false⟩], [⟨0, 2, 2, false⟩, ⟨1, 2, 2, false⟩], [⟨0, 3, 2, false⟩, ⟨1, 3, 2, false⟩]]⟩],
  .mul 7392 6880 7392,
  .sqr 7136 7136,
  .mul 6112 6624 6624,
  .sqr 6368 7904,
  .mul 7904 6368 7904,
  .mul 7904 6112 7904,
  .mul 7392 6112 7392,
  .lin [255, 239]
    [⟨102, [[⟨0, 0, 1, false⟩, ⟨1, 0, 4, false⟩], [⟨0, 1, 1, false⟩, ⟨1, 1, 4, false⟩], [⟨0, 2, 1, false⟩, ⟨1, 2, 4, false⟩], [⟨0, 3, 1, false⟩, ⟨1, 3, 4, false⟩]]⟩],
  .sqr 2240 2752,
  .mul 7648 7392 7648,
  .lin [118, 271, 60]
    [⟨126, [[⟨0, 0, 1, false⟩, ⟨1, 0, 4, true⟩, ⟨2, 1, 1, false⟩], [⟨0, 1, 1, false⟩, ⟨1, 1, 4, true⟩, ⟨2, 1, 1, false⟩], [⟨0, 2, 1, false⟩, ⟨1, 2, 4, true⟩, ⟨2, 1, 1, false⟩], [⟨0, 3, 1, false⟩, ⟨1, 3, 4, true⟩, ⟨2, 1, 1, false⟩]]⟩],
  .sqr 7904 3296,
  .mul 3296 7904 7904,
  .mul 5600 3008 1920,
  .lin [92]
    [⟨68, [[⟨0, 1, 1, false⟩], [⟨0, 0, 1, false⟩], [⟨0, 3, 1, false⟩], [⟨0, 2, 1, false⟩]]⟩],
  .mul 1920 1152 640,
  .lin [52]
    [⟨84, [[⟨0, 2, 1, false⟩], [⟨0, 3, 1, false⟩], [⟨0, 0, 1, false⟩], [⟨0, 1, 1, false⟩]]⟩],
  .mul 1152 1664 1152,
  .mul 1920 1152 1920,
  .mul 3008 1152 3008,
  .mul 5600 1152 5600,
  .sqr 3008 4064,
  .lin [126]
    [⟨175, [[⟨0, 0, 6, false⟩], [⟨0, 1, 6, false⟩], [⟨0, 2, 6, false⟩], [⟨0, 3, 6, false⟩]]⟩],
  .mul 4064 4576 4576,
  .mul 5856 4064 5856,
  .mul 5088 5856 5088,
  .lin [191]
    [⟨199, [[⟨0, 0, 3, false⟩], [⟨0, 1, 3, false⟩], [⟨0, 2, 3, false⟩], [⟨0, 3, 3, false⟩]]⟩],
  .mul 4832 4576 4832,
  .mul 4320 4832 4320,
  .lin [167]
    [⟨110, [[⟨0, 0, 6, false⟩], [⟨0, 1, 6, false⟩], [⟨0, 2, 6, false⟩], [⟨0, 3, 6, false⟩]]⟩],
  .sqr 5600 3552,
  .lin [207]
    [⟨151, [[⟨0, 0, 6, false⟩], [⟨0, 1, 6, false⟩], [⟨0, 2, 6, false⟩], [⟨0, 3, 6, false⟩]]⟩],
  .mul 3552 3808 3808,
  .mul 3296 3552 3296,
  .mul 2240 3296 2240,
  .lin [102]
    [⟨247, [[⟨0, 0, 3, false⟩], [⟨0, 1, 3, false⟩], [⟨0, 2, 3, false⟩], [⟨0, 3, 3, false⟩]]⟩],
  .mul 7904 3808 7904,
  .mul 7392 7904 7392,
  .lin [263, 247, 199]
    [⟨231, [[⟨0, 0, 6, false⟩], [⟨0, 1, 6, false⟩], [⟨0, 2, 6, false⟩], [⟨0, 3, 6, false⟩]]⟩,
    ⟨223, [[⟨1, 1, 1, false⟩], [⟨2, 2, 1, false⟩], [⟨1, 1, 1, false⟩], [⟨2, 2, 1, false⟩]]⟩],
  .lin [231, 110, 247, 199]
    [⟨239, [[⟨0, 1, 1, false⟩], [⟨1, 2, 1, false⟩], [⟨0, 1, 1, false⟩], [⟨1, 2, 1, false⟩]]⟩,
    ⟨255, [[⟨2, 0, 1, false⟩], [⟨3, 1, 1, false⟩], [⟨2, 0, 1, false⟩], [⟨3, 1, 1, false⟩]]⟩,
    ⟨271, [[⟨0, 0, 1, false⟩], [⟨1, 1, 1, false⟩], [⟨0, 0, 1, false⟩], [⟨1, 1, 1, false⟩]]⟩,
    ⟨118, [[⟨3, 3, 1, false⟩], [⟨3, 0, 1, false⟩], [⟨2, 2, 1, false⟩], [⟨2, 2, 1, false⟩]]⟩],
  .lin [110, 231, 255, 223, 60]
    [⟨52, [[⟨0, 3, 1, false⟩], [⟨0, 0, 1, false⟩], [⟨1, 2, 1, false⟩], [⟨1, 2, 1, false⟩]]⟩,
    ⟨84, [[⟨2, 0, 1, false⟩, ⟨3, 0, 1, true⟩, ⟨4, 0, 3, false⟩], [⟨2, 1, 1, false⟩, ⟨3, 1, 1, true⟩, ⟨4, 0, 3, false⟩], [⟨2, 2, 1, false⟩, ⟨3, 2, 1, true⟩, ⟨4, 0, 3, false⟩], [⟨2, 3, 1, false⟩, ⟨3, 3, 1, true⟩, ⟨4, 0, 3, false⟩]]⟩],
  .lin [84]
    [⟨68, [[⟨0, 1, 1, false⟩], [⟨0, 0, 1, false⟩], [⟨0, 3, 1, false⟩], [⟨0, 2, 1, false⟩]]⟩],
  .mul 1664 1152 3008,
  .lin [126]
    [⟨159, [[⟨0, 2, 1, false⟩], [⟨0, 3, 1, false⟩], [⟨0, 0, 1, false⟩], [⟨0, 1, 1, false⟩]]⟩],
  .mul 1152 4064 1152,
  .mul 1664 1152 1664,
  .sqr 1664 5856,
  .mul 5856 1664 5088,
  .mul 5856 6112 6112,
  .mul 5856 7136 7136,
  .mul 5088 6624 4576,
  .lin [271, 239, 60]
    [⟨183, [[⟨0, 0, 1, false⟩, ⟨1, 0, 1, true⟩, ⟨2, 1, 1, false⟩], [⟨0, 1, 1, false⟩, ⟨1, 1, 1, true⟩, ⟨2, 1, 1, false⟩], [⟨0, 2, 1, false⟩, ⟨1, 2, 1, true⟩, ⟨2, 1, 1, false⟩], [⟨0, 3, 1, false⟩, ⟨1, 3, 1, true⟩, ⟨2, 1, 1, false⟩]]⟩],
  .mul 4832 1152 4832,
  .sqr 4832 4320,
  .lin [167, 223, 255, 60]
    [⟨207, [[⟨0, 0, 1, false⟩, ⟨1, 0, 1, true⟩, ⟨2, 0, 1, true⟩, ⟨3, 0, 2, false⟩], [⟨0, 1, 1, false⟩, ⟨1, 1, 1, true⟩, ⟨2, 1, 1, true⟩, ⟨3, 0, 2, false⟩], [⟨0, 2, 1, false⟩, ⟨1, 2, 1, true⟩, ⟨2, 2, 1, true⟩, ⟨3, 0, 2, false⟩], [⟨0, 3, 1, false⟩, ⟨1, 3, 1, true⟩, ⟨2, 3, 1, true⟩, ⟨3, 0, 2, false⟩]]⟩,
    ⟨143, [[⟨1, 0, 2, false⟩, ⟨2, 0, 1, false⟩, ⟨0, 0, 1, true⟩, ⟨3, 0, 1, false⟩], [⟨1, 1, 2, false⟩, ⟨2, 1, 1, false⟩, ⟨0, 1, 1, true⟩, ⟨3, 0, 1, false⟩], [⟨1, 2, 2, false⟩, ⟨2, 2, 1, false⟩, ⟨0, 2, 1, true⟩, ⟨3, 0, 1, false⟩], [⟨1, 3, 2, false⟩, ⟨2, 3, 1, false⟩, ⟨0, 3, 1, true⟩, ⟨3, 0, 1, false⟩]]⟩],
  .mul 4832 3552 4832,
  .lin [183, 175, 60, 271, 239]
    [⟨135, [[⟨0, 0, 1, false⟩, ⟨1, 0, 1, true⟩, ⟨2, 0, 1, false⟩], [⟨0, 1, 1, false⟩, ⟨1, 1, 1, true⟩, ⟨2, 0, 1, false⟩], [⟨0, 2, 1, false⟩, ⟨1, 2, 1, true⟩, ⟨2, 0, 1, false⟩], [⟨0, 3, 1, false⟩, ⟨1, 3, 1, true⟩, ⟨2, 0, 1, false⟩]]⟩,
    ⟨102, [[⟨3, 0, 1, true⟩, ⟨4, 0, 1, true⟩, ⟨2, 2, 1, false⟩], [⟨3, 1, 1, true⟩, ⟨4, 1, 1, true⟩, ⟨2, 2, 1, false⟩], [⟨3, 2, 1, true⟩, ⟨4, 2, 1, true⟩, ⟨2, 2, 1, false⟩], [⟨3, 3, 1, true⟩, ⟨4, 3, 1, true⟩, ⟨2, 2, 1, false⟩]]⟩],
  .mul 2240 1152 2240,
  .sqr 2240 3808,
  .lin [151, 223, 255, 60]
    [⟨279, [[⟨0, 0, 1, false⟩, ⟨1, 0, 1, true⟩, ⟨2, 0, 1, true⟩, ⟨3, 0, 2, false⟩], [⟨0, 1, 1, false⟩, ⟨1, 1, 1, true⟩, ⟨2, 1, 1, true⟩, ⟨3, 0, 2, false⟩], [⟨0, 2, 1, false⟩, ⟨1, 2, 1, true⟩, ⟨2, 2, 1, true⟩, ⟨3, 0, 2, false⟩], [⟨0, 3, 1, false⟩, ⟨1, 3, 1, true⟩, ⟨2, 3, 1, true⟩, ⟨3, 0, 2, false⟩]]⟩,
    ⟨263, [[⟨1, 0, 2, false⟩, ⟨2, 0, 1, false⟩, ⟨0, 0, 1, true⟩, ⟨3, 0, 1, false⟩], [⟨1, 1, 2, false⟩, ⟨2, 1, 1, false⟩, ⟨0, 1, 1, true⟩, ⟨3, 0, 1, false⟩], [⟨1, 2, 2, false⟩, ⟨2, 2, 1, false⟩, ⟨0, 2, 1, true⟩, ⟨3, 0, 1, false⟩], [⟨1, 3, 2, false⟩, ⟨2, 3, 1, false⟩, ⟨0, 3, 1, true⟩, ⟨3, 0, 1, false⟩]]⟩],
  .mul 2240 7392 2240,
  .lin [102, 175, 60]
    [⟨199, [[⟨0, 0, 1, false⟩, ⟨1, 0, 1, true⟩, ⟨2, 0, 1, false⟩], [⟨0, 1, 1, false⟩, ⟨1, 1, 1, true⟩, ⟨2, 0, 1, false⟩], [⟨0, 2, 1, false⟩, ⟨1, 2, 1, true⟩, ⟨2, 0, 1, false⟩], [⟨0, 3, 1, false⟩, ⟨1, 3, 1, true⟩, ⟨2, 0, 1, false⟩]]⟩],
  .mul 2752 5856 2752,
  .mul 640 5088 640,
  .mul 1920 1664 1920,
  .lin [207, 279, 135, 199, 118, 52]
    [⟨247, [[⟨0, 0, 1, false⟩], [⟨1, 0, 1, false⟩], [⟨0, 1, 1, false⟩], [⟨1, 1, 1, false⟩]]⟩,
    ⟨110, [[⟨2, 0, 1, false⟩], [⟨3, 0, 1, false⟩], [⟨2, 1, 1, false⟩], [⟨3, 1, 1, false⟩]]⟩,
    ⟨231, [[⟨4, 0, 1, false⟩], [⟨4, 0, 1, false⟩], [⟨4, 1, 1, false⟩], [⟨4, 1, 1, false⟩]]⟩,
    ⟨126, [[⟨5, 0, 1, false⟩], [⟨5, 0, 1, false⟩], [⟨5, 1, 1, false⟩], [⟨5, 1, 1, false⟩]]⟩],
  .lin [118, 52, 231, 247, 60]
    [⟨159, [[⟨0, 2, 1, false⟩], [⟨0, 2, 1, false⟩], [⟨0, 2, 1, false⟩], [⟨0, 2, 1, false⟩]]⟩,
    ⟨167, [[⟨1, 2, 1, false⟩], [⟨1, 2, 1, false⟩], [⟨1, 2, 1, false⟩], [⟨1, 2, 1, false⟩]]⟩,
    ⟨143, [[⟨2, 0, 1, false⟩, ⟨3, 0, 1, true⟩, ⟨4, 1, 1, false⟩], [⟨2, 1, 1, false⟩, ⟨3, 1, 1, true⟩, ⟨4, 1, 1, false⟩], [⟨2, 2, 1, false⟩, ⟨3, 2, 1, true⟩, ⟨4, 1, 1, false⟩], [⟨2, 3, 1, false⟩, ⟨3, 3, 1, true⟩, ⟨4, 1, 1, false⟩]]⟩],
  .lin [143]
    [⟨183, [[⟨0, 1, 1, false⟩], [⟨0, 0, 1, false⟩], [⟨0, 3, 1, false⟩], [⟨0, 2, 1, false⟩]]⟩],
  .mul 3552 4832 6624,
  .lin [239]
    [⟨271, [[⟨0, 2, 1, false⟩], [⟨0, 3, 1, false⟩], [⟨0, 0, 1, false⟩], [⟨0, 1, 1, false⟩]]⟩],
  .mul 4832 7648 4832,
  .mul 3552 4832 3552,
  .sqr 3552 1152,
  .mul 1152 3552 6112,
  .mul 1152 6880 6880,
  .mul 1152 6368 6368,
  .mul 6112 2496 7136,
  .lin [126, 110, 60]
    [⟨151, [[⟨0, 0, 1, false⟩, ⟨1, 0, 1, true⟩, ⟨2, 0, 3, false⟩], [⟨0, 1, 1, false⟩, ⟨1, 1, 1, true⟩, ⟨2, 0, 3, false⟩], [⟨0, 2, 1, false⟩, ⟨1, 2, 1, true⟩, ⟨2, 0, 3, false⟩], [⟨0, 3, 1, false⟩, ⟨1, 3, 1, true⟩, ⟨2, 0, 3, false⟩]]⟩],
  .mul 3808 4832 3808,
  .sqr 3808 7392,
  .lin [263, 247, 231, 60]
    [⟨175, [[⟨0, 0, 1, false⟩, ⟨1, 0, 1, true⟩, ⟨2, 0, 1, true⟩, ⟨3, 0, 2, false⟩], [⟨0, 1, 1, false⟩, ⟨1, 1, 1, true⟩, ⟨2, 1, 1, true⟩, ⟨3, 0, 2, false⟩], [⟨0, 2, 1, false⟩, ⟨1, 2, 1, true⟩, ⟨2, 2, 1, true⟩, ⟨3, 0, 2, false⟩], [⟨0, 3, 1, false⟩, ⟨1, 3, 1, true⟩, ⟨2, 3, 1, true⟩, ⟨3, 0, 2, false⟩]]⟩,
    ⟨102, [[⟨1, 0, 2, false⟩, ⟨2, 0, 1, false⟩, ⟨0, 0, 1, true⟩, ⟨3, 0, 1, false⟩], [⟨1, 1, 2, false⟩, ⟨2, 1, 1, false⟩, ⟨0, 1, 1, true⟩, ⟨3, 0, 1, false⟩], [⟨1, 2, 2, false⟩, ⟨2, 2, 1, false⟩, ⟨0, 2, 1, true⟩, ⟨3, 0, 1, false⟩], [⟨1, 3, 2, false⟩, ⟨2, 3, 1, false⟩, ⟨0, 3, 1, true⟩, ⟨3, 0, 1, false⟩]]⟩],
  .mul 3808 2240 3808,
  .lin [151, 255, 60, 126, 110]
    [⟨215, [[⟨0, 0, 1, false⟩, ⟨1, 0, 1, true⟩, ⟨2, 0, 1, false⟩], [⟨0, 1, 1, false⟩, ⟨1, 1, 1, true⟩, ⟨2, 0, 1, false⟩], [⟨0, 2, 1, false⟩, ⟨1, 2, 1, true⟩, ⟨2, 0, 1, false⟩], [⟨0, 3, 1, false⟩, ⟨1, 3, 1, true⟩, ⟨2, 0, 1, false⟩]]⟩,
    ⟨191, [[⟨3, 0, 1, true⟩, ⟨4, 0, 1, true⟩, ⟨2, 1, 1, false⟩], [⟨3, 1, 1, true⟩, ⟨4, 1, 1, true⟩, ⟨2, 1, 1, false⟩], [⟨3, 2, 1, true⟩, ⟨4, 2, 1, true⟩, ⟨2, 1, 1, false⟩], [⟨3, 3, 1, true⟩, ⟨4, 3, 1, true⟩, ⟨2, 1, 1, false⟩]]⟩],
  .mul 5088 4832 5088,
  .sqr 5088 1664,
  .lin [84, 247, 231, 60]
    [⟨207, [[⟨0, 0, 1, false⟩, ⟨1, 0, 1, true⟩, ⟨2, 0, 1, true⟩, ⟨3, 0, 2, false⟩], [⟨0, 1, 1, false⟩, ⟨1, 1, 1, true⟩, ⟨2, 1, 1, true⟩, ⟨3, 0, 2, false⟩], [⟨0, 2, 1, false⟩, ⟨1, 2, 1, true⟩, ⟨2, 2, 1, true⟩, ⟨3, 0, 2, false⟩], [⟨0, 3, 1, false⟩, ⟨1, 3, 1, true⟩, ⟨2, 3, 1, true⟩, ⟨3, 0, 2, false⟩]]⟩,
    ⟨279, [[⟨1, 0, 2, false⟩, ⟨2, 0, 1, false⟩, ⟨0, 0, 1, true⟩, ⟨3, 0, 1, false⟩], [⟨1, 1, 2, false⟩, ⟨2, 1, 1, false⟩, ⟨0, 1, 1, true⟩, ⟨3, 0, 1, false⟩], [⟨1, 2, 2, false⟩, ⟨2, 2, 1, false⟩, ⟨0, 2, 1, true⟩, ⟨3, 0, 1, false⟩], [⟨1, 3, 2, false⟩, ⟨2, 3, 1, false⟩, ⟨0, 3, 1, true⟩, ⟨3, 0, 1, false⟩]]⟩],
  .mul 5088 7904 5088,
  .lin [191, 255, 60]
    [⟨135, [[⟨0, 0, 1, false⟩, ⟨1, 0, 1, true⟩, ⟨2, 0, 1, false⟩], [⟨0, 1, 1, false⟩, ⟨1, 1, 1, true⟩, ⟨2, 0, 1, false⟩], [⟨0, 2, 1, false⟩, ⟨1, 2, 1, true⟩, ⟨2, 0, 1, false⟩], [⟨0, 3, 1, false⟩, ⟨1, 3, 1, true⟩, ⟨2, 0, 1, false⟩]]⟩],
  .mul 4064 1152 4064,
  .mul 4320 6112 4320,
  .mul 1920 3552 1920,
  .lin [175, 207, 215, 135]
    [⟨199, [[⟨0, 0, 1, false⟩], [⟨1, 0, 1, false⟩], [⟨0, 1, 1, false⟩], [⟨1, 1, 1, false⟩]]⟩,
    ⟨118, [[⟨2, 0, 1, false⟩], [⟨3, 0, 1, false⟩], [⟨2, 1, 1, false⟩], [⟨3, 1, 1, false⟩]]⟩,
    ⟨52, [[⟨0, 2, 1, false⟩], [⟨1, 2, 1, false⟩], [⟨0, 3, 1, false⟩], [⟨1, 3, 1, false⟩]]⟩,
    ⟨239, [[⟨2, 2, 1, false⟩], [⟨3, 2, 1, false⟩], [⟨2, 3, 1, false⟩], [⟨3, 3, 1, false⟩]]⟩],
  .lin [52, 199, 60]
    [⟨271, [[⟨0, 0, 1, false⟩, ⟨1, 0, 1, true⟩, ⟨2, 1, 1, false⟩], [⟨0, 1, 1, false⟩, ⟨1, 0, 1, true⟩, ⟨2, 1, 1, false⟩], [⟨0, 2, 1, false⟩, ⟨1, 0, 1, true⟩, ⟨2, 1, 1, false⟩], [⟨0, 3, 1, false⟩, ⟨1, 0, 1, true⟩, ⟨2, 1, 1, false⟩]]⟩,
    ⟨263, [[⟨0, 0, 1, false⟩, ⟨1, 1, 1, true⟩, ⟨2, 1, 1, false⟩], [⟨0, 1, 1, false⟩, ⟨1, 1, 1, true⟩, ⟨2, 1, 1, false⟩], [⟨0, 2, 1, false⟩, ⟨1, 1, 1, true⟩, ⟨2, 1, 1, false⟩], [⟨0, 3, 1, false⟩, ⟨1, 1, 1, true⟩, ⟨2, 1, 1, false⟩]]⟩,
    ⟨102, [[⟨0, 0, 1, false⟩, ⟨1, 2, 1, true⟩, ⟨2, 1, 1, false⟩], [⟨0, 1, 1, false⟩, ⟨1, 2, 1, true⟩, ⟨2, 1, 1, false⟩], [⟨0, 2, 1, false⟩, ⟨1, 2, 1, true⟩, ⟨2, 1, 1, false⟩], [⟨0, 3, 1, false⟩, ⟨1, 2, 1, true⟩, ⟨2, 1, 1, false⟩]]⟩,
    ⟨151, [[⟨0, 0, 1, false⟩, ⟨1, 3, 1, true⟩, ⟨2, 1, 1, false⟩], [⟨0, 1, 1, false⟩, ⟨1, 3, 1, true⟩, ⟨2, 1, 1, false⟩], [⟨0, 2, 1, false⟩, ⟨1, 3, 1, true⟩, ⟨2, 1, 1, false⟩], [⟨0, 3, 1, false⟩, ⟨1, 3, 1, true⟩, ⟨2, 1, 1, false⟩]]⟩],
  .mul 7648 7392 2496,
  .mul 2240 3808 3008,
  .mul 2496 3008 4832,
  .lin [183]
    [⟨247, [[⟨0, 1, 1, false⟩], [⟨0, 0, 1, false⟩], [⟨0, 3, 1, false⟩], [⟨0, 2, 1, false⟩]]⟩],
  .mul 4832 6880 6368,
  .lin [231]
    [⟨84, [[⟨0, 2, 1, false⟩], [⟨0, 3, 1, false⟩], [⟨0, 0, 1, false⟩], [⟨0, 1, 1, false⟩]]⟩],
  .mul 6880 1664 6880,
  .mul 4832 6880 4832,
  .mul 3008 6880 3008,
  .mul 2496 6880 2496,
  .mul 7392 3008 7392,
  .mul 7648 3008 7648,
  .mul 3808 2496 3808,
  .mul 2240 2496 2240,
  .sqr 4832 7904,
  .mul 7904 4832 7136,
  .mul 1920 4832 1920,
  .mul 7904 640 640,
  .mul 7904 5344 5344,
  .mul 4064 7904 4064,
  .mul 4320 7136 4320,
  .mul 7136 2752 7136,
  .lin [60]
    [⟨191, [[⟨0, 3, 1, false⟩], [⟨0, 3, 1, false⟩], [⟨0, 3, 1, false⟩], [⟨0, 3, 1, false⟩]]⟩],
  .mul 1920 5088 1920,
  .sqr 1920 1152,
  .mul 1152 1920 1152,
  .lin [239, 118, 60]
    [⟨223, [[⟨0, 0, 1, false⟩, ⟨1, 0, 1, true⟩, ⟨2, 0, 3, false⟩], [⟨0, 1, 1, false⟩, ⟨1, 0, 1, true⟩, ⟨2, 0, 3, false⟩], [⟨0, 2, 1, false⟩, ⟨1, 0, 1, true⟩, ⟨2, 0, 3, false⟩], [⟨0, 3, 1, false⟩, ⟨1, 0, 1, true⟩, ⟨2, 0, 3, false⟩]]⟩],
  .mul 6112 7392 6112,
  .sqr 6112 3552,
  .lin [143, 199, 52, 60]
    [⟨175, [[⟨0, 0, 1, false⟩, ⟨1, 0, 1, true⟩, ⟨2, 0, 1, true⟩, ⟨3, 0, 2, false⟩], [⟨0, 1, 1, false⟩, ⟨1, 0, 1, true⟩, ⟨2, 1, 1, true⟩, ⟨3, 0, 2, false⟩], [⟨0, 2, 1, false⟩, ⟨1, 0, 1, true⟩, ⟨2, 2, 1, true⟩, ⟨3, 0, 2, false⟩], [⟨0, 3, 1, false⟩, ⟨1, 0, 1, true⟩, ⟨2, 3, 1, true⟩, ⟨3, 0, 2, false⟩]]⟩,
    ⟨207, [[⟨1, 0, 2, false⟩, ⟨2, 0, 1, false⟩, ⟨0, 0, 1, true⟩, ⟨3, 0, 1, false⟩], [⟨1, 0, 2, false⟩, ⟨2, 1, 1, false⟩, ⟨0, 1, 1, true⟩, ⟨3, 0, 1, false⟩], [⟨1, 0, 2, false⟩, ⟨2, 2, 1, false⟩, ⟨0, 2, 1, true⟩, ⟨3, 0, 1, false⟩], [⟨1, 0, 2, false⟩, ⟨2, 3, 1, false⟩, ⟨0, 3, 1, true⟩, ⟨3, 0, 1, false⟩]]⟩],
  .mul 6112 5600 6112,
  .lin [223, 255, 60, 239, 118]
    [⟨215, [[⟨0, 0, 2, false⟩, ⟨1, 0, 2, true⟩, ⟨2, 0, 2, false⟩], [⟨0, 1, 2, false⟩, ⟨1, 0, 2, true⟩, ⟨2, 0, 2, false⟩], [⟨0, 2, 2, false⟩, ⟨1, 0, 2, true⟩, ⟨2, 0, 2, false⟩], [⟨0, 3, 2, false⟩, ⟨1, 0, 2, true⟩, ⟨2, 0, 2, false⟩]]⟩,
    ⟨135, [[⟨3, 0, 1, true⟩, ⟨4, 0, 1, true⟩, ⟨2, 1, 1, false⟩], [⟨3, 1, 1, true⟩, ⟨4, 0, 1, true⟩, ⟨2, 1, 1, false⟩], [⟨3, 2, 1, true⟩, ⟨4, 0, 1, true⟩, ⟨2, 1, 1, false⟩], [⟨3, 3, 1, true⟩, ⟨4, 0, 1, true⟩, ⟨2, 1, 1, false⟩]]⟩],
  .mul 3296 7392 3296,
  .sqr 3296 6368,
  .lin [231, 199, 52, 60]
    [⟨84, [[⟨0, 0, 1, false⟩, ⟨1, 0, 1, true⟩, ⟨2, 0, 1, true⟩, ⟨3, 0, 2, false⟩], [⟨0, 1, 1, false⟩, ⟨1, 0, 1, true⟩, ⟨2, 1, 1, true⟩, ⟨3, 0, 2, false⟩], [⟨0, 2, 1, false⟩, ⟨1, 0, 1, true⟩, ⟨2, 2, 1, true⟩, ⟨3, 0, 2, false⟩], [⟨0, 3, 1, false⟩, ⟨1, 0, 1, true⟩, ⟨2, 3, 1, true⟩, ⟨3, 0, 2, false⟩]]⟩,
    ⟨247, [[⟨1, 0, 2, false⟩, ⟨2, 0, 1, false⟩, ⟨0, 0, 1, true⟩, ⟨3, 0, 1, false⟩], [⟨1, 0, 2, false⟩, ⟨2, 1, 1, false⟩, ⟨0, 1, 1, true⟩, ⟨3, 0, 1, false⟩], [⟨1, 0, 2, false⟩, ⟨2, 2, 1, false⟩, ⟨0, 2, 1, true⟩, ⟨3, 0, 1, false⟩], [⟨1, 0, 2, false⟩, ⟨2, 3, 1, false⟩, ⟨0, 3, 1, true⟩, ⟨3, 0, 1, false⟩]]⟩],
  .mul 3296 6880 3296,
  .lin [135, 255, 60, 239, 118]
    [⟨126, [[⟨0, 0, 2, false⟩, ⟨1, 0, 2, true⟩, ⟨2, 0, 2, false⟩], [⟨0, 1, 2, false⟩, ⟨1, 0, 2, true⟩, ⟨2, 0, 2, false⟩], [⟨0, 2, 2, false⟩, ⟨1, 0, 2, true⟩, ⟨2, 0, 2, false⟩], [⟨0, 3, 2, false⟩, ⟨1, 0, 2, true⟩, ⟨2, 0, 2, false⟩]]⟩,
    ⟨110, [[⟨3, 0, 1, false⟩, ⟨4, 1, 1, true⟩, ⟨2, 0, 3, false⟩], [⟨3, 1, 1, false⟩, ⟨4, 1, 1, true⟩, ⟨2, 0, 3, false⟩], [⟨3, 2, 1, false⟩, ⟨4, 1, 1, true⟩, ⟨2, 0, 3, false⟩], [⟨3, 3, 1, false⟩, ⟨4, 1, 1, true⟩, ⟨2, 0, 3, false⟩]]⟩],
  .mul 2496 7648 2496,
  .sqr 2496 4832,
  .lin [183, 199, 52, 60]
    [⟨279, [[⟨0, 0, 1, false⟩, ⟨1, 1, 1, true⟩, ⟨2, 0, 1, true⟩, ⟨3, 0, 2, false⟩], [⟨0, 1, 1, false⟩, ⟨1, 1, 1, true⟩, ⟨2, 1, 1, true⟩, ⟨3, 0, 2, false⟩], [⟨0, 2, 1, false⟩, ⟨1, 1, 1, true⟩, ⟨2, 2, 1, true⟩, ⟨3, 0, 2, false⟩], [⟨0, 3, 1, false⟩, ⟨1, 1, 1, true⟩, ⟨2, 3, 1, true⟩, ⟨3, 0, 2, false⟩]]⟩,
    ⟨191, [[⟨1, 1, 2, false⟩, ⟨2, 0, 1, false⟩, ⟨0, 0, 1, true⟩, ⟨3, 0, 1, false⟩], [⟨1, 1, 2, false⟩, ⟨2, 1, 1, false⟩, ⟨0, 1, 1, true⟩, ⟨3, 0, 1, false⟩], [⟨1, 1, 2, false⟩, ⟨2, 2, 1, false⟩, ⟨0, 2, 1, true⟩, ⟨3, 0, 1, false⟩], [⟨1, 1, 2, false⟩, ⟨2, 3, 1, false⟩, ⟨0, 3, 1, true⟩, ⟨3, 0, 1, false⟩]]⟩],
  .mul 2496 5088 2496,
  .lin [110, 255, 60, 239, 118]
    [⟨143, [[⟨0, 0, 2, false⟩, ⟨1, 1, 2, true⟩, ⟨2, 0, 2, false⟩], [⟨0, 1, 2, false⟩, ⟨1, 1, 2, true⟩, ⟨2, 0, 2, false⟩], [⟨0, 2, 2, false⟩, ⟨1, 1, 2, true⟩, ⟨2, 0, 2, false⟩], [⟨0, 3, 2, false⟩, ⟨1, 1, 2, true⟩, ⟨2, 0, 2, false⟩]]⟩,
    ⟨207, [[⟨3, 0, 1, true⟩, ⟨4, 1, 1, true⟩, ⟨2, 1, 1, false⟩], [⟨3, 1, 1, true⟩, ⟨4, 1, 1, true⟩, ⟨2, 1, 1, false⟩], [⟨3, 2, 1, true⟩, ⟨4, 1, 1, true⟩, ⟨2, 1, 1, false⟩], [⟨3, 3, 1, true⟩, ⟨4, 1, 1, true⟩, ⟨2, 1, 1, false⟩]]⟩],
  .mul 5600 7648 5600,
  .sqr 5600 6112,
  .lin [223, 199, 52, 60]
    [⟨263, [[⟨0, 0, 1, false⟩, ⟨1, 1, 1, true⟩, ⟨2, 0, 1, true⟩, ⟨3, 0, 2, false⟩], [⟨0, 1, 1, false⟩, ⟨1, 1, 1, true⟩, ⟨2, 1, 1, true⟩, ⟨3, 0, 2, false⟩], [⟨0, 2, 1, false⟩, ⟨1, 1, 1, true⟩, ⟨2, 2, 1, true⟩, ⟨3, 0, 2, false⟩], [⟨0, 3, 1, false⟩, ⟨1, 1, 1, true⟩, ⟨2, 3, 1, true⟩, ⟨3, 0, 2, false⟩]]⟩,
    ⟨231, [[⟨1, 1, 2, false⟩, ⟨2, 0, 1, false⟩, ⟨0, 0, 1, true⟩, ⟨3, 0, 1, false⟩], [⟨1, 1, 2, false⟩, ⟨2, 1, 1, false⟩, ⟨0, 1, 1, true⟩, ⟨3, 0, 1, false⟩], [⟨1, 1, 2, false⟩, ⟨2, 2, 1, false⟩, ⟨0, 2, 1, true⟩, ⟨3, 0, 1, false⟩], [⟨1, 1, 2, false⟩, ⟨2, 3, 1, false⟩, ⟨0, 3, 1, true⟩, ⟨3, 0, 1, false⟩]]⟩],
  .mul 5600 6368 5600,
  .lin [207, 255, 60, 239, 118]
    [⟨247, [[⟨0, 0, 2, false⟩, ⟨1, 1, 2, true⟩, ⟨2, 0, 2, false⟩], [⟨0, 1, 2, false⟩, ⟨1, 1, 2, true⟩, ⟨2, 0, 2, false⟩], [⟨0, 2, 2, false⟩, ⟨1, 1, 2, true⟩, ⟨2, 0, 2, false⟩], [⟨0, 3, 2, false⟩, ⟨1, 1, 2, true⟩, ⟨2, 0, 2, false⟩]]⟩,
    ⟨135, [[⟨3, 0, 1, false⟩, ⟨4, 2, 1, true⟩, ⟨2, 0, 3, false⟩], [⟨3, 1, 1, false⟩, ⟨4, 2, 1, true⟩, ⟨2, 0, 3, false⟩], [⟨3, 2, 1, false⟩, ⟨4, 2, 1, true⟩, ⟨2, 0, 3, false⟩], [⟨3, 3, 1, false⟩, ⟨4, 2, 1, true⟩, ⟨2, 0, 3, false⟩]]⟩],
  .mul 3296 3808 3296,
  .sqr 3296 4832,
  .lin [183, 199, 52, 60]
    [⟨191, [[⟨0, 0, 1, false⟩, ⟨1, 2, 1, true⟩, ⟨2, 0, 1, true⟩, ⟨3, 0, 2, false⟩], [⟨0, 1, 1, false⟩, ⟨1, 2, 1, true⟩, ⟨2, 1, 1, true⟩, ⟨3, 0, 2, false⟩], [⟨0, 2, 1, false⟩, ⟨1, 2, 1, true⟩, ⟨2, 2, 1, true⟩, ⟨3, 0, 2, false⟩], [⟨0, 3, 1, false⟩, ⟨1, 2, 1, true⟩, ⟨2, 3, 1, true⟩, ⟨3, 0, 2, false⟩]]⟩,
    ⟨110, [[⟨1, 2, 2, false⟩, ⟨2, 0, 1, false⟩, ⟨0, 0, 1, true⟩, ⟨3, 0, 1, false⟩], [⟨1, 2, 2, false⟩, ⟨2, 1, 1, false⟩, ⟨0, 1, 1, true⟩, ⟨3, 0, 1, false⟩], [⟨1, 2, 2, false⟩, ⟨2, 2, 1, false⟩, ⟨0, 2, 1, true⟩, ⟨3, 0, 1, false⟩], [⟨1, 2, 2, false⟩, ⟨2, 3, 1, false⟩, ⟨0, 3, 1, true⟩, ⟨3, 0, 1, false⟩]]⟩],
  .mul 3296 2496 3296,
  .lin [135, 255, 60, 239, 118]
    [⟨271, [[⟨0, 0, 2, false⟩, ⟨1, 2, 2, true⟩, ⟨2, 0, 2, false⟩], [⟨0, 1, 2, false⟩, ⟨1, 2, 2, true⟩, ⟨2, 0, 2, false⟩], [⟨0, 2, 2, false⟩, ⟨1, 2, 2, true⟩, ⟨2, 0, 2, false⟩], [⟨0, 3, 2, false⟩, ⟨1, 2, 2, true⟩, ⟨2, 0, 2, false⟩]]⟩,
    ⟨223, [[⟨3, 0, 1, true⟩, ⟨4, 2, 1, true⟩, ⟨2, 1, 1, false⟩], [⟨3, 1, 1, true⟩, ⟨4, 2, 1, true⟩, ⟨2, 1, 1, false⟩], [⟨3, 2, 1, true⟩, ⟨4, 2, 1, true⟩, ⟨2, 1, 1, false⟩], [⟨3, 3, 1, true⟩, ⟨4, 2, 1, true⟩, ⟨2, 1, 1, false⟩]]⟩],
  .mul 6112 3808 6112,
  .sqr 6112 6368,
  .lin [231, 199, 52, 60]
    [⟨207, [[⟨0, 0, 1, false⟩, ⟨1, 2, 1, true⟩, ⟨2, 0, 1, true⟩, ⟨3, 0, 2, false⟩], [⟨0, 1, 1, false⟩, ⟨1, 2, 1, true⟩, ⟨2, 1, 1, true⟩, ⟨3, 0, 2, false⟩], [⟨0, 2, 1, false⟩, ⟨1, 2, 1, true⟩, ⟨2, 2, 1, true⟩, ⟨3, 0, 2, false⟩], [⟨0, 3, 1, false⟩, ⟨1, 2, 1, true⟩, ⟨2, 3, 1, true⟩, ⟨3, 0, 2, false⟩]]⟩,
    ⟨183, [[⟨1, 2, 2, false⟩, ⟨2, 0, 1, false⟩, ⟨0, 0, 1, true⟩, ⟨3, 0, 1, false⟩], [⟨1, 2, 2, false⟩, ⟨2, 1, 1, false⟩, ⟨0, 1, 1, true⟩, ⟨3, 0, 1, false⟩], [⟨1, 2, 2, false⟩, ⟨2, 2, 1, false⟩, ⟨0, 2, 1, true⟩, ⟨3, 0, 1, false⟩], [⟨1, 2, 2, false⟩, ⟨2, 3, 1, false⟩, ⟨0, 3, 1, true⟩, ⟨3, 0, 1, false⟩]]⟩],
  .mul 6112 4832 6112,
  .lin [223, 255, 60, 239, 118]
    [⟨110, [[⟨0, 0, 2, false⟩, ⟨1, 2, 2, true⟩, ⟨2, 0, 2, false⟩], [⟨0, 1, 2, false⟩, ⟨1, 2, 2, true⟩, ⟨2, 0, 2, false⟩], [⟨0, 2, 2, false⟩, ⟨1, 2, 2, true⟩, ⟨2, 0, 2, false⟩], [⟨0, 3, 2, false⟩, ⟨1, 2, 2, true⟩, ⟨2, 0, 2, false⟩]]⟩,
    ⟨135, [[⟨3, 0, 1, false⟩, ⟨4, 3, 1, true⟩, ⟨2, 0, 3, false⟩], [⟨3, 1, 1, false⟩, ⟨4, 3, 1, true⟩, ⟨2, 0, 3, false⟩], [⟨3, 2, 1, false⟩, ⟨4, 3, 1, true⟩, ⟨2, 0, 3, false⟩], [⟨3, 3, 1, false⟩, ⟨4, 3, 1, true⟩, ⟨2, 0, 3, false⟩]]⟩],
  .mul 3296 2240 3296,
  .sqr 3296 3808,
  .lin [151, 199, 52, 60]
    [⟨231, [[⟨0, 0, 1, false⟩, ⟨1, 3, 1, true⟩, ⟨2, 0, 1, true⟩, ⟨3, 0, 2, false⟩], [⟨0, 1, 1, false⟩, ⟨1, 3, 1, true⟩, ⟨2, 1, 1, true⟩, ⟨3, 0, 2, false⟩], [⟨0, 2, 1, false⟩, ⟨1, 3, 1, true⟩, ⟨2, 2, 1, true⟩, ⟨3, 0, 2, false⟩], [⟨0, 3, 1, false⟩, ⟨1, 3, 1, true⟩, ⟨2, 3, 1, true⟩, ⟨3, 0, 2, false⟩]]⟩,
    ⟨183, [[⟨1, 3, 2, false⟩, ⟨2, 0, 1, false⟩, ⟨0, 0, 1, true⟩, ⟨3, 0, 1, false⟩], [⟨1, 3, 2, false⟩, ⟨2, 1, 1, false⟩, ⟨0, 1, 1, true⟩, ⟨3, 0, 1, false⟩], [⟨1, 3, 2, false⟩, ⟨2, 2, 1, false⟩, ⟨0, 2, 1, true⟩, ⟨3, 0, 1, false⟩], [⟨1, 3, 2, false⟩, ⟨2, 3, 1, false⟩, ⟨0, 3, 1, true⟩, ⟨3, 0, 1, false⟩]]⟩],
  .mul 3296 4832 3296,
  .lin [135, 255, 60, 239, 118]
    [⟨223, [[⟨0, 0, 2, false⟩, ⟨1, 3, 2, true⟩, ⟨2, 0, 2, false⟩], [⟨0, 1, 2, false⟩, ⟨1, 3, 2, true⟩, ⟨2, 0, 2, false⟩], [⟨0, 2, 2, false⟩, ⟨1, 3, 2, true⟩, ⟨2, 0, 2, false⟩], [⟨0, 3, 2, false⟩, ⟨1, 3, 2, true⟩, ⟨2, 0, 2, false⟩]]⟩,
    ⟨151, [[⟨3, 0, 1, true⟩, ⟨4, 3, 1, true⟩, ⟨2, 1, 1, false⟩], [⟨3, 1, 1, true⟩, ⟨4, 3, 1, true⟩, ⟨2, 1, 1, false⟩], [⟨3, 2, 1, true⟩, ⟨4, 3, 1, true⟩, ⟨2, 1, 1, false⟩], [⟨3, 3, 1, true⟩, ⟨4, 3, 1, true⟩, ⟨2, 1, 1, false⟩]]⟩],
  .mul 3808 2240 3808,
  .sqr 3808 4832,
  .lin [183, 199, 52, 60]
    [⟨135, [[⟨0, 0, 1, false⟩, ⟨1, 3, 1, true⟩, ⟨2, 0, 1, true⟩, ⟨3, 0, 2, false⟩], [⟨0, 1, 1, false⟩, ⟨1, 3, 1, true⟩, ⟨2, 1, 1, true⟩, ⟨3, 0, 2, false⟩], [⟨0, 2, 1, false⟩, ⟨1, 3, 1, true⟩, ⟨2, 2, 1, true⟩, ⟨3, 0, 2, false⟩], [⟨0, 3, 1, false⟩, ⟨1, 3, 1, true⟩, ⟨2, 3, 1, true⟩, ⟨3, 0, 2, false⟩]]⟩,
    ⟨118, [[⟨1, 3, 2, false⟩, ⟨2, 0, 1, false⟩, ⟨0, 0, 1, true⟩, ⟨3, 0, 1, false⟩], [⟨1, 3, 2, false⟩, ⟨2, 1, 1, false⟩, ⟨0, 1, 1, true⟩, ⟨3, 0, 1, false⟩], [⟨1, 3, 2, false⟩, ⟨2, 2, 1, false⟩, ⟨0, 2, 1, true⟩, ⟨3, 0, 1, false⟩], [⟨1, 3, 2, false⟩, ⟨2, 3, 1, false⟩, ⟨0, 3, 1, true⟩, ⟨3, 0, 1, false⟩]]⟩],
  .mul 3808 2752 3808,
  .lin [151, 255, 60]
    [⟨239, [[⟨0, 0, 2, false⟩, ⟨1, 3, 2, true⟩, ⟨2, 0, 2, false⟩], [⟨0, 1, 2, false⟩, ⟨1, 3, 2, true⟩, ⟨2, 0, 2, false⟩], [⟨0, 2, 2, false⟩, ⟨1, 3, 2, true⟩, ⟨2, 0, 2, false⟩], [⟨0, 3, 2, false⟩, ⟨1, 3, 2, true⟩, ⟨2, 0, 2, false⟩]]⟩]]

def initSteps : List Step := [
  .lin [102, 60]
    [⟨199, [[⟨0, 2, 1, false⟩], [⟨0, 3, 1, false⟩], [⟨0, 2, 1, false⟩], [⟨0, 3, 1, false⟩]]⟩,
    ⟨52, [[], [], [], [⟨1, 3, 1, false⟩]]⟩],
  .lin [167, 60, 159, 199]
    [⟨183, [[⟨0, 0, 1, false⟩], [⟨1, 3, 1, false⟩], [⟨2, 0, 1, false⟩], [⟨3, 0, 1, false⟩]]⟩,
    ⟨118, [[⟨1, 3, 1, false⟩], [⟨1, 3, 1, false⟩], [⟨1, 3, 1, false⟩], [⟨1, 3, 1, false⟩]]⟩],
  .mul 4832 2752 4832]

def bodySteps : List Step := [
  .lin [183, 52, 60, 199]
    [⟨255, [[⟨0, 3, 1, false⟩, ⟨0, 2, 1, true⟩, ⟨1, 0, 4, true⟩, ⟨2, 1, 1, false⟩], [⟨3, 1, 1, false⟩], [⟨1, 1, 1, false⟩], []]⟩,
    ⟨151, [[⟨0, 3, 1, false⟩, ⟨0, 2, 1, true⟩, ⟨1, 0, 4, true⟩, ⟨2, 1, 1, false⟩], [⟨0, 1, 1, false⟩], [⟨0, 1, 1, false⟩], []]⟩],
  .mul 7136 3808 3808,
  .lin [151, 183, 60, 52]
    [⟨255, [[⟨0, 1, 1, false⟩, ⟨1, 0, 2, true⟩, ⟨0, 2, 1, false⟩, ⟨2, 0, 2, false⟩], [⟨0, 0, 1, false⟩], [⟨1, 3, 1, false⟩, ⟨1, 2, 1, true⟩, ⟨3, 0, 4, true⟩, ⟨2, 1, 1, false⟩], []]⟩,
    ⟨102, [[⟨0, 1, 1, false⟩, ⟨1, 0, 2, true⟩, ⟨0, 2, 1, false⟩, ⟨2, 0, 2, false⟩], [⟨1, 3, 1, false⟩, ⟨1, 2, 2, false⟩, ⟨3, 0, 8, false⟩], [⟨1, 0, 2, false⟩, ⟨0, 2, 1, true⟩, ⟨2, 0, 1, false⟩], []]⟩],
  .mul 7136 2240 2240,
  .lin [151, 183, 60, 102]
    [⟨255, [[⟨0, 1, 1, false⟩, ⟨1, 0, 2, true⟩, ⟨0, 2, 1, false⟩, ⟨2, 0, 2, false⟩], [⟨3, 0, 1, false⟩, ⟨3, 1, 4, true⟩, ⟨2, 1, 1, false⟩], [⟨3, 2, 1, false⟩], []]⟩,
    ⟨159, [[⟨3, 0, 1, false⟩, ⟨3, 1, 4, true⟩, ⟨2, 1, 1, false⟩], [⟨3, 0, 1, false⟩, ⟨3, 1, 4, true⟩, ⟨2, 1, 1, false⟩], [⟨0, 0, 1, false⟩], []]⟩],
  .mul 7136 4064 4064,
  .lin [102, 183, 151, 60, 159, 52]
    [⟨255, [[⟨0, 2, 1, false⟩], [⟨1, 0, 2, false⟩, ⟨2, 2, 1, true⟩, ⟨3, 0, 1, false⟩], [⟨4, 1, 1, false⟩], [⟨5, 3, 1, false⟩]]⟩,
    ⟨52, [[⟨4, 0, 1, false⟩, ⟨4, 2, 4, false⟩], [⟨4, 0, 1, false⟩, ⟨4, 2, 8, false⟩], [⟨0, 0, 1, false⟩, ⟨0, 1, 4, true⟩, ⟨3, 1, 1, false⟩], [⟨4, 1, 1, false⟩]]⟩],
  .mul 7136 640 640,
  .lin [159, 183, 199, 52]
    [⟨255, [[⟨0, 0, 1, false⟩, ⟨0, 2, 4, false⟩], [⟨1, 1, 1, false⟩], [⟨2, 0, 1, false⟩], [⟨2, 2, 1, false⟩]]⟩,
    ⟨183, [[⟨3, 1, 2, false⟩, ⟨0, 1, 1, false⟩], [⟨3, 2, 1, false⟩], [⟨3, 3, 1, false⟩], [⟨3, 3, 1, false⟩]]⟩],
  .mul 7136 4832 4832,
  .lin [52, 199]
    [⟨52, [[⟨0, 0, 1, false⟩], [⟨1, 1, 1, false⟩], [⟨0, 2, 1, false⟩], [⟨0, 3, 1, false⟩]]⟩,
    ⟨199, [[⟨1, 2, 1, false⟩], [⟨1, 3, 1, false⟩], [⟨1, 2, 1, false⟩], [⟨1, 3, 1, false⟩]]⟩]]

def finSteps : List Step := [
  .lin [52, 183]
    [⟨167, [[⟨0, 1, 1, false⟩], [⟨1, 2, 2, false⟩, ⟨0, 0, 8, false⟩], [⟨0, 3, 2, false⟩], []]⟩,
    ⟨118, [[⟨1, 1, 1, false⟩], [⟨1, 1, 1, false⟩], [⟨1, 1, 1, false⟩], []]⟩],
  .mul 4320 2752 4320,
  .lin [183, 167, 60, 52, 92, 68]
    [⟨175, [[⟨0, 0, 2, false⟩, ⟨1, 0, 1, true⟩, ⟨2, 0, 1, false⟩], [⟨1, 1, 1, false⟩], [⟨1, 2, 1, false⟩], []]⟩,
    ⟨215, [[⟨3, 3, 1, false⟩], [⟨4, 0, 1, false⟩], [⟨5, 0, 1, false⟩], []]⟩],
  .mul 4576 5856 4576]

/-! ## Constants -/

/-- `14 p` in limbs of 48 bits, each in `[12 U, 13 U]`. -/
def b13 : List Nat := [3940709803491314, 3940649673949170, 3940589544407012, 3940649673949170, 3940649673949170,
  3940649673949170, 3940649673949170, 3940649673949170]

/-- `24⁻¹` modulo `p`. -/
def inv24 : Nat := 1641750258183103300511626670839317241878322469602726944497845558510238407145702930376969420344122416744233623879680

/-- The slot of constants (place 60): the biases `B1`, `B8`, `B13` in lanes 0 to 2, `24⁻¹` in lane 3. -/
def CS : Nat := 896

def constW (i : Nat) : Nat :=
  let r := i / 4
  let k := i % 4
  if k = 0 then P384Ecdh.biasW1.getD r 0 else if k = 1 then P384Plane.biasW.getD r 0
  else if k = 2 then b13.getD r 0 else P384Ecdh.limb48 inv24 r

def setC : List Instr := setConst 32 CS (P384Ecdh.wordsNum constW 32)

/-- The slot of constants after the table: lane 3 becomes 1. -/
def constW1 (i : Nat) : Nat := if i % 4 = 3 then P384Ecdh.limb48 1 (i / 4) else constW i

/-- Lane 3 of the slot of constants to 1 (the slot written again). -/
def setOne : List Instr := setConst 32 CS (P384Ecdh.wordsNum constW1 32)


/-! ## Digits -/

/-- Where the digits go: byte `c` for column `c`. -/
def MK : Nat := 1408

/-- `[rdi + rbx + d]`. -/
def bAt (d : Nat) : MemOp := { base := .rdi, index := some .rbx, disp := d }

/-- Column `rbx`'s digit, from bit `64 v + rbx` of `u` at `ub + 64 v + rbx`: with `b_v` those bits and `a_v = b_v xor
b_5`, the index `16 a_4 + 8 a_3 + 4 a_2 + ((2 a_1 + a_0) xor 3 a_2)` and `b_5` at bit 5. -/
def digBody (ub : Nat) : List Instr :=
  [.movzx8 .r8 (bAt (ub + 320)),
   .movzx8 .rax (bAt ub), .alu .xor .rax (.reg .r8),
   .movzx8 .rcx (bAt (ub + 64)), .alu .xor .rcx (.reg .r8),
   .lea .rax { base := .rax, index := some .rcx, scale := 2 },
   .movzx8 .rcx (bAt (ub + 128)), .alu .xor .rcx (.reg .r8),
   .lea .rdx { base := .rcx, index := some .rcx, scale := 2 }, .alu .xor .rax (.reg .rdx),
   .lea .rax { base := .rax, index := some .rcx, scale := 4 },
   .movzx8 .rcx (bAt (ub + 192)), .alu .xor .rcx (.reg .r8),
   .lea .rax { base := .rax, index := some .rcx, scale := 8 },
   .movzx8 .rcx (bAt (ub + 256)), .alu .xor .rcx (.reg .r8), .shift .shl .rcx 4, .alu .add .rax (.reg .rcx),
   .shift .shl .r8 5, .alu .or .rax (.reg .r8), .store8 (bAt MK) .rax,
   .alu .add .rbx (.imm 1), .alu .cmp .rbx (.imm 64)]

def digits (ub : Nat) : Prog isa :=
  .seq (.block [.alu32 .xor .rbx (.reg .rbx)]) (.loop (.block (digBody ub)) .ne)

/-! ## The lookup -/

/-- The table's entries `(X, N)` (slots), entry `t = 2 g + s`. -/
def tab : List (Nat × Nat) :=
  [(4576, 5856), (1664, 3008), (7904, 3552), (7392, 6880), (5088, 7648), (5600, 2496), (6368, 6112), (3296, 6624)]

/-- The scalar part: `k7` from bit 5 of column `rcx`'s digit, and `rcx = 2 ^ idx` from its low 5 bits (by `shl rax, cl`,
not `shlx`, which a called function may not run: `Instr.rspFree`). -/
def selScal : List Instr :=
  [.movzx8 .rax { base := .rdi, index := some .rcx, disp := MK },
   .mov .rdx (.reg .rax), .shift .shr .rdx 5, .alu .sub .rdx (.imm 1), .alu .and .rdx (.imm 15), .kmovwK .k7 .rdx,
   .alu .and .rax (.imm 31), .mov .rcx (.reg .rax), .mov32 .rax (.imm 1), .shiftCl .shl .rax, .mov .rcx (.reg .rax)]

/-- Slot pair `t`'s mask: lane `j` all ones where `2 ^ idx` has bit `4 t + j`. -/
def selMask (t : Nat) : List Instr :=
  [.evLoad (vreg (21 + t)) (at_ .r9 (32 * t)), .eop (.bin .vpandq (vreg (21 + t)) (vreg (21 + t)) (vreg 20)),
   .eop (.bin .vpsubq (vreg (21 + t)) (vreg 19) (vreg (21 + t))), .eop (.vpsraq (vreg (21 + t)) (vreg (21 + t)) 63)]

/-- The masks of column `rcx`'s digit: `k7` all lanes for a negative one, `ymm21 + t` lane `j` all ones where the
index is `4 t + j`. -/
def selMasks : List Instr :=
  selScal ++ [.eop (.vmovq (vreg 20) .rcx), .eop (.vpbroadcastq (vreg 20) (vreg 20)),
   .eop (.bin .vpxorq (vreg 19) (vreg 19) (vreg 19)), .lea .r9 (at_ .r10 P384EcdhWin.selOff)] ++ (List.range 8).flatMap selMask

/-- Slot pair `t` of the table, at `r11`, under its mask (`vreg (21 + t)`), into `ymm16` (`x`) and `ymm17` (`n`). -/
def selTerm (t : Nat) : List Instr :=
  [.evLoad (vreg 18) (at_ .r11 (tab.getD t (0, 0)).1), .eop (.vpternlogq (vreg 16) (vreg (21 + t)) (vreg 18) 248),
   .evLoad (vreg 18) (at_ .r11 (tab.getD t (0, 0)).2), .eop (.vpternlogq (vreg 17) (vreg (21 + t)) (vreg 18) 248)]

/-- The or of the four lanes of `vreg r`, into each. -/
def selRed (r : Nat) : List Instr :=
  [.eop (.vpermq (vreg 18) (vreg r) 78), .eop (.bin .vporq (vreg r) (vreg r) (vreg 18)),
   .eop (.vpermq (vreg 18) (vreg r) 177), .eop (.bin .vporq (vreg r) (vreg r) (vreg 18))]

/-- One limb (at `r11`): the entry's `x` and `n` (negated with `B8` under `k7`) into lanes 2 and 3 of the slot `d`.
Each lane is chosen by a 256-bit masked add or subtract (`kAddSub`, of zero for a plain move), not `vpblendmq`, whose
512-bit form keeps the vector ports of Intel cores at half width while the whole comb runs. -/
def selLimb (d : Nat) : List Instr :=
  [.eop (.bin .vpxorq (vreg 16) (vreg 16) (vreg 16)), .eop (.bin .vpxorq (vreg 17) (vreg 17) (vreg 17))] ++
  (List.range 8).flatMap selTerm ++ selRed 16 ++ selRed 17 ++
  [.evBroadcastLoad (vreg 18) (at_ .r11 (CS + 8)), .kAddSub true (vreg 17) .k7 (vreg 18) (vreg 17),
   .evLoad (vreg 19) (at_ .r11 d), .eop (.bin .vpxorq (vreg 18) (vreg 18) (vreg 18)),
   .kAddSub false (vreg 19) .k4 (vreg 16) (vreg 18), .kAddSub false (vreg 19) .k5 (vreg 17) (vreg 18),
   .evStore (at_ .r11 d) (vreg 19)]

/-- The lookup of column `rcx`'s entry into lanes 2 and 3 of the slot `d`. -/
def lookup (pre : List Instr) (d : Nat) : Prog isa :=
  .seq (.block (pre ++ selMasks ++ [.lea .r11 (at_ .rdi 0), .mov32 .rcx (.imm 8)]))
    (.loop (.block (selLimb d ++ [.alu .add .r11 (.imm 32), .alu .sub .rcx (.imm 1)])) .ne)

/-! ## The entry into the plane

From `x R` and `y R` (lanes 0 and 1 of the slot at `P384Plane.pC`, with `R⁻¹` and 1 in lanes 2 and 3), five rounds of
products give the point's state: `x`, `y`; `q = (2y)²`, `M = (x - 1)(3x + 3)`; `3xq`, `M²`, `q²`; with
`D = 3xq - M²`, `m = M D`, `D²`; with `N = 2m - q²`, `[D³, 2yN, N², N q²]`. Each round's factors go to places 102 and
110, its products to place 118, and what later rounds need to place 84.
-/

/-- The rounds' factors, and what is kept, from the products before them (place 118; the first round's from `pC`),
what was kept and the bias. -/
def entOut0 : List Lanes.OutV := [⟨102, [[⟨0, 0, 1, false⟩], [⟨0, 1, 1, false⟩], [], []]⟩,
  ⟨110, [[⟨0, 2, 1, false⟩], [⟨0, 2, 1, false⟩], [], []]⟩]

def entOut1 : List Lanes.OutV := [⟨102, [[⟨0, 1, 2, false⟩], [⟨0, 0, 1, false⟩, ⟨1, 3, 1, true⟩, ⟨2, 1, 1, false⟩], [], []]⟩,
  ⟨110, [[⟨0, 1, 2, false⟩], [⟨0, 0, 3, false⟩, ⟨1, 3, 3, false⟩], [], []]⟩,
  ⟨84, [[⟨0, 0, 1, false⟩], [⟨0, 1, 1, false⟩], [], []]⟩]

def entOut2 : List Lanes.OutV := [⟨102, [[⟨1, 0, 3, false⟩], [⟨0, 1, 1, false⟩], [⟨0, 0, 1, false⟩], []]⟩,
  ⟨110, [[⟨0, 0, 1, false⟩], [⟨0, 1, 1, false⟩], [⟨0, 0, 1, false⟩], []]⟩,
  ⟨84, [[], [⟨1, 1, 1, false⟩], [⟨0, 1, 1, false⟩], []]⟩]

def entOut3 : List Lanes.OutV := [⟨102, [[⟨1, 2, 1, false⟩], [⟨0, 0, 1, false⟩, ⟨0, 1, 1, true⟩, ⟨2, 1, 1, false⟩], [], []]⟩,
  ⟨110, [[⟨0, 0, 1, false⟩, ⟨0, 1, 1, true⟩, ⟨2, 0, 1, false⟩], [⟨0, 0, 1, false⟩, ⟨0, 1, 1, true⟩, ⟨2, 1, 1, false⟩], [], []]⟩,
  ⟨84, [[⟨0, 0, 1, false⟩, ⟨0, 1, 1, true⟩, ⟨2, 0, 1, false⟩], [⟨1, 1, 1, false⟩], [], [⟨0, 2, 1, false⟩]]⟩]

def entOut4 : List Lanes.OutV := [⟨102, [[⟨0, 1, 1, false⟩], [⟨1, 1, 2, false⟩], [⟨0, 0, 2, false⟩, ⟨1, 3, 1, true⟩, ⟨2, 2, 1, false⟩], [⟨0, 0, 2, false⟩, ⟨1, 3, 1, true⟩, ⟨2, 3, 1, false⟩]]⟩,
  ⟨110, [[⟨1, 0, 1, false⟩], [⟨0, 0, 2, false⟩, ⟨1, 3, 1, true⟩, ⟨2, 1, 1, false⟩], [⟨0, 0, 2, false⟩, ⟨1, 3, 1, true⟩, ⟨2, 2, 1, false⟩], [⟨1, 3, 1, false⟩]]⟩]

/-- A round's products. -/
def entMul : Prog isa := P384Odd.prodX false 2240 2496 2752

/-- The entry's code: the state is left in `ymm0`–`ymm7`. -/
def entCode : Prog isa :=
  seqP [LanesK.loopLin 0 0 0 [68, 52] entOut0, entMul, LanesK.loopLin 0 0 0 [118, 68, 52] entOut1, entMul,
    LanesK.loopLin 0 0 0 [118, 84, 52] entOut2, entMul, LanesK.loopLin 0 0 0 [118, 84, 52] entOut3, entMul,
    LanesK.loopLin 0 0 0 [118, 84, 52] entOut4, entMul,
    .block (LanesK.genLinK P384Plane.mb [118] [⟨0, P384Plane.idLanes 0⟩])]

/-! ## The comb -/

/-- The plane's states for 0, 1, 64, 128, 192, 256 and 320 doublings, each doubling by `d`; the entry is a function
of its own (`vg_p384_comb6_entry_ifma`), which the combs with other doublings share. -/
def planeG (d : Prog isa) : Prog isa :=
  .seq (.call "vg_p384_comb6_entry_ifma" entCode) <| .seq (.block (P384Plane.saveSt 102)) <| .seq d <|
  .seq (.block (P384Plane.saveSt 110)) <| .seq (P384Plane.dblLoopG d 63) <| .seq (.block (P384Plane.saveSt 118)) <|
  .seq (P384Plane.dblLoopG d 64) <| .seq (.block (P384Plane.saveSt 126)) <| .seq (P384Plane.dblLoopG d 64) <|
  .seq (.block (P384Plane.saveSt 135)) <| .seq (P384Plane.dblLoopG d 64) <| .seq (.block (P384Plane.saveSt 143)) <|
  .seq (P384Plane.dblLoopG d 64) (.block (P384Plane.saveSt 151))

/-- The plane's states, by the 256-bit doubling `P384Plane.dblP`. -/
def plane : Prog isa := planeG P384Plane.dblP

/-- The chain's 64 columns, `rbx` from 64 down: column `rbx - 1`, with the lookup of column `rbx - 2` (mod 64). -/
def chain : Prog isa :=
  .seq (.block [.mov32 .rbx (.imm 64)]) <|
  .loop (.seq (lookup [.lea .rcx { base := .rbx, disp := -2 }, .alu .and .rcx (.imm 63)] 5344)
    (.seq (steps bodySteps) (.block [.alu .sub .rbx (.imm 1)]))) .ne

/-- What follows the plane: the table, the chain and the result. -/
def combTail (K : JacWinCfg) : Prog isa :=
  .seq (.block setC) <| .seq (steps tblSteps) <| .seq (.block setOne) <|
  .seq (lookup [.mov32 .rcx (.imm 63)] 2240) <| .seq (steps initSteps) <| .seq chain <| .seq (steps finSteps) <|
  .seq (steps [.lin [175] [⟨126, P384Plane.idLanes 0⟩]]) <|
  .block (vzOut ++ P384.pack K.M 1 K.R.x ++ P384.pack K.M 0 K.R.y ++ P384.pack K.M 2 K.R.z)

/-- `[k]P` into `R` in projective coordinates (words below `p`), for the window's table of bits (`u`'s bit `t` at
`K.bits + t`) and `P` at `K.P`, with the plane's phase `pl`. The set-up and all that follows the plane are functions
of their own (`vg_p384_comb6_setup_ifma`, `vg_p384_comb6_tail_ifma`), which the combs with other planes share. -/
def combWinG (pl : Prog isa) (K : JacWinCfg) : Prog isa :=
  .seq (.block [.movqR .rsi .xmm10]) <| .seq (digits K.bits) <|
  .seq (.call "vg_p384_comb6_setup_ifma"
    (.block ([.leaSym .r10 P384EcdhWin.constsName] ++ P384Ecdh.cLo ++ P384Ecdh.entryP K.P.x K.P.y ++ LanesK.kInit))) <|
  .seq pl (.call "vg_p384_comb6_tail_ifma" (combTail K))

/-- `combWinG` with the 256-bit doublings. -/
def combWin (K : JacWinCfg) : Prog isa := combWinG plane K

end VG.Impl.Fe48.X86_64.P384C6

namespace VG.Impl.Ecdh.X86_64

open VG.X86_64 VG.Impl.Ecdsa.X86_64

/-- The constant the scalar's prep adds for the comb: its bits are those of `(k + 2^384 - 2^65)/2`, with
`k` the odd scalar. -/
def combE : Nat := 2 ^ 384 - 2 ^ 65

/-- `[d]P` for P-384 by the six-base comb, with the plane's phase `pl`. -/
def mulQP384C6G (pl : Prog isa) (c : Cfg := p384x) : Prog isa :=
  .seq (.block (Cfg.maskK c)) <| .seq (Cfg.jwinPrepO c combE) <|
  .seq (Impl.Fe48.X86_64.P384C6.combWinG pl (Cfg.jwinCfgO c)) (.block (Cfg.fixSign c))

/-- `[d]P` for P-384 by the six-base comb. -/
def mulQP384C6 (c : Cfg := p384x) : Prog isa := mulQP384C6G Impl.Fe48.X86_64.P384C6.plane c

end VG.Impl.Ecdh.X86_64
