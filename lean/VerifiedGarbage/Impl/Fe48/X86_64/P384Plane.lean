module

public import VerifiedGarbage.Impl.Fe48.X86_64.P384NCode

/-!
# P-384 on x86-64 with AVX512_IFMA: doublings in the slope plane

A point `R` is kept as four field elements `(s, η, t, H)`, one in each lane of a vector, from which
`2R`'s are two rounds of four products (crypto-notes' slope-plane doubling):

* `w = H - s`, `e = w - t`, then `e²`, `s e`, `w²` and `t²` (`G = s e`, `u = w²`);
* `F = G - u`, then `s' = e² G`, `η' = η F`, `t' = F²` and `H' = t² F`.

The products are `mulNI`'s, whose factors' limbs must not be negative: each difference has a bias added, an
element `B` that is zero modulo `p` and whose limbs are each about `2^51` (`biasW`), kept in a slot of the
working space in lanes 0 and 2 (zeros in lanes 1 and 3). `lin1` builds the first round's factors from the
point in `ymm0`–`ymm7` (and stores it, for `η`), `lin2` the second round's from the first round's results;
both read the lanes' masks from the table of constants.

Nothing here is trusted or proved.
-/

@[expose] public section

namespace VG.Impl.Fe48.X86_64.P384Plane

open VG VG.X86_64
open VG.Impl.Rsa.X86_64.CrtIfma (at_ vreg)
open VG.Impl.Fe48.X86_64.P384N

/-- The bias's limbs: `2^51` each, less what makes their number zero modulo `p`. -/
def biasW : List Nat := [2 ^ 51 + 2 ^ 35 - 8, 2 ^ 51 - 8, 2 ^ 51 - 2 ^ 35 - 16, 2 ^ 51 - 8, 2 ^ 51 - 8, 2 ^ 51 - 8, 2 ^ 51 - 8,
  2 ^ 51 - 8]

/-- The masks of lanes: 0 and 2, 0, 2, and 1 (each lane all ones or zeros). -/
def masks : List Nat := [2 ^ 64 - 1, 0, 2 ^ 64 - 1, 0, 2 ^ 64 - 1, 0, 0, 0, 0, 0, 2 ^ 64 - 1, 0, 0, 2 ^ 64 - 1, 0, 0]

/-- All the constants at `r10`: the products' (`kwordsN`), then the masks. -/
def kwordsP : List Nat := kwordsN ++ masks

/-- The byte offset of mask `i` at `r10`. -/
def mOff (i : Nat) : Nat := 8 * kwordsN.length + 32 * i

/-- The masks into `ymm28`–`ymm31`. -/
def ldMasks : List Instr := (List.range 4).map fun i => .evLoad (vreg (28 + i)) (at_ .r10 (mOff i))

/-- The slot of a place from 32 on. -/
def slotOff (p : Nat) : Nat := 32 * (p - 32)

/-- The first round's factors, limb `j`: from the point in `ymm j` (stored at place `pS`), and the bias at place `pB`,
`[e + B, s, w + B, t]` into `ymm j` and `[e + B, e + B, w + B, t]` into `ymm (8 + j)`. -/
def lin1Limb (pS pB j : Nat) : List Instr :=
  [.evStore (at_ .rdi (slotOff pS + 32 * j)) (vreg j),
   .eop (.vpermq (vreg 16) (vreg j) 179),
   .eop (.vpermq (vreg 17) (vreg j) 0),
   .eop (.bin .vpandq (vreg 17) (vreg 17) (vreg 28)),
   .eop (.bin .vpsubq (vreg 16) (vreg 16) (vreg 17)),
   .eop (.vpermq (vreg 18) (vreg j) 2),
   .eop (.bin .vpandq (vreg 18) (vreg 18) (vreg 29)),
   .eop (.bin .vpsubq (vreg 16) (vreg 16) (vreg 18)),
   .evLoad (vreg 19) (at_ .rdi (slotOff pB + 32 * j)),
   .eop (.bin .vpaddq (vreg j) (vreg 16) (vreg 19)),
   .eop (.vpermq (vreg (8 + j)) (vreg j) 224)]

def lin1 (pS pB : Nat) : List Instr := ldMasks ++ (List.range 8).flatMap (lin1Limb pS pB)

/-- The second round's factors, limb `j`: from the first round's results `[e², G, u, t²]` in `ymm j`, `η` (lane 1 at
place `pS`) and the bias, `[e², η, F + B, t²]` into `ymm j` and `[G, F + B, F + B, F + B]` into `ymm (8 + j)`. -/
def lin2Limb (pS pB j : Nat) : List Instr :=
  [.eop (.vpermq (vreg 16) (vreg j) 85),
   .eop (.vpermq (vreg 17) (vreg j) 170),
   .eop (.bin .vpsubq (vreg 17) (vreg 16) (vreg 17)),
   .evLoad (vreg 18) (at_ .rdi (slotOff pB + 32 * j)),
   .eop (.vpermq (vreg 18) (vreg 18) 0),
   .eop (.bin .vpaddq (vreg (8 + j)) (vreg 17) (vreg 18)),
   .eop (.vpternlogq (vreg j) (vreg (8 + j)) (vreg 30) 0xD8),
   .evLoad (vreg 19) (at_ .rdi (slotOff pS + 32 * j)),
   .eop (.vpternlogq (vreg j) (vreg 19) (vreg 31) 0xD8),
   .eop (.vpternlogq (vreg (8 + j)) (vreg 16) (vreg 29) 0xD8)]

def lin2 (pS pB : Nat) : List Instr := ldMasks ++ (List.range 8).flatMap (lin2Limb pS pB)

end VG.Impl.Fe48.X86_64.P384Plane
