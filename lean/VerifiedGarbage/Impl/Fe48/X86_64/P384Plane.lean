module

public import VerifiedGarbage.Impl.Fe48.X86_64.P384LanesK
public import VerifiedGarbage.Impl.Fe48.X86_64.P384Lanes

/-!
# P-384 on x86-64 with AVX512_IFMA: doublings in the slope plane

A point `R` is kept as four field elements `(s, η, t, H)`, one in each lane of a vector, from which
`2R`'s are two rounds of four products (crypto-notes' slope-plane doubling):

* `w = H - s`, `e = w - t`, then `e²`, `s e`, `w²` and `t²` (`G = s e`, `u = w²`);
* `F = G - u`, then `s' = e² G`, `η' = η F`, `t' = F²` and `H' = t² F`.

The products are `mulNI`'s, whose factors' limbs must not be negative: each difference has a bias added, an
element `B` that is zero modulo `p` and whose limbs are each about `2^51` (`biasW`), kept in all four lanes of a
slot of the working space. `lin1` builds the first round's factors from the point in `ymm0`–`ymm7` (and stores
it, for `η`), `lin2` the second round's from the first round's results, both read masks of lanes from the table
of constants (`Lanes.maskWords`).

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

/-- All the constants at `r10`: the products' (`kwordsN`), then the masks of lanes. -/
def kwordsP : List Nat := kwordsN ++ Lanes.maskWords

/-- The byte offset of the masks at `r10`. -/
def mb : Nat := 8 * kwordsN.length

/-- The masks of lanes `m` into `ymm28`–`ymm31`: lanes 0 and 2, lane 0, lane 2, lane 1. -/
def ldMasks : List Instr := [5, 1, 4, 2].zipIdx.map fun (m, i) => .evLoad (vreg (28 + i)) (at_ .r10 (mb + 32 * m))

/-- The slot of a place from 32 on. -/
def slotOff (p : Nat) : Nat := 32 * (p - 32)

/-- The first round's factors, limb `j`: from the point `[s, η, t, H]` in `ymm j` (stored at place `pS`) and the bias at
place `pB`, `[e, s, w, t] + B` into `ymm j` and `[e, e, w, t] + B` into `ymm (8 + j)`. -/
def lin1Limb (pS pB j : Nat) : List Instr :=
  [.evStore (at_ .rdi (slotOff pS + 32 * j)) (vreg j),
   .eop (.vpermq (vreg 16) (vreg j) 179),
   .kAddSubBcst true (vreg 16) .k6 (vreg 16) (at_ .rdi (slotOff pS + 32 * j)),
   .kAddSubBcst true (vreg 16) .k2 (vreg 16) (at_ .rdi (slotOff pS + 32 * j + 16)),
   .evLoad (vreg 19) (at_ .rdi (slotOff pB + 32 * j)),
   .eop (.bin .vpaddq (vreg j) (vreg 16) (vreg 19)),
   .eop (.vpermq (vreg (8 + j)) (vreg j) 224)]

def lin1 (pS pB : Nat) : List Instr := LanesK.setK .k6 5 ++ (List.range 8).flatMap (lin1Limb pS pB)

/-- The second round's factors, limb `j`: from the first round's results `[e², G, u, t²]` in `ymm j`, `η` (lane 1 at
place `pS`) and the bias, `[e², η, F + B, t²]` into `ymm j` and `[G, F + B, F + B, F + B]` into `ymm (8 + j)`. -/
def lin2Limb (pS pB j : Nat) : List Instr :=
  [.eop (.vpermq (vreg 16) (vreg j) 85),
   .eop (.vpermq (vreg 17) (vreg j) 170),
   .eop (.bin .vpsubq (vreg 17) (vreg 16) (vreg 17)),
   .evLoad (vreg 18) (at_ .rdi (slotOff pB + 32 * j)),
   .eop (.bin .vpaddq (vreg (8 + j)) (vreg 17) (vreg 18)),
   .eop (.vpternlogq (vreg j) (vreg (8 + j)) (vreg 30) 0xD8),
   .evLoad (vreg 19) (at_ .rdi (slotOff pS + 32 * j)),
   .eop (.vpternlogq (vreg j) (vreg 19) (vreg 31) 0xD8),
   .eop (.vpternlogq (vreg (8 + j)) (vreg 16) (vreg 29) 0xD8)]

def lin2 (pS pB : Nat) : List Instr := ldMasks ++ (List.range 8).flatMap (lin2Limb pS pB)

/-- Where the bias, the point's copy and the entry's constants are (places, from 32 on: `slotOff`): the working
space's bytes 640, 896 and 1152. -/
def pB : Nat := 52
def pS : Nat := 60
def pC : Nat := 68

/-- `mulNI` as a call. -/
def mulP : Prog isa := .call "vg_p384_mulni_ifma" (.block mulNI)

/-- A doubling in the slope plane, of the point in `ymm0`–`ymm7`. -/
def dblCode : Prog isa := .seq (.block (lin1 pS pB)) (.seq mulP (.seq (.block (lin2 pS pB)) mulP))

/-- The doubling as a call. -/
def dblP : Prog isa := .call "vg_p384_plane_dbl_ifma" dblCode

/-- `n` doublings by `d`, counted down in `rbx`. -/
def dblLoopG (d : Prog isa) (n : Nat) : Prog isa :=
  .seq (.block [.mov32 .rbx (.imm (BitVec.ofNat 32 n))])
    (.loop (.seq d (.block [.alu .sub .rbx (.imm 1), .alu .test .rbx (.reg .rbx)])) .ne)

/-- `n` doublings, counted down in `rbx`. -/
def dblLoop (n : Nat) : Prog isa := dblLoopG dblP n

/-! ## Saving a state -/

/-- The four lanes of input `v`, unchanged. -/
def idLanes (v : Nat) : List (List Lanes.LT) := (List.range 4).map fun k => [⟨v, k, 1, false⟩]

/-- The state into the slot at `p`. -/
def saveSt (p : Nat) : List Instr := LanesK.genLinK mb [0] [⟨p, idLanes 0⟩]

end VG.Impl.Fe48.X86_64.P384Plane
