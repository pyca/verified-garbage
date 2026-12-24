module

public import VerifiedGarbage.Impl.Fe48.X86_64.P384LanesK
public import VerifiedGarbage.Impl.Fe48.X86_64.P384Chain

/-!
# P-384 on x86-64 with AVX512_IFMA: the chain's end

`16 R + B` from the chain's point `R` in tangent coordinates (`X`, `N = 2Y`, `Z = H C`, `L`, at `RS`) and the last
column `B` (`x`, `n = 2y`, `z` in lane 3 of the column group's results), in projective coordinates and Montgomery's
scale: four doublings as in a window (`P384Chain.lean`), then both points in projective coordinates
(`(2 X Z, N, 2 Z³)`, `(2 x z, n, 2 z³)`) and Renes, Costello and Batina's complete addition (`b3 = 3 b` and `3` from a
slot of constants), whose sum is multiplied by `R mod p`, so that its limbs are the Montgomery words' (lanes 0 to 2 of
the slot at 3008). The blocks between the products are written by `Lanes.genLin` from the specifications below, which a generator
wrote; what they compute is checked (`Proof/Fe48/X86_64/P384ChainExit.lean`).

Nothing here is trusted or proved.
-/

@[expose] public section

namespace VG.Impl.Fe48.X86_64.P384ChainExit

open VG VG.X86_64
open VG.Impl.Fe48.X86_64.P384N VG.Impl.Fe48.X86_64.P384Plane VG.Impl.Fe48.X86_64.P384Odd

def xIn0 : List Nat := [150, 68, 84, 92, 60, 52, 160, 142]
def xOut0 : List Lanes.OutV := [⟨0, [[⟨0, 1, 1, false⟩], [⟨0, 3, 1, false⟩], [⟨0, 3, 1, false⟩], [⟨0, 2, 1, false⟩]]⟩,
  ⟨8, [[⟨0, 1, 1, false⟩], [⟨0, 3, 1, false⟩], [⟨0, 0, 1, false⟩], [⟨4, 1, 1, false⟩]]⟩,
  ⟨150, [[⟨0, 0, 1, false⟩], [⟨0, 1, 1, false⟩], [⟨0, 2, 1, false⟩], [⟨0, 3, 1, false⟩]]⟩,
  ⟨68, [[⟨1, 0, 1, false⟩], [⟨1, 1, 1, false⟩], [⟨1, 2, 1, false⟩], [⟨1, 3, 1, false⟩]]⟩,
  ⟨84, [[⟨2, 0, 1, false⟩], [⟨2, 1, 1, false⟩], [⟨2, 2, 1, false⟩], [⟨2, 3, 1, false⟩]]⟩,
  ⟨92, [[⟨3, 0, 1, false⟩], [⟨3, 1, 1, false⟩], [⟨3, 2, 1, false⟩], [⟨3, 3, 1, false⟩]]⟩,
  ⟨60, [[⟨4, 0, 1, false⟩], [⟨4, 1, 1, false⟩], [⟨4, 2, 1, false⟩], [⟨4, 3, 1, false⟩]]⟩,
  ⟨52, [[⟨5, 0, 1, false⟩], [⟨5, 1, 1, false⟩], [⟨5, 2, 1, false⟩], [⟨5, 3, 1, false⟩]]⟩,
  ⟨160, [[⟨6, 0, 1, false⟩], [⟨6, 1, 1, false⟩], [⟨6, 2, 1, false⟩], [⟨6, 3, 1, false⟩]]⟩,
  ⟨142, [[⟨7, 0, 1, false⟩], [⟨7, 1, 1, false⟩], [⟨7, 2, 1, false⟩], [⟨7, 3, 1, false⟩]]⟩]

def xIn1 : List Nat := [0, 150, 68, 84, 92, 60, 52, 160, 142]
def xOut1 : List Lanes.OutV := [⟨0, [[⟨0, 0, 1, false⟩], [⟨1, 3, 1, false⟩], [⟨0, 0, 1, false⟩], [⟨4, 3, 1, false⟩]]⟩,
  ⟨8, [[⟨1, 0, 1, false⟩], [⟨0, 1, 1, false⟩], [⟨0, 0, 1, false⟩, ⟨0, 2, 6, true⟩, ⟨6, 2, 1, false⟩], [⟨4, 3, 1, false⟩]]⟩,
  ⟨102, [[⟨0, 0, 1, false⟩], [⟨0, 1, 1, false⟩], [⟨0, 2, 1, false⟩], [⟨0, 3, 1, false⟩]]⟩,
  ⟨150, [[⟨1, 0, 1, false⟩], [⟨1, 1, 1, false⟩], [⟨1, 2, 1, false⟩], [⟨1, 3, 1, false⟩]]⟩,
  ⟨68, [[⟨2, 0, 1, false⟩], [⟨2, 1, 1, false⟩], [⟨2, 2, 1, false⟩], [⟨2, 3, 1, false⟩]]⟩,
  ⟨84, [[⟨3, 0, 1, false⟩], [⟨3, 1, 1, false⟩], [⟨3, 2, 1, false⟩], [⟨3, 3, 1, false⟩]]⟩,
  ⟨92, [[⟨4, 0, 1, false⟩], [⟨4, 1, 1, false⟩], [⟨4, 2, 1, false⟩], [⟨4, 3, 1, false⟩]]⟩,
  ⟨60, [[⟨5, 0, 1, false⟩], [⟨5, 1, 1, false⟩], [⟨5, 2, 1, false⟩], [⟨5, 3, 1, false⟩]]⟩,
  ⟨52, [[⟨6, 0, 1, false⟩], [⟨6, 1, 1, false⟩], [⟨6, 2, 1, false⟩], [⟨6, 3, 1, false⟩]]⟩,
  ⟨160, [[⟨7, 0, 1, false⟩], [⟨7, 1, 1, false⟩], [⟨7, 2, 1, false⟩], [⟨7, 3, 1, false⟩]]⟩,
  ⟨142, [[⟨8, 0, 1, false⟩], [⟨8, 1, 1, false⟩], [⟨8, 2, 1, false⟩], [⟨8, 3, 1, false⟩]]⟩]

def xIn2 : List Nat := [0, 102, 150, 68, 84, 92, 60, 52, 160, 142]
def xOut2 : List Lanes.OutV := [⟨0, [[⟨1, 1, 1, false⟩, ⟨0, 0, 3, true⟩, ⟨9, 0, 3, false⟩], [⟨2, 3, 1, false⟩], [⟨0, 2, 1, false⟩, ⟨0, 1, 2, false⟩], [⟨1, 3, 1, false⟩]]⟩,
  ⟨8, [[⟨1, 1, 1, false⟩, ⟨0, 0, 3, true⟩, ⟨9, 0, 3, false⟩], [⟨0, 2, 1, false⟩, ⟨0, 1, 2, false⟩], [⟨0, 2, 1, false⟩, ⟨0, 1, 2, false⟩], [⟨2, 1, 1, false⟩]]⟩,
  ⟨110, [[⟨0, 0, 1, false⟩], [⟨0, 1, 1, false⟩], [⟨0, 2, 1, false⟩], [⟨0, 3, 1, false⟩]]⟩,
  ⟨102, [[⟨1, 0, 1, false⟩], [⟨1, 1, 1, false⟩], [⟨1, 2, 1, false⟩], [⟨1, 3, 1, false⟩]]⟩,
  ⟨68, [[⟨3, 0, 1, false⟩], [⟨3, 1, 1, false⟩], [⟨3, 2, 1, false⟩], [⟨3, 3, 1, false⟩]]⟩,
  ⟨84, [[⟨4, 0, 1, false⟩], [⟨4, 1, 1, false⟩], [⟨4, 2, 1, false⟩], [⟨4, 3, 1, false⟩]]⟩,
  ⟨92, [[⟨5, 0, 1, false⟩], [⟨5, 1, 1, false⟩], [⟨5, 2, 1, false⟩], [⟨5, 3, 1, false⟩]]⟩,
  ⟨60, [[⟨6, 0, 1, false⟩], [⟨6, 1, 1, false⟩], [⟨6, 2, 1, false⟩], [⟨6, 3, 1, false⟩]]⟩,
  ⟨52, [[⟨7, 0, 1, false⟩], [⟨7, 1, 1, false⟩], [⟨7, 2, 1, false⟩], [⟨7, 3, 1, false⟩]]⟩,
  ⟨160, [[⟨8, 0, 1, false⟩], [⟨8, 1, 1, false⟩], [⟨8, 2, 1, false⟩], [⟨8, 3, 1, false⟩]]⟩,
  ⟨142, [[⟨9, 0, 1, false⟩], [⟨9, 1, 1, false⟩], [⟨9, 2, 1, false⟩], [⟨9, 3, 1, false⟩]]⟩]

def xIn3 : List Nat := [0, 110, 102, 68, 84, 92, 60, 52, 160, 142]
def xOut3 : List Lanes.OutV := [⟨0, [[⟨0, 2, 1, false⟩], [⟨0, 0, 1, false⟩, ⟨0, 1, 1, false⟩], [⟨0, 2, 1, false⟩], [⟨0, 3, 1, false⟩]]⟩,
  ⟨8, [[⟨2, 1, 1, false⟩, ⟨1, 0, 2, true⟩, ⟨9, 0, 2, false⟩], [⟨0, 0, 1, false⟩, ⟨0, 1, 1, false⟩], [⟨0, 2, 1, false⟩], [⟨1, 2, 1, false⟩, ⟨1, 1, 2, false⟩]]⟩,
  ⟨118, [[⟨0, 0, 1, false⟩], [⟨0, 1, 1, false⟩], [⟨0, 2, 1, false⟩], [⟨0, 3, 1, false⟩]]⟩,
  ⟨110, [[⟨1, 0, 1, false⟩], [⟨1, 1, 1, false⟩], [⟨1, 2, 1, false⟩], [⟨1, 3, 1, false⟩]]⟩,
  ⟨68, [[⟨3, 0, 1, false⟩], [⟨3, 1, 1, false⟩], [⟨3, 2, 1, false⟩], [⟨3, 3, 1, false⟩]]⟩,
  ⟨84, [[⟨4, 0, 1, false⟩], [⟨4, 1, 1, false⟩], [⟨4, 2, 1, false⟩], [⟨4, 3, 1, false⟩]]⟩,
  ⟨92, [[⟨5, 0, 1, false⟩], [⟨5, 1, 1, false⟩], [⟨5, 2, 1, false⟩], [⟨5, 3, 1, false⟩]]⟩,
  ⟨60, [[⟨6, 0, 1, false⟩], [⟨6, 1, 1, false⟩], [⟨6, 2, 1, false⟩], [⟨6, 3, 1, false⟩]]⟩,
  ⟨52, [[⟨7, 0, 1, false⟩], [⟨7, 1, 1, false⟩], [⟨7, 2, 1, false⟩], [⟨7, 3, 1, false⟩]]⟩,
  ⟨160, [[⟨8, 0, 1, false⟩], [⟨8, 1, 1, false⟩], [⟨8, 2, 1, false⟩], [⟨8, 3, 1, false⟩]]⟩,
  ⟨142, [[⟨9, 0, 1, false⟩], [⟨9, 1, 1, false⟩], [⟨9, 2, 1, false⟩], [⟨9, 3, 1, false⟩]]⟩]

def xIn4 : List Nat := [0, 118, 110, 68, 84, 92, 60, 52, 160, 142]
def xOut4 : List Lanes.OutV := [⟨0, [[⟨1, 0, 1, false⟩, ⟨1, 1, 1, false⟩], [⟨0, 1, 1, false⟩, ⟨0, 0, 3, true⟩, ⟨9, 1, 3, false⟩], [⟨1, 0, 1, false⟩, ⟨1, 1, 1, false⟩], [⟨5, 3, 1, false⟩]]⟩,
  ⟨8, [[⟨0, 1, 1, false⟩, ⟨0, 0, 3, true⟩, ⟨9, 0, 3, false⟩], [⟨0, 1, 1, false⟩, ⟨0, 0, 1, true⟩, ⟨9, 1, 1, false⟩], [⟨0, 2, 1, false⟩], [⟨2, 3, 1, false⟩]]⟩,
  ⟨102, [[⟨0, 0, 1, false⟩], [⟨0, 1, 1, false⟩], [⟨0, 2, 1, false⟩], [⟨0, 3, 1, false⟩]]⟩,
  ⟨68, [[⟨3, 0, 1, false⟩], [⟨3, 1, 1, false⟩], [⟨3, 2, 1, false⟩], [⟨3, 3, 1, false⟩]]⟩,
  ⟨84, [[⟨4, 0, 1, false⟩], [⟨4, 1, 1, false⟩], [⟨4, 2, 1, false⟩], [⟨4, 3, 1, false⟩]]⟩,
  ⟨92, [[⟨5, 0, 1, false⟩], [⟨5, 1, 1, false⟩], [⟨5, 2, 1, false⟩], [⟨5, 3, 1, false⟩]]⟩,
  ⟨60, [[⟨6, 0, 1, false⟩], [⟨6, 1, 1, false⟩], [⟨6, 2, 1, false⟩], [⟨6, 3, 1, false⟩]]⟩,
  ⟨52, [[⟨7, 0, 1, false⟩], [⟨7, 1, 1, false⟩], [⟨7, 2, 1, false⟩], [⟨7, 3, 1, false⟩]]⟩,
  ⟨160, [[⟨8, 0, 1, false⟩], [⟨8, 1, 1, false⟩], [⟨8, 2, 1, false⟩], [⟨8, 3, 1, false⟩]]⟩,
  ⟨142, [[⟨9, 0, 1, false⟩], [⟨9, 1, 1, false⟩], [⟨9, 2, 1, false⟩], [⟨9, 3, 1, false⟩]]⟩]

def xIn5 : List Nat := [0, 102, 68, 84, 92, 60, 52, 160, 142]
def xOut5 : List Lanes.OutV := [⟨0, [[⟨1, 2, 1, false⟩, ⟨0, 0, 2, false⟩], [⟨0, 2, 1, false⟩, ⟨0, 1, 3, false⟩], [⟨0, 2, 1, false⟩, ⟨0, 1, 3, false⟩], [⟨1, 3, 1, false⟩]]⟩,
  ⟨8, [[⟨1, 2, 1, false⟩, ⟨0, 0, 2, false⟩], [⟨0, 2, 1, false⟩, ⟨0, 1, 3, false⟩], [⟨1, 1, 1, false⟩, ⟨1, 0, 2, true⟩, ⟨8, 2, 2, false⟩], [⟨1, 2, 1, false⟩, ⟨0, 0, 2, false⟩]]⟩,
  ⟨110, [[⟨0, 0, 1, false⟩], [⟨0, 1, 1, false⟩], [⟨0, 2, 1, false⟩], [⟨0, 3, 1, false⟩]]⟩,
  ⟨102, [[⟨1, 0, 1, false⟩], [⟨1, 1, 1, false⟩], [⟨1, 2, 1, false⟩], [⟨1, 3, 1, false⟩]]⟩,
  ⟨68, [[⟨2, 0, 1, false⟩], [⟨2, 1, 1, false⟩], [⟨2, 2, 1, false⟩], [⟨2, 3, 1, false⟩]]⟩,
  ⟨84, [[⟨3, 0, 1, false⟩], [⟨3, 1, 1, false⟩], [⟨3, 2, 1, false⟩], [⟨3, 3, 1, false⟩]]⟩,
  ⟨92, [[⟨4, 0, 1, false⟩], [⟨4, 1, 1, false⟩], [⟨4, 2, 1, false⟩], [⟨4, 3, 1, false⟩]]⟩,
  ⟨60, [[⟨5, 0, 1, false⟩], [⟨5, 1, 1, false⟩], [⟨5, 2, 1, false⟩], [⟨5, 3, 1, false⟩]]⟩,
  ⟨52, [[⟨6, 0, 1, false⟩], [⟨6, 1, 1, false⟩], [⟨6, 2, 1, false⟩], [⟨6, 3, 1, false⟩]]⟩,
  ⟨160, [[⟨7, 0, 1, false⟩], [⟨7, 1, 1, false⟩], [⟨7, 2, 1, false⟩], [⟨7, 3, 1, false⟩]]⟩,
  ⟨142, [[⟨8, 0, 1, false⟩], [⟨8, 1, 1, false⟩], [⟨8, 2, 1, false⟩], [⟨8, 3, 1, false⟩]]⟩]

def xIn6 : List Nat := [0, 110, 102, 68, 84, 92, 60, 52, 160, 142]
def xOut6 : List Lanes.OutV := [⟨0, [[⟨0, 0, 1, false⟩], [⟨1, 2, 1, false⟩, ⟨1, 1, 3, false⟩], [⟨0, 0, 1, false⟩], []]⟩,
  ⟨8, [[⟨2, 1, 1, false⟩, ⟨2, 0, 2, true⟩, ⟨9, 0, 2, false⟩], [⟨0, 1, 1, false⟩], [⟨0, 0, 1, false⟩, ⟨0, 2, 6, true⟩, ⟨7, 2, 1, false⟩], []]⟩,
  ⟨118, [[⟨0, 0, 1, false⟩], [⟨0, 1, 1, false⟩], [⟨0, 2, 1, false⟩], [⟨0, 3, 1, false⟩]]⟩,
  ⟨110, [[⟨1, 0, 1, false⟩], [⟨1, 1, 1, false⟩], [⟨1, 2, 1, false⟩], [⟨1, 3, 1, false⟩]]⟩,
  ⟨68, [[⟨3, 0, 1, false⟩], [⟨3, 1, 1, false⟩], [⟨3, 2, 1, false⟩], [⟨3, 3, 1, false⟩]]⟩,
  ⟨84, [[⟨4, 0, 1, false⟩], [⟨4, 1, 1, false⟩], [⟨4, 2, 1, false⟩], [⟨4, 3, 1, false⟩]]⟩,
  ⟨92, [[⟨5, 0, 1, false⟩], [⟨5, 1, 1, false⟩], [⟨5, 2, 1, false⟩], [⟨5, 3, 1, false⟩]]⟩,
  ⟨60, [[⟨6, 0, 1, false⟩], [⟨6, 1, 1, false⟩], [⟨6, 2, 1, false⟩], [⟨6, 3, 1, false⟩]]⟩,
  ⟨52, [[⟨7, 0, 1, false⟩], [⟨7, 1, 1, false⟩], [⟨7, 2, 1, false⟩], [⟨7, 3, 1, false⟩]]⟩,
  ⟨160, [[⟨8, 0, 1, false⟩], [⟨8, 1, 1, false⟩], [⟨8, 2, 1, false⟩], [⟨8, 3, 1, false⟩]]⟩,
  ⟨142, [[⟨9, 0, 1, false⟩], [⟨9, 1, 1, false⟩], [⟨9, 2, 1, false⟩], [⟨9, 3, 1, false⟩]]⟩]

def xIn7 : List Nat := [0, 118, 110, 68, 84, 92, 60, 52, 160, 142]
def xOut7 : List Lanes.OutV := [⟨0, [[⟨1, 1, 1, false⟩, ⟨0, 0, 3, true⟩, ⟨9, 0, 3, false⟩], [⟨2, 2, 1, false⟩, ⟨2, 1, 3, false⟩], [⟨0, 2, 1, false⟩, ⟨0, 1, 2, false⟩], [⟨1, 3, 1, false⟩]]⟩,
  ⟨8, [[⟨1, 1, 1, false⟩, ⟨0, 0, 3, true⟩, ⟨9, 0, 3, false⟩], [⟨0, 2, 1, false⟩, ⟨0, 1, 2, false⟩], [⟨0, 2, 1, false⟩, ⟨0, 1, 2, false⟩], [⟨0, 2, 1, false⟩, ⟨0, 1, 2, false⟩]]⟩,
  ⟨102, [[⟨0, 0, 1, false⟩], [⟨0, 1, 1, false⟩], [⟨0, 2, 1, false⟩], [⟨0, 3, 1, false⟩]]⟩,
  ⟨118, [[⟨1, 0, 1, false⟩], [⟨1, 1, 1, false⟩], [⟨1, 2, 1, false⟩], [⟨1, 3, 1, false⟩]]⟩,
  ⟨110, [[⟨2, 0, 1, false⟩], [⟨2, 1, 1, false⟩], [⟨2, 2, 1, false⟩], [⟨2, 3, 1, false⟩]]⟩,
  ⟨68, [[⟨3, 0, 1, false⟩], [⟨3, 1, 1, false⟩], [⟨3, 2, 1, false⟩], [⟨3, 3, 1, false⟩]]⟩,
  ⟨84, [[⟨4, 0, 1, false⟩], [⟨4, 1, 1, false⟩], [⟨4, 2, 1, false⟩], [⟨4, 3, 1, false⟩]]⟩,
  ⟨92, [[⟨5, 0, 1, false⟩], [⟨5, 1, 1, false⟩], [⟨5, 2, 1, false⟩], [⟨5, 3, 1, false⟩]]⟩,
  ⟨60, [[⟨6, 0, 1, false⟩], [⟨6, 1, 1, false⟩], [⟨6, 2, 1, false⟩], [⟨6, 3, 1, false⟩]]⟩,
  ⟨52, [[⟨7, 0, 1, false⟩], [⟨7, 1, 1, false⟩], [⟨7, 2, 1, false⟩], [⟨7, 3, 1, false⟩]]⟩,
  ⟨160, [[⟨8, 0, 1, false⟩], [⟨8, 1, 1, false⟩], [⟨8, 2, 1, false⟩], [⟨8, 3, 1, false⟩]]⟩,
  ⟨142, [[⟨9, 0, 1, false⟩], [⟨9, 1, 1, false⟩], [⟨9, 2, 1, false⟩], [⟨9, 3, 1, false⟩]]⟩]

def xIn8 : List Nat := [0, 102, 118, 110, 68, 84, 92, 60, 52, 160, 142]
def xOut8 : List Lanes.OutV := [⟨0, [[⟨0, 2, 1, false⟩], [⟨0, 0, 1, false⟩, ⟨0, 1, 1, false⟩], [⟨0, 2, 1, false⟩], [⟨0, 3, 1, false⟩]]⟩,
  ⟨8, [[⟨2, 1, 1, false⟩, ⟨1, 0, 2, true⟩, ⟨10, 0, 2, false⟩], [⟨0, 0, 1, false⟩, ⟨0, 1, 1, false⟩], [⟨0, 2, 1, false⟩], [⟨0, 3, 1, false⟩]]⟩,
  ⟨126, [[⟨0, 0, 1, false⟩], [⟨0, 1, 1, false⟩], [⟨0, 2, 1, false⟩], [⟨0, 3, 1, false⟩]]⟩,
  ⟨110, [[⟨3, 0, 1, false⟩], [⟨3, 1, 1, false⟩], [⟨3, 2, 1, false⟩], [⟨3, 3, 1, false⟩]]⟩,
  ⟨68, [[⟨4, 0, 1, false⟩], [⟨4, 1, 1, false⟩], [⟨4, 2, 1, false⟩], [⟨4, 3, 1, false⟩]]⟩,
  ⟨84, [[⟨5, 0, 1, false⟩], [⟨5, 1, 1, false⟩], [⟨5, 2, 1, false⟩], [⟨5, 3, 1, false⟩]]⟩,
  ⟨92, [[⟨6, 0, 1, false⟩], [⟨6, 1, 1, false⟩], [⟨6, 2, 1, false⟩], [⟨6, 3, 1, false⟩]]⟩,
  ⟨60, [[⟨7, 0, 1, false⟩], [⟨7, 1, 1, false⟩], [⟨7, 2, 1, false⟩], [⟨7, 3, 1, false⟩]]⟩,
  ⟨52, [[⟨8, 0, 1, false⟩], [⟨8, 1, 1, false⟩], [⟨8, 2, 1, false⟩], [⟨8, 3, 1, false⟩]]⟩,
  ⟨160, [[⟨9, 0, 1, false⟩], [⟨9, 1, 1, false⟩], [⟨9, 2, 1, false⟩], [⟨9, 3, 1, false⟩]]⟩,
  ⟨142, [[⟨10, 0, 1, false⟩], [⟨10, 1, 1, false⟩], [⟨10, 2, 1, false⟩], [⟨10, 3, 1, false⟩]]⟩]

def xIn9 : List Nat := [0, 126, 110, 68, 84, 92, 60, 52, 160, 142]
def xOut9 : List Lanes.OutV := [⟨0, [[⟨1, 0, 1, false⟩, ⟨1, 1, 1, false⟩], [⟨0, 1, 1, false⟩, ⟨0, 0, 2, true⟩, ⟨9, 1, 2, false⟩], [⟨0, 3, 1, false⟩], [⟨3, 3, 1, false⟩]]⟩,
  ⟨8, [[⟨0, 1, 1, false⟩, ⟨0, 0, 3, true⟩, ⟨9, 0, 3, false⟩], [⟨1, 3, 1, false⟩], [⟨1, 3, 1, false⟩], [⟨5, 3, 1, false⟩]]⟩,
  ⟨102, [[⟨0, 0, 1, false⟩], [⟨0, 1, 1, false⟩], [⟨0, 2, 1, false⟩], [⟨0, 3, 1, false⟩]]⟩,
  ⟨110, [[⟨2, 0, 1, false⟩], [⟨2, 1, 1, false⟩], [⟨2, 2, 1, false⟩], [⟨2, 3, 1, false⟩]]⟩,
  ⟨68, [[⟨3, 0, 1, false⟩], [⟨3, 1, 1, false⟩], [⟨3, 2, 1, false⟩], [⟨3, 3, 1, false⟩]]⟩,
  ⟨84, [[⟨4, 0, 1, false⟩], [⟨4, 1, 1, false⟩], [⟨4, 2, 1, false⟩], [⟨4, 3, 1, false⟩]]⟩,
  ⟨92, [[⟨5, 0, 1, false⟩], [⟨5, 1, 1, false⟩], [⟨5, 2, 1, false⟩], [⟨5, 3, 1, false⟩]]⟩,
  ⟨60, [[⟨6, 0, 1, false⟩], [⟨6, 1, 1, false⟩], [⟨6, 2, 1, false⟩], [⟨6, 3, 1, false⟩]]⟩,
  ⟨52, [[⟨7, 0, 1, false⟩], [⟨7, 1, 1, false⟩], [⟨7, 2, 1, false⟩], [⟨7, 3, 1, false⟩]]⟩,
  ⟨160, [[⟨8, 0, 1, false⟩], [⟨8, 1, 1, false⟩], [⟨8, 2, 1, false⟩], [⟨8, 3, 1, false⟩]]⟩,
  ⟨142, [[⟨9, 0, 1, false⟩], [⟨9, 1, 1, false⟩], [⟨9, 2, 1, false⟩], [⟨9, 3, 1, false⟩]]⟩]

def xIn10 : List Nat := [0, 102, 110, 68, 84, 92, 60, 52, 160, 142]
def xOut10 : List Lanes.OutV := [⟨0, [[⟨0, 1, 2, false⟩], [⟨1, 2, 1, false⟩, ⟨0, 0, 2, false⟩], [⟨0, 2, 2, false⟩], [⟨0, 1, 2, false⟩, ⟨1, 2, 1, false⟩, ⟨0, 0, 2, false⟩]]⟩,
  ⟨8, [[⟨0, 3, 2, false⟩], [⟨4, 3, 1, false⟩], [⟨2, 3, 2, false⟩], [⟨0, 3, 2, false⟩, ⟨4, 3, 1, false⟩]]⟩,
  ⟨118, [[⟨0, 0, 1, false⟩], [⟨0, 1, 1, false⟩], [⟨0, 2, 1, false⟩], [⟨0, 3, 1, false⟩]]⟩,
  ⟨102, [[⟨1, 0, 1, false⟩], [⟨1, 1, 1, false⟩], [⟨1, 2, 1, false⟩], [⟨1, 3, 1, false⟩]]⟩,
  ⟨110, [[⟨2, 0, 1, false⟩], [⟨2, 1, 1, false⟩], [⟨2, 2, 1, false⟩], [⟨2, 3, 1, false⟩]]⟩,
  ⟨68, [[⟨3, 0, 1, false⟩], [⟨3, 1, 1, false⟩], [⟨3, 2, 1, false⟩], [⟨3, 3, 1, false⟩]]⟩,
  ⟨84, [[⟨4, 0, 1, false⟩], [⟨4, 1, 1, false⟩], [⟨4, 2, 1, false⟩], [⟨4, 3, 1, false⟩]]⟩,
  ⟨92, [[⟨5, 0, 1, false⟩], [⟨5, 1, 1, false⟩], [⟨5, 2, 1, false⟩], [⟨5, 3, 1, false⟩]]⟩,
  ⟨60, [[⟨6, 0, 1, false⟩], [⟨6, 1, 1, false⟩], [⟨6, 2, 1, false⟩], [⟨6, 3, 1, false⟩]]⟩,
  ⟨52, [[⟨7, 0, 1, false⟩], [⟨7, 1, 1, false⟩], [⟨7, 2, 1, false⟩], [⟨7, 3, 1, false⟩]]⟩,
  ⟨160, [[⟨8, 0, 1, false⟩], [⟨8, 1, 1, false⟩], [⟨8, 2, 1, false⟩], [⟨8, 3, 1, false⟩]]⟩,
  ⟨142, [[⟨9, 0, 1, false⟩], [⟨9, 1, 1, false⟩], [⟨9, 2, 1, false⟩], [⟨9, 3, 1, false⟩]]⟩]

def xIn11 : List Nat := [0, 118, 102, 110, 68, 84, 92, 60, 52, 160, 142]
def xOut11 : List Lanes.OutV := [⟨0, [[⟨1, 1, 2, false⟩, ⟨1, 2, 2, false⟩], [⟨2, 2, 1, false⟩, ⟨1, 0, 2, false⟩, ⟨1, 2, 2, false⟩], [⟨9, 0, 1, false⟩], [⟨9, 1, 1, false⟩]]⟩,
  ⟨8, [[⟨1, 3, 2, false⟩, ⟨3, 3, 2, false⟩], [⟨5, 3, 1, false⟩, ⟨3, 3, 2, false⟩], [⟨0, 2, 1, false⟩], [⟨0, 0, 1, false⟩, ⟨0, 2, 3, false⟩]]⟩,
  ⟨126, [[⟨0, 0, 1, false⟩], [⟨0, 1, 1, false⟩], [⟨0, 2, 1, false⟩], [⟨0, 3, 1, false⟩]]⟩,
  ⟨68, [[⟨4, 0, 1, false⟩], [⟨4, 1, 1, false⟩], [⟨4, 2, 1, false⟩], [⟨4, 3, 1, false⟩]]⟩,
  ⟨84, [[⟨5, 0, 1, false⟩], [⟨5, 1, 1, false⟩], [⟨5, 2, 1, false⟩], [⟨5, 3, 1, false⟩]]⟩,
  ⟨92, [[⟨6, 0, 1, false⟩], [⟨6, 1, 1, false⟩], [⟨6, 2, 1, false⟩], [⟨6, 3, 1, false⟩]]⟩,
  ⟨60, [[⟨7, 0, 1, false⟩], [⟨7, 1, 1, false⟩], [⟨7, 2, 1, false⟩], [⟨7, 3, 1, false⟩]]⟩,
  ⟨52, [[⟨8, 0, 1, false⟩], [⟨8, 1, 1, false⟩], [⟨8, 2, 1, false⟩], [⟨8, 3, 1, false⟩]]⟩,
  ⟨160, [[⟨9, 0, 1, false⟩], [⟨9, 1, 1, false⟩], [⟨9, 2, 1, false⟩], [⟨9, 3, 1, false⟩]]⟩,
  ⟨142, [[⟨10, 0, 1, false⟩], [⟨10, 1, 1, false⟩], [⟨10, 2, 1, false⟩], [⟨10, 3, 1, false⟩]]⟩]

def xIn12 : List Nat := [0, 126, 68, 84, 92, 60, 52, 160, 142]
def xOut12 : List Lanes.OutV := [⟨0, [[⟨0, 0, 1, false⟩, ⟨1, 0, 1, true⟩, ⟨1, 2, 1, true⟩, ⟨8, 0, 2, false⟩], [⟨1, 1, 1, false⟩, ⟨0, 2, 1, true⟩, ⟨0, 0, 3, false⟩, ⟨1, 0, 3, true⟩, ⟨1, 2, 3, true⟩, ⟨6, 1, 1, false⟩], [⟨0, 1, 1, false⟩, ⟨1, 1, 1, true⟩, ⟨1, 2, 1, true⟩, ⟨8, 2, 2, false⟩], [⟨1, 1, 1, false⟩, ⟨0, 2, 1, true⟩, ⟨0, 0, 3, false⟩, ⟨1, 0, 3, true⟩, ⟨1, 2, 3, true⟩, ⟨6, 3, 1, false⟩]]⟩,
  ⟨8, [[⟨7, 0, 1, false⟩], [⟨1, 3, 1, false⟩, ⟨1, 0, 1, true⟩, ⟨1, 1, 1, true⟩, ⟨8, 1, 2, false⟩], [⟨1, 1, 1, false⟩, ⟨0, 2, 1, false⟩, ⟨0, 0, 3, true⟩, ⟨1, 0, 3, false⟩, ⟨1, 2, 3, false⟩, ⟨8, 2, 3, false⟩], [⟨1, 1, 1, false⟩, ⟨0, 2, 1, false⟩, ⟨0, 0, 3, true⟩, ⟨1, 0, 3, false⟩, ⟨1, 2, 3, false⟩, ⟨8, 3, 3, false⟩]]⟩,
  ⟨102, [[⟨0, 0, 1, false⟩], [⟨0, 1, 1, false⟩], [⟨0, 2, 1, false⟩], [⟨0, 3, 1, false⟩]]⟩,
  ⟨126, [[⟨1, 0, 1, false⟩], [⟨1, 1, 1, false⟩], [⟨1, 2, 1, false⟩], [⟨1, 3, 1, false⟩]]⟩,
  ⟨68, [[⟨2, 0, 1, false⟩], [⟨2, 1, 1, false⟩], [⟨2, 2, 1, false⟩], [⟨2, 3, 1, false⟩]]⟩,
  ⟨84, [[⟨3, 0, 1, false⟩], [⟨3, 1, 1, false⟩], [⟨3, 2, 1, false⟩], [⟨3, 3, 1, false⟩]]⟩,
  ⟨92, [[⟨4, 0, 1, false⟩], [⟨4, 1, 1, false⟩], [⟨4, 2, 1, false⟩], [⟨4, 3, 1, false⟩]]⟩,
  ⟨60, [[⟨5, 0, 1, false⟩], [⟨5, 1, 1, false⟩], [⟨5, 2, 1, false⟩], [⟨5, 3, 1, false⟩]]⟩,
  ⟨52, [[⟨6, 0, 1, false⟩], [⟨6, 1, 1, false⟩], [⟨6, 2, 1, false⟩], [⟨6, 3, 1, false⟩]]⟩,
  ⟨160, [[⟨7, 0, 1, false⟩], [⟨7, 1, 1, false⟩], [⟨7, 2, 1, false⟩], [⟨7, 3, 1, false⟩]]⟩,
  ⟨142, [[⟨8, 0, 1, false⟩], [⟨8, 1, 1, false⟩], [⟨8, 2, 1, false⟩], [⟨8, 3, 1, false⟩]]⟩]

def xIn13 : List Nat := [0, 102, 126, 68, 84, 92, 60, 52, 160, 142]
def xOut13 : List Lanes.OutV := [⟨0, [[⟨2, 0, 3, false⟩, ⟨2, 2, 3, true⟩, ⟨9, 0, 3, false⟩], [⟨1, 1, 1, false⟩, ⟨2, 1, 1, true⟩, ⟨2, 2, 1, true⟩, ⟨9, 1, 2, false⟩], [⟨2, 3, 1, false⟩, ⟨2, 0, 1, true⟩, ⟨2, 1, 1, true⟩, ⟨9, 2, 2, false⟩], []]⟩,
  ⟨8, [[⟨0, 0, 1, false⟩, ⟨1, 3, 1, true⟩, ⟨9, 0, 1, false⟩], [⟨0, 0, 1, false⟩, ⟨1, 3, 1, true⟩, ⟨9, 1, 1, false⟩], [⟨2, 0, 3, false⟩, ⟨2, 2, 3, true⟩, ⟨9, 2, 3, false⟩], []]⟩,
  ⟨110, [[⟨0, 0, 1, false⟩], [⟨0, 1, 1, false⟩], [⟨0, 2, 1, false⟩], [⟨0, 3, 1, false⟩]]⟩,
  ⟨68, [[⟨3, 0, 1, false⟩], [⟨3, 1, 1, false⟩], [⟨3, 2, 1, false⟩], [⟨3, 3, 1, false⟩]]⟩,
  ⟨84, [[⟨4, 0, 1, false⟩], [⟨4, 1, 1, false⟩], [⟨4, 2, 1, false⟩], [⟨4, 3, 1, false⟩]]⟩,
  ⟨92, [[⟨5, 0, 1, false⟩], [⟨5, 1, 1, false⟩], [⟨5, 2, 1, false⟩], [⟨5, 3, 1, false⟩]]⟩,
  ⟨60, [[⟨6, 0, 1, false⟩], [⟨6, 1, 1, false⟩], [⟨6, 2, 1, false⟩], [⟨6, 3, 1, false⟩]]⟩,
  ⟨52, [[⟨7, 0, 1, false⟩], [⟨7, 1, 1, false⟩], [⟨7, 2, 1, false⟩], [⟨7, 3, 1, false⟩]]⟩,
  ⟨160, [[⟨8, 0, 1, false⟩], [⟨8, 1, 1, false⟩], [⟨8, 2, 1, false⟩], [⟨8, 3, 1, false⟩]]⟩,
  ⟨142, [[⟨9, 0, 1, false⟩], [⟨9, 1, 1, false⟩], [⟨9, 2, 1, false⟩], [⟨9, 3, 1, false⟩]]⟩]

def xIn14 : List Nat := [0, 110, 68, 84, 92, 60, 52, 160, 142]
def xOut14 : List Lanes.OutV := [⟨0, [[⟨1, 1, 1, false⟩, ⟨0, 1, 1, true⟩, ⟨8, 0, 1, false⟩], [⟨1, 3, 1, false⟩, ⟨0, 0, 1, false⟩], [⟨1, 2, 1, false⟩, ⟨0, 2, 1, false⟩], []]⟩,
  ⟨8, [[⟨7, 2, 1, false⟩], [⟨7, 2, 1, false⟩], [⟨7, 2, 1, false⟩], []]⟩,
  ⟨68, [[⟨2, 0, 1, false⟩], [⟨2, 1, 1, false⟩], [⟨2, 2, 1, false⟩], [⟨2, 3, 1, false⟩]]⟩,
  ⟨84, [[⟨3, 0, 1, false⟩], [⟨3, 1, 1, false⟩], [⟨3, 2, 1, false⟩], [⟨3, 3, 1, false⟩]]⟩,
  ⟨92, [[⟨4, 0, 1, false⟩], [⟨4, 1, 1, false⟩], [⟨4, 2, 1, false⟩], [⟨4, 3, 1, false⟩]]⟩,
  ⟨60, [[⟨5, 0, 1, false⟩], [⟨5, 1, 1, false⟩], [⟨5, 2, 1, false⟩], [⟨5, 3, 1, false⟩]]⟩,
  ⟨52, [[⟨6, 0, 1, false⟩], [⟨6, 1, 1, false⟩], [⟨6, 2, 1, false⟩], [⟨6, 3, 1, false⟩]]⟩,
  ⟨142, [[⟨8, 0, 1, false⟩], [⟨8, 1, 1, false⟩], [⟨8, 2, 1, false⟩], [⟨8, 3, 1, false⟩]]⟩]

def xIn15 : List Nat := [0, 68, 84, 92, 60, 52, 142]
def xOut15 : List Lanes.OutV := [⟨126, [[⟨0, 0, 1, false⟩], [⟨0, 1, 1, false⟩], [⟨0, 2, 1, false⟩], []]⟩]

/-- Part 0 of the chain's end. -/
def xC0 : Prog isa :=
  .seq (.block (LanesK.genLinK mb xIn0 xOut0)) <|
  .seq (mulP) <|
  .seq (.block (LanesK.genLinK mb xIn1 xOut1)) <|
  .seq (mulP) <|
  .seq (.block (LanesK.genLinK mb xIn2 xOut2)) <|
  .seq (mulP) <|
  .seq (.block (LanesK.genLinK mb xIn3 xOut3)) <|
  .seq (mulP) <|
  .seq (.block (LanesK.genLinK mb xIn4 xOut4)) <|
  mulP

/-- Part 1 of the chain's end. -/
def xC1 : Prog isa :=
  .seq (.block (LanesK.genLinK mb xIn5 xOut5)) <|
  .seq (mulP) <|
  .seq (.block (LanesK.genLinK mb xIn6 xOut6)) <|
  .seq (mulP) <|
  .seq (.block (LanesK.genLinK mb xIn7 xOut7)) <|
  .seq (mulP) <|
  .seq (.block (LanesK.genLinK mb xIn8 xOut8)) <|
  .seq (mulP) <|
  .seq (.block (LanesK.genLinK mb xIn9 xOut9)) <|
  mulP

/-- Part 2 of the chain's end. -/
def xC2 : Prog isa :=
  .seq (.block (LanesK.genLinK mb xIn10 xOut10)) <|
  .seq (mulP) <|
  .seq (.block (LanesK.genLinK mb xIn11 xOut11)) <|
  .seq (mulP) <|
  .seq (.block (LanesK.genLinK mb xIn12 xOut12)) <|
  .seq (mulP) <|
  .seq (.block (LanesK.genLinK mb xIn13 xOut13)) <|
  .seq (mulP) <|
  .seq (.block (LanesK.genLinK mb xIn14 xOut14)) <|
  .seq (mulP) <|
  .block (LanesK.genLinK mb xIn15 xOut15)

/-- The chain's end. -/
def exitCode : Prog isa := .seq xC0 (.seq xC1 xC2)

end VG.Impl.Fe48.X86_64.P384ChainExit
