module

public import VerifiedGarbage.Impl.Fe48.X86_64.P384LanesK
public import VerifiedGarbage.Impl.Fe48.X86_64.P384Odd

/-!
# P-384 on x86-64 with AVX512_IFMA: a window of the chain

`16 R + B` from the chain's point `R` in tangent coordinates (`X`, `N = 2Y`, `Z = H C`, `L = 3 (X - Z²)(X + Z²)`, at
`RS`, `C` in lane 1 of `US`) and the column `B` (`x`, `n = 2y`, `z` in lane 3 of the column group's results at 1152,
1664 and 1920): four doublings (no curve
coefficient: `L` gives the slope) and an addition, then `L` afresh, in 13 rounds of four products, each lane its own
value. The blocks between the products are written by `Lanes.genLin` from the specifications below, which a generator
wrote; what they compute is checked (`Proof/Fe48/X86_64/P384Chain.lean`).

Nothing here is trusted or proved.
-/

@[expose] public section

namespace VG.Impl.Fe48.X86_64.P384Chain

open VG VG.X86_64
open VG.Impl.Fe48.X86_64.P384N VG.Impl.Fe48.X86_64.P384Plane VG.Impl.Fe48.X86_64.P384Odd

/-- The chain's point. -/
def RS : Nat := 3776

/-- The scale of the tables in lane 0, and the chain's `C` in lane 1. -/
def US : Nat := 896

def wIn0 : List Nat := [150, 68, 84, 92, 60, 52]
def wOut0 : List Lanes.OutV := [⟨0, [[⟨0, 1, 1, false⟩], [⟨0, 3, 1, false⟩], [⟨0, 3, 1, false⟩], [⟨0, 2, 1, false⟩]]⟩,
  ⟨8, [[⟨0, 1, 1, false⟩], [⟨0, 3, 1, false⟩], [⟨0, 0, 1, false⟩], [⟨4, 1, 1, false⟩]]⟩,
  ⟨150, [[⟨0, 0, 1, false⟩], [⟨0, 1, 1, false⟩], [⟨0, 2, 1, false⟩], [⟨0, 3, 1, false⟩]]⟩,
  ⟨68, [[⟨1, 0, 1, false⟩], [⟨1, 1, 1, false⟩], [⟨1, 2, 1, false⟩], [⟨1, 3, 1, false⟩]]⟩,
  ⟨84, [[⟨2, 0, 1, false⟩], [⟨2, 1, 1, false⟩], [⟨2, 2, 1, false⟩], [⟨2, 3, 1, false⟩]]⟩,
  ⟨92, [[⟨3, 0, 1, false⟩], [⟨3, 1, 1, false⟩], [⟨3, 2, 1, false⟩], [⟨3, 3, 1, false⟩]]⟩,
  ⟨60, [[⟨4, 0, 1, false⟩], [⟨4, 1, 1, false⟩], [⟨4, 2, 1, false⟩], [⟨4, 3, 1, false⟩]]⟩,
  ⟨52, [[⟨5, 0, 1, false⟩], [⟨5, 1, 1, false⟩], [⟨5, 2, 1, false⟩], [⟨5, 3, 1, false⟩]]⟩]

def wIn1 : List Nat := [0, 150, 68, 84, 92, 60, 52]
def wOut1 : List Lanes.OutV := [⟨0, [[⟨0, 0, 1, false⟩], [⟨1, 3, 1, false⟩], [⟨0, 0, 1, false⟩], [⟨4, 3, 1, false⟩]]⟩,
  ⟨8, [[⟨1, 0, 1, false⟩], [⟨0, 1, 1, false⟩], [⟨0, 0, 1, false⟩, ⟨0, 2, 6, true⟩, ⟨6, 2, 1, false⟩], [⟨4, 3, 1, false⟩]]⟩,
  ⟨102, [[⟨0, 0, 1, false⟩], [⟨0, 1, 1, false⟩], [⟨0, 2, 1, false⟩], [⟨0, 3, 1, false⟩]]⟩,
  ⟨150, [[⟨1, 0, 1, false⟩], [⟨1, 1, 1, false⟩], [⟨1, 2, 1, false⟩], [⟨1, 3, 1, false⟩]]⟩,
  ⟨68, [[⟨2, 0, 1, false⟩], [⟨2, 1, 1, false⟩], [⟨2, 2, 1, false⟩], [⟨2, 3, 1, false⟩]]⟩,
  ⟨84, [[⟨3, 0, 1, false⟩], [⟨3, 1, 1, false⟩], [⟨3, 2, 1, false⟩], [⟨3, 3, 1, false⟩]]⟩,
  ⟨92, [[⟨4, 0, 1, false⟩], [⟨4, 1, 1, false⟩], [⟨4, 2, 1, false⟩], [⟨4, 3, 1, false⟩]]⟩,
  ⟨60, [[⟨5, 0, 1, false⟩], [⟨5, 1, 1, false⟩], [⟨5, 2, 1, false⟩], [⟨5, 3, 1, false⟩]]⟩,
  ⟨52, [[⟨6, 0, 1, false⟩], [⟨6, 1, 1, false⟩], [⟨6, 2, 1, false⟩], [⟨6, 3, 1, false⟩]]⟩]

def wIn2 : List Nat := [0, 102, 150, 68, 84, 92, 60, 52]
def wOut2 : List Lanes.OutV := [⟨0, [[⟨1, 1, 1, false⟩, ⟨0, 0, 3, true⟩, ⟨7, 0, 1, false⟩], [⟨2, 3, 1, false⟩], [⟨0, 2, 1, false⟩, ⟨0, 1, 2, false⟩], [⟨1, 3, 1, false⟩]]⟩,
  ⟨8, [[⟨1, 1, 1, false⟩, ⟨0, 0, 3, true⟩, ⟨7, 0, 1, false⟩], [⟨0, 2, 1, false⟩, ⟨0, 1, 2, false⟩], [⟨0, 2, 1, false⟩, ⟨0, 1, 2, false⟩], [⟨2, 1, 1, false⟩]]⟩,
  ⟨110, [[⟨0, 0, 1, false⟩], [⟨0, 1, 1, false⟩], [⟨0, 2, 1, false⟩], [⟨0, 3, 1, false⟩]]⟩,
  ⟨102, [[⟨1, 0, 1, false⟩], [⟨1, 1, 1, false⟩], [⟨1, 2, 1, false⟩], [⟨1, 3, 1, false⟩]]⟩,
  ⟨68, [[⟨3, 0, 1, false⟩], [⟨3, 1, 1, false⟩], [⟨3, 2, 1, false⟩], [⟨3, 3, 1, false⟩]]⟩,
  ⟨84, [[⟨4, 0, 1, false⟩], [⟨4, 1, 1, false⟩], [⟨4, 2, 1, false⟩], [⟨4, 3, 1, false⟩]]⟩,
  ⟨92, [[⟨5, 0, 1, false⟩], [⟨5, 1, 1, false⟩], [⟨5, 2, 1, false⟩], [⟨5, 3, 1, false⟩]]⟩,
  ⟨60, [[⟨6, 0, 1, false⟩], [⟨6, 1, 1, false⟩], [⟨6, 2, 1, false⟩], [⟨6, 3, 1, false⟩]]⟩,
  ⟨52, [[⟨7, 0, 1, false⟩], [⟨7, 1, 1, false⟩], [⟨7, 2, 1, false⟩], [⟨7, 3, 1, false⟩]]⟩]

def wIn3 : List Nat := [0, 110, 102, 68, 84, 92, 60, 52]
def wOut3 : List Lanes.OutV := [⟨0, [[⟨0, 2, 1, false⟩], [⟨0, 0, 1, false⟩, ⟨0, 1, 1, false⟩], [⟨0, 2, 1, false⟩], [⟨0, 3, 1, false⟩]]⟩,
  ⟨8, [[⟨2, 1, 1, false⟩, ⟨1, 0, 2, true⟩, ⟨7, 0, 1, false⟩], [⟨0, 0, 1, false⟩, ⟨0, 1, 1, false⟩], [⟨0, 2, 1, false⟩], [⟨1, 2, 1, false⟩, ⟨1, 1, 2, false⟩]]⟩,
  ⟨118, [[⟨0, 0, 1, false⟩], [⟨0, 1, 1, false⟩], [⟨0, 2, 1, false⟩], [⟨0, 3, 1, false⟩]]⟩,
  ⟨110, [[⟨1, 0, 1, false⟩], [⟨1, 1, 1, false⟩], [⟨1, 2, 1, false⟩], [⟨1, 3, 1, false⟩]]⟩,
  ⟨68, [[⟨3, 0, 1, false⟩], [⟨3, 1, 1, false⟩], [⟨3, 2, 1, false⟩], [⟨3, 3, 1, false⟩]]⟩,
  ⟨84, [[⟨4, 0, 1, false⟩], [⟨4, 1, 1, false⟩], [⟨4, 2, 1, false⟩], [⟨4, 3, 1, false⟩]]⟩,
  ⟨92, [[⟨5, 0, 1, false⟩], [⟨5, 1, 1, false⟩], [⟨5, 2, 1, false⟩], [⟨5, 3, 1, false⟩]]⟩,
  ⟨60, [[⟨6, 0, 1, false⟩], [⟨6, 1, 1, false⟩], [⟨6, 2, 1, false⟩], [⟨6, 3, 1, false⟩]]⟩,
  ⟨52, [[⟨7, 0, 1, false⟩], [⟨7, 1, 1, false⟩], [⟨7, 2, 1, false⟩], [⟨7, 3, 1, false⟩]]⟩]

def wIn4 : List Nat := [0, 118, 110, 68, 84, 92, 60, 52]
def wOut4 : List Lanes.OutV := [⟨0, [[⟨1, 0, 1, false⟩, ⟨1, 1, 1, false⟩], [⟨0, 1, 1, false⟩, ⟨0, 0, 3, true⟩, ⟨7, 1, 1, false⟩], [⟨1, 0, 1, false⟩, ⟨1, 1, 1, false⟩], [⟨5, 3, 1, false⟩]]⟩,
  ⟨8, [[⟨0, 1, 1, false⟩, ⟨0, 0, 3, true⟩, ⟨7, 0, 1, false⟩], [⟨0, 1, 1, false⟩, ⟨0, 0, 1, true⟩, ⟨7, 1, 1, false⟩], [⟨0, 2, 1, false⟩], [⟨2, 3, 1, false⟩]]⟩,
  ⟨102, [[⟨0, 0, 1, false⟩], [⟨0, 1, 1, false⟩], [⟨0, 2, 1, false⟩], [⟨0, 3, 1, false⟩]]⟩,
  ⟨110, [[⟨2, 0, 1, false⟩], [⟨2, 1, 1, false⟩], [⟨2, 2, 1, false⟩], [⟨2, 3, 1, false⟩]]⟩,
  ⟨68, [[⟨3, 0, 1, false⟩], [⟨3, 1, 1, false⟩], [⟨3, 2, 1, false⟩], [⟨3, 3, 1, false⟩]]⟩,
  ⟨84, [[⟨4, 0, 1, false⟩], [⟨4, 1, 1, false⟩], [⟨4, 2, 1, false⟩], [⟨4, 3, 1, false⟩]]⟩,
  ⟨92, [[⟨5, 0, 1, false⟩], [⟨5, 1, 1, false⟩], [⟨5, 2, 1, false⟩], [⟨5, 3, 1, false⟩]]⟩,
  ⟨60, [[⟨6, 0, 1, false⟩], [⟨6, 1, 1, false⟩], [⟨6, 2, 1, false⟩], [⟨6, 3, 1, false⟩]]⟩,
  ⟨52, [[⟨7, 0, 1, false⟩], [⟨7, 1, 1, false⟩], [⟨7, 2, 1, false⟩], [⟨7, 3, 1, false⟩]]⟩]

def wIn5 : List Nat := [0, 102, 110, 68, 84, 92, 60, 52]
def wOut5 : List Lanes.OutV := [⟨0, [[⟨1, 2, 1, false⟩, ⟨0, 0, 2, false⟩], [⟨0, 2, 1, false⟩, ⟨0, 1, 3, false⟩], [⟨0, 2, 1, false⟩, ⟨0, 1, 3, false⟩], [⟨1, 3, 1, false⟩]]⟩,
  ⟨8, [[⟨1, 2, 1, false⟩, ⟨0, 0, 2, false⟩], [⟨0, 2, 1, false⟩, ⟨0, 1, 3, false⟩], [⟨1, 1, 1, false⟩, ⟨1, 0, 2, true⟩, ⟨7, 2, 1, false⟩], [⟨1, 2, 1, false⟩, ⟨0, 0, 2, false⟩]]⟩,
  ⟨118, [[⟨0, 0, 1, false⟩], [⟨0, 1, 1, false⟩], [⟨0, 2, 1, false⟩], [⟨0, 3, 1, false⟩]]⟩,
  ⟨102, [[⟨1, 0, 1, false⟩], [⟨1, 1, 1, false⟩], [⟨1, 2, 1, false⟩], [⟨1, 3, 1, false⟩]]⟩,
  ⟨110, [[⟨2, 0, 1, false⟩], [⟨2, 1, 1, false⟩], [⟨2, 2, 1, false⟩], [⟨2, 3, 1, false⟩]]⟩,
  ⟨68, [[⟨3, 0, 1, false⟩], [⟨3, 1, 1, false⟩], [⟨3, 2, 1, false⟩], [⟨3, 3, 1, false⟩]]⟩,
  ⟨84, [[⟨4, 0, 1, false⟩], [⟨4, 1, 1, false⟩], [⟨4, 2, 1, false⟩], [⟨4, 3, 1, false⟩]]⟩,
  ⟨92, [[⟨5, 0, 1, false⟩], [⟨5, 1, 1, false⟩], [⟨5, 2, 1, false⟩], [⟨5, 3, 1, false⟩]]⟩,
  ⟨60, [[⟨6, 0, 1, false⟩], [⟨6, 1, 1, false⟩], [⟨6, 2, 1, false⟩], [⟨6, 3, 1, false⟩]]⟩,
  ⟨52, [[⟨7, 0, 1, false⟩], [⟨7, 1, 1, false⟩], [⟨7, 2, 1, false⟩], [⟨7, 3, 1, false⟩]]⟩]

def wIn6 : List Nat := [0, 118, 102, 110, 68, 84, 92, 60, 52]
def wOut6 : List Lanes.OutV := [⟨0, [[⟨0, 0, 1, false⟩], [⟨1, 2, 1, false⟩, ⟨1, 1, 3, false⟩], [⟨0, 0, 1, false⟩], []]⟩,
  ⟨8, [[⟨2, 1, 1, false⟩, ⟨2, 0, 2, true⟩, ⟨8, 0, 1, false⟩], [⟨0, 1, 1, false⟩], [⟨0, 0, 1, false⟩, ⟨0, 2, 6, true⟩, ⟨8, 2, 1, false⟩], []]⟩,
  ⟨126, [[⟨0, 0, 1, false⟩], [⟨0, 1, 1, false⟩], [⟨0, 2, 1, false⟩], [⟨0, 3, 1, false⟩]]⟩,
  ⟨118, [[⟨1, 0, 1, false⟩], [⟨1, 1, 1, false⟩], [⟨1, 2, 1, false⟩], [⟨1, 3, 1, false⟩]]⟩,
  ⟨110, [[⟨3, 0, 1, false⟩], [⟨3, 1, 1, false⟩], [⟨3, 2, 1, false⟩], [⟨3, 3, 1, false⟩]]⟩,
  ⟨68, [[⟨4, 0, 1, false⟩], [⟨4, 1, 1, false⟩], [⟨4, 2, 1, false⟩], [⟨4, 3, 1, false⟩]]⟩,
  ⟨84, [[⟨5, 0, 1, false⟩], [⟨5, 1, 1, false⟩], [⟨5, 2, 1, false⟩], [⟨5, 3, 1, false⟩]]⟩,
  ⟨92, [[⟨6, 0, 1, false⟩], [⟨6, 1, 1, false⟩], [⟨6, 2, 1, false⟩], [⟨6, 3, 1, false⟩]]⟩,
  ⟨60, [[⟨7, 0, 1, false⟩], [⟨7, 1, 1, false⟩], [⟨7, 2, 1, false⟩], [⟨7, 3, 1, false⟩]]⟩,
  ⟨52, [[⟨8, 0, 1, false⟩], [⟨8, 1, 1, false⟩], [⟨8, 2, 1, false⟩], [⟨8, 3, 1, false⟩]]⟩]

def wIn7 : List Nat := [0, 126, 118, 110, 68, 84, 92, 60, 52]
def wOut7 : List Lanes.OutV := [⟨0, [[⟨1, 1, 1, false⟩, ⟨0, 0, 3, true⟩, ⟨8, 0, 1, false⟩], [⟨2, 2, 1, false⟩, ⟨2, 1, 3, false⟩], [⟨0, 2, 1, false⟩, ⟨0, 1, 2, false⟩], [⟨1, 3, 1, false⟩]]⟩,
  ⟨8, [[⟨1, 1, 1, false⟩, ⟨0, 0, 3, true⟩, ⟨8, 0, 1, false⟩], [⟨0, 2, 1, false⟩, ⟨0, 1, 2, false⟩], [⟨0, 2, 1, false⟩, ⟨0, 1, 2, false⟩], [⟨0, 2, 1, false⟩, ⟨0, 1, 2, false⟩]]⟩,
  ⟨102, [[⟨0, 0, 1, false⟩], [⟨0, 1, 1, false⟩], [⟨0, 2, 1, false⟩], [⟨0, 3, 1, false⟩]]⟩,
  ⟨126, [[⟨1, 0, 1, false⟩], [⟨1, 1, 1, false⟩], [⟨1, 2, 1, false⟩], [⟨1, 3, 1, false⟩]]⟩,
  ⟨118, [[⟨2, 0, 1, false⟩], [⟨2, 1, 1, false⟩], [⟨2, 2, 1, false⟩], [⟨2, 3, 1, false⟩]]⟩,
  ⟨110, [[⟨3, 0, 1, false⟩], [⟨3, 1, 1, false⟩], [⟨3, 2, 1, false⟩], [⟨3, 3, 1, false⟩]]⟩,
  ⟨68, [[⟨4, 0, 1, false⟩], [⟨4, 1, 1, false⟩], [⟨4, 2, 1, false⟩], [⟨4, 3, 1, false⟩]]⟩,
  ⟨84, [[⟨5, 0, 1, false⟩], [⟨5, 1, 1, false⟩], [⟨5, 2, 1, false⟩], [⟨5, 3, 1, false⟩]]⟩,
  ⟨92, [[⟨6, 0, 1, false⟩], [⟨6, 1, 1, false⟩], [⟨6, 2, 1, false⟩], [⟨6, 3, 1, false⟩]]⟩,
  ⟨60, [[⟨7, 0, 1, false⟩], [⟨7, 1, 1, false⟩], [⟨7, 2, 1, false⟩], [⟨7, 3, 1, false⟩]]⟩,
  ⟨52, [[⟨8, 0, 1, false⟩], [⟨8, 1, 1, false⟩], [⟨8, 2, 1, false⟩], [⟨8, 3, 1, false⟩]]⟩]

def wIn8 : List Nat := [0, 102, 126, 118, 110, 68, 84, 92, 60, 52]
def wOut8 : List Lanes.OutV := [⟨0, [[⟨0, 2, 1, false⟩], [⟨0, 0, 1, false⟩, ⟨0, 1, 1, false⟩], [⟨0, 2, 1, false⟩], [⟨0, 3, 1, false⟩]]⟩,
  ⟨8, [[⟨2, 1, 1, false⟩, ⟨1, 0, 2, true⟩, ⟨9, 0, 1, false⟩], [⟨0, 0, 1, false⟩, ⟨0, 1, 1, false⟩], [⟨0, 2, 1, false⟩], [⟨0, 3, 1, false⟩]]⟩,
  ⟨150, [[⟨0, 0, 1, false⟩], [⟨0, 1, 1, false⟩], [⟨0, 2, 1, false⟩], [⟨0, 3, 1, false⟩]]⟩,
  ⟨118, [[⟨3, 0, 1, false⟩], [⟨3, 1, 1, false⟩], [⟨3, 2, 1, false⟩], [⟨3, 3, 1, false⟩]]⟩,
  ⟨110, [[⟨4, 0, 1, false⟩], [⟨4, 1, 1, false⟩], [⟨4, 2, 1, false⟩], [⟨4, 3, 1, false⟩]]⟩,
  ⟨68, [[⟨5, 0, 1, false⟩], [⟨5, 1, 1, false⟩], [⟨5, 2, 1, false⟩], [⟨5, 3, 1, false⟩]]⟩,
  ⟨84, [[⟨6, 0, 1, false⟩], [⟨6, 1, 1, false⟩], [⟨6, 2, 1, false⟩], [⟨6, 3, 1, false⟩]]⟩,
  ⟨92, [[⟨7, 0, 1, false⟩], [⟨7, 1, 1, false⟩], [⟨7, 2, 1, false⟩], [⟨7, 3, 1, false⟩]]⟩,
  ⟨60, [[⟨8, 0, 1, false⟩], [⟨8, 1, 1, false⟩], [⟨8, 2, 1, false⟩], [⟨8, 3, 1, false⟩]]⟩,
  ⟨52, [[⟨9, 0, 1, false⟩], [⟨9, 1, 1, false⟩], [⟨9, 2, 1, false⟩], [⟨9, 3, 1, false⟩]]⟩]

def wIn9 : List Nat := [0, 150, 118, 110, 68, 84, 92, 60, 52]
def wOut9 : List Lanes.OutV := [⟨0, [[⟨1, 0, 1, false⟩, ⟨1, 1, 1, false⟩], [⟨4, 3, 1, false⟩], [⟨0, 1, 1, false⟩, ⟨0, 0, 2, true⟩, ⟨8, 2, 1, false⟩], [⟨5, 3, 1, false⟩]]⟩,
  ⟨8, [[⟨0, 1, 1, false⟩, ⟨0, 0, 3, true⟩, ⟨8, 0, 1, false⟩], [⟨0, 3, 1, false⟩], [⟨3, 3, 1, false⟩], [⟨1, 3, 1, false⟩]]⟩,
  ⟨102, [[⟨0, 0, 1, false⟩], [⟨0, 1, 1, false⟩], [⟨0, 2, 1, false⟩], [⟨0, 3, 1, false⟩]]⟩,
  ⟨150, [[⟨1, 0, 1, false⟩], [⟨1, 1, 1, false⟩], [⟨1, 2, 1, false⟩], [⟨1, 3, 1, false⟩]]⟩,
  ⟨118, [[⟨2, 0, 1, false⟩], [⟨2, 1, 1, false⟩], [⟨2, 2, 1, false⟩], [⟨2, 3, 1, false⟩]]⟩,
  ⟨110, [[⟨3, 0, 1, false⟩], [⟨3, 1, 1, false⟩], [⟨3, 2, 1, false⟩], [⟨3, 3, 1, false⟩]]⟩,
  ⟨68, [[⟨4, 0, 1, false⟩], [⟨4, 1, 1, false⟩], [⟨4, 2, 1, false⟩], [⟨4, 3, 1, false⟩]]⟩,
  ⟨84, [[⟨5, 0, 1, false⟩], [⟨5, 1, 1, false⟩], [⟨5, 2, 1, false⟩], [⟨5, 3, 1, false⟩]]⟩,
  ⟨92, [[⟨6, 0, 1, false⟩], [⟨6, 1, 1, false⟩], [⟨6, 2, 1, false⟩], [⟨6, 3, 1, false⟩]]⟩,
  ⟨60, [[⟨7, 0, 1, false⟩], [⟨7, 1, 1, false⟩], [⟨7, 2, 1, false⟩], [⟨7, 3, 1, false⟩]]⟩,
  ⟨52, [[⟨8, 0, 1, false⟩], [⟨8, 1, 1, false⟩], [⟨8, 2, 1, false⟩], [⟨8, 3, 1, false⟩]]⟩]

def wIn10 : List Nat := [0, 102, 150, 118, 110, 68, 84, 92, 60, 52]
def wOut10 : List Lanes.OutV := [⟨0, [[⟨0, 1, 1, false⟩, ⟨0, 2, 1, true⟩, ⟨9, 0, 1, false⟩], [⟨0, 3, 1, false⟩], [⟨1, 2, 1, false⟩, ⟨0, 0, 2, false⟩], [⟨4, 3, 1, false⟩]]⟩,
  ⟨8, [[⟨0, 1, 1, false⟩, ⟨0, 2, 1, true⟩, ⟨9, 0, 1, false⟩], [⟨1, 3, 1, false⟩], [⟨3, 3, 1, false⟩], [⟨1, 3, 1, false⟩]]⟩,
  ⟨126, [[⟨0, 0, 1, false⟩], [⟨0, 1, 1, false⟩], [⟨0, 2, 1, false⟩], [⟨0, 3, 1, false⟩]]⟩,
  ⟨150, [[⟨2, 0, 1, false⟩], [⟨2, 1, 1, false⟩], [⟨2, 2, 1, false⟩], [⟨2, 3, 1, false⟩]]⟩,
  ⟨68, [[⟨5, 0, 1, false⟩], [⟨5, 1, 1, false⟩], [⟨5, 2, 1, false⟩], [⟨5, 3, 1, false⟩]]⟩,
  ⟨84, [[⟨6, 0, 1, false⟩], [⟨6, 1, 1, false⟩], [⟨6, 2, 1, false⟩], [⟨6, 3, 1, false⟩]]⟩,
  ⟨92, [[⟨7, 0, 1, false⟩], [⟨7, 1, 1, false⟩], [⟨7, 2, 1, false⟩], [⟨7, 3, 1, false⟩]]⟩,
  ⟨60, [[⟨8, 0, 1, false⟩], [⟨8, 1, 1, false⟩], [⟨8, 2, 1, false⟩], [⟨8, 3, 1, false⟩]]⟩,
  ⟨52, [[⟨9, 0, 1, false⟩], [⟨9, 1, 1, false⟩], [⟨9, 2, 1, false⟩], [⟨9, 3, 1, false⟩]]⟩]

def wIn11 : List Nat := [0, 126, 150, 68, 84, 92, 60, 52]
def wOut11 : List Lanes.OutV := [⟨0, [[⟨0, 1, 1, false⟩, ⟨0, 2, 1, true⟩, ⟨7, 0, 1, false⟩], [⟨1, 2, 1, false⟩], [⟨1, 1, 1, false⟩, ⟨1, 2, 1, true⟩, ⟨7, 2, 1, false⟩], [⟨0, 0, 4, false⟩]]⟩,
  ⟨8, [[⟨0, 1, 1, false⟩, ⟨0, 2, 1, true⟩, ⟨7, 0, 1, false⟩], [⟨0, 0, 4, false⟩], [⟨0, 0, 4, false⟩], [⟨0, 3, 1, false⟩]]⟩,
  ⟨102, [[⟨0, 0, 1, false⟩], [⟨0, 1, 1, false⟩], [⟨0, 2, 1, false⟩], [⟨0, 3, 1, false⟩]]⟩,
  ⟨126, [[⟨1, 0, 1, false⟩], [⟨1, 1, 1, false⟩], [⟨1, 2, 1, false⟩], [⟨1, 3, 1, false⟩]]⟩,
  ⟨150, [[⟨2, 0, 1, false⟩], [⟨2, 1, 1, false⟩], [⟨2, 2, 1, false⟩], [⟨2, 3, 1, false⟩]]⟩,
  ⟨68, [[⟨3, 0, 1, false⟩], [⟨3, 1, 1, false⟩], [⟨3, 2, 1, false⟩], [⟨3, 3, 1, false⟩]]⟩,
  ⟨84, [[⟨4, 0, 1, false⟩], [⟨4, 1, 1, false⟩], [⟨4, 2, 1, false⟩], [⟨4, 3, 1, false⟩]]⟩,
  ⟨92, [[⟨5, 0, 1, false⟩], [⟨5, 1, 1, false⟩], [⟨5, 2, 1, false⟩], [⟨5, 3, 1, false⟩]]⟩,
  ⟨60, [[⟨6, 0, 1, false⟩], [⟨6, 1, 1, false⟩], [⟨6, 2, 1, false⟩], [⟨6, 3, 1, false⟩]]⟩,
  ⟨52, [[⟨7, 0, 1, false⟩], [⟨7, 1, 1, false⟩], [⟨7, 2, 1, false⟩], [⟨7, 3, 1, false⟩]]⟩]

def wIn12 : List Nat := [0, 102, 126, 150, 68, 84, 92, 60, 52]
def wOut12 : List Lanes.OutV := [⟨0, [[⟨1, 1, 1, false⟩, ⟨1, 2, 1, true⟩, ⟨8, 0, 1, false⟩], [⟨1, 2, 1, false⟩], [⟨0, 0, 1, false⟩, ⟨0, 2, 1, true⟩, ⟨0, 1, 2, true⟩, ⟨0, 3, 1, true⟩, ⟨8, 2, 1, false⟩], [⟨6, 3, 1, false⟩]]⟩,
  ⟨8, [[⟨0, 0, 1, false⟩, ⟨0, 2, 1, true⟩, ⟨0, 1, 3, true⟩, ⟨8, 0, 1, false⟩], [⟨0, 2, 1, false⟩], [⟨0, 0, 1, false⟩, ⟨0, 2, 1, true⟩, ⟨0, 1, 2, true⟩, ⟨0, 3, 1, false⟩, ⟨8, 2, 1, false⟩], [⟨3, 3, 1, false⟩]]⟩,
  ⟨110, [[⟨0, 0, 1, false⟩], [⟨0, 1, 1, false⟩], [⟨0, 2, 1, false⟩], [⟨0, 3, 1, false⟩]]⟩,
  ⟨126, [[⟨2, 0, 1, false⟩], [⟨2, 1, 1, false⟩], [⟨2, 2, 1, false⟩], [⟨2, 3, 1, false⟩]]⟩,
  ⟨68, [[⟨4, 0, 1, false⟩], [⟨4, 1, 1, false⟩], [⟨4, 2, 1, false⟩], [⟨4, 3, 1, false⟩]]⟩,
  ⟨84, [[⟨5, 0, 1, false⟩], [⟨5, 1, 1, false⟩], [⟨5, 2, 1, false⟩], [⟨5, 3, 1, false⟩]]⟩,
  ⟨92, [[⟨6, 0, 1, false⟩], [⟨6, 1, 1, false⟩], [⟨6, 2, 1, false⟩], [⟨6, 3, 1, false⟩]]⟩,
  ⟨60, [[⟨7, 0, 1, false⟩], [⟨7, 1, 1, false⟩], [⟨7, 2, 1, false⟩], [⟨7, 3, 1, false⟩]]⟩,
  ⟨52, [[⟨8, 0, 1, false⟩], [⟨8, 1, 1, false⟩], [⟨8, 2, 1, false⟩], [⟨8, 3, 1, false⟩]]⟩]

def wIn13 : List Nat := [0, 110, 126, 68, 84, 92, 60, 52]
def wOut13 : List Lanes.OutV := [⟨150, [[⟨1, 0, 1, false⟩, ⟨1, 2, 1, true⟩, ⟨1, 1, 2, true⟩, ⟨7, 0, 1, false⟩], [⟨0, 0, 2, true⟩, ⟨0, 1, 2, true⟩, ⟨7, 1, 1, false⟩], [⟨2, 1, 1, false⟩, ⟨2, 2, 1, true⟩, ⟨7, 2, 1, false⟩], [⟨0, 2, 3, false⟩]]⟩,
  ⟨68, [[⟨3, 0, 1, false⟩], [⟨3, 1, 1, false⟩], [⟨3, 2, 1, false⟩], [⟨3, 3, 1, false⟩]]⟩,
  ⟨84, [[⟨4, 0, 1, false⟩], [⟨4, 1, 1, false⟩], [⟨4, 2, 1, false⟩], [⟨4, 3, 1, false⟩]]⟩,
  ⟨92, [[⟨5, 0, 1, false⟩], [⟨5, 1, 1, false⟩], [⟨5, 2, 1, false⟩], [⟨5, 3, 1, false⟩]]⟩,
  ⟨60, [[⟨6, 0, 1, false⟩], [⟨0, 3, 2, false⟩], [⟨6, 2, 1, false⟩], [⟨6, 3, 1, false⟩]]⟩,
  ⟨52, [[⟨7, 0, 1, false⟩], [⟨7, 1, 1, false⟩], [⟨7, 2, 1, false⟩], [⟨7, 3, 1, false⟩]]⟩]

/-- Part 0 of a window. -/
def wC0 : Prog isa :=
  .seq ((LanesK.loopLin 0 2496 2240 wIn0 wOut0)) <|
  .seq ((prodX false 2496 2240 2496)) <|
  .seq ((LanesK.loopLin 2496 2752 3008 wIn1 wOut1)) <|
  .seq ((prodX false 2752 3008 2752)) <|
  .seq ((LanesK.loopLin 2752 3008 384 wIn2 wOut2)) <|
  .seq ((prodX false 3008 384 3008)) <|
  .seq ((LanesK.loopLin 3008 3776 384 wIn3 wOut3)) <|
  .seq ((prodX false 3776 384 3776)) <|
  .seq ((LanesK.loopLin 3776 3008 384 wIn4 wOut4)) <|
  .seq ((prodX false 3008 384 3008)) <|
  .seq ((LanesK.loopLin 3008 3776 384 wIn5 wOut5)) <|
  .seq ((prodX false 3776 384 0)) <|
  .seq (.block (LanesK.genLinK mb wIn6 wOut6)) <|
  mulP

/-- Part 1 of a window. -/
def wC1 : Prog isa :=
  .seq (.block (LanesK.genLinK mb wIn7 wOut7)) <|
  .seq (mulP) <|
  .seq (.block (LanesK.genLinK mb wIn8 wOut8)) <|
  .seq (mulP) <|
  .seq (.block (LanesK.genLinK mb wIn9 wOut9)) <|
  .seq (mulP) <|
  .seq (.block (LanesK.genLinK mb wIn10 wOut10)) <|
  .seq ((prodX false 0 0 2496)) <|
  .seq ((LanesK.loopLin 2496 2752 384 wIn11 wOut11)) <|
  .seq ((prodX false 2752 384 0)) <|
  .seq (.block (LanesK.genLinK mb wIn12 wOut12)) <|
  .seq ((prodX false 0 0 2240)) <|
  (LanesK.loopLin 2240 0 0 wIn13 wOut13)

/-- A window. -/
def winCode : Prog isa := .seq wC0 wC1

end VG.Impl.Fe48.X86_64.P384Chain
