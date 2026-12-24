module

public import VerifiedGarbage.Impl.Fe48.X86_64.P384LanesK
public import VerifiedGarbage.Impl.Fe48.X86_64.P384Chain

/-!
# P-384 on x86-64 with AVX512_IFMA: the chain's start

The chain's point from its first column `B` (`x`, `n = 2y`, `z` in lane 3 of the column group's results): `B` itself in
tangent coordinates at the scale `z` (`X = x z²`, `N = n z³`, `H = C = z`, `L = 3 z⁴ (x - z²)(x + z²)`), in three rounds
of products, laid out as a window (`P384Chain.lean`) needs it. The blocks between the products are written by
`Lanes.genLin` from the specifications below; what they compute is checked (`Proof/Fe48/X86_64/P384ChainInit.lean`).

Nothing here is trusted or proved.
-/

@[expose] public section

namespace VG.Impl.Fe48.X86_64.P384ChainInit

open VG VG.X86_64
open VG.Impl.Fe48.X86_64.P384N VG.Impl.Fe48.X86_64.P384Plane VG.Impl.Fe48.X86_64.P384Odd

def iIn0 : List Nat := [68, 84, 92, 60, 52]
def iOut0 : List Lanes.OutV := [⟨0, [[⟨2, 3, 1, false⟩], [⟨1, 3, 1, false⟩], [], []]⟩,
  ⟨8, [[⟨2, 3, 1, false⟩], [⟨2, 3, 1, false⟩], [], []]⟩,
  ⟨68, [[⟨0, 0, 1, false⟩], [⟨0, 1, 1, false⟩], [⟨0, 2, 1, false⟩], [⟨0, 3, 1, false⟩]]⟩,
  ⟨84, [[⟨1, 0, 1, false⟩], [⟨1, 1, 1, false⟩], [⟨1, 2, 1, false⟩], [⟨1, 3, 1, false⟩]]⟩,
  ⟨92, [[⟨2, 0, 1, false⟩], [⟨2, 1, 1, false⟩], [⟨2, 2, 1, false⟩], [⟨2, 3, 1, false⟩]]⟩,
  ⟨60, [[⟨3, 0, 1, false⟩], [⟨3, 1, 1, false⟩], [⟨3, 2, 1, false⟩], [⟨3, 3, 1, false⟩]]⟩,
  ⟨52, [[⟨4, 0, 1, false⟩], [⟨4, 1, 1, false⟩], [⟨4, 2, 1, false⟩], [⟨4, 3, 1, false⟩]]⟩]

def iIn1 : List Nat := [0, 68, 84, 92, 60, 52]
def iOut1 : List Lanes.OutV := [⟨0, [[⟨1, 3, 1, false⟩], [⟨0, 1, 1, false⟩], [⟨1, 3, 1, false⟩, ⟨0, 0, 1, true⟩, ⟨5, 2, 1, false⟩], [⟨0, 0, 1, false⟩]]⟩,
  ⟨8, [[⟨0, 0, 1, false⟩], [⟨0, 0, 1, false⟩], [⟨1, 3, 1, false⟩, ⟨0, 0, 1, false⟩], [⟨0, 0, 1, false⟩]]⟩,
  ⟨68, [[⟨1, 0, 1, false⟩], [⟨1, 1, 1, false⟩], [⟨1, 2, 1, false⟩], [⟨1, 3, 1, false⟩]]⟩,
  ⟨84, [[⟨2, 0, 1, false⟩], [⟨2, 1, 1, false⟩], [⟨2, 2, 1, false⟩], [⟨2, 3, 1, false⟩]]⟩,
  ⟨92, [[⟨3, 0, 1, false⟩], [⟨3, 1, 1, false⟩], [⟨3, 2, 1, false⟩], [⟨3, 3, 1, false⟩]]⟩,
  ⟨60, [[⟨4, 0, 1, false⟩], [⟨4, 1, 1, false⟩], [⟨4, 2, 1, false⟩], [⟨4, 3, 1, false⟩]]⟩,
  ⟨52, [[⟨5, 0, 1, false⟩], [⟨5, 1, 1, false⟩], [⟨5, 2, 1, false⟩], [⟨5, 3, 1, false⟩]]⟩]

def iIn2 : List Nat := [0, 68, 84, 92, 60, 52]
def iOut2 : List Lanes.OutV := [⟨0, [[⟨0, 3, 1, false⟩], [], [], []]⟩,
  ⟨8, [[⟨0, 2, 1, false⟩], [], [], []]⟩,
  ⟨102, [[⟨0, 0, 1, false⟩], [⟨0, 1, 1, false⟩], [⟨0, 2, 1, false⟩], [⟨0, 3, 1, false⟩]]⟩,
  ⟨68, [[⟨1, 0, 1, false⟩], [⟨1, 1, 1, false⟩], [⟨1, 2, 1, false⟩], [⟨1, 3, 1, false⟩]]⟩,
  ⟨84, [[⟨2, 0, 1, false⟩], [⟨2, 1, 1, false⟩], [⟨2, 2, 1, false⟩], [⟨2, 3, 1, false⟩]]⟩,
  ⟨92, [[⟨3, 0, 1, false⟩], [⟨3, 1, 1, false⟩], [⟨3, 2, 1, false⟩], [⟨3, 3, 1, false⟩]]⟩,
  ⟨60, [[⟨4, 0, 1, false⟩], [⟨4, 1, 1, false⟩], [⟨4, 2, 1, false⟩], [⟨4, 3, 1, false⟩]]⟩,
  ⟨52, [[⟨5, 0, 1, false⟩], [⟨5, 1, 1, false⟩], [⟨5, 2, 1, false⟩], [⟨5, 3, 1, false⟩]]⟩]

def iIn3 : List Nat := [0, 102, 68, 84, 92, 60, 52]
def iOut3 : List Lanes.OutV := [⟨150, [[⟨1, 0, 1, false⟩], [⟨1, 1, 1, false⟩], [⟨4, 3, 1, false⟩], [⟨0, 0, 3, false⟩]]⟩,
  ⟨68, [[⟨2, 0, 1, false⟩], [⟨2, 1, 1, false⟩], [⟨2, 2, 1, false⟩], [⟨2, 3, 1, false⟩]]⟩,
  ⟨84, [[⟨3, 0, 1, false⟩], [⟨3, 1, 1, false⟩], [⟨3, 2, 1, false⟩], [⟨3, 3, 1, false⟩]]⟩,
  ⟨92, [[⟨4, 0, 1, false⟩], [⟨4, 1, 1, false⟩], [⟨4, 2, 1, false⟩], [⟨4, 3, 1, false⟩]]⟩,
  ⟨60, [[⟨5, 0, 1, false⟩], [⟨4, 3, 1, false⟩], [⟨5, 2, 1, false⟩], [⟨5, 3, 1, false⟩]]⟩,
  ⟨52, [[⟨6, 0, 1, false⟩], [⟨6, 1, 1, false⟩], [⟨6, 2, 1, false⟩], [⟨6, 3, 1, false⟩]]⟩]

/-- Part 0 of a window. -/
def iC0 : Prog isa :=
  .seq (.block (LanesK.genLinK mb iIn0 iOut0)) <|
  .seq (mulP) <|
  .seq (.block (LanesK.genLinK mb iIn1 iOut1)) <|
  .seq (mulP) <|
  .seq (.block (LanesK.genLinK mb iIn2 iOut2)) <|
  .seq (mulP) <|
  .block (LanesK.genLinK mb iIn3 iOut3)

/-- The chain's start. -/
def iniCode : Prog isa := iC0

end VG.Impl.Fe48.X86_64.P384ChainInit
