module

public import VerifiedGarbage.Impl.Fe48.X86_64.P384C6
public import VerifiedGarbage.Impl.Fe48.X86_64.P384ZCode

/-!
# P-384 on x86-64 with AVX512_IFMA: the six-base comb with 512-bit products in its doublings

The comb of `P384C6.lean` whose plane's doublings multiply by `P384Z.mulZI` (each product's columns in the two
halves of `zmm` registers), for the cores where that is faster (AMD Zen 5). Only the plane's loop is code of its
own: the comb's set-up, entry and all that follows the plane are the functions `P384C6.combWinG` and
`P384C6.planeG` call.

Nothing here is trusted or proved.
-/

@[expose] public section

namespace VG.Impl.Fe48.X86_64.P384C6Z

open VG VG.X86_64

/-- `mulZI` as a call. -/
def mulZP : Prog isa := .call "vg_p384_mulni_zmm" (.block P384Z.mulZI)

/-- The plane's doubling (`P384Plane.dblCode`) with `mulZI`. -/
def dblCodeZ : Prog isa :=
  .seq (.block (P384Plane.lin1 P384Plane.pS P384Plane.pB))
    (.seq mulZP (.seq (.block (P384Plane.lin2 P384Plane.pS P384Plane.pB)) mulZP))

/-- The doubling as a call. -/
def dblPZ : Prog isa := .call "vg_p384_plane_dbl_zmm" dblCodeZ

/-- The plane's phase with these doublings. -/
def planeZ : Prog isa := P384C6.planeG dblPZ

end VG.Impl.Fe48.X86_64.P384C6Z
