module

public import VerifiedGarbage.Impl.Fe48.X86_64.Comb
public import VerifiedGarbage.Impl.Fe48.X86_64.P521Joint

/-!
# P-521 on x86-64 with AVX512_IFMA: the comb's working space

The working space and the products of `[k]G` in vectors (`P521.lean`), which
the signed comb (`P521HComb.lean`) uses.
-/

@[expose] public section

namespace VG.Impl.Fe48.X86_64.P521.Comb

open VG.Impl.Rsa.X86_64.CrtIfma (at_)
open VG VG.X86_64 VG.Impl.Mont VG.Impl.Mont.X86_64 VG.Impl.Weierstrass VG.Impl.Weierstrass.X86_64
open VG.Impl.Fe48.X86_64.Comb

/-! ## The working space

The constants; the entry selected; the scalar's words (`P521HComb.lean`); `1`, for the accumulators; and the four
entries from which the entry is selected. -/

def KC : Nat := 2560
def EN : Nat := 2880
def KD : Nat := 3024
def RI : Nat := 3104
def E4 : Nat := 7232

/-! ## The products -/

/-- Products of two vectors in each half. -/
def mul8 : Prog isa := .call "vg_p521_mul8_ifma" (.block (car2Z ++ mulZ))

end VG.Impl.Fe48.X86_64.P521.Comb
