module

public import VerifiedGarbage.Impl.Fe48.X86_64.P384Tree
public import VerifiedGarbage.Impl.Fe48.X86_64.P384Comb
public import VerifiedGarbage.Impl.Fe48.X86_64.P384HComb
public import VerifiedGarbage.Impl.P384.HComb64Table
public import VerifiedGarbage.Impl.Weierstrass.TCombWords

/-!
# P-384 on x86-64 with AVX512_IFMA: the comb's tables and the conversion of its result

The tables of Hamburg's signed comb (`VG_P384_HCOMB64`) by columns of words, which the other implementations of `[k]G`
read too, and the conversion of the comb's result to Montgomery's form (`toR`), with the constants at `Comb.KC`.
-/

@[expose] public section

namespace VG.Impl.Fe48.X86_64.P384.Comb8

open VG VG.X86_64 VG.Impl.Mont VG.Impl.Mont.X86_64 VG.Impl.Weierstrass VG.Impl.Weierstrass.X86_64
open VG.Impl.Rsa.X86_64.CrtIfma (at_ vreg)

/-- `VG_P384_HCOMB64`: the tables by columns of words. -/
def words : List (BitVec 64) := tcombWordsCols 6 Impl.P384.hcomb64

/-- `R` from the result, `(x W, y W, W)`, each coordinate to Montgomery's form (`Comb.toR` converts only `Z`,
whose result has `1 / R` of it there). -/
def toR (M : Mod) : Prog isa :=
  .seq (.block (carI ++ save ST ++ vzOut ++ pack M 0 Comb.RX ++ pack M 1 Comb.RY ++
      pack M 2 Comb.RZ ++ setConst 6 Comb.DX (2 ^ 768 % Spec.P384.p)))
    (fprogB M [.mul Comb.RX Comb.RX Comb.DX, .mul Comb.RY Comb.RY Comb.DX, .mul Comb.RZ Comb.RZ Comb.DX])

end VG.Impl.Fe48.X86_64.P384.Comb8
