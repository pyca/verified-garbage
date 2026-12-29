module

public import VerifiedGarbage.Impl.Fe48.X86_64.P384LanesK
public import VerifiedGarbage.Impl.Fe48.X86_64.P384Ecdh
public import VerifiedGarbage.Impl.Fe48.X86_64.P384Sel
public import VerifiedGarbage.Impl.Ecdh.X86_64
public import VerifiedGarbage.Impl.Ecdsa.P384.X86_64

/-!
# P-384 on x86-64 with AVX512_IFMA: the comb's static of constants

The static `VG_P384_ECDH_IFMA` (`constsWords`): the products' constants and the lanes' masks, the six-base comb's
lookup rows, then the 512-bit products' constants, at `r10` for all of the comb's vector code
(`Impl/Fe48/X86_64/P384C6.lean`); and where the window keeps
its digits.

Nothing here is trusted or proved.
-/

@[expose] public section

namespace VG.Impl.Fe48.X86_64.P384EcdhWin

open VG VG.X86_64 VG.Impl.Weierstrass.X86_64

/-- The name of the static of the products' constants and the lanes' masks. -/
def constsName : String := "VG_P384_ECDH_IFMA"

/-- The six-base comb's lookup rows: word `i` is `2 ^ i`. -/
def selWords : List (BitVec 64) := (List.range 32).map fun i => BitVec.ofNat 64 (2 ^ i)

/-- Where the lookup rows start in the static. -/
def selOff : Nat := 8 * P384Plane.kwordsP.length

/-- Its words: the products' constants and the lanes' masks, the lookup rows, then the constants of the 512-bit
products (`P384N.zWords`). -/
def constsWords : List (BitVec 64) := P384Plane.kwordsP.map (BitVec.ofNat 64) ++ selWords ++ P384N.zWords.map (BitVec.ofNat 64)

/-- The table of constants of the functions that run the comb (`Artifact.consts`). -/
def ecdhConsts : List (String × List (BitVec 64)) := [(constsName, constsWords)]

/-- Where the table of bits starts for the digits: a byte before the window's, so that byte `t` of the digits' table
is the window's bit `t - 1`. -/
def WB : Nat := 3568

/-- Where the window keeps its digits, a byte a column (`P384C6.digits`). -/
def MK : Nat := 1408

end VG.Impl.Fe48.X86_64.P384EcdhWin
