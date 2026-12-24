module

public import VerifiedGarbage.Impl.Fe48.X86_64.P384LanesK
public import VerifiedGarbage.Impl.Fe48.X86_64.P384Ecdh
public import VerifiedGarbage.Impl.Fe48.X86_64.P384Sel
public import VerifiedGarbage.Impl.Fe48.X86_64.P384ChainLoop
public import VerifiedGarbage.Impl.Fe48.X86_64.P384ChainExit
public import VerifiedGarbage.Impl.Ecdh.X86_64
public import VerifiedGarbage.Impl.Ecdsa.P384.X86_64

/-!
# P-384 on x86-64 with AVX512_IFMA: `[k]P` by the run-time comb

The window of the odd scalar method (`Cfg.jwinPrepO` with the constant `32^J - 1 + 2^384`, so that the table of bits
holds `(k + 2^384 - 1) / 2`): the digits' masks from the table of bits, the comb's constants and the point as elements,
the slope plane's doublings and the odd tables, the chain of column groups and windows, its end, and the result packed
into Montgomery words at `R`. The products' constants and the lanes' masks are the static `VG_P384_ECDH_IFMA`
(`consts`), at `r10` for all of the vector code.

Nothing here is trusted or proved.
-/

@[expose] public section

namespace VG.Impl.Fe48.X86_64.P384EcdhWin

open VG VG.X86_64 VG.Impl.Weierstrass.X86_64

/-- The name of the static of the products' constants and the lanes' masks. -/
def constsName : String := "VG_P384_ECDH_IFMA"

/-- Its words. -/
def constsWords : List (BitVec 64) := P384Plane.kwordsP.map (BitVec.ofNat 64)

/-- Where the table of bits starts for the digits: a byte before the window's, so that byte `t` of the digits' table
is the window's bit `t - 1`. -/
def WB : Nat := 3568

/-- Where the digits' masks go (`P384ChainLoop.DM`). -/
def MK : Nat := 1408

/-- `[k]P` into `R` in projective coordinates and Montgomery's form, for the window's table of bits and `P` at
`K.P`. `out` is kept in `rsi` while the vector code runs (`vzOut` brings it back to `xmm10`). -/
def combWin (K : JacWinCfg) : Prog isa :=
  .seq (P384Sel.digits WB MK) <|
  .seq (.block ([.movqR .rsi .xmm10, .leaSym .r10 constsName] ++ LanesK.kInit ++ P384Ecdh.cLo ++ P384Ecdh.cHi ++
    P384Ecdh.entryP K.P.x K.P.y)) <|
  .seq P384Plane.plane <| .seq P384Odd.oddCode <| .seq P384ChainLoop.chain <| .seq (.block P384Ecdh.cExit) <|
  .seq P384ChainExit.exitCode <|
  .block (vzOut ++ P384.pack K.M 0 K.R.x ++ P384.pack K.M 1 K.R.y ++ P384.pack K.M 2 K.R.z)

end VG.Impl.Fe48.X86_64.P384EcdhWin

namespace VG.Impl.Ecdh.X86_64

open VG.X86_64 VG.Impl.Ecdsa.X86_64

/-- `[d]P` for P-384 by the run-time comb in vectors. -/
def mulQP384Comb (c : Cfg := p384x) : Prog isa :=
  .seq (.block (Cfg.maskK c)) <| .seq (Cfg.jwinPrepO c (2 ^ 384)) <|
  .seq (Impl.Fe48.X86_64.P384EcdhWin.combWin (Cfg.jwinCfgO c)) (.block (Cfg.fixSign c))

end VG.Impl.Ecdh.X86_64
