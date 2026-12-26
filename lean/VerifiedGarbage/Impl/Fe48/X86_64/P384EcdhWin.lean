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

/-- The six-base comb's lookup rows: word `i` is `2 ^ i`. -/
def selWords : List (BitVec 64) := (List.range 32).map fun i => BitVec.ofNat 64 (2 ^ i)

/-- Where the lookup rows start in the static. -/
def selOff : Nat := 8 * P384Plane.kwordsP.length

/-- Its words: the products' constants and the lanes' masks, then the lookup rows. -/
def constsWords : List (BitVec 64) := P384Plane.kwordsP.map (BitVec.ofNat 64) ++ selWords

/-- The table of constants of the functions that run the comb (`Artifact.consts`). -/
def ecdhConsts : List (String × List (BitVec 64)) := [(constsName, constsWords)]

/-- Where the table of bits starts for the digits: a byte before the window's, so that byte `t` of the digits' table
is the window's bit `t - 1`. -/
def WB : Nat := 3568

/-- Where the digits' masks go (`P384ChainLoop.DM`). -/
def MK : Nat := 1408

/-- The name of the static of the curve's constants the chain overwrites. -/
def fixName : String := "VG_P384_ECDH_FIX"

/-- Word `i` of `v`. -/
def wordN (v i : Nat) : BitVec 64 := BitVec.ofNat 64 (v / 2 ^ (64 * i))

/-- The six words of `v`. -/
def w6 (v : Nat) : List (BitVec 64) := [wordN v 0, wordN v 1, wordN v 2, wordN v 3, wordN v 4, wordN v 5]

/-- The bytes `[384, 640)` of the working space as the exchange keeps them: the last two words of `a`, then `3 b`, the
base point and the two constants modulo `n`, in Montgomery's form (`Cfg.mont`), as `Fixed` states them. -/
def fixWords : List (BitVec 64) :=
  let c := VG.Impl.Ecdsa.X86_64.p384x
  [wordN (c.mont c.C.a) 4, wordN (c.mont c.C.a) 5] ++ w6 (c.mont (3 * c.C.b)) ++ w6 (c.mont c.C.gx) ++
    w6 (c.mont c.C.gy) ++ w6 (2 ^ (64 * c.n) * 2 ^ (64 * c.n) % c.C.n) ++ w6 (2 ^ (64 * c.n) % c.C.n)

/-- Put them back, from the static `fixName`, after the chain, which uses those bytes. -/
def restore : List Instr :=
  [.leaSym .r11 fixName] ++
  (List.range 8).map (fun (j : Nat) => .vmovdquTbl ([XReg.xmm0, .xmm1, .xmm2, .xmm3, .xmm4, .xmm5, .xmm6, .xmm7].getD j .xmm0) { base := .r11, disp := ((32 * j : Nat) : Int) }
    fixName fixWords) ++
  [.lea .r11 { base := .rdi, disp := 384 }] ++
  (List.range 8).map fun j => .evStore (Rsa.X86_64.CrtIfma.at_ .r11 (32 * j)) (Rsa.X86_64.CrtIfma.vreg j)

/-- `[k]P` into `R` in projective coordinates and Montgomery's form, for the window's table of bits and `P` at
`K.P`. `out` is kept in `rsi` from the start, before the digits, until the vector code ends (`vzOut` brings it
back to `xmm10`). -/
def combWin (K : JacWinCfg) : Prog isa :=
  .seq (.block [.movqR .rsi .xmm10]) <| .seq (P384Sel.digits WB MK) <|
  .seq (.block ([.leaSym .r10 constsName] ++ P384Ecdh.cLo ++ P384Ecdh.cHi ++
    P384Ecdh.entryP K.P.x K.P.y ++ LanesK.kInit)) <|
  .seq P384Plane.plane <| .seq P384Odd.oddCode <| .seq P384ChainLoop.chain <| .seq (.block P384Ecdh.cExit) <|
  .seq P384ChainExit.exitCode <|
  .block (restore ++ vzOut ++ P384.pack K.M 0 K.R.x ++ P384.pack K.M 1 K.R.y ++ P384.pack K.M 2 K.R.z)

end VG.Impl.Fe48.X86_64.P384EcdhWin

namespace VG.Impl.Ecdh.X86_64

open VG.X86_64 VG.Impl.Ecdsa.X86_64

/-- `[d]P` for P-384 by the run-time comb in vectors. -/
def mulQP384Comb (c : Cfg := p384x) : Prog isa :=
  .seq (.block (Cfg.maskK c)) <| .seq (Cfg.jwinPrepO c (2 ^ 384)) <|
  .seq (Impl.Fe48.X86_64.P384EcdhWin.combWin (Cfg.jwinCfgO c)) (.block (Cfg.fixSign c))

end VG.Impl.Ecdh.X86_64
