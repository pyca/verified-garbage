module

public import VerifiedGarbage.Impl.Ecdh.P384.AArch64
public import VerifiedGarbage.Impl.P384.AArch64.Joint
public import VerifiedGarbage.Impl.P384.GTable9
public import VerifiedGarbage.Impl.Weierstrass.AArch64.PubNafWide
public import VerifiedGarbage.Impl.Ecdsa.Verify.AArch64

/-! # ECDSA verification over P-384 on AArch64: one loop for `[u]G + [v]Q`

`Impl/P384/AArch64/Joint.lean`, past the digits, with
ECDH's table of eight affine points for `Q` and the static `VG_P384_GTAB` for
`G`. Their digits, the width-five NAF of `v` and the width-eight one of `u`, are
right after the caller's slots, where the table's inversion worked before. -/

@[expose] public section

namespace VG.Impl.Ecdsa.Verify.AArch64.P384Joint

open VG VG.AArch64 VG.Impl.Ecdsa.AArch64 VG.Impl.Ecdsa.Verify.AArch64
open VG.Impl.Weierstrass VG.Impl.Weierstrass.AArch64
open VG.Impl.Ecdh.AArch64 (PX PY)
open VG.Impl.Ecdh.AArch64.P384Window (at_ table)
open VG.Impl.Fe58.AArch64.Area (near)

/-- Every other element, from the first. -/
def odds {α : Type} : List α → List α
  | a :: _ :: l => a :: odds l
  | l => l

/-- `[m]G` for odd `m` below 128, affine. -/
def gpoints : List (List (Nat × Nat)) := [odds ((Impl.P384.p384G9.getD 0 []).take 128)]

/-- `gpoints`'s words. -/
def gwords : List (BitVec 64) := tcombWords 6 1 p384.C.p gpoints

/-- The tables that the code reads. -/
def consts : List (String × List (BitVec 64)) := [("VG_P384_GTAB", gwords)]

/-- Where the area is: past the digits. -/
def areaV : Nat := 3392

/-- Where the recoding of `v` puts its digits. -/
def K : WinCfg := {Cfg.winCfg p384 PX PY with bits := 2224}

/-- Where that of `u` puts its own, as words: past `v`'s and below the area. -/
def KG : WinCfg := {K with bits := 2616}

/-- The digits of both scalars. -/
def prep : Prog isa := .seq (PubNafWide.prep8 KG (p384.sl U)) (PubNaf.prep K (p384.sl V))

def points : Prog isa :=
  .seq (table areaV p384) <| .seq prep <| .seq (near (.seq P384.AArch64.tback P384.AArch64.jmult) 288 areaV) <|
  .block (copy 6 (p384.sl RX) (at_ areaV 0) ++ copy 6 (p384.sl RY) (at_ areaV 1) ++ copy 6 (p384.sl RZ) (at_ areaV 2))

def verify : Prog isa :=
  .seq (.block (Cfg.args p384)) <| .seq (VG.Impl.Ecdh.AArch64.Cfg.prefixWith p384 (some D)) <|
  .seq (.block (Cfg.loadS p384)) <| .seq (.block (VG.Impl.Ecdh.AArch64.Cfg.peer p384)) <|
  .seq (VG.Impl.Ecdh.AArch64.Cfg.validate p384) <|
  .seq (Cfg.scalars p384) <| .seq p384.nPow <| .seq (Cfg.uv p384) <| .seq points (Cfg.tail p384)

end VG.Impl.Ecdsa.Verify.AArch64.P384Joint
