module

public import VerifiedGarbage.Impl.Ecdh.P521.AArch64.Window
public import VerifiedGarbage.Impl.Ecdsa.Verify.AArch64.P521Joint
public import VerifiedGarbage.Impl.Fe58.AArch64.P521Joint

/-! # P-521 verification's `[u]G + [v]Q` in nine 58-bit limbs

`Impl/Fe58/AArch64/P521Joint.lean`, on the second half of the working space, as
`Impl/Ecdh/P521/AArch64/Window.lean`. Its additions are those of distinct
points. If two were equal or opposite, the result's `Z` is zero, as it is for a
sum of infinity, and `P521Joint.points` computes the sum instead. -/

@[expose] public section

namespace VG.Impl.Ecdsa.Verify.AArch64.P521Limbs

open VG VG.AArch64 VG.Impl.Ecdsa.AArch64 VG.Impl.Ecdsa.Verify.AArch64
open VG.Impl.Mont VG.Impl.Weierstrass VG.Impl.Weierstrass.AArch64
open VG.Impl.Ecdh.AArch64.P521Window (table)
open VG.Impl.Fe58.AArch64.Area (at_ near)

/-- Where the recoding of `v` puts its digits: in the table of bits. -/
def K : WinCfg := {P521Joint.K with bits := 3304}

/-- Where that of `u` puts its own, as words: over `RX` and the slots after it. -/
def KG : WinCfg := {P521Joint.K with bits := 1072}

/-- The digits of both scalars. -/
def prep : Prog isa := .seq (PubNafWide.prep9 KG (p521.sl U)) (PubNaf.prep K (p521.sl V))

/-- The sum, and whether its `Z` is zero. -/
def sum : List Instr :=
  Mont.AArch64.P521.add (p521.sl RX) (at_ 16) (at_ 17) ++ Mont.AArch64.P521.add (p521.sl RY) (at_ 18) (at_ 19) ++
    Mont.AArch64.P521.add (p521.sl RZ) (at_ 20) (at_ 21) ++ zeroMask 9 (p521.sl RZ)

/-- The sum's fallback, which both variants call: `x30` in `v21`, which neither it nor the functions it calls write. -/
def slow : Prog isa :=
  .call "vg_p521_verify_slow" <|
    .seq (.block [.vop (.dup .d2 .v21 .x30)]) <| .seq P521Joint.points (.block [.umov .x .x30 .v21 0])

/-- The table and both scalars' digits, which both variants call: `x30` in `v25`, which neither it nor the functions it
calls write. -/
def tablePrep : Prog isa :=
  .call "vg_p521_verify_table58" <|
    .seq (.block [.vop (.dup .d2 .v25 .x30)]) <| .seq (.seq (table p521) prep) (.block [.umov .x .x30 .v25 0])

/-- The sum, its doublings `dbl` and its mixed additions `madd`. -/
def points (dbl : Prog isa := Fe58.AArch64.dbl1) (madd : Prog isa := Fe58.AArch64.maddF) : Prog isa :=
  .seq tablePrep <| .seq (near (.seq (Fe58.AArch64.tbackL 8) (Fe58.AArch64.jmult dbl madd))) <| .seq (.block sum) <|
  .ite (.nonzero .x .x2) slow (.block [])

/-- What both variants run between the key's check and the sum: the checks of `r` and `s`, `s⁻¹`, and
the scalars `u` and `v`. -/
def frontBody : Prog isa :=
  .seq (Cfg.scalars p521) <| .seq p521.nPow <| .seq (Cfg.uv p521) (.block [])

/-- `frontBody`, which both variants call: `x30` in `v27`, which neither it nor the functions it calls
write. The caller's own link is in the working space, from which the final check restores it. -/
def front : Prog isa :=
  .call "vg_p521_verify_front" <|
    .seq (.block [.vop (.dup .d2 .v27 .x30)]) <| .seq frontBody (.block [.umov .x .x30 .v27 0])

/-- What both variants run after the sum: `x = rZ` and `x = (r+n)Z` as two differences in field Montgomery form. -/
def backBody : Prog isa :=
  .seq (.block (Cfg.projectivePrepare p521)) <|
  .seq (Cfg.projectiveConvert p521) (fprogB p521.MP' (Cfg.projectiveOps p521.sl) true)

/-- `backBody` as a function both variants call: `x30` in `v27`, which neither it nor the functions it calls write. -/
def back : Prog isa :=
  .call "vg_p521_verify_back" <|
    .seq (.block [.vop (.dup .d2 .v27 .x30)]) <| .seq backBody (.block [.umov .x .x30 .v27 0])

/-- `Cfg.tail p521` with its arithmetic called. -/
def tail : Prog isa := .seq back (.block (Cfg.projectiveChecks p521))

/-- The verification, its doublings `dbl` and its mixed additions `madd`. -/
def verify (dbl : Prog isa := Fe58.AArch64.dbl1) (madd : Prog isa := Fe58.AArch64.maddF) : Prog isa :=
  .seq (.block (Cfg.args p521)) <| .seq (VG.Impl.Ecdh.AArch64.Cfg.prefixWith p521 (some D)) <|
  .seq (.block (Cfg.loadS p521)) <| .seq (.block (VG.Impl.Ecdh.AArch64.Cfg.peer p521)) <|
  .seq (VG.Impl.Ecdh.AArch64.Cfg.validate p521) <|
  .seq front <| .seq (points dbl madd) tail

end VG.Impl.Ecdsa.Verify.AArch64.P521Limbs
