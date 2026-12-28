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
open VG.Impl.Ecdh.AArch64.P521Window (table part)
open VG.Impl.Fe58.AArch64.Area (at_ near)

/-- The digits of both scalars. -/
def prep : Prog isa := .seq (PubNafWide.prep9 P521Joint.K (p521Compact.sl U)) (PubNafWide.prepP P521Joint.K (p521Compact.sl V))

/-- Where `r` and the flag wait while the area is where their slots are. -/
def R' : Nat := p521Compact.sl EXPP
def FLAG' : Nat := 2048

/-- The inversion's input, and where the table's data wait that are where the inversion's function works (byte, waiting byte and
length in 32 bytes): in the area's first slots, which hold nothing then. -/
def ZI : Nat := at_ 2 P521Joint.AT
def lent : List (Nat × Nat × Nat) := [(3544, 2336, 1), (4024, 2368, 1), (4632, 2400, 4)]

open VG.Impl.Ecdh.AArch64.P521Window (move)

def invert : Prog isa :=
  .seq (.block (lent.flatMap fun (a, d, k) => move d a k)) <|
  .seq (p521Compact.invShared p521Compact.MP' p521Compact.C.p ZI) (.block (lent.flatMap fun (a, d, k) => move a d k))

/-- The sum's `Z`, apart from the digits, and whether it is zero. -/
def sumZ : List Instr := Mont.AArch64.P521.add ZI (at_ 20 P521Joint.AT) (at_ 21 P521Joint.AT) ++ zeroMask 9 ZI

/-- The sum. -/
def sum : List Instr :=
  Mont.AArch64.P521.add (p521Compact.sl RX) (at_ 16 P521Joint.AT) (at_ 17 P521Joint.AT) ++ Mont.AArch64.P521.add (p521Compact.sl RY) (at_ 18 P521Joint.AT) (at_ 19 P521Joint.AT) ++
    copy 9 (p521Compact.sl RZ) ZI

/-- The sum's fallback, as a function: `x30` in `v21`, which neither it nor the functions it calls write. -/
def slow : Prog isa :=
  .call "vg_p521_verify_slow" <|
    .seq (.block [.vop (.dup .d2 .v21 .x30)]) <| .seq P521Joint.points (.block [.umov .x .x30 .v21 0])

/-- Both scalars' digits and the table, as a function: `x30` in `v25`, which neither it nor the functions it
calls write. -/
def tablePrep : Prog isa :=
  .call "vg_p521_verify_table58" <|
    .seq (.block [.vop (.dup .d2 .v25 .x30)]) <| .seq (.seq prep (.seq
      (.block (copy 9 R' (p521Compact.sl Impl.Ecdsa.AArch64.K) ++ copy 1 FLAG' (p521Compact.sl FLAG)))
      (table p521Compact 8 P521Joint.WS P521Joint.AT invert ZI))) (.block [.umov .x .x30 .v25 0])

/-- The sum. -/
def points : Prog isa :=
  .seq tablePrep <| .seq (near (.seq (Fe58.AArch64.tbackL 8) Fe58.AArch64.jmult) P521Joint.WS P521Joint.AT) <| .seq (.block sumZ) <|
  .seq (.ite (.nonzero .x .x2) slow (.block sum)) <|
  .block (copy 9 (p521Compact.sl Impl.Ecdsa.AArch64.K) R' ++ copy 1 (p521Compact.sl FLAG) FLAG')

/-- What comes before the sum: the checks of the key and the signature, and both scalars. -/
def before : Prog isa :=
  .seq (.block (Cfg.args p521Compact)) <| .seq (VG.Impl.Ecdh.AArch64.Cfg.prefixWith p521Compact (some D)) <|
  .seq (.block (Cfg.loadS p521Compact)) <| .seq (.block (VG.Impl.Ecdh.AArch64.Cfg.peer p521Compact)) <|
  .seq (VG.Impl.Ecdh.AArch64.Cfg.validate p521Compact) <|
  .seq (Cfg.scalars p521Compact) <| .seq p521Compact.nPow <| .seq (Cfg.uv p521Compact) (.block [])

/-- The verification; what comes before and after the sum are functions. -/
def verify : Prog isa :=
  .seq (part "vg_p521_verify_scalars" before) <| .seq points (part "vg_p521_verify_final" (Cfg.tail p521Compact))

end VG.Impl.Ecdsa.Verify.AArch64.P521Limbs
