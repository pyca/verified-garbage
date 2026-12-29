module

public import VerifiedGarbage.Impl.Weierstrass.AArch64.PubNaf
public import VerifiedGarbage.Impl.Ecdsa.Verify.AArch64
public import VerifiedGarbage.Impl.Ecdsa.Verify.AArch64.DigitCall
public import VerifiedGarbage.Impl.Ecdsa.P521.AArch64
public import VerifiedGarbage.Impl.Fe58.AArch64.P521
public import VerifiedGarbage.Impl.Weierstrass.AArch64.PubNafWide
public import VerifiedGarbage.Impl.Weierstrass.AArch64.P521Point
public import VerifiedGarbage.Impl.P521.GTable9
public import VerifiedGarbage.Impl.Weierstrass.TCombWords

@[expose] public section

namespace VG.Impl.Ecdsa.Verify.AArch64.P521Joint
open VG VG.AArch64 VG.Impl.Ecdsa.AArch64 VG.Impl.Ecdsa.Verify.AArch64
open VG.Impl.Mont VG.Impl.Mont.AArch64 VG.Impl.Weierstrass VG.Impl.Weierstrass.AArch64
open Jacobian

/-- Every other element, from the first. -/
def odds {α : Type} : List α → List α
  | a :: _ :: l => a :: odds l
  | l => l

/-- `[m]G` for odd `m` below 128, affine: the table of both the sum's methods. -/
def gpoints : List (List (Nat × Nat)) := [odds ((Impl.P521.p521G9.getD 0 []).take 128)]

/-- `gpoints`'s words, in Montgomery's form. -/
def gwords : List (BitVec 64) := tcombWords 9 p521.R p521.C.p gpoints

/-- The table that the code reads. -/
def consts : List (String × List (BitVec 64)) := [("VG_P521_GTAB", gwords)]

/-- The digits of both scalars, a word of sixteen bits for each position. -/
def DG : Nat := 1000

/-- Where the area is: past the digits. -/
def AT : Nat := 2112

/-- The word of the area, past its table, where registers are kept. -/
def WS : Nat := 459

/-- The fallback's points and temporaries, at the area's start, which holds nothing then. It has neither a base point nor a
table of its own: `P`, `tbl` and `neg` are not used. -/
def K : WinCfg :=
  { p521.winCfg ONEP ONEP with
    tbl := 4024, neg := p521.sl 44
    R := p521.pt 29 30 31, D := p521.pt 32 33 34, E := p521.pt 35 36 37,
    S := ⟨p521.sl AP, p521.sl BM, p521.sl 38, p521.sl 39, p521.sl 40, p521.sl 41, p521.sl 42, p521.sl 43⟩, bits := DG }

/-- The functions of the table's sums and differences. -/
def lin : WinCfg.LinFns := ⟨"vg_p521_add_mod_p", "vg_p521_sub_mod_p"⟩
/-- The body of `R = 2R`, its field operations calls (`linProg`, the link in lane 0 of `v28`): the doubling of
a fallback that is almost never run. -/
def doubleBody : Prog isa := WinCfg.linProg (some lin) K.M (P521.doubleOps K.S K.R K.R) .v28 0
/-- `R = 2R`. -/
def double : Prog isa := P521.callDouble "vg_p521_window_double" doubleBody
/-- `R = D + E`, with `E`'s `Z²` and `Z³` in `R.y` and `R.z`: one function for both of a step's additions. -/
def add : Prog isa := callDigits "vg_p521_window_add" (PubNaf.addC K lin double K.D K.E K.R) .v22

/-- The byte `b` of the digits' word at `x19`, in `x2`. -/
def word (b : Nat) : List Instr := [.add .x .x16 .x0 .x19, .add .x .x16 .x16 .x19, .ldrb .x2 .x16 (DG + b)]

/-- `v`'s digit, seven bits. -/
def readQ : List Instr := word 1 ++ [.lsr .x .x2 .x2 1]
/-- `u`'s, but for its sign. -/
def readG : List Instr := word 0
/-- Their signs, in `x3`. -/
def signQ : List Instr := word 1 ++ [.lsr .x .x3 .x2 7]
def signG : List Instr := word 1 ++ [.movz .x .x3 1 0, .logic .and .x .x3 .x3 .x2]

/-- The entry's number, half the digit's magnitude, in `x2`, for the sign in `x3`. -/
def index (m : BitVec 16) : List Instr :=
  [.movz .x .x4 0 0, .sub .x .x4 .x4 .x3, .lsr .x .x2 .x2 1, .logic .eor .x .x2 .x2 .x4, .movz .x .x4 m 0, .logic .and .x .x2 .x2 .x4]

/-- `v`'s entry, from the area's table, whose limbs become words. -/
def loadQ : Prog isa :=
  .seq (Fe58.AArch64.Area.near (.block (
    [.lsr .x .x3 .x2 6] ++ index 63 ++ [.movz .x .x16 144 0, .mul .x .x17 .x2 .x16, .add .x .x17 .x17 .x0, .addImm .x .x17 .x17 2520] ++
    Fe58.AArch64.ofT 0 16 ++ Fe58.AArch64.ofT 1 17 ++ Fe58.AArch64.words 16 18 ++ Fe58.AArch64.words 17 20)) WS AT) <|
  .block (Mont.AArch64.P521.add K.E.x (Fe58.AArch64.Area.at_ 18 AT) (Fe58.AArch64.Area.at_ 19 AT) ++
    Mont.AArch64.P521.add K.E.y (Fe58.AArch64.Area.at_ 20 AT) (Fe58.AArch64.Area.at_ 21 AT))

/-- `u`'s. -/
def loadG : Prog isa := .block (
  [.addImm .x .x5 .x2 0] ++ signG ++ [.addImm .x .x2 .x5 0] ++ index 127 ++
  [.movz .x .x3 144 0, .mul .x .x2 .x2 .x3, .adrSym .x16 "VG_P521_GTAB", .add .x .x16 .x16 .x2] ++
  (List.range 18).flatMap (fun i => [.ldr .x .x4 .x16 (8 * i), st .x4 (K.E.x + 8 * i)]))

/-- `R = R + [d]P` for a digit `d` of the words at `x19`, whose affine entry has `Z² = Z³ = 1`. -/
def digitA (read sign : List Instr) (load : Prog isa) : Prog isa :=
  .seq (.block read) <| .ite (.nonzero .x .x2)
    (.seq load <| .seq (.block sign) <|
      .seq (.ite (.nonzero .x .x3) (.block (VG.Impl.Mont.AArch64.sub K.M K.E.y K.zero K.E.y)) (.block [])) <|
      .seq (.block (copy 9 K.E.z (p521.sl ONEP) ++ copyPt 9 K.D K.R ++ copy 9 K.R.y (p521.sl ONEP) ++ copy 9 K.R.z (p521.sl ONEP))) add)
    (.block [])
def digitsBody : Prog isa := .seq (digitA readQ signQ loadQ) (digitA readG signG loadG)
/-- Both digits, as a function: `x30` in `v23`, which neither it nor the functions it calls write. -/
def digits : Prog isa :=
  .call "vg_ecdsa_p521_verify_digits" <|
    .seq (.block [.vop (.dup .d2 .v23 .x30)]) <| .seq digitsBody (.block [.umov .x .x30 .v23 0])
def step : Prog isa := .seq (.block [decCounter]) <| .seq double digits

/-- The sum by additions that are complete, from the digits and the table that are there, into the points' slots. -/
def points : Prog isa :=
  .seq (.block (infinity K K.R ++ [.movz .x .x19 521 0])) <|
  .seq digits <| .seq (.loop step (.nonzero .x .x19)) <| .seq (PubNaf.finish K) <|
  .block (copyPt 9 (p521.pt RX RY RZ) K.R)
end VG.Impl.Ecdsa.Verify.AArch64.P521Joint
