module

public import VerifiedGarbage.Impl.Ecdsa.Verify.AArch64.PackedNaf
public import VerifiedGarbage.Impl.Ecdsa.Verify.AArch64.DigitCall
public import VerifiedGarbage.Impl.Ecdsa.P521.AArch64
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

/-- `[m]G` for odd `m` below 256, affine: the table of both the sum's methods. -/
def gpoints : List (List (Nat × Nat)) := [odds (Impl.P521.p521G9.getD 0 [])]

/-- `gpoints`'s words, in Montgomery's form. -/
def gwords : List (BitVec 64) := tcombWords 9 p521.R p521.C.p gpoints

/-- The table that the code reads. -/
def consts : List (String × List (BitVec 64)) := [("VG_P521_GTAB", gwords)]

def K : WinCfg := Cfg.packedNafQ p521
def KG : WinCfg := {K with bits := slot 9 45}
def prep7 : Prog isa := PubNafWide.prep KG (p521.sl U) 7

def fixedLoad : List Instr :=
 Naf.digitIndex ++ [.subImm .x .x2 .x2 1,.movz .x .x3 144 0,
 .mul .x .x2 .x2 .x3,.adrSym .x16 "VG_P521_GTAB",.add .x .x16 .x16 .x2] ++
 (List.range 18).flatMap (fun i => [.ldr .x .x4 .x16 (8*i),st .x4 (K.E.x+8*i)]) ++
 copy 9 K.E.z (p521.sl ONEP)
def fixedEntry : Prog isa := .seq (.block fixedLoad) <|
 .seq (.block (Naf.signRead KG)) <|
 .ite (.nonzero .x .x3) (.block (VG.Impl.Mont.AArch64.sub K.M K.E.y K.zero K.E.y)) (.block [])
/-- The functions of the table's sums and differences. -/
def lin : WinCfg.LinFns := ⟨"vg_p521_add_mod_p", "vg_p521_sub_mod_p"⟩
/-- The body of `R = 2R`, its field operations calls (`linProg`, the link in lane 0 of `v28`): the doubling of
a fallback that is almost never run. -/
def doubleBody : Prog isa := WinCfg.linProg (some lin) K.M (P521.doubleOps K.S K.R K.R) .v28 0
/-- `R = 2R`. -/
def double : Prog isa := P521.callDouble "vg_p521_window_double" doubleBody
/-- `R = D + E`, with `E`'s `Z²` and `Z³` in `R.y` and `R.z`: one function for both of a step's additions. -/
def add : Prog isa := callDigits "vg_p521_window_add" (PubNaf.addC K lin double K.D K.E K.R) .v22
/-- `R = R + [d]G` for the digit `d` at `x19`, whose affine entry has `Z² = Z³ = 1`. -/
def fixedDigit : Prog isa := .seq (.block (Naf.digitRead KG)) <|
 .ite (.nonzero .x .x2)
  (.seq fixedEntry <| .seq (.block (copyPt 9 K.D K.R)) <|
   .seq (.block (copy 9 K.R.y (p521.sl ONEP))) <| .seq (.block (copy 9 K.R.z (p521.sl ONEP))) add) (.block [])
def digitsBody : Prog isa := .seq (PubNaf.digitR K add) fixedDigit
def digits : Prog isa := callDigits "vg_ecdsa_p521_verify_digits" digitsBody
def step : Prog isa := .seq (.block [decCounter]) <|
 .seq double digits
def window : Prog isa :=
 .seq (PubNaf.table K (some lin)) <| .seq (PubNaf.cache K) <|
 .seq (.block (infinity K K.R ++ [.movz .x .x19 521 0])) <|
 .seq digits <| .seq (.loop step (.nonzero .x .x19)) (PubNaf.finish K)
def points : Prog isa := .seq prep7 <| .seq (PubNaf.prep K (p521.sl V)) window
end VG.Impl.Ecdsa.Verify.AArch64.P521Joint
