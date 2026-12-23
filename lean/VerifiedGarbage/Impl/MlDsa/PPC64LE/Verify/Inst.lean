module

public import VerifiedGarbage.Impl.MlDsa.PPC64LE.Verify.Verify
public import VerifiedGarbage.Impl.MlDsa.PPC64LE.PreparedKey.Entry
public import VerifiedGarbage.Impl.MlDsa.PPC64LE.Arith
public import VerifiedGarbage.Impl.MlDsa.PPC64LE.VNttInv
public import VerifiedGarbage.Impl.MlDsa.PPC64LE.Round
public import VerifiedGarbage.Impl.MlDsa.PPC64LE.Pack.Encode
public import VerifiedGarbage.Impl.MlDsa.PPC64LE.Pack.Hint
public import VerifiedGarbage.Impl.MlDsa.PPC64LE.Sample.RejNtt
public import VerifiedGarbage.Impl.MlDsa.PPC64LE.Sample.Ball

/-!
# ML-DSA verification on PPC64LE, with this library's primitives

`withRows` (`Verify.lean`) called with the PPC64LE implementations of the
primitives it calls, the kernels `vg_mldsa*_verify_with_rows`, and the
entries calling them: `vg_mldsa*_verify` and `vg_mldsa*_verify_prepared_matrix`
(`PreparedKey/Entry.lean`).
-/

@[expose] public section

namespace VG.Impl.MlDsa.PPC64LE.Verify

open VG.PPC64LE
open VG.Impl.MlDsa (KeyForm)

/-- The PPC64LE implementations of the primitives verification calls. -/
def prims : Prims where
  ntt := VNtt.ntt
  invNtt := VNtt.nttInv
  mul := Arith.mul
  mulAdd := Arith.mulAdd
  sub := Arith.sub
  ball := Sample.sampleInBall
  useHint := Round.useHint
  simpleBitPack := Pack.simpleBitPack
  bitUnpack := Pack.bitUnpack
  unpackT1 := Pack.unpackT1
  hintUnpack := Pack.hintBitUnpack
  normLt := Round.normLt

/-- `vg_mldsa44_verify_with_rows` -/
def withRows44 : Prog isa := withRows prims Spec.MlDsa.mlDsa44
/-- `vg_mldsa65_verify_with_rows` -/
def withRows65 : Prog isa := withRows prims Spec.MlDsa.mlDsa65
/-- `vg_mldsa87_verify_with_rows` -/
def withRows87 : Prog isa := withRows prims Spec.MlDsa.mlDsa87

/-- `vg_mldsa44_verify` and `vg_mldsa44_verify_prepared_matrix`. -/
def verify44E (kf : KeyForm) : Prog isa :=
  PreparedKey.verifyEntry Spec.MlDsa.mlDsa44 "vg_mldsa44_verify_with_rows" withRows44 kf
/-- `vg_mldsa65_verify` and `vg_mldsa65_verify_prepared_matrix`. -/
def verify65E (kf : KeyForm) : Prog isa :=
  PreparedKey.verifyEntry Spec.MlDsa.mlDsa65 "vg_mldsa65_verify_with_rows" withRows65 kf
/-- `vg_mldsa87_verify` and `vg_mldsa87_verify_prepared_matrix`. -/
def verify87E (kf : KeyForm) : Prog isa :=
  PreparedKey.verifyEntry Spec.MlDsa.mlDsa87 "vg_mldsa87_verify_with_rows" withRows87 kf

/-- `vg_mldsa44_verify` -/
def verify44 : Prog isa := verify44E .encoded
/-- `vg_mldsa65_verify` -/
def verify65 : Prog isa := verify65E .encoded
/-- `vg_mldsa87_verify` -/
def verify87 : Prog isa := verify87E .encoded

end VG.Impl.MlDsa.PPC64LE.Verify
