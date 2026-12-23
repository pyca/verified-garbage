module

public import VerifiedGarbage.Impl.MlDsa.PPC64LE.Sign.Sign
public import VerifiedGarbage.Impl.MlDsa.PPC64LE.PreparedKey.Entry
public import VerifiedGarbage.Impl.MlDsa.PPC64LE.Arith
public import VerifiedGarbage.Impl.MlDsa.PPC64LE.VNttInv
public import VerifiedGarbage.Impl.MlDsa.PPC64LE.Round
public import VerifiedGarbage.Impl.MlDsa.PPC64LE.Pack.Encode
public import VerifiedGarbage.Impl.MlDsa.PPC64LE.Pack.Hint
public import VerifiedGarbage.Impl.MlDsa.PPC64LE.Sample.RejNtt
public import VerifiedGarbage.Impl.MlDsa.PPC64LE.Sample.ExpandMask
public import VerifiedGarbage.Impl.MlDsa.PPC64LE.Sample.Ball

/-!
# ML-DSA signing on PPC64LE, with this library's primitives

`withRows` (`Sign.lean`) called with the PPC64LE implementations of the
primitives it calls, the kernels `vg_mldsa*_sign_with_rows`, and the
entries calling them: `vg_mldsa*_sign` and `vg_mldsa*_sign_prepared_matrix`
(`PreparedKey/Entry.lean`).
-/

@[expose] public section

namespace VG.Impl.MlDsa.PPC64LE.Sign

open VG.PPC64LE
open VG.Impl.MlDsa (KeyForm)

/-- The PPC64LE implementations of the primitives signing calls. -/
def prims : Prims where
  ntt := VNtt.ntt
  invNtt := VNtt.nttInv
  mul := Arith.mul
  mulAdd := Arith.mulAdd
  add := Arith.add
  sub := Arith.sub
  expandMask := Sample.expandMask
  ball := Sample.sampleInBall
  highBits := Round.highBits
  lowBits := Round.lowBits
  normLt := Round.normLt
  makeHint := Round.makeHint
  simpleBitPack := Pack.simpleBitPack
  bitPack := Pack.bitPack
  bitUnpack := Pack.bitUnpack
  hintBitPack := Pack.hintBitPack

/-- `vg_mldsa44_sign_with_rows` -/
def withRows44 : Prog isa := withRows prims Spec.MlDsa.mlDsa44
/-- `vg_mldsa65_sign_with_rows` -/
def withRows65 : Prog isa := withRows prims Spec.MlDsa.mlDsa65
/-- `vg_mldsa87_sign_with_rows` -/
def withRows87 : Prog isa := withRows prims Spec.MlDsa.mlDsa87

/-- `vg_mldsa44_sign` and `vg_mldsa44_sign_prepared_matrix`. -/
def sign44E (kf : KeyForm) : Prog isa :=
  PreparedKey.signEntry Spec.MlDsa.mlDsa44 "vg_mldsa44_sign_with_rows" withRows44 kf
/-- `vg_mldsa65_sign` and `vg_mldsa65_sign_prepared_matrix`. -/
def sign65E (kf : KeyForm) : Prog isa :=
  PreparedKey.signEntry Spec.MlDsa.mlDsa65 "vg_mldsa65_sign_with_rows" withRows65 kf
/-- `vg_mldsa87_sign` and `vg_mldsa87_sign_prepared_matrix`. -/
def sign87E (kf : KeyForm) : Prog isa :=
  PreparedKey.signEntry Spec.MlDsa.mlDsa87 "vg_mldsa87_sign_with_rows" withRows87 kf

/-- `vg_mldsa44_sign` -/
def sign44 : Prog isa := sign44E .encoded
/-- `vg_mldsa65_sign` -/
def sign65 : Prog isa := sign65E .encoded
/-- `vg_mldsa87_sign` -/
def sign87 : Prog isa := sign87E .encoded

end VG.Impl.MlDsa.PPC64LE.Sign
