module

public import VerifiedGarbage.Impl.MlDsa.RISCV64.Verify.Verify
public import VerifiedGarbage.Impl.MlDsa.RISCV64.Arith
public import VerifiedGarbage.Impl.MlDsa.RISCV64.Round
public import VerifiedGarbage.Impl.MlDsa.RISCV64.Pack.Encode
public import VerifiedGarbage.Impl.MlDsa.RISCV64.Pack.Hint
public import VerifiedGarbage.Impl.MlDsa.RISCV64.Sample
public import VerifiedGarbage.Impl.MlDsa.RISCV64.PreparedKey.Entry

/-!
# ML-DSA verification on RISC-V, with this library's primitives

`verify` (`Verify.lean`) called with the RISC-V implementations of the
primitives it calls.
-/

@[expose] public section

namespace VG.Impl.MlDsa.RISCV64.Verify

open VG.RISCV64
open VG.Impl.MlDsa (KeyForm)

/-- The RISC-V implementations of the primitives verification calls. -/
def prims : Prims where
  ntt := Arith.ntt
  invNtt := Arith.nttInv
  mul := Arith.mul
  mulAdd := Arith.mulAdd
  sub := Arith.sub
  rejNtt := Sample.rejNTT
  ball := Sample.sampleInBall
  useHint := Round.useHint
  simpleBitPack := Pack.simpleBitPack
  bitUnpack := Pack.bitUnpack
  unpackT1 := Pack.unpackT1
  hintUnpack := Pack.hintBitUnpack
  normLt := Round.normLt

/-- `vg_mldsa44_verify_with_rows` -/
def withRows44 : Prog isa := verify prims Spec.MlDsa.mlDsa44
/-- `vg_mldsa65_verify_with_rows` -/
def withRows65 : Prog isa := verify prims Spec.MlDsa.mlDsa65
/-- `vg_mldsa87_verify_with_rows` -/
def withRows87 : Prog isa := verify prims Spec.MlDsa.mlDsa87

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

end VG.Impl.MlDsa.RISCV64.Verify
