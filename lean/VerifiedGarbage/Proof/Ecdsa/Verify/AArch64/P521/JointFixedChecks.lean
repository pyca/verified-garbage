module
public import VerifiedGarbage.Proof.Framework.AArch64.TaintSym
public import VerifiedGarbage.Impl.Ecdsa.Verify.AArch64.P521Joint
public import VerifiedGarbage.Proof.Weierstrass.AArch64.JacAddTiming
import VerifiedGarbage.Proof.Weierstrass.AArch64.Forward.P256Bounds
import VerifiedGarbage.Proof.Weierstrass.AArch64.Forward.Snapshot
import VerifiedGarbage.Proof.Weierstrass.AArch64.TComb
import VerifiedGarbage.Proof.Weierstrass.AArch64.WindowBase
meta import VerifiedGarbage.Proof.Framework.AArch64.TaintSym
meta import VerifiedGarbage.Impl.Ecdsa.Verify.AArch64.P521Joint
meta import VerifiedGarbage.Proof.Weierstrass.AArch64.JacAddTiming
meta import VerifiedGarbage.Proof.Weierstrass.AArch64.Forward.P256Bounds
meta import VerifiedGarbage.Proof.Weierstrass.AArch64.Forward.Snapshot
meta import VerifiedGarbage.Proof.Weierstrass.AArch64.TComb
meta import VerifiedGarbage.Proof.Weierstrass.AArch64.WindowBase
@[expose] public section
namespace VG.Proof.Ecdsa.Verify.AArch64.P521.Joint
open VG VG.AArch64 VG.Impl.Weierstrass.AArch64 VG.Impl.Ecdsa.Verify.AArch64
open VG.Proof.Weierstrass.AArch64

theorem fixedLookup_ct : ConstantTime isa (fun _ => True)
 (Taint.AgreeS ["VG_P521_GTAB"] (Taint.ofRegs [.x0,.x2])) (.block P521Joint.fixedLoad) :=
 VG.Taint.constantTime (A:=taintS ["VG_P521_GTAB"]) (Taint.ofRegs [.x0,.x2])
 (fun _ _ _ _ h=>h) (by taint_decide)

theorem fixedRead_ct : ConstantTime isa (fun _ => True)
 (AArch64.Taint.Agree (Taint.ofRegs [.x0,.x19])) (.block (Naf.digitRead P521Joint.KG)) :=
 VG.Taint.constantTime (A:=taint) (Taint.ofRegs [.x0,.x19]) (fun _ _ _ _ h=>h) (by taint_decide)

theorem fixedSign_ct : ConstantTime isa (fun _ => True)
 (AArch64.Taint.Agree (Taint.ofRegs [.x0,.x19])) (.block (Naf.signRead P521Joint.KG)) :=
 VG.Taint.constantTime (A:=taint) (Taint.ofRegs [.x0,.x19]) (fun _ _ _ _ h=>h) (by taint_decide)

theorem fixedNeg_ct : FieldCT (.block (Impl.Mont.AArch64.sub P521Joint.K.M P521Joint.K.E.y P521Joint.K.zero P521Joint.K.E.y)) :=
 VG.Taint.constantTime (A:=taint) (Taint.ofRegs [.x0]) (fun _ _ _ _ h=>h) (by taint_decide)

theorem fixedCopy_ct : FieldCT (.block (copyPt 9 P521Joint.K.D P521Joint.K.R)) :=
 VG.Taint.constantTime (A:=taint) (Taint.ofRegs [.x0]) (fun _ _ _ _ h=>h) (by taint_decide)

theorem fixedOneY_ct : FieldCT (.block (copy 9 P521Joint.K.R.y (VG.Impl.Ecdsa.AArch64.p521.sl VG.Impl.Ecdsa.AArch64.ONEP))) :=
 VG.Taint.constantTime (A:=taint) (Taint.ofRegs [.x0]) (fun _ _ _ _ h=>h) (by taint_decide)

theorem fixedOneZ_ct : FieldCT (.block (copy 9 P521Joint.K.R.z (VG.Impl.Ecdsa.AArch64.p521.sl VG.Impl.Ecdsa.AArch64.ONEP))) :=
 VG.Taint.constantTime (A:=taint) (Taint.ofRegs [.x0]) (fun _ _ _ _ h=>h) (by taint_decide)
end VG.Proof.Ecdsa.Verify.AArch64.P521.Joint
