module
public import VerifiedGarbage.Proof.Framework.X86_64.InstrBits
import VerifiedGarbage.Proof.Framework.KernelRfl
meta import VerifiedGarbage.Proof.Framework.KernelRfl
public import VerifiedGarbage.Proof.Framework.X86_64.CallInlineN

public import VerifiedGarbage.Proof.Framework.X86_64.TaintErase
public import VerifiedGarbage.Proof.Framework.X86_64.Abi
meta import VerifiedGarbage.Proof.Framework.X86_64.TaintErase
meta import VerifiedGarbage.Proof.Framework.X86_64.Abi
import VerifiedGarbage.Proof.Ecdsa.Verify.X86_64.EraseChecks
meta import VerifiedGarbage.Proof.Ecdsa.Verify.X86_64.EraseChecks
import VerifiedGarbage.Proof.Framework.LitShare
meta import VerifiedGarbage.Proof.Framework.LitShare
import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.X86_64.Lit
meta import VerifiedGarbage.Proof.Framework.X86_64.Lit
import VerifiedGarbage.Proof.Ecdsa.Verify.X86_64.JointLit
meta import VerifiedGarbage.Proof.Ecdsa.Verify.X86_64.JointLit
public import VerifiedGarbage.Impl.Ecdsa.Verify.P256.X86_64.Joint
public import VerifiedGarbage.Proof.Framework.X86_64.Parts
import VerifiedGarbage.Proof.P256.X86_64.Shared
meta import VerifiedGarbage.Impl.Ecdsa.Verify.P256.X86_64.Joint

/-!
# ECDSA verification over P-256 on x86-64, the joint verifier: the ABI's checks of every instruction, on the code without its displacements

`InlineOk`, and no instruction writing `rsp` or loading MXCSR, checked on the
code with its displacements erased, as a literal of shared blocks
(`materialize_shared`; `EraseChecks`), where the field arithmetic is the same
few blocks again and again, each evaluated once.
-/

@[expose] public section

namespace VG.Proof.Ecdsa.Verify.X86_64

open VG VG.X86_64 VG.Impl.Ecdsa.Verify.X86_64

/-- `jointVerifyP256S` without its displacements, as a literal of shared blocks. -/
def jointVerifyP256Erased : Prog isa := Code.erase jointVerifyP256S

materialize_shared jointVerifyP256Erased

theorem jointVerifyP256_checks :
    jointVerifyP256S.InlineOkN 2 = true ∧
      jointVerifyP256S.allInstrs (fun i => !Taint.clobbers i .rsp && !Taint.clobbers i .rbp && !loadsMxcsr i) = true :=
  Code.checks_of_erase (show jointVerifyP256Erased.InlineOkNB 2 _ = true by lit_decide)

/-- `InlineOkN`, calls nested two deep (the end of the additions calls the products of its doubling). -/
theorem jointVerifyP256_inlineOk : jointVerifyP256S.InlineOkN 2 = true :=
  jointVerifyP256_checks.1

/-- The code the proofs run, with the additions' end inline. -/
abbrev jointVerifyP256F : Prog isa :=
  Cfg.jointVerify Impl.P256.X86_64.p256v Impl.P256.X86_64.publicJoint
    (Impl.P256.X86_64.jointDouble Impl.P256.X86_64.publicJoint.K)

theorem jointVerifyP256_inlineAll : jointVerifyP256.inlineAll = jointVerifyP256F.inline := by kernel_rfl

/-- With its calls inlined, `jointVerifyP256S` runs as the code its proofs run. -/
theorem jointVerifyP256_same : SameRuns jointVerifyP256F.inline jointVerifyP256S.inlineAll :=
  jointVerifyP256_inlineAll ▸ Proof.P256.X86_64.Shared.same jointVerifyP256

theorem jointVerifyP256_rspMxcsr :
    jointVerifyP256S.allInstrs (fun i => !Taint.clobbers i .rsp && !Taint.clobbers i .rbp && !loadsMxcsr i) = true :=
  jointVerifyP256_checks.2

/-- `jointVerifyP256AdxS` without its displacements, as a literal of shared blocks. -/
def jointVerifyP256AdxErased : Prog isa := Code.erase jointVerifyP256AdxS

materialize_shared jointVerifyP256AdxErased

theorem jointVerifyP256Adx_checks :
    jointVerifyP256AdxS.InlineOkN 3 = true ∧
      jointVerifyP256AdxS.allInstrs (fun i => !Taint.clobbers i .rsp && !Taint.clobbers i .rbp && !loadsMxcsr i) = true :=
  Code.checks_of_erase (show jointVerifyP256AdxErased.InlineOkNB 3 _ = true by lit_decide)

/-- `InlineOkN`, calls nested three deep (the loop over the digits, `vg_p256_joint_adx`, calls the end of
its additions, which calls the products of its doubling). -/
theorem jointVerifyP256Adx_inlineOk : jointVerifyP256AdxS.InlineOkN 3 = true :=
  jointVerifyP256Adx_checks.1

/-- The code the proofs run, with the loop over the digits inline. -/
abbrev jointVerifyP256AdxF : Prog isa :=
  Cfg.jointVerifyU Impl.P256.X86_64.p256vx (Cfg.jointPoints Impl.P256.X86_64.p256vx Impl.P256.X86_64.publicJointAdx
    (Impl.P256.X86_64.jointDouble Impl.P256.X86_64.publicJointAdx.K))

theorem jointVerifyP256Adx_inlineAll : jointVerifyP256Adx.inlineAll = jointVerifyP256AdxF.inline := by kernel_rfl

/-- With its calls inlined, `jointVerifyP256AdxS` runs as the code its proofs run. -/
theorem jointVerifyP256Adx_same : SameRuns jointVerifyP256AdxF.inline jointVerifyP256AdxS.inlineAll :=
  jointVerifyP256Adx_inlineAll ▸ Proof.P256.X86_64.Shared.same jointVerifyP256Adx

theorem jointVerifyP256Adx_rspMxcsr :
    jointVerifyP256AdxS.allInstrs (fun i => !Taint.clobbers i .rsp && !Taint.clobbers i .rbp && !loadsMxcsr i) = true :=
  jointVerifyP256Adx_checks.2

end VG.Proof.Ecdsa.Verify.X86_64
