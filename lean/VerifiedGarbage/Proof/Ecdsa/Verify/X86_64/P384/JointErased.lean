module

public import VerifiedGarbage.Proof.Framework.X86_64.InstrBits
public import VerifiedGarbage.Proof.P384.X86_64.Shared
meta import VerifiedGarbage.Proof.P384.X86_64.Shared
public import VerifiedGarbage.Proof.Framework.X86_64.Parts
meta import VerifiedGarbage.Proof.Framework.X86_64.Parts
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
import VerifiedGarbage.Proof.Ecdsa.Verify.X86_64.P384.JointLit
meta import VerifiedGarbage.Proof.Ecdsa.Verify.X86_64.P384.JointLit
public import VerifiedGarbage.Impl.Ecdsa.Verify.P384.X86_64
public import VerifiedGarbage.Proof.Framework.X86_64.CallInlineN
import VerifiedGarbage.Proof.Framework.KernelRfl
meta import VerifiedGarbage.Proof.Framework.KernelRfl
meta import VerifiedGarbage.Impl.Ecdsa.Verify.P384.X86_64

/-!
# ECDSA verification over P-384 on x86-64: the ABI's checks of every instruction, on the code without its displacements

`InlineOk`, and no instruction writing `rsp` or loading MXCSR, checked on the
code with its displacements erased, as a literal of shared blocks
(`materialize_shared`; `EraseChecks`), where the field arithmetic is the same
few blocks again and again, each evaluated once.
-/

@[expose] public section

namespace VG.Proof.Ecdsa.Verify.X86_64.P384

open VG VG.X86_64 VG.Impl.Ecdsa.Verify.X86_64

/-- `jointVerifyP384S` without its displacements, as a literal of shared blocks. -/
def jointVerifyP384Erased : Prog isa := Code.erase jointVerifyP384S

materialize_shared jointVerifyP384Erased

theorem jointVerifyP384_checks :
    jointVerifyP384S.InlineOkN 4 = true ∧
      jointVerifyP384S.allInstrs (fun i => !Taint.clobbers i .rsp && !Taint.clobbers i .rbp && !loadsMxcsr i) = true :=
  Code.checks_of_erase (show jointVerifyP384Erased.InlineOkNB 4 _ = true by lit_decide)

/-- `InlineOkN`, calls nested four deep (the loop over the digits, `vg_p384_joint`, calls
the additions, which call the end of the addition, `vg_p384_jac_add_tail`, which calls
`vg_p384_mul_mod_p`). -/
theorem jointVerifyP384_inlineOk : jointVerifyP384S.InlineOkN 4 = true :=
  jointVerifyP384_checks.1

/-- The code the proofs run: `jointVerifyP384` with the additions' end inline
(`publicJointF`), which is `jointVerifyP384` inlined at every depth. -/
abbrev jointVerifyP384F : Prog isa :=
  Cfg.jointVerifyU Impl.P384.X86_64.p384v (Cfg.jointPoints Impl.P384.X86_64.p384v Impl.P384.X86_64.publicJointF
    (Impl.P384.X86_64.jointDouble Impl.P384.X86_64.publicJointF.K)) true

theorem jointVerifyP384_inlineAll : (jointVerifyP384.joinCallsTo "vg_divsteps14").inlineAll = jointVerifyP384F.inline := by kernel_rfl

/-- With its calls inlined, `jointVerifyP384S` runs as the code its proofs run. -/
theorem jointVerifyP384_same : SameRuns jointVerifyP384F.inline jointVerifyP384S.inlineAll :=
  (SameRuns.of_joinCallsTo jointVerifyP384_inlineAll).trans (Proof.P384.X86_64.Shared.same jointVerifyP384 "vg_ecdsa_p384_verify")

theorem jointVerifyP384_rspMxcsr :
    jointVerifyP384S.allInstrs (fun i => !Taint.clobbers i .rsp && !Taint.clobbers i .rbp && !loadsMxcsr i) = true :=
  jointVerifyP384_checks.2

end VG.Proof.Ecdsa.Verify.X86_64.P384
