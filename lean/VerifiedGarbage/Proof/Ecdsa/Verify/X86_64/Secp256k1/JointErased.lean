module

public import VerifiedGarbage.Proof.Framework.X86_64.InstrBits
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
import VerifiedGarbage.Proof.Ecdsa.Verify.X86_64.Secp256k1.Lit
meta import VerifiedGarbage.Proof.Ecdsa.Verify.X86_64.Secp256k1.Lit
public import VerifiedGarbage.Impl.Ecdsa.Verify.Secp256k1.X86_64
public import VerifiedGarbage.Proof.Framework.X86_64.CallInlineN
import VerifiedGarbage.Proof.Framework.KernelRfl
meta import VerifiedGarbage.Proof.Framework.KernelRfl
meta import VerifiedGarbage.Impl.Ecdsa.Verify.Secp256k1.X86_64
public import VerifiedGarbage.Proof.Framework.X86_64.Parts
import VerifiedGarbage.Proof.Secp256k1.X86_64.Shared

/-!
# ECDSA verification over secp256k1 on x86-64: the ABI's checks of every instruction, on the code without its displacements

`InlineOk`, and no instruction writing `rsp` or loading MXCSR, checked on the
code with its displacements erased, as a literal of shared blocks
(`materialize_shared`; `EraseChecks`), where the field arithmetic is the same
few blocks again and again, each evaluated once.
-/

@[expose] public section

namespace VG.Proof.Ecdsa.Verify.X86_64.Secp256k1

open VG VG.X86_64 VG.Impl.Ecdsa.Verify.X86_64

/-- `verifySecp256k1S` without its displacements, as a literal of shared blocks. -/
def verifySecp256k1Erased : Prog isa := Code.erase verifySecp256k1S

materialize_shared verifySecp256k1Erased

theorem verifySecp256k1_checks :
    verifySecp256k1S.InlineOkN 3 = true ∧
      verifySecp256k1S.allInstrs (fun i => !Taint.clobbers i .rsp && !Taint.clobbers i .rbp && !loadsMxcsr i) = true :=
  Code.checks_of_erase (show verifySecp256k1Erased.InlineOkNB 3 _ = true by lit_decide)

/-- `InlineOkN`, calls nested three deep (the additions call the end of the
addition, `vg_secp256k1_jac_add_tail`). -/
theorem verify_inlineOk : verifySecp256k1S.InlineOkN 3 = true :=
  verifySecp256k1_checks.1

/-- The code the proofs run: `verifySecp256k1` with the additions' end inline
(`publicJointF`), which is `verifySecp256k1` inlined at every depth. -/
abbrev verifySecp256k1F : Prog isa :=
  Cfg.jointVerify Impl.Secp256k1.X86_64.secp256k1v Impl.Secp256k1.X86_64.publicJointF
    (Impl.Secp256k1.X86_64.jointDouble Impl.Secp256k1.X86_64.publicJointF.K true)

theorem verify_inlineAll : verifySecp256k1.inlineAll = verifySecp256k1F.inline := by kernel_rfl

/-- With its calls inlined, `verifySecp256k1S` runs as the code its proofs run. -/
theorem verify_same : SameRuns verifySecp256k1F.inline verifySecp256k1S.inlineAll :=
  verify_inlineAll ▸ Proof.Secp256k1.X86_64.Shared.same verifySecp256k1 Proof.Secp256k1.X86_64.Shared.verifyFns_ok

theorem verify_rspMxcsr :
    verifySecp256k1S.allInstrs (fun i => !Taint.clobbers i .rsp && !Taint.clobbers i .rbp && !loadsMxcsr i) = true :=
  verifySecp256k1_checks.2

end VG.Proof.Ecdsa.Verify.X86_64.Secp256k1
