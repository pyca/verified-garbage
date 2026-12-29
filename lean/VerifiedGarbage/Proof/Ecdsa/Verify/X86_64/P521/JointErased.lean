module

public import VerifiedGarbage.Proof.Framework.X86_64.InstrBits
public import VerifiedGarbage.Proof.P521.X86_64.Shared
meta import VerifiedGarbage.Proof.P521.X86_64.Shared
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
public import VerifiedGarbage.Impl.Ecdsa.Verify.P521.X86_64
meta import VerifiedGarbage.Impl.Ecdsa.Verify.P521.X86_64
public import VerifiedGarbage.Proof.Framework.X86_64.CallInlineN
import VerifiedGarbage.Proof.Framework.KernelRfl
meta import VerifiedGarbage.Proof.Framework.KernelRfl

/-!
# ECDSA verification over P-521 on x86-64: the ABI's checks of every instruction, on the code without its displacements

`InlineOkN`, and no instruction writing `rsp` or loading MXCSR, checked on the
code with its displacements erased, as a literal of shared blocks
(`materialize_shared`; `EraseChecks`), where the field arithmetic is the same
few blocks again and again, each evaluated once; and the code with its calls
inlined at every depth, the code its proofs run (`jointVerifyP521F`).
-/

@[expose] public section

namespace VG.Proof.Ecdsa.Verify.X86_64.P521

open VG VG.X86_64 VG.Impl.Ecdsa.Verify.X86_64

/-- `jointVerifyP521S` without its displacements, as a literal of shared blocks. -/
def jointVerifyP521Erased : Prog isa := Code.erase jointVerifyP521S

materialize_shared jointVerifyP521Erased

theorem jointVerifyP521_checks :
    jointVerifyP521S.InlineOkN 4 = true ∧
      jointVerifyP521S.allInstrs (fun i => !Taint.clobbers i .rsp && !Taint.clobbers i .rbp && !loadsMxcsr i) = true :=
  Code.checks_of_erase (show jointVerifyP521Erased.InlineOkNB 4 _ = true by lit_decide)

/-- `InlineOkN`, calls nested three deep (the end of the additions calls the doubling, which
calls the products). -/
theorem jointVerifyP521_inlineOk : jointVerifyP521S.InlineOkN 4 = true :=
  jointVerifyP521_checks.1

theorem jointVerifyP521_inlineAll : (jointVerifyP521.joinCallsTo "vg_divsteps14").inlineAll = jointVerifyP521F.inline := by kernel_rfl

/-- With its calls inlined, `jointVerifyP521S` runs as the code its proofs run. -/
theorem jointVerifyP521_same : SameRuns jointVerifyP521F.inline jointVerifyP521S.inlineAll :=
  (SameRuns.of_joinCallsTo jointVerifyP521_inlineAll).trans (Proof.P521.X86_64.Shared.same jointVerifyP521 hotP521)

theorem jointVerifyP521_rspMxcsr :
    jointVerifyP521S.allInstrs (fun i => !Taint.clobbers i .rsp && !Taint.clobbers i .rbp && !loadsMxcsr i) = true :=
  jointVerifyP521_checks.2

end VG.Proof.Ecdsa.Verify.X86_64.P521
