module

-- separate module: the taint analysis of verification's own blocks, kept apart from the proofs that use them

public import VerifiedGarbage.Proof.SlhDsa.Arm.TopTaint
public import VerifiedGarbage.Impl.SlhDsa.Arm.Verify
meta import VerifiedGarbage.Proof.SlhDsa.Arm.TopTaint
meta import VerifiedGarbage.Impl.SlhDsa.Arm.Verify

/-!
# SLH-DSA on ARMv7, `verify`: its blocks, by the taint analysis

The blocks of verification (`Impl/SlhDsa/Arm/Verify.lean`) that signing's
(`TopTaint`) do not cover leak only what the registers that address memory
say (`taint_decide`), for each parameter set (`Set4`): the result 0, the
test of `sig_len`, which reads the stack arguments (`CkA`), the prologue
(`verifyPro`), from the arguments `r0`–`r3` and the stack arguments, and
the comparison of the root with the epilogue, from `scratch` (`r4`). The
block after the digest, before the layers, before and after each layer's
call, and the test of `ctx_len` are signing's.
-/

@[expose] public section

namespace VG.Proof.SlhDsa.Arm.VerifyTop

open VG VG.Arm
open VG.Spec.SlhDsa
open VG.Impl.SlhDsa.Arm
open VG.Proof.SlhDsa.Arm.TopTaint (Ck CkA Set4)

theorem ck_ret0 : Ck [] (.block [.mov .r0 (.imm 0)]) := ⟨_, by taint_decide⟩

section
variable {p : Params} (hp : Set4 p)
include hp

theorem ck_chk2 : CkA [] (.block (([.ldrSp .r12 8] : List Instr) ++ subChunks .r12 p.sigLen ++
    ([.cmp .r12 (.imm 0)] : List Instr))) := by
  rcases hp with rfl | rfl | rfl | rfl <;> exact ⟨_, by taint_decide⟩

theorem ck_vpro : CkA [.r0, .r1, .r2, .r3] (.block (Verify.verifyPro p)) := by
  rcases hp with rfl | rfl | rfl | rfl <;> exact ⟨_, by taint_decide⟩

theorem ck_vtail : Ck [.r4] (.block (Verify.compareRoot p ++ restoreRegsAt Layout.oTop Shake.topSaved ++
    [mov .r0 .r1])) := by
  rcases hp with rfl | rfl | rfl | rfl <;> exact ⟨_, by taint_decide⟩

end

end VG.Proof.SlhDsa.Arm.VerifyTop
