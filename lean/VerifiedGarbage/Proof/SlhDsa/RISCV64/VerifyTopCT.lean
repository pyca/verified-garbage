module

-- separate module: the taint analysis of verify's blocks, kept apart from the proofs that use them

public import VerifiedGarbage.Proof.SlhDsa.RISCV64.VerifyTopLoop
public import VerifiedGarbage.Proof.Framework.RISCV64.Taint
meta import VerifiedGarbage.Proof.SlhDsa.RISCV64.VerifyTopLoop
meta import VerifiedGarbage.Proof.Framework.RISCV64.Taint

/-!
# SLH-DSA on RISC-V, `verify`: the blocks in constant time

Each block of `verify` by the taint analysis, for the parameter sets the
RISC-V code is registered for (`VSet`), from the registers that hold the
same public values in both runs.
-/

@[expose] public section

namespace VG.Proof.SlhDsa.RISCV64.VerifyTop

open VG VG.RISCV64 VG.Proof.SlhDsa.RISCV64.Blocks
open VG.Spec.SlhDsa
open VG.Impl.SlhDsa.RISCV64

/-- The parameter sets registered on RISC-V. -/
abbrev VSet (p : Params) : Prop := p = shake_128s ∨ p = shake_128f ∨ p = shake_256s ∨ p = sha2_128s

section
variable {p : Params} {P : State → State → Prop}

/-- The test of `ctx_len` and `sig_len`. -/
theorem ct_chk (hp : VSet p) (hr : ∀ x y, P x y → x.sp = y.sp ∧ ∀ r ∈ [Reg.a4, .a6], x.gpr r = y.gpr r) :
    RelCT isa P (.block (chkCode p)) fun _ _ => True := by
  rcases hp with rfl | rfl | rfl | rfl <;> exact taintR _ hr (by taint_decide)

theorem ct_ret0 (hr : ∀ x y, P x y → x.sp = y.sp ∧ ∀ r ∈ ([] : List Reg), x.gpr r = y.gpr r) :
    RelCT isa P (.block [.li .a0 0]) fun _ _ => True :=
  taintR _ hr (by taint_decide)

/-- The prologue. -/
theorem ct_pro (hp : VSet p)
    (hr : ∀ x y, P x y → x.sp = y.sp ∧ ∀ r ∈ [Reg.a0, .a1, .a2, .a3, .a4, .a5, .a6, .a7], x.gpr r = y.gpr r) :
    RelCT isa P (.block (proCode p)) fun _ _ => True := by
  rcases hp with rfl | rfl | rfl | rfl <;> exact taintR _ hr (by taint_decide)

/-- The lanes, the indices, and `forsPk`'s arguments. -/
theorem ct_fblock (hp : VSet p) (hr : ∀ x y, P x y → x.sp = y.sp ∧ ∀ r ∈ [Reg.s2, .s7], x.gpr r = y.gpr r) :
    RelCT isa P (.block (fblock p)) fun _ _ => True := by
  rcases hp with rfl | rfl | rfl | rfl <;> exact taintR _ hr (by taint_decide)

/-- Before the layers. -/
theorem ct_init (hp : VSet p) (hr : ∀ x y, P x y → x.sp = y.sp ∧ ∀ r ∈ [Reg.s7], x.gpr r = y.gpr r) :
    RelCT isa P (.block (([.li .s4 0] : List Instr) ++ lea .s3 .s7 (p.n + p.forsSigLen))) fun _ _ => True := by
  rcases hp with rfl | rfl | rfl | rfl <;> exact taintR _ hr (by taint_decide)

/-- A layer's lanes and `xmssPk`'s arguments. -/
theorem ct_lblock (hp : VSet p) (hr : ∀ x y, P x y → x.sp = y.sp ∧ ∀ r ∈ [Reg.s2, .s3, .s4], x.gpr r = y.gpr r) :
    RelCT isa P (.block (lblock p)) fun _ _ => True := by
  rcases hp with rfl | rfl | rfl | rfl <;> exact taintR _ hr (by taint_decide)

/-- After a layer's call. -/
theorem ct_nblock (hp : VSet p) (hr : ∀ x y, P x y → x.sp = y.sp ∧ ∀ r ∈ [Reg.s3, .s4], x.gpr r = y.gpr r) :
    RelCT isa P (.block (nblock p)) fun _ _ => True := by
  rcases hp with rfl | rfl | rfl | rfl <;> exact taintR _ hr (by taint_decide)

/-- The comparison of the root and the epilogue. -/
theorem ct_tail (hp : VSet p) (hr : ∀ x y, P x y → x.sp = y.sp ∧ ∀ r ∈ [Reg.s2], x.gpr r = y.gpr r) :
    RelCT isa P (.block (Verify.compareRoot p ++ restoreRegsAt Layout.oTop Shake.topSaved ++
      ([Thash4.mov .a0 .t0] : List Instr))) fun _ _ => True := by
  rcases hp with rfl | rfl | rfl | rfl <;> exact taintR _ hr (by taint_decide)

end

end VG.Proof.SlhDsa.RISCV64.VerifyTop
