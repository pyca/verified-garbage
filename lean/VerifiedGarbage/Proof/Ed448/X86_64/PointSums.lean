module

public import VerifiedGarbage.Proof.Framework.X86_64.TaintMono
public import VerifiedGarbage.Proof.Framework.RelCT
import VerifiedGarbage.Proof.Ed448.X86_64.FieldVariant
import VerifiedGarbage.Proof.Ed448.X86_64.Point64.Lit
public import VerifiedGarbage.Impl.Ed448.X86_64.FieldVariant
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.X448.X86_64.Lit
meta import VerifiedGarbage.Proof.Framework.X86_64.TaintMono
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.X86_64.Lit
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.X86_64.Lit
meta import VerifiedGarbage.Proof.Framework.RelCT
meta import VerifiedGarbage.Proof.Ed448.X86_64.FieldVariant
meta import VerifiedGarbage.Proof.Ed448.X86_64.Point64.Lit
meta import VerifiedGarbage.Impl.Ed448.X86_64.FieldVariant
meta import VerifiedGarbage.Proof.Framework.Contract
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.RegionsSub
meta import VerifiedGarbage.Proof.X448.X86_64.Lit

/-!
# Taint summaries of the Ed448 x86-64 point functions

The verifier's timing proofs check code that runs the point doubling and
addition (`FieldVariant.bodies`) many times, in many theorems: each
`taint_decide` analysed each body again. These summaries analyse each body
once, from `rdi` public, and `rbx` (the loop counter, which the bodies save
and restore) public or not; `relCT_sum` turns a check that uses them
(`taint_decide_sum`) into the same `RelCT` as `RelCT.taint`.
-/

@[expose] public section

namespace VG.Proof.Ed448.X86_64

open VG VG.X86_64 VG.Impl.Ed448.X86_64

materialize_code dblBody := (Point64.doubleFn.inlineAll : Prog isa)
materialize_code addBody := (Point64.addFn.inlineAll : Prog isa)
materialize_code dblAdxBody := (Point64.doubleAdxFn.inlineAll : Prog isa)
materialize_code addAdxBody := (Point64.addAdxFn.inlineAll : Prog isa)

taint_summary dblRbxSum : taintS (Taint.ofRegs [.rdi, .rbx]) (Point64.doubleFn.inlineAll)
taint_summary dblSum : taintS (Taint.ofRegs [.rdi]) (Point64.doubleFn.inlineAll)
taint_summary addRbxSum : taintS (Taint.ofRegs [.rdi, .rbx]) (Point64.addFn.inlineAll)
taint_summary addSum : taintS (Taint.ofRegs [.rdi]) (Point64.addFn.inlineAll)
taint_summary dblAdxRbxSum : taintS (Taint.ofRegs [.rdi, .rbx]) (Point64.doubleAdxFn.inlineAll)
taint_summary dblAdxSum : taintS (Taint.ofRegs [.rdi]) (Point64.doubleAdxFn.inlineAll)
taint_summary addAdxRbxSum : taintS (Taint.ofRegs [.rdi, .rbx]) (Point64.addAdxFn.inlineAll)
taint_summary addAdxSum : taintS (Taint.ofRegs [.rdi]) (Point64.addAdxFn.inlineAll)

/-- `RelCT.taint` for `taintS`, from a check that `taint_decide_sum` proves. -/
theorem relCT_sum {P : State → State → Prop} {c : Prog isa} (τ : X86_64.Taint.T)
    (hp : ∀ s₁ s₂, P s₁ s₂ → X86_64.Taint.Agree τ s₁ s₂) (h : ∃ hc, (taintS.check τ c hc).isSome = true) :
    RelCT isa P c fun _ _ => True :=
  let ⟨_, h⟩ := h
  RelCT.taint (A := taintS) τ hp h

end VG.Proof.Ed448.X86_64
