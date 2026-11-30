module

import VerifiedGarbage.Proof.Ed448.X86_64.BaseVerified
public import VerifiedGarbage.Proof.Framework.X86_64.CallInlineN
public import VerifiedGarbage.Proof.Ed448.X86_64.BaseLocal
import VerifiedGarbage.Proof.Ed448.X86_64.VerifyMain
import VerifiedGarbage.Proof.Ed448.X86_64.BaseMain
import VerifiedGarbage.Proof.Weierstrass.X86_64.CallVerified
import VerifiedGarbage.Proof.Ed448.X86_64.VariantLit
import VerifiedGarbage.Proof.Ed448.X86_64.VerifyVerified
public import VerifiedGarbage.Proof.Ed448.X86_64.VerifyLocal
import VerifiedGarbage.Proof.Ed448.X86_64.BaseLit
public import VerifiedGarbage.Impl.Ed448.X86_64.VerifyEquation
public import VerifiedGarbage.Proof.Ed448.Ref
public import VerifiedGarbage.Proof.Framework.X86_64.CallInlineSig
public import Aesop.BuiltinRules
import VerifiedGarbage.Proof.Ed448.X86_64.PointSums
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.MlKem.X86_64.Wp
meta import VerifiedGarbage.Proof.Ed448.X86_64.BaseVerified
meta import VerifiedGarbage.Proof.Ed448.X86_64.BaseLocal
meta import VerifiedGarbage.Proof.Ed448.X86_64.VerifyMain
meta import VerifiedGarbage.Proof.Ed448.X86_64.BaseMain
meta import VerifiedGarbage.Proof.Weierstrass.X86_64.CallVerified
meta import VerifiedGarbage.Proof.Ed448.X86_64.VariantLit
meta import VerifiedGarbage.Proof.Ed448.X86_64.VerifyVerified
meta import VerifiedGarbage.Proof.Ed448.X86_64.VerifyLocal
meta import VerifiedGarbage.Proof.Ed448.X86_64.BaseLit
meta import VerifiedGarbage.Impl.Ed448.X86_64.VerifyEquation
meta import VerifiedGarbage.Proof.Ed448.Ref
meta import VerifiedGarbage.Proof.Framework.X86_64.CallInlineSig
meta import Aesop.BuiltinRules
meta import VerifiedGarbage.Proof.Ed448.X86_64.PointSums
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.RegionsSub
meta import VerifiedGarbage.Proof.MlKem.X86_64.Wp
import VerifiedGarbage.Proof.Ed448.X86_64.VerifyLit
meta import VerifiedGarbage.Proof.Ed448.X86_64.VerifyLit
public import VerifiedGarbage.Spec.Ed448.Contract

/-! The same scalar and verification contracts for every field backend. -/

@[expose] public section

namespace VG.Proof.Ed448.X86_64

open VG VG.X86_64 VG.Impl.Ed448.X86_64

theorem scalarBaseFor_inlineOk (v : Impl.Ed448.X86_64.FieldVariant) :
    (scalarBaseFor v).InlineOkN 2 = true := by
  cases v
  · exact scalarBase_inlineOk
  · exact scalarBaseAdx_inlineOk

theorem scalarBaseFor_okI (v : Impl.Ed448.X86_64.FieldVariant) (hL : Proof.Ed448.BaseLadderOk)
    (s : State) (hs : scalarBaseLocal.pre s) :
    ∃ t s', Exec isa (scalarBaseFor v).inlineAll s t s' ∧ abiPreserved s s' ∧ scalarBaseLocal.post s s' := by
  obtain ⟨t, s', he, h⟩ := scalarBaseFor_correct_inline v hL hs
  exact ⟨t, s', he, abiPreserved_of_exec (Code.allInstrs_inlineAll (by cases v <;> lit_decide)) he h.1, h.2⟩

theorem scalarBaseFor_ok (v : Impl.Ed448.X86_64.FieldVariant) (hL : Proof.Ed448.BaseLadderOk) :
    ∀ s, (scalarBaseLocal.clearN 2).pre s →
      ∃ t s', Exec isa (scalarBaseFor v) s t s' ∧ abiPreserved s s' ∧ scalarBaseLocal.post s s' :=
  ok_of_inlineAll (scalarBaseFor_inlineOk v) (by decide) (scalarBaseFor_okI v hL) scalarBase_patch

theorem scalarBaseFor_ct0 (v : Impl.Ed448.X86_64.FieldVariant) :
    ConstantTime isa scalarBaseLocal.pre scalarBaseLocal.pub (scalarBaseFor v) := by
  cases v
  · exact scalarBase_ct0
  · change ConstantTime isa scalarBaseLocal.pre scalarBaseLocal.pub scalarBaseAdx
    exact VG.Taint.constantTime (A := taint) scalarBaseτ
      (fun _ _ h₁ h₂ hp => scalarBase_agree h₁ h₂ hp) (by taint_decide)

theorem scalarBaseFor_ct (v : Impl.Ed448.X86_64.FieldVariant) :
    ConstantTime isa (scalarBaseLocal.clearN 2).pre scalarBaseLocal.pub (scalarBaseFor v) :=
  fun s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ hp e₁ e₂ =>
    scalarBaseFor_ct0 v s₁ s₂ t₁ t₂ s₁' s₂' h₁.1 h₂.1 hp e₁ e₂

theorem verifyEquationFor_inlineOk (v : Impl.Ed448.X86_64.FieldVariant) :
    (verifyEquationFor v).InlineOkN 2 = true := by
  cases v
  · exact verifyEquation_inlineOk
  · exact verifyEquationAdx_inlineOk

theorem verifyEquationFor_okI (v : Impl.Ed448.X86_64.FieldVariant)
    (hR : Proof.Ed448.RecoverOk) (hE : Proof.Ed448.VerifyEqOk) (s : State)
    (hs : verifyEquationLocal.pre s) :
    ∃ t s', Exec isa (verifyEquationFor v).inlineAll s t s' ∧ abiPreserved s s' ∧ verifyEquationLocal.post s s' := by
  obtain ⟨t, s', he, h⟩ := verifyEquationFor_correct_inline v hR hE hs
  exact ⟨t, s', he, abiPreserved_of_exec (Code.allInstrs_inlineAll (by cases v <;> lit_decide)) he h.1, h.2⟩

theorem verifyEquationFor_ok (v : Impl.Ed448.X86_64.FieldVariant)
    (hR : Proof.Ed448.RecoverOk) (hE : Proof.Ed448.VerifyEqOk) :
    ∀ s, (verifyEquationLocal.clearN 2).pre s →
      ∃ t s', Exec isa (verifyEquationFor v) s t s' ∧ abiPreserved s s' ∧ verifyEquationLocal.post s s' :=
  ok_of_inlineAll (verifyEquationFor_inlineOk v) (by decide) (verifyEquationFor_okI v hR hE) verifyEquation_patch

theorem verifyEquationFor_ct (v : Impl.Ed448.X86_64.FieldVariant)
    (hR : Proof.Ed448.RecoverOk) (hE : Proof.Ed448.VerifyEqOk) :
    ConstantTime isa (verifyEquationLocal.clearN 2).pre verifyEquationLocal.pub (verifyEquationFor v) :=
  ct_of_inlineAll (verifyEquationFor_inlineOk v) (by decide)
    (fun s hs => let ⟨t, u, he, _⟩ := verifyEquationFor_okI v hR hE s hs; ⟨t, u, he⟩)
    (fun _ _ h => h.1) (verifyEquationFor_ctI v hR)

end VG.Proof.Ed448.X86_64
