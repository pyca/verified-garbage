module

public import VerifiedGarbage.Impl.Ed448.X86_64.FieldVariant
public import VerifiedGarbage.Proof.Ed448.X86_64.Point64.Fn
public import VerifiedGarbage.Proof.Framework.X86_64.Abi
public import VerifiedGarbage.Proof.Framework.X86_64.Outline
import VerifiedGarbage.Proof.X448.X86_64.Adx.Sqr
import VerifiedGarbage.Proof.X448.X86_64.Adx.Lit
import VerifiedGarbage.Proof.Ed448.X86_64.Point64.AddSmall
import VerifiedGarbage.Proof.Ed448.X86_64.Point64.Lit
import VerifiedGarbage.Proof.X448.X86_64.Lit
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.RegionsSub
meta import VerifiedGarbage.Impl.Ed448.X86_64.FieldVariant
meta import VerifiedGarbage.Proof.Ed448.X86_64.Point64.Fn
meta import VerifiedGarbage.Proof.Framework.X86_64.Abi
meta import VerifiedGarbage.Proof.X448.X86_64.Adx.Sqr
meta import VerifiedGarbage.Proof.X448.X86_64.Adx.Lit
meta import VerifiedGarbage.Proof.Ed448.X86_64.Point64.AddSmall
meta import VerifiedGarbage.Proof.Ed448.X86_64.Point64.Lit
meta import VerifiedGarbage.Proof.X448.X86_64.Lit
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.X86_64.Lit
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.X86_64.Lit
public import VerifiedGarbage.Spec.X448
public import VerifiedGarbage.TCB.Artifact
import VerifiedGarbage.Proof.Framework.Contract
meta import VerifiedGarbage.Spec.X448
meta import VerifiedGarbage.TCB.Artifact
meta import VerifiedGarbage.Proof.Framework.Contract
public import VerifiedGarbage.Spec.Ed448
meta import VerifiedGarbage.Spec.Ed448

/-! The field backends implement the same point programs and public contracts. -/

@[expose] public section

namespace VG.Impl.Ed448.X86_64.FieldVariant

open VG.X86_64

/-- The point functions' code, with the code of those they call. -/
def bodies (v : FieldVariant) : Point64.Ops := ⟨v.doubleFn.inlineAll, v.addFn.inlineAll⟩

end VG.Impl.Ed448.X86_64.FieldVariant

namespace VG

materialize_code Impl.Ed448.X86_64.Point64.doubleAdxFn
materialize_code Impl.Ed448.X86_64.Point64.addAdxFn

end VG

namespace VG.Proof.Ed448.X86_64.FieldVariant

open VG VG.X86_64 VG.Impl.Ed448 VG.Impl.Ed448.X86_64
open VG.Proof.Ed448 VG.Proof.Ed448.X86_64.Point64
open VG.Impl.X448.X86_64 (baselineCall adxCall baselineFns adxFns)

theorem field_ok (v : Impl.Ed448.X86_64.FieldVariant) : Proof.X448.X86_64.FieldOk v.field := by
  cases v
  · exact Proof.X448.X86_64.baseline_ok
  · exact Proof.X448.X86_64.adx_ok

theorem callField_ok (v : Impl.Ed448.X86_64.FieldVariant) :
    Proof.X448.X86_64.FieldOk v.callField Proof.X448.X86_64.wclob := by
  cases v
  · exact Proof.X448.X86_64.baselineCall_ok
  · exact Proof.X448.X86_64.adxCall_ok Proof.X448.X86_64.adx_ok

theorem double_scal (v : Impl.Ed448.X86_64.FieldVariant) :
    scalCode (.block (fieldCode v.callField doubleOps)) = true := by cases v <;> decide +kernel

theorem add_scal (v : Impl.Ed448.X86_64.FieldVariant) :
    scalCode (.block (Impl.Ed448.X86_64.Point64.addCodeWith v.callField)) = true := by cases v <;> decide +kernel

theorem block_runs {c : Prog isa} (F : List OutFn) {l : List Instr} (h : c = .block l) :
    Runs c (c.outline F).inlineAll := by
  have := Runs.outline F c
  rwa [show c.inlineAll = c by rw [h]; rfl] at this

theorem doubleFn_runs (v : Impl.Ed448.X86_64.FieldVariant) : Runs (Point64.doubleFnWith v.callField) v.bodies.dbl := by
  cases v
  all_goals
    simp only [FieldVariant.bodies, FieldVariant.doubleFn, FieldVariant.callField, Point64.doubleFn, Point64.doubleAdxFn]
    exact block_runs _ rfl

theorem addFn_runs (v : Impl.Ed448.X86_64.FieldVariant) : Runs (Point64.addFnWith v.callField) v.bodies.add := by
  cases v
  all_goals
    simp only [FieldVariant.bodies, FieldVariant.addFn, FieldVariant.callField, Point64.addFn, Point64.addAdxFn]
    exact block_runs _ rfl

theorem WP.runs {a b : Prog isa} (h : Runs a b) {s : State} {Q : State → Prop} (w : WP isa a s Q) : WP isa b s Q :=
  let ⟨_, s', he, hq⟩ := w
  let ⟨t', he'⟩ := h s _ s' he
  ⟨t', s', he', hq⟩

theorem bodies_ok (v : Impl.Ed448.X86_64.FieldVariant) : Point64.PointOk v.bodies where
  dbl hs := WP.runs (doubleFn_runs v) (WP.mono
    (fnWith_ok (callField_ok v) doubleOps doubleOps_valid (double_scal v) hs) (fun _ ⟨k, e, _⟩ => ⟨k, e⟩))
  add hs hd := WP.runs (addFn_runs v) (WP.mono
    (addFnWith_ok (callField_ok v) (add_scal v) hs hd) (fun _ ⟨k, e, _⟩ => ⟨k, e⟩))

end VG.Proof.Ed448.X86_64.FieldVariant
