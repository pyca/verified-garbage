module

public import VerifiedGarbage.Impl.Ed448.X86_64.FieldVariant
public import VerifiedGarbage.Proof.Ed448.X86_64.Point64.Fn
public import VerifiedGarbage.Proof.Framework.X86_64.Abi
public import VerifiedGarbage.Proof.Framework.X86_64.Parts
public import VerifiedGarbage.Proof.X448.X86_64.Inv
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
meta import VerifiedGarbage.Proof.X448.X86_64.Inv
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

theorem field_ok (v : Impl.Ed448.X86_64.FieldVariant) : Proof.X448.X86_64.FieldOk v.field := by
  cases v
  · exact Proof.X448.X86_64.baseline_ok
  · exact Proof.X448.X86_64.adx_ok

theorem field_keepsX (v : Impl.Ed448.X86_64.FieldVariant) : Proof.X448.X86_64.SqrKeepsX v.field := by
  cases v
  · unfold Proof.X448.X86_64.SqrKeepsX; lit_decide
  · unfold Proof.X448.X86_64.SqrKeepsX; lit_decide

theorem callField_ok (v : Impl.Ed448.X86_64.FieldVariant) :
    Proof.X448.X86_64.FieldOk v.callField Proof.X448.X86_64.wclob := by
  cases v
  · exact Proof.X448.X86_64.baselineCall_ok
  · exact Proof.X448.X86_64.adxCall_ok Proof.X448.X86_64.adx_ok

theorem parts_flat (v : Impl.Ed448.X86_64.FieldVariant) : v.parts.flat = v.callField := by
  cases v
  · exact Proof.X448.X86_64.baselineParts_flat
  · exact Proof.X448.X86_64.adxParts_flat

theorem mulField_eq (v : Impl.Ed448.X86_64.FieldVariant) :
    v.mulField = Impl.X448.X86_64.keepField v.callField := by
  rw [FieldVariant.mulField, FieldVariant.partField, Proof.X448.X86_64.keep_flat, parts_flat]

theorem mulField_ok (v : Impl.Ed448.X86_64.FieldVariant) : Proof.X448.X86_64.FieldOk v.mulField := by
  rw [mulField_eq]
  cases v
  · exact Proof.X448.X86_64.keepField_ok Proof.X448.X86_64.baselineCall_ok Proof.X448.X86_64.baselineCall_scal
      Proof.X448.X86_64.baseline_ok.a24
  · exact Proof.X448.X86_64.keepField_ok (Proof.X448.X86_64.adxCall_ok Proof.X448.X86_64.adx_ok)
      Proof.X448.X86_64.adxCall_scal Proof.X448.X86_64.adx_ok.a24

theorem items_flat (G : Impl.X448.X86_64.PartField) (is : List Item) :
    flatParts (is.flatMap (Item.parts G)) = is.flatMap (Item.flat G.flat) := by
  have hop : ∀ op, flatParts (partOp G op) = fopCode G.flat op := fun op => by
    cases op <;> simp only [partOp, fopCode, Impl.X448.X86_64.PartField.flat, flatParts, Part.flat, List.flatMap_cons,
      List.flatMap_nil, List.append_nil]
  have happ : ∀ a b : List Part, flatParts (a ++ b) = flatParts a ++ flatParts b := fun a b =>
    List.flatMap_append
  have hops : ∀ l : List FOp, flatParts (l.flatMap (partOp G)) = fieldCode G.flat l := fun l => by
    induction l with
    | nil => rfl
    | cons op l ih => rw [List.flatMap_cons, happ, hop, ih]; rfl
  induction is with
  | nil => rfl
  | cons i is ih =>
    rw [List.flatMap_cons, List.flatMap_cons, happ, ih]
    congr 1
    cases i with
    | code l => simp only [Item.parts, Item.flat, flatParts, Part.flat, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    | ops l => exact hops l

/-- The items with their multiplications called run as with them in place. -/
theorem inCalls_flat (G : Impl.X448.X86_64.PartField) (is : List Item) :
    SameRuns (inPlace G.flat is) (inCalls G is).inlineAll := by
  rw [inPlace, ← items_flat]
  exact SameRuns.callParts _

theorem inCalls_same (v : Impl.Ed448.X86_64.FieldVariant) (is : List Item) :
    SameRuns (inPlace v.mulField is) (inCalls v.partField is).inlineAll := inCalls_flat _ is

theorem double_scal (v : Impl.Ed448.X86_64.FieldVariant) :
    scalCode (.block (fieldCode v.callField doubleOps)) = true := by cases v <;> decide +kernel

theorem add_scal (v : Impl.Ed448.X86_64.FieldVariant) :
    scalCode (.block (Impl.Ed448.X86_64.Point64.addCodeWith v.callField)) = true := by cases v <;> decide +kernel

theorem doubleFn_eq (v : Impl.Ed448.X86_64.FieldVariant) :
    v.doubleFn = Point64.doubleFnWith v.callField (inCalls v.parts) := by cases v <;> rfl

theorem addFn_eq (v : Impl.Ed448.X86_64.FieldVariant) :
    v.addFn = Point64.addFnWith v.callField (inCalls v.parts) := by cases v <;> rfl

theorem doubleFn_same (v : Impl.Ed448.X86_64.FieldVariant) :
    SameRuns (Point64.doubleFnWith v.callField) v.bodies.dbl := by
  rw [FieldVariant.bodies, doubleFn_eq, ← parts_flat]
  exact inCalls_flat _ _

theorem addFn_same (v : Impl.Ed448.X86_64.FieldVariant) :
    SameRuns (Point64.addFnWith v.callField) v.bodies.add := by
  rw [FieldVariant.bodies, addFn_eq, ← parts_flat]
  exact inCalls_flat _ _

theorem bodies_ok (v : Impl.Ed448.X86_64.FieldVariant) : Point64.PointOk v.bodies where
  dbl hs := WP.same (doubleFn_same v) (by
    rw [doubleFnWith_eq]
    exact WP.mono (fnWith_ok (callField_ok v) doubleOps doubleOps_valid (double_scal v) hs) fun _ ⟨k, e, _⟩ => ⟨k, e⟩)
  add hs hd := WP.same (addFn_same v) (WP.mono
    (addFnWith_ok (callField_ok v) (add_scal v) hs hd) (fun _ ⟨k, e, _⟩ => ⟨k, e⟩))

end VG.Proof.Ed448.X86_64.FieldVariant
