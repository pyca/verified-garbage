module

public import VerifiedGarbage.Proof.Framework.X86_64.Call
import VerifiedGarbage.Proof.Ed448.X86_64.BaseLit
import VerifiedGarbage.Proof.Ed448.X86_64.VerifyLit
import VerifiedGarbage.Proof.Weierstrass.X86_64.CallVerified
import VerifiedGarbage.Proof.Ed448.X86_64.VariantLit
public import VerifiedGarbage.Impl.Ed448.X86_64.VerifyEquation
public import VerifiedGarbage.Proof.Framework.X86_64.CallInlineN
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.RegionsSub

/-! Stack and register bounds shared by callers of every field backend. -/

@[expose] public section

namespace VG.Proof.Ed448.X86_64

open VG VG.X86_64 VG.Impl.Ed448.X86_64

theorem nosp_of_all {c : Prog isa} (h : c.allInstrs (fun i => !Taint.clobbers i .rsp) = true) : NoSp c := by
  rw [Code.allInstrs_eq, List.all_eq_true] at h
  intro i hi; simpa using h i hi

theorem scalarBaseFor_nosp (v : Impl.Ed448.X86_64.FieldVariant) : NoSp (scalarBaseFor v) := by
  cases v <;> exact nosp_of_all (by lit_decide)

theorem scalarBaseFor_depth (v : Impl.Ed448.X86_64.FieldVariant) : (scalarBaseFor v).depth ≤ 2 := by
  cases v <;> lit_decide

theorem verifyEquationFor_nosp (v : Impl.Ed448.X86_64.FieldVariant) : NoSp (verifyEquationFor v) := by
  cases v <;> exact nosp_of_all (by lit_decide)

theorem verifyEquationFor_depth (v : Impl.Ed448.X86_64.FieldVariant) : (verifyEquationFor v).depth ≤ 2 := by
  cases v <;> lit_decide

end VG.Proof.Ed448.X86_64
