module

public import VerifiedGarbage.Proof.X448.Contract
import VerifiedGarbage.Proof.X448.X86_64.Adx.Sqr
public import VerifiedGarbage.Proof.Framework.X86_64.TaintErase
import VerifiedGarbage.Proof.Weierstrass.X86_64.CallVerified
import VerifiedGarbage.Proof.Framework.X86_64.CallInlineSig
import VerifiedGarbage.Proof.Framework.X86_64.Parts
import VerifiedGarbage.Proof.X448.X86_64.Verified
import VerifiedGarbage.Proof.Framework.LitShare
public import VerifiedGarbage.Proof.X448.X86_64.Main
import VerifiedGarbage.Proof.X448.X86_64.Adx.Lit
public import VerifiedGarbage.Impl.X448.X86_64.Call
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.X448.X86_64.Lit
meta import VerifiedGarbage.Proof.X448.X86_64.Adx.Sqr
meta import VerifiedGarbage.Proof.Framework.X86_64.TaintErase
meta import VerifiedGarbage.Proof.Weierstrass.X86_64.CallVerified
meta import VerifiedGarbage.Proof.Framework.X86_64.CallInlineSig
meta import VerifiedGarbage.Proof.X448.X86_64.Verified
meta import VerifiedGarbage.Proof.Framework.LitShare
meta import VerifiedGarbage.Proof.X448.X86_64.Main
meta import VerifiedGarbage.Proof.X448.X86_64.Adx.Lit
meta import VerifiedGarbage.Impl.X448.X86_64.Call
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.RegionsSub
meta import VerifiedGarbage.Proof.X448.X86_64.Lit
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.X86_64.Lit
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.X86_64.Lit
meta import VerifiedGarbage.Proof.X448.Contract

/-!
# X448 on x86-64 with BMI2 and ADX: `Verified`

The proof of `vg_x448` (`Proof/X448/X86_64/Verified.lean`) for the field
multiplications `adx` (`adx_ok`): correctness from `correct_of`, constant time by
taint tracking (the only branches are on the loop counters, and every address
is an argument plus a constant or a counter), satisfiability, and the shared
contract.
-/

@[expose] public section

namespace VG.Proof.X448.X86_64

open VG VG.X86_64

theorem adx_keepsX : SqrKeepsX Impl.X448.X86_64.adx := by
  unfold SqrKeepsX; lit_decide

theorem x448Adx_ok (s : State) (hs : Proof.X448.x448X86_64.pre s) :
    ∃ t s', Exec isa (Impl.X448.X86_64.x448Flat Impl.X448.X86_64.adx Impl.X448.X86_64.adxCall "_adx").inlineAll s t s' ∧ abiPreserved s s' ∧
      Proof.X448.x448X86_64.post s s' := by
  obtain ⟨t, s', he, h⟩ := correct_flat adx_ok adx_keepsX (adxCall_ok adx_ok) adxCall_scal
    (keepField_ok (adxCall_ok adx_ok) adxCall_scal fun hs _ _ ho ha => adx_ok.a24 hs ho ha) "_adx" (Pre.of s hs)
  have he' := x448With_same adxParts_flat _ _ _ _ he
  exact ⟨t, s', he, abiPreserved_of_exec (c := Impl.X448.X86_64.x448Adx.inlineAll)
    (Code.allInstrs_inlineAll (by lit_decide)) he' h.1, h.2⟩

/-- The code without its displacements: from a taint that knows no region
bases, the analysis does not read them (`Proof/Framework/X86_64/TaintErase.lean`),
and the field arithmetic is then the same few blocks, each a constant
(`materialize_shared`) whose analysis from the same taint the kernel evaluates
once. -/
def x448AdxErased : Prog isa := Code.erase Impl.X448.X86_64.x448Adx

materialize_shared x448AdxErased

/-- Constant time by the analysis of the code without its displacements (`x448AdxErased`). -/
theorem x448Adx_ct : ConstantTime isa Proof.X448.x448X86_64.pre Proof.X448.x448X86_64.pub
    Impl.X448.X86_64.x448Adx := by
  refine VG.Taint.constantTime_mapBlocks (c' := x448AdxErased) taintS_eraseInv
    (Taint.ofRegs [.rdi, .rsi, .rdx, .rcx, .rsp]) rfl ?_ rfl (by taint_decide)
  intro s₁ s₂ _ _ ⟨h0, h1, h2, h3, h4⟩
  refine Taint.agree_ofRegs fun r hr => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl <;> with_reducible assumption

theorem x448Adx_verified :
    Verified X86_64.target Impl.X448.X86_64.x448Adx (Proof.X448.x448Contract X86_64.abi 16) :=
  Verified.of_same_ct (b := (Impl.X448.X86_64.x448Flat Impl.X448.X86_64.adx Impl.X448.X86_64.adxCall "_adx").inlineAll)
    (x448With_same adxParts_flat _) (d := 2) (by lit_decide) (by decide) x448Adx_ok x448Adx_ct x448_implies16
    (fun _ h => Sig.clearN_of_pre (d := 1) h) x448_patch

theorem x448BaseAdx_ok (s : State) (hs : Proof.X448.x448BaseX86_64.pre s) :
    ∃ t s', Exec isa (Impl.X448.X86_64.x448BaseFlat Impl.X448.X86_64.adx Impl.X448.X86_64.adxCall "_adx").inlineAll s t s' ∧ abiPreserved s s' ∧
      Proof.X448.x448BaseX86_64.post s s' := by
  obtain ⟨t, s', he, h⟩ := correctBase_flat adx_ok adx_keepsX (adxCall_ok adx_ok) adxCall_scal
    (keepField_ok (adxCall_ok adx_ok) adxCall_scal fun hs _ _ ho ha => adx_ok.a24 hs ho ha) "_adx" (BasePre.of s hs)
  have he' := x448BaseWith_same adxParts_flat _ _ _ _ he
  exact ⟨t, s', he, abiPreserved_of_exec (c := Impl.X448.X86_64.x448BaseAdx.inlineAll)
    (Code.allInstrs_inlineAll (by lit_decide)) he' h.1, h.2⟩

/-- `x448AdxErased` for `vg_x448_base_adx`. -/
def x448BaseAdxErased : Prog isa := Code.erase Impl.X448.X86_64.x448BaseAdx

materialize_shared x448BaseAdxErased

theorem x448BaseAdx_ct : ConstantTime isa Proof.X448.x448BaseX86_64.pre Proof.X448.x448BaseX86_64.pub
    Impl.X448.X86_64.x448BaseAdx := by
  refine VG.Taint.constantTime_mapBlocks (c' := x448BaseAdxErased) taintS_eraseInv
    (Taint.ofRegs [.rdi, .rsi, .rdx, .rsp]) rfl ?_ rfl (by taint_decide)
  intro s₁ s₂ _ _ ⟨h0, h1, h2, h3⟩
  refine Taint.agree_ofRegs fun r hr => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl <;> with_reducible assumption

theorem x448BaseAdx_verified :
    Verified X86_64.target Impl.X448.X86_64.x448BaseAdx (Spec.X448.x448BaseContract X86_64.abi 16) :=
  Verified.of_same_ct (b := (Impl.X448.X86_64.x448BaseFlat Impl.X448.X86_64.adx Impl.X448.X86_64.adxCall "_adx").inlineAll)
    (x448BaseWith_same adxParts_flat _) (d := 2) (by lit_decide) (by decide) x448BaseAdx_ok x448BaseAdx_ct x448Base_implies16
    (fun _ h => Sig.clearN_of_pre (d := 1) h) x448Base_patch

end VG.Proof.X448.X86_64
