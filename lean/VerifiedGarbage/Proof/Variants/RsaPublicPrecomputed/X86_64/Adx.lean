module

import VerifiedGarbage.Proof.Framework.KernelRfl
import VerifiedGarbage.Proof.Framework.Lit
public import VerifiedGarbage.Proof.Framework.X86_64.InstrBits
public import VerifiedGarbage.Proof.Rsa.X86_64.PublicImpl
public import VerifiedGarbage.Proof.Bignum.X86_64.FoldedBackend
public import VerifiedGarbage.Proof.Bignum.X86_64.MontFnAdxMont
public import VerifiedGarbage.Proof.Bignum.X86_64.FoldedCTChecked

/-!
# Precomputed RSA public operation: Adx: the variant's code and proofs

The variant `VG.Variants.RsaPublicPrecomputed.X86_64.Adx.variant`
(`Variants/RsaPublicPrecomputed/X86_64/Adx.lean`), with the proofs its
interface asks for.
-/

@[expose] public section

namespace VG.Proof.Variants.RsaPublicPrecomputed.X86_64.Adx

open VG.X86_64 VG.Proof.Bignum VG.Proof.Bignum.X86_64 VG.Proof.Rsa.X86_64

/-- The code: the exponentiation's multiplications are calls of `vg_rsa_mont_mul_adx`. -/
def code : Prog isa :=
  Impl.Rsa.X86_64.Folded.checked (Impl.Bignum.X86_64.MontFn.call "vg_rsa_mont_mul_adx" Impl.Bignum.X86_64.MontFn.mulAdx)

theorem inlined : code.inlineAll = Impl.Rsa.X86_64.Folded.checked Mont.fnAdx.mm := by
  unfold code; kernel_rfl

/-- The tests of the code's instructions, in one walk. -/
theorem code_checks : code.InlineOkN 2 = true ∧ code.depth ≤ 2 ∧
    code.allInstrs (fun i => !Taint.clobbers i .rsp) = true ∧ code.all (fun i => !isa.writesSp i) = true := by
  unfold code; lit_decide

theorem ok : ∀ s, (pdContract.clearN 2).pre s → ∃ t s', Exec isa code s t s' ∧ abiPreserved s s' ∧
    pdChkContract.post s s' :=
  ok_of_inlineAll (k := ⟨pdContract.pre, pdChkContract.post, pdContract.pub, none⟩) code_checks.1 (by decide)
    (inlined ▸ FoldedPublic.checked_correct Mont.fnAdx (by lit_decide)) pdChk_patchN

theorem ct : ConstantTime isa (pdContract.clearN 2).pre pdContract.pub code :=
  ct_of_inlineAll (k := pdContract) code_checks.1 (by decide)
    (fun s h => let ⟨t, s', e, _⟩ := FoldedPublic.checked_correct Mont.fnAdx (by lit_decide) s h
      ⟨t, s', inlined ▸ e⟩)
    (fun _ _ h => h.1 .rsp (by simp))
    (inlined ▸ FoldedPublic.checked_ct _ Mont.fnAdx_final_ct)

def variant : PublicImpl where
  name := "vg_rsa_public_precomputed_checked" ++ "_adx"
  code := code
  ok := ok
  ct := ct
  nosp := noSp_of code_checks.2.2.1
  depth := code_checks.2.1
  spSafe := code_checks.2.2.2
  level := .sse
  side := by unfold code; lit_decide
  up := fun _ => by rw [X86_64.Scrub.upCallee]; unfold code; lit_decide
  suffix := "_adx"
  features := ["bmi2", "adx"]

end VG.Proof.Variants.RsaPublicPrecomputed.X86_64.Adx
