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

theorem inlined : code.inline = Impl.Rsa.X86_64.Folded.checked Mont.fnAdx.mm := by
  unfold code; kernel_rfl

theorem code_bits : code.InlineOkB (bMx + bSp + bNs) = true := by unfold code; decide +kernel

theorem ok : ∀ s, pdContract.clear.pre s → ∃ t s', Exec isa code s t s' ∧ abiPreserved s s' ∧ pdChkContract.post s s' :=
  ok_of_inline (k := ⟨pdContract.pre, pdChkContract.post, pdContract.pub, none⟩) (Code.inlineOk_of_B code_bits)
    (inlined ▸ FoldedPublic.checked_correct Mont.fnAdx (by decide +kernel) (by decide +kernel)) pdChk_patch

theorem ct : ConstantTime isa pdContract.clear.pre pdContract.pub code :=
  ct_of_inline (k := pdContract) (Code.inlineOk_of_B code_bits)
    (fun s h => let ⟨t, s', e, _⟩ := FoldedPublic.checked_correct Mont.fnAdx (by decide +kernel) (by decide +kernel) s h
      ⟨t, s', inlined ▸ e⟩)
    (fun _ _ h => h.1 .rsp (by simp))
    (inlined ▸ FoldedPublic.checked_ct _ Mont.fnAdx_final_ct)

def variant : PublicImpl where
  name := "vg_rsa_public_precomputed_checked" ++ "_adx"
  code := code
  ok := ok
  ct := ct
  nosp := noSp_of (by unfold code; decide +kernel)
  depth := by unfold code; decide +kernel
  spSafe := Code.all_of_spTest (by unfold code; decide +kernel)
  level := .sse
  side := by unfold code; lit_decide
  up := fun _ => by rw [X86_64.Scrub.upCallee]; unfold code; lit_decide
  suffix := "_adx"
  features := ["bmi2", "adx"]

end VG.Proof.Variants.RsaPublicPrecomputed.X86_64.Adx
