module

public import VerifiedGarbage.Impl.Ffdh.X86_64.SharedR2
public import VerifiedGarbage.Proof.Ffdh.X86_64.DomainScrub
public import VerifiedGarbage.Proof.Ffdh.X86_64.RoundScrub
public import VerifiedGarbage.Proof.Variants.MillerRabin.X86_64.Base
public import VerifiedGarbage.Proof.Variants.FfdhExp.X86_64
import VerifiedGarbage.Proof.Framework.KernelRfl
import VerifiedGarbage.Proof.Framework.X86_64.ScrubSavedArgs
import VerifiedGarbage.Proof.Ffdh.X86_64.SaveArgsFacts
import VerifiedGarbage.Proof.Framework.X86_64.ScrubProved
meta import VerifiedGarbage.Impl.Ffdh.X86_64.SharedR2
meta import VerifiedGarbage.Proof.Framework.X86_64.ScrubProved
meta import VerifiedGarbage.Proof.Variants.MillerRabin.X86_64.Base
meta import VerifiedGarbage.Proof.Variants.FfdhExp.X86_64

/-! # FFDH with a shared scalar precomputation

The existing functional and constant-time proofs cover the inlined
code. A call fits the original return-address slot. The same cleanup
wipes that slot after the call.
-/

-- separate module: the concrete cleanup certificates take longer than the registration to check

@[expose] public section

namespace VG.Proof.Ffdh.X86_64.SharedR2

open VG.X86_64 VG.X86_64.Scrub VG.Impl.Scrub.X86_64

private abbrev arith := Variants.MillerRabin.X86_64.Base.variant
abbrev expBase := Variants.FfdhExp.X86_64.base

theorem precompute_verified :
    VerifiedScrubbed target Impl.Ffdh.X86_64.Fn.precomputeSharedR2
      (Spec.Ffdh.generationPrecomputeApi.contract (abi.withConsts Impl.Ffdh.X86_64.VettedValidation.tableConsts) 40) 32 :=
  verifiedScrubbedAllAC (api := Spec.Ffdh.generationPrecomputeApi)
    { code := Impl.Ffdh.X86_64.SharedR2.precompute
      verified := Cached.verifyPrecompute (by lit_decide)
        (by
          have h := Cached.precomputeInline_verified arith
          have eq : Impl.Ffdh.X86_64.SharedR2.precompute.inline = Cached.precomputeInline arith := by kernel_rfl
          exact eq.symm ▸ h) }
    .sse (fun k => Proof.Ffdh.X86_64.Scrub.generationPrecomputeOut k Impl.Ffdh.X86_64.VettedValidation.tableConsts)
    RoundScrub.precompute_saveFacts

theorem publicBase_verified :
    VerifiedScrubbed target (Impl.Save.X86_64.withSaveArgs 24 1 <| scrubAll .sse 32 8 (Impl.Ffdh.X86_64.SharedR2.publicCode (expBase.code Impl.Ffdh.X86_64.SharedR2.mul)))
      (Spec.Ffdh.checkPublicApi.contract abi 40) 32 :=
  verifiedScrubbedAllAP (api := Spec.Ffdh.checkPublicApi)
    { code := Impl.Ffdh.X86_64.SharedR2.publicCode (expBase.code Impl.Ffdh.X86_64.SharedR2.mul)
      verified := CheckPublic.verifyCode (by lit_decide)
        (by
          have h := CheckPublic.publicInline_verified arith expBase
          have eq : (Impl.Ffdh.X86_64.SharedR2.publicCode (expBase.code Impl.Ffdh.X86_64.SharedR2.mul)).inline =
              CheckPublic.publicInline arith expBase := by kernel_rfl
          exact eq.symm ▸ h) }
    .sse (fun n => Proof.Ffdh.X86_64.Scrub.checkPublicOut n) (SaveArgsFacts.public_saveFacts (by decide))

end VG.Proof.Ffdh.X86_64.SharedR2
