module

public import VerifiedGarbage.Proof.Framework.EntryLocal
public import VerifiedGarbage.Spec.Ffdh.CachedKeyGenerationContract
public import VerifiedGarbage.Spec.Ffdh.Contract
public import VerifiedGarbage.Spec.Ffdh.DerivePublicContract
public import VerifiedGarbage.Proof.Ffdh.ParameterPublic

-- separate module: the same facts serve every architecture

/-!
# FFDH: the contracts read the memory on entry only within the buffers
-/

@[expose] public section

namespace VG.Proof.Ffdh

theorem generationPrecompute_local {M : ISA} (A : Abi M) :
    LocalContract A Spec.Ffdh.generationPrecomputeSig fun n => Spec.Ffdh.generationPrecomputeContract A n := by
  entry_local [Spec.Ffdh.generationPrecomputeSig]

theorem cachedKeySearch_local {M : ISA} (A : Abi M) :
    LocalContract A Spec.Ffdh.cachedKeySearchSig fun n => Spec.Ffdh.cachedKeySearchContract A n := by
  entry_local [Spec.Ffdh.cachedKeySearchSig]

theorem checkDomain_local {M : ISA} (A : Abi M) :
    LocalContract A Spec.Ffdh.checkDomainSig fun n => Spec.Ffdh.checkDomainContract A n := by
  entry_local [Spec.Ffdh.checkDomainSig]

theorem checkPublic_local {M : ISA} (A : Abi M) :
    LocalContract A Spec.Ffdh.checkPublicSig fun n => Spec.Ffdh.checkPublicContract A n := by
  entry_local [Spec.Ffdh.checkPublicSig]

theorem checkPrivate_local {M : ISA} (A : Abi M) :
    LocalContract A Spec.Ffdh.checkPrivateSig fun n => Spec.Ffdh.checkPrivateContract A n := by
  entry_local [Spec.Ffdh.checkPrivateSig]

theorem exchange_local {M : ISA} (A : Abi M) :
    LocalContract A Spec.Ffdh.exchangeSig fun n => Spec.Ffdh.exchangeContract A n := by
  entry_local [Spec.Ffdh.exchangeSig]

theorem derivePublic_local {M : ISA} (A : Abi M) :
    LocalContract A Spec.Ffdh.derivePublicSig fun n => Spec.Ffdh.derivePublicContract A n := by
  entry_local [Spec.Ffdh.derivePublicSig]

theorem sievedParameterSearchAsked_local {M : ISA} (A : Abi M) :
    LocalContract A Spec.Ffdh.parameterSearchSig fun n => sievedParameterSearchAskedContract A n := by
  entry_local [Spec.Ffdh.parameterSearchSig]

end VG.Proof.Ffdh
