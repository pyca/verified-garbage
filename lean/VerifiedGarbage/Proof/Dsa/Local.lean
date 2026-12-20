module

public import VerifiedGarbage.Proof.Dsa.ParameterPublic
public import VerifiedGarbage.Proof.Framework.EntryLocal
public import VerifiedGarbage.Spec.Dsa.Derive
public import VerifiedGarbage.Spec.Dsa.Generate
public import VerifiedGarbage.Spec.Dsa.Prevalidated
public import VerifiedGarbage.Spec.Dsa.PrevalidatedSign

-- separate module: the same facts serve every architecture

/-!
# DSA: the contracts read the memory on entry only within the buffers
-/

@[expose] public section

namespace VG.Proof.Dsa

theorem deriveKey_local {M : ISA} (A : Abi M) :
    LocalContract A Spec.Dsa.deriveKeySig fun n => Spec.Dsa.deriveKeyContract A n := by
  entry_local [Spec.Dsa.deriveKeySig]

theorem generateKey_local {M : ISA} (A : Abi M) :
    LocalContract A Spec.Dsa.generateKeySig fun n => Spec.Dsa.generateKeyContract A n := by
  entry_local [Spec.Dsa.generateKeySig]

theorem parameterSearchAsked_local {M : ISA} (A : Abi M) :
    LocalContract A Spec.Dsa.parameterSearchSig fun n => parameterSearchAskedContract A n := by
  entry_local [Spec.Dsa.parameterSearchSig]

theorem validatePublicKey_local {M : ISA} (A : Abi M) :
    LocalContract A Spec.Dsa.validatePublicKeySig fun n => Spec.Dsa.validatePublicKeyContract A n := by
  entry_local [Spec.Dsa.validatePublicKeySig]

theorem verifyPrevalidated_local {M : ISA} (A : Abi M) :
    LocalContract A Spec.Dsa.verifySig fun n => Spec.Dsa.verifyPrevalidatedContract A n := by
  entry_local [Spec.Dsa.verifySig]

theorem validatePrivateKey_local {M : ISA} (A : Abi M) :
    LocalContract A Spec.Dsa.validatePrivateKeySig fun n => Spec.Dsa.validatePrivateKeyContract A n := by
  entry_local [Spec.Dsa.validatePrivateKeySig]

theorem randomSignPrevalidated_local {M : ISA} (A : Abi M) :
    LocalContract A Spec.Dsa.randomSignSig fun n => Spec.Dsa.randomSignPrevalidatedContract A n := by
  entry_local [Spec.Dsa.randomSignSig]

end VG.Proof.Dsa
