module

public import VerifiedGarbage.Proof.RsaKeyGen.KeySearchPublic
public import VerifiedGarbage.Proof.Framework.EntryLocal
public import VerifiedGarbage.Spec.Rsa.Contract
public import VerifiedGarbage.Spec.Rsa.PrivatePrecompute
public import VerifiedGarbage.Spec.Rsa.RecoverDet

-- separate module: the same facts serve every architecture

/-!
# RSA: the contracts read the memory on entry only within the buffers
-/

@[expose] public section

namespace VG.Proof.Rsa

theorem publicPrecompute_local {M : ISA} (A : Abi M) :
    LocalContract A Spec.Rsa.publicPrecomputeSig fun n => Spec.Rsa.publicPrecomputeContract A n := by
  entry_local [Spec.Rsa.publicPrecomputeSig]

theorem privatePrecompute_local {M : ISA} (A : Abi M) :
    LocalContract A Spec.Rsa.privatePrecomputeSig fun n => Spec.Rsa.privatePrecomputeContract A n := by
  entry_local [Spec.Rsa.privatePrecomputeSig]

theorem crtValues_local {M : ISA} (A : Abi M) :
    LocalContract A Spec.Rsa.crtValuesSig fun n => Spec.Rsa.crtValuesContract A n := by
  entry_local [Spec.Rsa.crtValuesSig]

theorem recoverPrimesDet_local {M : ISA} (A : Abi M) :
    LocalContract A Spec.Rsa.recoverPrimesDetSig fun n => Spec.Rsa.recoverPrimesDetContract A n := by
  entry_local [Spec.Rsa.recoverPrimesDetSig]

theorem checkKey_local {M : ISA} (A : Abi M) :
    LocalContract A Spec.Rsa.checkKeySig fun n => Spec.Rsa.checkKeyContract A n := by
  entry_local [Spec.Rsa.checkKeySig]

theorem keySearchAsked_local {M : ISA} (A : Abi M) :
    LocalContract A Spec.RsaKeyGen.keySearchSig fun n => RsaKeyGen.keySearchAskedContract A n := by
  entry_local [Spec.RsaKeyGen.keySearchSig]

end VG.Proof.Rsa
