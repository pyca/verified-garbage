module

public import VerifiedGarbage.Proof.RsaPkcs1Enc.RandomPublic
public import VerifiedGarbage.Spec.RsaPkcs1Enc.Contract
public import VerifiedGarbage.Proof.Framework.EntryLocal

-- separate module: the same facts serve every architecture

/-!
# RSAES-PKCS1-v1_5: the contracts read the memory on entry only within the buffers
-/

@[expose] public section

namespace VG.Proof.RsaPkcs1Enc

theorem decryptPrecomputed_local {M : ISA} (A : Abi M) :
    LocalContract A Spec.RsaPkcs1Enc.decryptPrecomputedSig fun n => Spec.RsaPkcs1Enc.decryptPrecomputedContract A n := by
  entry_local [Spec.RsaPkcs1Enc.decryptPrecomputedSig, Spec.Rsa.privatePrecomputedWords, Spec.Rsa.precomputedWords, Spec.Rsa.modulusWords, Spec.Rsa.primeWords]

theorem encryptRandomAsked_local {M : ISA} (A : Abi M) :
    LocalContract A Spec.RsaPkcs1Enc.encryptRandomSig fun n => encryptRandomAskedContract A n := by
  entry_local [Spec.RsaPkcs1Enc.encryptRandomSig, Spec.Rsa.privatePrecomputedWords, Spec.Rsa.precomputedWords, Spec.Rsa.modulusWords, Spec.Rsa.primeWords]

end VG.Proof.RsaPkcs1Enc
