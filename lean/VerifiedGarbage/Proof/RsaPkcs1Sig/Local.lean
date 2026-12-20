module

public import VerifiedGarbage.Proof.Framework.EntryLocal
public import VerifiedGarbage.Spec.RsaPkcs1Sig.Contract
public import VerifiedGarbage.Spec.RsaPkcs1Sig.Precomputed

-- separate module: the same facts serve every architecture

/-!
# RSASSA-PKCS1-v1_5: the contracts read the memory on entry only within the buffers
-/

@[expose] public section

namespace VG.Proof.RsaPkcs1Sig

theorem signPrecomputed_local {M : ISA} (A : Abi M) :
    LocalContract A Spec.RsaPkcs1Sig.signPrecomputedSig fun n => Spec.RsaPkcs1Sig.signPrecomputedContract A n := by
  entry_local [Spec.RsaPkcs1Sig.signPrecomputedSig, Spec.Rsa.privatePrecomputedWords, Spec.Rsa.precomputedWords, Spec.Rsa.modulusWords, Spec.Rsa.primeWords]

theorem verifyPrecomputed_local {M : ISA} (A : Abi M) :
    LocalContract A Spec.RsaPkcs1Sig.verifyPrecomputedSig fun n => Spec.RsaPkcs1Sig.verifyPrecomputedContract A n := by
  entry_local [Spec.RsaPkcs1Sig.verifyPrecomputedSig, Spec.Rsa.privatePrecomputedWords, Spec.Rsa.precomputedWords, Spec.Rsa.modulusWords, Spec.Rsa.primeWords]

theorem recoverPrecomputed_local {M : ISA} (A : Abi M) :
    LocalContract A Spec.RsaPkcs1Sig.recoverPrecomputedSig fun n => Spec.RsaPkcs1Sig.recoverPrecomputedContract A n := by
  entry_local [Spec.RsaPkcs1Sig.recoverPrecomputedSig, Spec.Rsa.privatePrecomputedWords, Spec.Rsa.precomputedWords, Spec.Rsa.modulusWords, Spec.Rsa.primeWords]

end VG.Proof.RsaPkcs1Sig
