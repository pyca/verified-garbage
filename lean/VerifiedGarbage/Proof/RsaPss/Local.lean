module

public import VerifiedGarbage.Proof.Framework.EntryLocal
public import VerifiedGarbage.Spec.RsaPss.MdTable

-- separate module: the same facts serve every architecture

/-!
# RSASSA-PSS: the contracts read the memory on entry only within the buffers
-/

@[expose] public section

namespace VG.Proof.RsaPss

theorem verifyPrecomputedMdTable_local {M : ISA} (A : Abi M) :
    LocalContract A Spec.RsaPss.verifyPrecomputedMdTableSig fun n => Spec.RsaPss.verifyPrecomputedMdTableContract A n := by
  entry_local [Spec.RsaPss.verifyPrecomputedMdTableSig, Spec.Rsa.privatePrecomputedWords, Spec.Rsa.precomputedWords, Spec.Rsa.modulusWords, Spec.Rsa.primeWords]
  grind [Spec.RsaPss.digestLenOk]

theorem signPrecomputedMdTable_local {M : ISA} (A : Abi M) :
    LocalContract A Spec.RsaPss.signPrecomputedMdTableSig fun n => Spec.RsaPss.signPrecomputedMdTableContract A n := by
  entry_local [Spec.RsaPss.signPrecomputedMdTableSig, Spec.Rsa.privatePrecomputedWords, Spec.Rsa.precomputedWords, Spec.Rsa.modulusWords, Spec.Rsa.primeWords]
  grind [Spec.RsaPss.digestLenOk]

end VG.Proof.RsaPss
