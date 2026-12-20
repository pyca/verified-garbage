module

public import VerifiedGarbage.Proof.Framework.EntryLocal
public import VerifiedGarbage.Spec.RsaOaep.MdTables

-- separate module: the same facts serve every architecture

/-!
# RSAES-OAEP: the contracts read the memory on entry only within the buffers
-/

@[expose] public section

namespace VG.Proof.RsaOaep

theorem encryptMdTables_local {M : ISA} (A : Abi M) :
    LocalContract A Spec.RsaOaep.encryptMdTablesSig fun n => Spec.RsaOaep.encryptMdTablesContract A n := by
  entry_local [Spec.RsaOaep.encryptMdTablesSig, Spec.Rsa.privatePrecomputedWords, Spec.Rsa.precomputedWords, Spec.Rsa.modulusWords, Spec.Rsa.primeWords]
  grind [Spec.RsaOaep.seedLenMdOk]

theorem decryptPrecomputedMdTables_local {M : ISA} (A : Abi M) :
    LocalContract A Spec.RsaOaep.decryptPrecomputedMdTablesSig fun n => Spec.RsaOaep.decryptPrecomputedMdTablesContract A n := by
  entry_local [Spec.RsaOaep.decryptPrecomputedMdTablesSig, Spec.Rsa.privatePrecomputedWords, Spec.Rsa.precomputedWords, Spec.Rsa.modulusWords, Spec.Rsa.primeWords]

end VG.Proof.RsaOaep
