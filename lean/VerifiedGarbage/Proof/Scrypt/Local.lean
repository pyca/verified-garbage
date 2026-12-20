module

public import VerifiedGarbage.Proof.Framework.EntryLocal
public import VerifiedGarbage.Spec.Scrypt.Contract

-- separate module: the same facts serve every architecture

/-!
# scrypt: the contracts read the memory on entry only within the buffers
-/

@[expose] public section

namespace VG.Proof.Scrypt

theorem scrypt_local {M : ISA} (A : Abi M) :
    LocalContract A Spec.Scrypt.scryptSig fun n => Spec.Scrypt.scryptContract A n := by
  entry_local [Spec.Scrypt.scryptSig]

end VG.Proof.Scrypt
