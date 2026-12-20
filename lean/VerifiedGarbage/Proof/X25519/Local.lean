module

public import VerifiedGarbage.Proof.Framework.EntryLocal
public import VerifiedGarbage.Spec.X25519.Contract

/-!
# X25519: the contracts read the memory on entry only within the buffers
-/

@[expose] public section

namespace VG.Proof.X25519

open Spec.X25519

theorem x25519Base_local {M : ISA} (A : Abi M) : LocalContract A x25519BaseSig fun n => x25519BaseContract A n := by
  entry_local [x25519BaseSig]

theorem exchange_local {M : ISA} (A : Abi M) : LocalContract A exchangeSig fun n => exchangeContract A n := by
  entry_local [exchangeSig]

end VG.Proof.X25519
