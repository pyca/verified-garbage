module

public import VerifiedGarbage.Proof.Framework.EntryLocal
public import VerifiedGarbage.Spec.X448.Contract

/-!
# X448: the contracts read the memory on entry only within the buffers
-/

@[expose] public section

namespace VG.Proof.X448

open Spec.X448

theorem x448Base_local {M : ISA} (A : Abi M) : LocalContract A x448BaseSig fun n => x448BaseContract A n := by
  entry_local [x448BaseSig]

theorem exchange_local {M : ISA} (A : Abi M) : LocalContract A exchangeSig fun n => exchangeContract A n := by
  entry_local [exchangeSig]

end VG.Proof.X448
