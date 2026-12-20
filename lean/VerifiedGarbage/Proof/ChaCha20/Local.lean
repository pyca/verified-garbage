module

public import VerifiedGarbage.Proof.Framework.EntryLocal
public import VerifiedGarbage.Spec.ChaCha20.Contract
public import VerifiedGarbage.Spec.ChaCha20Poly1305.Contract
public import VerifiedGarbage.Spec.ChaCha20Poly1305.OutOfPlace

/-!
# ChaCha20 and ChaCha20-Poly1305: the contracts read the memory on entry only within the buffers
-/

@[expose] public section

namespace VG.Proof.ChaCha20

theorem apply_local {M : ISA} (A : Abi M) : LocalContract A Spec.ChaCha20.applySig fun n => Spec.ChaCha20.applyContract A n := by
  entry_local [Spec.ChaCha20.applySig, List.length_take, List.length_drop, List.length_map, List.length_range]

theorem seal_local {M : ISA} (A : Abi M) : LocalContract A Spec.ChaCha20Poly1305.sealSig fun n => Spec.ChaCha20Poly1305.sealContract A n := by
  entry_local [Spec.ChaCha20Poly1305.sealSig, List.length_take, List.length_drop, List.length_map, List.length_range]

theorem openZero_local {M : ISA} (A : Abi M) : LocalContract A Spec.ChaCha20Poly1305.openSig fun n => Spec.ChaCha20Poly1305.openZeroContract A n := by
  entry_local [Spec.ChaCha20Poly1305.openSig, List.length_take, List.length_drop, List.length_map, List.length_range]

theorem openTo_local {M : ISA} (A : Abi M) : LocalContract A Spec.ChaCha20Poly1305.openToSig fun n => Spec.ChaCha20Poly1305.openToContract A n := by
  entry_local [Spec.ChaCha20Poly1305.openToSig, Spec.ChaCha20Poly1305.openToPre, List.length_take, List.length_drop, List.length_map, List.length_range]

theorem sealGather_local {M : ISA} (A : Abi M) : LocalContract A Spec.ChaCha20Poly1305.sealGatherSig fun n => Spec.ChaCha20Poly1305.sealGatherContract A n := by
  entry_local [Spec.ChaCha20Poly1305.sealGatherSig, List.length_take, List.length_drop, List.length_map, List.length_range]

end VG.Proof.ChaCha20
