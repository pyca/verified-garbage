module

public import VerifiedGarbage.Proof.Framework.EntryLocal
public import VerifiedGarbage.Proof.Framework.X86.FramedScrub
public import VerifiedGarbage.Spec.Cmac.TripleDesContract
meta import VerifiedGarbage.Proof.Framework.EntryLocal
meta import VerifiedGarbage.Proof.Framework.X86.FramedScrub

/-!
# The memory CmacTripleDes's contracts read on 32-bit x86

Each contract reads only the memory that its signature lists, so it survives moving the arguments into a frame (`Proof/Framework/X86/FramedScrub.lean`).
-/

public section

namespace VG.Proof.CmacTripleDes.X86

open VG.Proof

theorem tdesStreamInit_local :
    LocalContract X86.abi Spec.Cmac.tdesStreamInitSig fun n => Spec.Cmac.tdesStreamInitContract X86.abi n := by
  x86_entry_local [Spec.Cmac.tdesStreamInitSig]

theorem tdesAbsorb_local :
    LocalContract X86.abi Spec.Cmac.tdesAbsorbSig fun n => Spec.Cmac.tdesAbsorbContract X86.abi n := by
  x86_entry_local [Spec.Cmac.tdesAbsorbSig, Spec.Cmac.chainedLen, List.length_append, List.length_take, List.length_drop, Spec.Aes.bytesAt, List.length_map, List.length_range]

theorem tdesFinish_local :
    LocalContract X86.abi Spec.Cmac.tdesFinishSig fun n => Spec.Cmac.tdesFinishContract X86.abi n := by
  x86_entry_local [Spec.Cmac.tdesFinishSig, Spec.Cmac.chainedLen, List.length_append, List.length_take, List.length_drop, Spec.Aes.bytesAt, List.length_map, List.length_range]

end VG.Proof.CmacTripleDes.X86
