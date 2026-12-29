module

public import VerifiedGarbage.Proof.Framework.EntryLocal
public import VerifiedGarbage.Proof.Framework.X86.FramedScrub
public import VerifiedGarbage.Spec.Sm4.Gcm.Contract
meta import VerifiedGarbage.Proof.Framework.EntryLocal
meta import VerifiedGarbage.Proof.Framework.X86.FramedScrub

/-!
# The memory Sm4Gcm's contracts read on 32-bit x86

Each contract reads only the memory that its signature lists, so it survives moving the arguments into a frame (`Proof/Framework/X86/FramedScrub.lean`).
-/

public section

namespace VG.Proof.Sm4Gcm.X86

open VG.Proof

theorem init_local :
    LocalContract X86.abi Spec.Sm4.Gcm.initSig fun n => Spec.Sm4.Gcm.initContract X86.abi n := by
  x86_entry_local [Spec.Sm4.Gcm.initSig]

theorem streamEncrypt_local :
    LocalContract X86.abi Spec.Sm4.Gcm.streamCryptSig fun n => Spec.Sm4.Gcm.streamEncryptContract X86.abi n := by
  x86_entry_local [Spec.Sm4.Gcm.streamCryptSig]

theorem streamDecrypt_local :
    LocalContract X86.abi Spec.Sm4.Gcm.streamCryptSig fun n => Spec.Sm4.Gcm.streamDecryptContract X86.abi n := by
  x86_entry_local [Spec.Sm4.Gcm.streamCryptSig]

theorem streamFinish_local :
    LocalContract X86.abi Spec.Sm4.Gcm.streamFinishSig fun n => Spec.Sm4.Gcm.streamFinishContract X86.abi n := by
  x86_entry_local [Spec.Sm4.Gcm.streamFinishSig]

theorem streamVerify_local :
    LocalContract X86.abi Spec.Sm4.Gcm.streamVerifySig fun n => Spec.Sm4.Gcm.streamVerifyContract X86.abi n := by
  x86_entry_local [Spec.Sm4.Gcm.streamVerifySig]

theorem seal_local :
    LocalContract X86.abi Spec.Sm4.Gcm.sealSig fun n => Spec.Sm4.Gcm.sealContract X86.abi n := by
  x86_entry_local [Spec.Sm4.Gcm.sealSig]

theorem open_local :
    LocalContract X86.abi Spec.Sm4.Gcm.openSig fun n => Spec.Sm4.Gcm.openContract X86.abi n := by
  x86_entry_local [Spec.Sm4.Gcm.openSig]

end VG.Proof.Sm4Gcm.X86
