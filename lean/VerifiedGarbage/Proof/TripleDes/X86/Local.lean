module

public import VerifiedGarbage.Proof.Framework.EntryLocal
public import VerifiedGarbage.Proof.Framework.X86.FramedScrub
public import VerifiedGarbage.Spec.TripleDes.Cbc
public import VerifiedGarbage.Spec.TripleDes.Cfb
public import VerifiedGarbage.Spec.TripleDes.Cfb8
public import VerifiedGarbage.Spec.TripleDes.CfbFinal
public import VerifiedGarbage.Spec.TripleDes.Contract
public import VerifiedGarbage.Spec.TripleDes.Ofb
public import VerifiedGarbage.Spec.TripleDes.OfbFinal
meta import VerifiedGarbage.Proof.Framework.EntryLocal
meta import VerifiedGarbage.Proof.Framework.X86.FramedScrub

/-!
# The memory TripleDes's contracts read on 32-bit x86

Each contract reads only the memory that its signature lists, so it survives moving the arguments into a frame (`Proof/Framework/X86/FramedScrub.lean`).
-/

public section

namespace VG.Proof.TripleDes.X86

open VG.Proof VG.Spec.TripleDes

theorem ecb_local {direction : Direction} :
    LocalContract X86.abi Spec.TripleDes.ecbSig fun n => Spec.TripleDes.ecbContract X86.abi direction n := by
  x86_entry_local [Spec.TripleDes.ecbSig]

theorem cbcEncryptChained_local :
    LocalContract X86.abi Spec.TripleDes.cbcChainedSig fun n => Spec.TripleDes.cbcEncryptChainedContract X86.abi n := by
  x86_entry_local [Spec.TripleDes.cbcChainedSig]

theorem cbcDecryptChained_local :
    LocalContract X86.abi Spec.TripleDes.cbcChainedSig fun n => Spec.TripleDes.cbcDecryptChainedContract X86.abi n := by
  x86_entry_local [Spec.TripleDes.cbcChainedSig]

theorem cfbEncrypt_local :
    LocalContract X86.abi Spec.TripleDes.cfbSig fun n => Spec.TripleDes.cfbEncryptContract X86.abi n := by
  x86_entry_local [Spec.TripleDes.cfbSig]

theorem cfbDecrypt_local :
    LocalContract X86.abi Spec.TripleDes.cfbSig fun n => Spec.TripleDes.cfbDecryptContract X86.abi n := by
  x86_entry_local [Spec.TripleDes.cfbSig]

theorem cfbEncryptFinal_local :
    LocalContract X86.abi Spec.TripleDes.cfbFinalSig fun n => Spec.TripleDes.cfbEncryptFinalContract X86.abi n := by
  x86_entry_local [Spec.TripleDes.cfbFinalSig]

theorem cfbDecryptFinal_local :
    LocalContract X86.abi Spec.TripleDes.cfbFinalSig fun n => Spec.TripleDes.cfbDecryptFinalContract X86.abi n := by
  x86_entry_local [Spec.TripleDes.cfbFinalSig]

theorem cfb8Encrypt_local :
    LocalContract X86.abi Spec.TripleDes.cfb8Sig fun n => Spec.TripleDes.cfb8EncryptContract X86.abi n := by
  x86_entry_local [Spec.TripleDes.cfb8Sig]

theorem cfb8Decrypt_local :
    LocalContract X86.abi Spec.TripleDes.cfb8Sig fun n => Spec.TripleDes.cfb8DecryptContract X86.abi n := by
  x86_entry_local [Spec.TripleDes.cfb8Sig]

theorem ofb_local :
    LocalContract X86.abi Spec.TripleDes.ofbSig fun n => Spec.TripleDes.ofbContract X86.abi n := by
  x86_entry_local [Spec.TripleDes.ofbSig]

theorem ofbFinal_local :
    LocalContract X86.abi Spec.TripleDes.ofbFinalSig fun n => Spec.TripleDes.ofbFinalContract X86.abi n := by
  x86_entry_local [Spec.TripleDes.ofbFinalSig]

end VG.Proof.TripleDes.X86
