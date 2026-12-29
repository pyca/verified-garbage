module

public import VerifiedGarbage.Proof.Framework.EntryLocal
public import VerifiedGarbage.Proof.Framework.X86.FramedScrub
public import VerifiedGarbage.Spec.Idea.Cbc
public import VerifiedGarbage.Spec.Idea.Cfb
public import VerifiedGarbage.Spec.Idea.CfbFinal
public import VerifiedGarbage.Spec.Idea.Ofb
public import VerifiedGarbage.Spec.Idea.OfbFinal
meta import VerifiedGarbage.Proof.Framework.EntryLocal
meta import VerifiedGarbage.Proof.Framework.X86.FramedScrub

/-!
# The memory Idea's contracts read on 32-bit x86

Each contract reads only the memory that its signature lists, so it survives moving the arguments into a frame (`Proof/Framework/X86/FramedScrub.lean`).
-/

public section

namespace VG.Proof.Idea.X86

open VG.Proof

theorem cbcEncryptChained_local :
    LocalContract X86.abi Spec.Idea.cbcChainedSig fun n => Spec.Idea.cbcEncryptChainedContract X86.abi n := by
  x86_entry_local [Spec.Idea.cbcChainedSig]

theorem cbcDecryptChained_local :
    LocalContract X86.abi Spec.Idea.cbcChainedSig fun n => Spec.Idea.cbcDecryptChainedContract X86.abi n := by
  x86_entry_local [Spec.Idea.cbcChainedSig]

theorem cfbEncrypt_local :
    LocalContract X86.abi Spec.Idea.cfbSig fun n => Spec.Idea.cfbEncryptContract X86.abi n := by
  x86_entry_local [Spec.Idea.cfbSig]

theorem cfbDecrypt_local :
    LocalContract X86.abi Spec.Idea.cfbSig fun n => Spec.Idea.cfbDecryptContract X86.abi n := by
  x86_entry_local [Spec.Idea.cfbSig]

theorem cfbEncryptFinal_local :
    LocalContract X86.abi Spec.Idea.cfbFinalSig fun n => Spec.Idea.cfbEncryptFinalContract X86.abi n := by
  x86_entry_local [Spec.Idea.cfbFinalSig]

theorem cfbDecryptFinal_local :
    LocalContract X86.abi Spec.Idea.cfbFinalSig fun n => Spec.Idea.cfbDecryptFinalContract X86.abi n := by
  x86_entry_local [Spec.Idea.cfbFinalSig]

theorem ofb_local :
    LocalContract X86.abi Spec.Idea.ofbSig fun n => Spec.Idea.ofbContract X86.abi n := by
  x86_entry_local [Spec.Idea.ofbSig]

theorem ofbFinal_local :
    LocalContract X86.abi Spec.Idea.ofbFinalSig fun n => Spec.Idea.ofbFinalContract X86.abi n := by
  x86_entry_local [Spec.Idea.ofbFinalSig]

end VG.Proof.Idea.X86
