module

public import VerifiedGarbage.Proof.Framework.EntryLocal
public import VerifiedGarbage.Proof.Framework.X86.FramedScrub
public import VerifiedGarbage.Spec.Sm4.Cbc
public import VerifiedGarbage.Spec.Sm4.Cfb
public import VerifiedGarbage.Spec.Sm4.CfbFinal
public import VerifiedGarbage.Spec.Sm4.Contract
public import VerifiedGarbage.Spec.Sm4.Ctr
public import VerifiedGarbage.Spec.Sm4.CtrFinal
public import VerifiedGarbage.Spec.Sm4.Ofb
public import VerifiedGarbage.Spec.Sm4.OfbFinal
meta import VerifiedGarbage.Proof.Framework.EntryLocal
meta import VerifiedGarbage.Proof.Framework.X86.FramedScrub

/-!
# The memory Sm4's contracts read on 32-bit x86

Each contract reads only the memory that its signature lists, so it survives moving the arguments into a frame (`Proof/Framework/X86/FramedScrub.lean`).
-/

public section

namespace VG.Proof.Sm4.X86

open VG.Proof VG.Spec.Sm4

theorem expandKey_local :
    LocalContract X86.abi Spec.Sm4.expandKeySig fun n => Spec.Sm4.expandKeyContract X86.abi n := by
  x86_entry_local [Spec.Sm4.expandKeySig]

theorem cbcEncryptChained_local :
    LocalContract X86.abi Spec.Sm4.cbcChainedSig fun n => Spec.Sm4.cbcEncryptChainedContract X86.abi n := by
  x86_entry_local [Spec.Sm4.cbcChainedSig]

theorem ofb_local :
    LocalContract X86.abi Spec.Sm4.ofbSig fun n => Spec.Sm4.ofbContract X86.abi n := by
  x86_entry_local [Spec.Sm4.ofbSig]

theorem ofbFinal_local :
    LocalContract X86.abi Spec.Sm4.ofbFinalSig fun n => Spec.Sm4.ofbFinalContract X86.abi n := by
  x86_entry_local [Spec.Sm4.ofbFinalSig]

theorem cfbEncrypt_local :
    LocalContract X86.abi Spec.Sm4.cfbSig fun n => Spec.Sm4.cfbEncryptContract X86.abi n := by
  x86_entry_local [Spec.Sm4.cfbSig]

theorem cfbEncryptFinal_local :
    LocalContract X86.abi Spec.Sm4.cfbFinalSig fun n => Spec.Sm4.cfbEncryptFinalContract X86.abi n := by
  x86_entry_local [Spec.Sm4.cfbFinalSig]

theorem cfbDecryptFinal_local :
    LocalContract X86.abi Spec.Sm4.cfbFinalSig fun n => Spec.Sm4.cfbDecryptFinalContract X86.abi n := by
  x86_entry_local [Spec.Sm4.cfbFinalSig]

theorem ecb_local {direction : Direction} :
    LocalContract X86.abi Spec.Sm4.ecbSig fun n => Spec.Sm4.ecbContract X86.abi direction n := by
  x86_entry_local [Spec.Sm4.ecbSig]

theorem cbcDecryptChained_local :
    LocalContract X86.abi Spec.Sm4.cbcChainedSig fun n => Spec.Sm4.cbcDecryptChainedContract X86.abi n := by
  x86_entry_local [Spec.Sm4.cbcChainedSig]

theorem cfbDecrypt_local :
    LocalContract X86.abi Spec.Sm4.cfbSig fun n => Spec.Sm4.cfbDecryptContract X86.abi n := by
  x86_entry_local [Spec.Sm4.cfbSig]

theorem ctr_local :
    LocalContract X86.abi Spec.Sm4.ctrSig fun n => Spec.Sm4.ctrContract X86.abi n := by
  x86_entry_local [Spec.Sm4.ctrSig]

theorem ctrFinal_local :
    LocalContract X86.abi Spec.Sm4.ctrFinalSig fun n => Spec.Sm4.ctrFinalContract X86.abi n := by
  x86_entry_local [Spec.Sm4.ctrFinalSig]

end VG.Proof.Sm4.X86
