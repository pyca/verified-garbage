module

public import VerifiedGarbage.Proof.Framework.EntryLocal
public import VerifiedGarbage.Proof.Framework.X86.FramedScrub
public import VerifiedGarbage.Spec.Blowfish.Cbc
public import VerifiedGarbage.Spec.Blowfish.Cfb
public import VerifiedGarbage.Spec.Blowfish.CfbFinal
public import VerifiedGarbage.Spec.Blowfish.Contract
public import VerifiedGarbage.Spec.Blowfish.Ofb
public import VerifiedGarbage.Spec.Blowfish.OfbFinal
meta import VerifiedGarbage.Proof.Framework.EntryLocal
meta import VerifiedGarbage.Proof.Framework.X86.FramedScrub

/-!
# The memory Blowfish's contracts read on 32-bit x86

Each contract reads only the memory that its signature lists, so it survives moving the arguments into a frame (`Proof/Framework/X86/FramedScrub.lean`).
-/

public section

namespace VG.Proof.Blowfish.X86

open VG.Proof VG.Spec.Blowfish

theorem cbcEncryptChained_local :
    LocalContract X86.abi Spec.Blowfish.cbcChainedSig fun n => Spec.Blowfish.cbcEncryptChainedContract X86.abi n := by
  x86_entry_local [Spec.Blowfish.cbcChainedSig]

theorem ofb_local :
    LocalContract X86.abi Spec.Blowfish.ofbSig fun n => Spec.Blowfish.ofbContract X86.abi n := by
  x86_entry_local [Spec.Blowfish.ofbSig]

theorem cfbEncrypt_local :
    LocalContract X86.abi Spec.Blowfish.cfbSig fun n => Spec.Blowfish.cfbEncryptContract X86.abi n := by
  x86_entry_local [Spec.Blowfish.cfbSig]

theorem cfbEncryptFinal_local :
    LocalContract X86.abi Spec.Blowfish.cfbFinalSig fun n => Spec.Blowfish.cfbEncryptFinalContract X86.abi n := by
  x86_entry_local [Spec.Blowfish.cfbFinalSig]

theorem cfbDecryptFinal_local :
    LocalContract X86.abi Spec.Blowfish.cfbFinalSig fun n => Spec.Blowfish.cfbDecryptFinalContract X86.abi n := by
  x86_entry_local [Spec.Blowfish.cfbFinalSig]

theorem ofbFinal_local :
    LocalContract X86.abi Spec.Blowfish.ofbFinalSig fun n => Spec.Blowfish.ofbFinalContract X86.abi n := by
  x86_entry_local [Spec.Blowfish.ofbFinalSig]

theorem expandKey_local {cs : List (String × List (BitVec 64))} :
    LocalContract (X86.abi.withConsts cs) Spec.Blowfish.expandKeySig
      fun n => Spec.Blowfish.expandKeyContract (X86.abi.withConsts cs) n := by
  x86_entry_local [Spec.Blowfish.expandKeySig]

theorem cbcDecryptChained_local :
    LocalContract X86.abi Spec.Blowfish.cbcChainedSig fun n => Spec.Blowfish.cbcDecryptChainedContract X86.abi n := by
  x86_entry_local [Spec.Blowfish.cbcChainedSig]

theorem cfbDecrypt_local :
    LocalContract X86.abi Spec.Blowfish.cfbSig fun n => Spec.Blowfish.cfbDecryptContract X86.abi n := by
  x86_entry_local [Spec.Blowfish.cfbSig]

theorem ecb_local {direction : Direction} :
    LocalContract X86.abi Spec.Blowfish.ecbSig fun n => Spec.Blowfish.ecbContract X86.abi direction n := by
  x86_entry_local [Spec.Blowfish.ecbSig]

end VG.Proof.Blowfish.X86
