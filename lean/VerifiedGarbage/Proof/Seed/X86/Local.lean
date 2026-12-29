module

public import VerifiedGarbage.Proof.Framework.EntryLocal
public import VerifiedGarbage.Proof.Framework.X86.FramedScrub
public import VerifiedGarbage.Spec.Seed.Cbc
public import VerifiedGarbage.Spec.Seed.Cfb
public import VerifiedGarbage.Spec.Seed.CfbFinal
public import VerifiedGarbage.Spec.Seed.Contract
public import VerifiedGarbage.Spec.Seed.Ofb
public import VerifiedGarbage.Spec.Seed.OfbFinal
meta import VerifiedGarbage.Proof.Framework.EntryLocal
meta import VerifiedGarbage.Proof.Framework.X86.FramedScrub

/-!
# The memory Seed's contracts read on 32-bit x86

Each contract reads only the memory that its signature lists, so it survives moving the arguments into a frame (`Proof/Framework/X86/FramedScrub.lean`).
-/

public section

namespace VG.Proof.Seed.X86

open VG.Proof VG.Spec.Seed

theorem cbcEncryptChained_local :
    LocalContract X86.abi Spec.Seed.cbcChainedSig fun n => Spec.Seed.cbcEncryptChainedContract X86.abi n := by
  x86_entry_local [Spec.Seed.cbcChainedSig]

theorem ofb_local :
    LocalContract X86.abi Spec.Seed.ofbSig fun n => Spec.Seed.ofbContract X86.abi n := by
  x86_entry_local [Spec.Seed.ofbSig]

theorem ofbFinal_local :
    LocalContract X86.abi Spec.Seed.ofbFinalSig fun n => Spec.Seed.ofbFinalContract X86.abi n := by
  x86_entry_local [Spec.Seed.ofbFinalSig]

theorem cfbEncrypt_local :
    LocalContract X86.abi Spec.Seed.cfbSig fun n => Spec.Seed.cfbEncryptContract X86.abi n := by
  x86_entry_local [Spec.Seed.cfbSig]

theorem cfbEncryptFinal_local :
    LocalContract X86.abi Spec.Seed.cfbFinalSig fun n => Spec.Seed.cfbEncryptFinalContract X86.abi n := by
  x86_entry_local [Spec.Seed.cfbFinalSig]

theorem cfbDecryptFinal_local :
    LocalContract X86.abi Spec.Seed.cfbFinalSig fun n => Spec.Seed.cfbDecryptFinalContract X86.abi n := by
  x86_entry_local [Spec.Seed.cfbFinalSig]

theorem ecb_local {direction : Direction} :
    LocalContract X86.abi Spec.Seed.ecbSig fun n => Spec.Seed.ecbContract X86.abi direction n := by
  x86_entry_local [Spec.Seed.ecbSig]

theorem cbcDecryptChained_local :
    LocalContract X86.abi Spec.Seed.cbcChainedSig fun n => Spec.Seed.cbcDecryptChainedContract X86.abi n := by
  x86_entry_local [Spec.Seed.cbcChainedSig]

theorem cfbDecrypt_local :
    LocalContract X86.abi Spec.Seed.cfbSig fun n => Spec.Seed.cfbDecryptContract X86.abi n := by
  x86_entry_local [Spec.Seed.cfbSig]

theorem expandKey_local :
    LocalContract X86.abi Spec.Seed.expandKeySig fun n => Spec.Seed.expandKeyContract X86.abi n := by
  x86_entry_local [Spec.Seed.expandKeySig]

end VG.Proof.Seed.X86
