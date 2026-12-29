module

public import VerifiedGarbage.Proof.Framework.EntryLocal
public import VerifiedGarbage.Proof.Framework.X86.FramedScrub
public import VerifiedGarbage.Spec.Cast5.Cbc
public import VerifiedGarbage.Spec.Cast5.Cfb
public import VerifiedGarbage.Spec.Cast5.CfbFinal
public import VerifiedGarbage.Spec.Cast5.Contract
public import VerifiedGarbage.Spec.Cast5.Ofb
public import VerifiedGarbage.Spec.Cast5.OfbFinal
meta import VerifiedGarbage.Proof.Framework.EntryLocal
meta import VerifiedGarbage.Proof.Framework.X86.FramedScrub

/-!
# The memory Cast5's contracts read on 32-bit x86

Each contract reads only the memory that its signature lists, so it survives moving the arguments into a frame (`Proof/Framework/X86/FramedScrub.lean`).
-/

public section

namespace VG.Proof.Cast5.X86

open VG.Proof VG.Spec.Cast5

theorem expandKey_local {cs : List (String × List (BitVec 64))} :
    LocalContract (X86.abi.withConsts cs) Spec.Cast5.expandKeySig fun n => Spec.Cast5.expandKeyContract (X86.abi.withConsts cs) n := by
  x86_entry_local [Spec.Cast5.expandKeySig]

theorem ecb_local {cs : List (String × List (BitVec 64))} (direction : Direction) :
    LocalContract (X86.abi.withConsts cs) Spec.Cast5.ecbSig
      fun n => Spec.Cast5.ecbContract (X86.abi.withConsts cs) direction n := by
  x86_entry_local [Spec.Cast5.ecbSig]

theorem ecbEncrypt_local {cs : List (String × List (BitVec 64))} :
    LocalContract (X86.abi.withConsts cs) Spec.Cast5.ecbSig fun n => Spec.Cast5.ecbEncryptContract (X86.abi.withConsts cs) n := ecb_local .encrypt

theorem ecbDecrypt_local {cs : List (String × List (BitVec 64))} :
    LocalContract (X86.abi.withConsts cs) Spec.Cast5.ecbSig fun n => Spec.Cast5.ecbDecryptContract (X86.abi.withConsts cs) n := ecb_local .decrypt

theorem cbcEncryptChained_local {cs : List (String × List (BitVec 64))} :
    LocalContract (X86.abi.withConsts cs) Spec.Cast5.cbcChainedSig fun n => Spec.Cast5.cbcEncryptChainedContract (X86.abi.withConsts cs) n := by
  x86_entry_local [Spec.Cast5.cbcChainedSig]

theorem cbcDecryptChained_local {cs : List (String × List (BitVec 64))} :
    LocalContract (X86.abi.withConsts cs) Spec.Cast5.cbcChainedSig fun n => Spec.Cast5.cbcDecryptChainedContract (X86.abi.withConsts cs) n := by
  x86_entry_local [Spec.Cast5.cbcChainedSig]

theorem cfbEncrypt_local {cs : List (String × List (BitVec 64))} :
    LocalContract (X86.abi.withConsts cs) Spec.Cast5.cfbSig fun n => Spec.Cast5.cfbEncryptContract (X86.abi.withConsts cs) n := by
  x86_entry_local [Spec.Cast5.cfbSig]

theorem cfbDecrypt_local {cs : List (String × List (BitVec 64))} :
    LocalContract (X86.abi.withConsts cs) Spec.Cast5.cfbSig fun n => Spec.Cast5.cfbDecryptContract (X86.abi.withConsts cs) n := by
  x86_entry_local [Spec.Cast5.cfbSig]

theorem cfbEncryptFinal_local {cs : List (String × List (BitVec 64))} :
    LocalContract (X86.abi.withConsts cs) Spec.Cast5.cfbFinalSig fun n => Spec.Cast5.cfbEncryptFinalContract (X86.abi.withConsts cs) n := by
  x86_entry_local [Spec.Cast5.cfbFinalSig]

theorem cfbDecryptFinal_local {cs : List (String × List (BitVec 64))} :
    LocalContract (X86.abi.withConsts cs) Spec.Cast5.cfbFinalSig fun n => Spec.Cast5.cfbDecryptFinalContract (X86.abi.withConsts cs) n := by
  x86_entry_local [Spec.Cast5.cfbFinalSig]

theorem ofb_local {cs : List (String × List (BitVec 64))} :
    LocalContract (X86.abi.withConsts cs) Spec.Cast5.ofbSig fun n => Spec.Cast5.ofbContract (X86.abi.withConsts cs) n := by
  x86_entry_local [Spec.Cast5.ofbSig]

theorem ofbFinal_local {cs : List (String × List (BitVec 64))} :
    LocalContract (X86.abi.withConsts cs) Spec.Cast5.ofbFinalSig fun n => Spec.Cast5.ofbFinalContract (X86.abi.withConsts cs) n := by
  x86_entry_local [Spec.Cast5.ofbFinalSig]

end VG.Proof.Cast5.X86
