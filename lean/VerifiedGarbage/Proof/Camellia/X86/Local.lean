module

public import VerifiedGarbage.Proof.Framework.EntryLocal
public import VerifiedGarbage.Proof.Framework.X86.FramedScrub
public import VerifiedGarbage.Proof.Camellia.CtrScratch
public import VerifiedGarbage.Spec.Camellia.Cbc
public import VerifiedGarbage.Spec.Camellia.Cfb
public import VerifiedGarbage.Spec.Camellia.CfbFinal
public import VerifiedGarbage.Spec.Camellia.Contract
public import VerifiedGarbage.Spec.Camellia.Ctr
public import VerifiedGarbage.Spec.Camellia.CtrFinal
public import VerifiedGarbage.Spec.Camellia.Ofb
public import VerifiedGarbage.Spec.Camellia.OfbFinal
meta import VerifiedGarbage.Proof.Framework.EntryLocal
meta import VerifiedGarbage.Proof.Framework.X86.FramedScrub

/-!
# The memory Camellia's contracts read on 32-bit x86

Each contract reads only the memory that its signature lists, so it survives moving the arguments into a frame (`Proof/Framework/X86/FramedScrub.lean`).
-/

public section

namespace VG.Proof.Camellia.X86

open VG.Proof VG.Spec.Camellia

/-- `x86_entry_local`, for a schedule whose length is that of its rounds. -/
macro "camellia_local " sig:ident : tactic => `(tactic|
  entry_local [$sig] <;>
    (simp only [scheduleLength, rounds, IntTy.bits, X86.abi, BitVec.toNat_setWidth] at *
     first | omega | (split at * <;> omega)))

theorem cbcEncryptChained_local :
    LocalContract X86.abi Spec.Camellia.cbcChainedSig fun n => Spec.Camellia.cbcEncryptChainedContract X86.abi n := by
  camellia_local Spec.Camellia.cbcChainedSig

theorem ofb_local :
    LocalContract X86.abi Spec.Camellia.ofbSig fun n => Spec.Camellia.ofbContract X86.abi n := by
  camellia_local Spec.Camellia.ofbSig

theorem ofbFinal_local :
    LocalContract X86.abi Spec.Camellia.ofbFinalSig fun n => Spec.Camellia.ofbFinalContract X86.abi n := by
  camellia_local Spec.Camellia.ofbFinalSig

theorem cfbEncrypt_local :
    LocalContract X86.abi Spec.Camellia.cfbSig fun n => Spec.Camellia.cfbEncryptContract X86.abi n := by
  camellia_local Spec.Camellia.cfbSig

theorem cfbEncryptFinal_local :
    LocalContract X86.abi Spec.Camellia.cfbFinalSig fun n => Spec.Camellia.cfbEncryptFinalContract X86.abi n := by
  camellia_local Spec.Camellia.cfbFinalSig

theorem cfbDecryptFinal_local :
    LocalContract X86.abi Spec.Camellia.cfbFinalSig fun n => Spec.Camellia.cfbDecryptFinalContract X86.abi n := by
  camellia_local Spec.Camellia.cfbFinalSig

theorem ecb_local {direction : Direction} :
    LocalContract X86.abi Spec.Camellia.ecbSig fun n => Spec.Camellia.ecbContract X86.abi direction n := by
  camellia_local Spec.Camellia.ecbSig

theorem cbcDecryptChained_local :
    LocalContract X86.abi Spec.Camellia.cbcChainedSig fun n => Spec.Camellia.cbcDecryptChainedContract X86.abi n := by
  camellia_local Spec.Camellia.cbcChainedSig

theorem cfbDecrypt_local :
    LocalContract X86.abi Spec.Camellia.cfbSig fun n => Spec.Camellia.cfbDecryptContract X86.abi n := by
  camellia_local Spec.Camellia.cfbSig

theorem ctr_local :
    LocalContract X86.abi Spec.Camellia.ctrSig fun n => Spec.Camellia.ctrContract X86.abi n := by
  camellia_local Spec.Camellia.ctrSig

theorem ctrFinal_local :
    LocalContract X86.abi Spec.Camellia.ctrFinalSig fun n => Spec.Camellia.ctrFinalContract X86.abi n := by
  camellia_local Spec.Camellia.ctrFinalSig

theorem ctrSk_local :
    LocalContract X86.abi Spec.Camellia.ctrSig fun n => Proof.Camellia.ctrContractSk X86.abi n :=
  ⟨_, _, _, _, fun _ => rfl, ⟨fun vs m₁ m₂ hl hb h => Proof.Camellia.ctrPre_local _ vs m₁ m₂ hl hb.1 h,
    fun vs m₁ m₂ m' r hl hb _ _ h => Proof.Camellia.ctrPost_local _ vs m₁ m₂ m' r hl hb.1 h,
    fun vs m m₁ m₂ r hl hb _ hp => Proof.Camellia.ctrPostOut_local _ vs m m₁ m₂ r hl hb hp, fun _ h => nomatch h⟩⟩

end VG.Proof.Camellia.X86
