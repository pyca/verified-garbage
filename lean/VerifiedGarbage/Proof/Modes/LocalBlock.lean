module

public import VerifiedGarbage.Spec.Sm4.Cbc
public import VerifiedGarbage.Spec.Sm4.Cfb
public import VerifiedGarbage.Spec.Sm4.Ctr
public import VerifiedGarbage.Spec.Sm4.CtrFinal
public import VerifiedGarbage.Proof.Camellia.CbcScratch
public import VerifiedGarbage.Proof.Camellia.FbScratch
public import VerifiedGarbage.Proof.Camellia.Scratch
public import VerifiedGarbage.Proof.Framework.EntryLocal
public import VerifiedGarbage.Spec.Camellia.Ctr
public import VerifiedGarbage.Spec.Camellia.CtrFinal
public import VerifiedGarbage.Spec.Cast5.Contract
public import VerifiedGarbage.Spec.Idea.Contract
public import VerifiedGarbage.Spec.Seed.Cbc
public import VerifiedGarbage.Spec.Seed.Cfb
public import VerifiedGarbage.Spec.Seed.Contract
public import VerifiedGarbage.Spec.Sm4.Contract

/-!
# SEED, Camellia, CAST5, IDEA and SM4: the contracts read the memory on entry only within the buffers
-/

@[expose] public section

namespace VG.Proof.Modes

theorem cast5ExpandKey_local {M : ISA} (A : Abi M) : LocalContract A Spec.Cast5.expandKeySig fun n => Spec.Cast5.expandKeyContract A n := by
  entry_local [Spec.Cast5.expandKeySig]

theorem cast5Ecb_local {M : ISA} (A : Abi M) (d : Spec.Cast5.Direction) : LocalContract A Spec.Cast5.ecbSig fun n => Spec.Cast5.ecbContract A d n := by
  entry_local [Spec.Cast5.ecbSig, List.length_take, List.length_drop, List.length_map, List.length_range]

theorem ideaInvertKey_local {M : ISA} (A : Abi M) : LocalContract A Spec.Idea.invertKeySig fun n => Spec.Idea.invertKeyContract A n := by
  entry_local [Spec.Idea.invertKeySig]

theorem ideaEcb_local {M : ISA} (A : Abi M) : LocalContract A Spec.Idea.ecbSig fun n => Spec.Idea.ecbContract A n := by
  entry_local [Spec.Idea.ecbSig, List.length_take, List.length_drop, List.length_map, List.length_range]

theorem sm4ExpandKey_local {M : ISA} (A : Abi M) : LocalContract A Spec.Sm4.expandKeySig fun n => Spec.Sm4.expandKeyContract A n := by
  entry_local [Spec.Sm4.expandKeySig]

theorem seedEcb_local {M : ISA} (A : Abi M) (d : Spec.Seed.Direction) : LocalContract A Spec.Seed.ecbSig fun n => Spec.Seed.ecbContract A d n := by
  entry_local [Spec.Seed.ecbSig, List.length_take, List.length_drop, List.length_map, List.length_range]

theorem seedCbcDecrypt_local {M : ISA} (A : Abi M) : LocalContract A Spec.Seed.cbcChainedSig fun n => Spec.Seed.cbcDecryptChainedContract A n := by
  entry_local [Spec.Seed.cbcChainedSig, List.length_take, List.length_drop, List.length_map, List.length_range]

theorem seedCfbDecrypt_local {M : ISA} (A : Abi M) : LocalContract A Spec.Seed.cfbSig fun n => Spec.Seed.cfbDecryptContract A n := by
  entry_local [Spec.Seed.cfbSig, List.length_take, List.length_drop, List.length_map, List.length_range]

theorem camelliaEcb_local {M : ISA} (A : Abi M) (d : Spec.Camellia.Direction) : LocalContract A Spec.Camellia.ecbSig fun n => Camellia.ecbContractSk A d n := by
  entry_local [Spec.Camellia.ecbSig, Spec.Camellia.scheduleLength, Spec.Camellia.rounds, List.length_take, List.length_drop, List.length_map, List.length_range]

theorem camelliaCbcDecrypt_local {M : ISA} (A : Abi M) : LocalContract A Spec.Camellia.cbcChainedSig fun n => Camellia.cbcDecryptChainedContractSk A n := by
  entry_local [Spec.Camellia.cbcChainedSig, Spec.Camellia.scheduleLength, Spec.Camellia.rounds, List.length_take, List.length_drop, List.length_map, List.length_range]

theorem camelliaCfbDecrypt_local {M : ISA} (A : Abi M) : LocalContract A Spec.Camellia.cfbSig fun n => Camellia.cfbDecryptContractSk A n := by
  entry_local [Spec.Camellia.cfbSig, Spec.Camellia.scheduleLength, Spec.Camellia.rounds, List.length_take, List.length_drop, List.length_map, List.length_range]

/-- A byte of the schedule of a key is within the 272 of the longest. -/
private theorem camellia_schedule_lt {r n i : Nat} (h : r = Spec.Camellia.rounds n)
    (hi : i < 8 * Spec.Camellia.scheduleLength r) : 0 + i < 272 := by
  subst h
  simp only [Spec.Camellia.scheduleLength, Spec.Camellia.rounds] at hi
  split at hi <;> omega

theorem camelliaCtr_local {M : ISA} (A : Abi M) : LocalContract A Spec.Camellia.ctrSig fun n => Spec.Camellia.ctrContract A n := by
  entry_local [Spec.Camellia.ctrSig, Spec.Camellia.scheduleLength, Spec.Camellia.rounds, List.length_take, List.length_drop, List.length_map, List.length_range]
  all_goals exact camellia_schedule_lt (by assumption) (by assumption)

theorem camelliaCtrFinal_local {M : ISA} (A : Abi M) : LocalContract A Spec.Camellia.ctrFinalSig fun n => Spec.Camellia.ctrFinalContract A n := by
  entry_local [Spec.Camellia.ctrFinalSig, Spec.Camellia.scheduleLength, Spec.Camellia.rounds, List.length_take, List.length_drop, List.length_map, List.length_range]
  all_goals exact camellia_schedule_lt (by assumption) (by assumption)

theorem sm4Ecb_local {M : ISA} (A : Abi M) (d : Spec.Sm4.Direction) : LocalContract A Spec.Sm4.ecbSig fun n => Spec.Sm4.ecbContract A d n := by
  entry_local [Spec.Sm4.ecbSig, List.length_take, List.length_drop, List.length_map, List.length_range]

theorem sm4CbcDecrypt_local {M : ISA} (A : Abi M) : LocalContract A Spec.Sm4.cbcChainedSig fun n => Spec.Sm4.cbcDecryptChainedContract A n := by
  entry_local [Spec.Sm4.cbcChainedSig, List.length_take, List.length_drop, List.length_map, List.length_range]

theorem sm4CfbDecrypt_local {M : ISA} (A : Abi M) : LocalContract A Spec.Sm4.cfbSig fun n => Spec.Sm4.cfbDecryptContract A n := by
  entry_local [Spec.Sm4.cfbSig, List.length_take, List.length_drop, List.length_map, List.length_range]

theorem sm4Ctr_local {M : ISA} (A : Abi M) : LocalContract A Spec.Sm4.ctrSig fun n => Spec.Sm4.ctrContract A n := by
  entry_local [Spec.Sm4.ctrSig, List.length_take, List.length_drop, List.length_map, List.length_range]

theorem sm4CtrFinal_local {M : ISA} (A : Abi M) : LocalContract A Spec.Sm4.ctrFinalSig fun n => Spec.Sm4.ctrFinalContract A n := by
  entry_local [Spec.Sm4.ctrFinalSig, List.length_take, List.length_drop, List.length_map, List.length_range]

end VG.Proof.Modes
