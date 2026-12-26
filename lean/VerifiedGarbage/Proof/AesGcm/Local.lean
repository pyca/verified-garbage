module

public import VerifiedGarbage.Proof.Framework.EntryLocal
public import VerifiedGarbage.Spec.Gcm.Bitsliced
public import VerifiedGarbage.Spec.Gcm.Contiguous
public import VerifiedGarbage.Spec.Gcm.Contract
public import VerifiedGarbage.Spec.Gcm.Prepared

/-!
# AES-GCM: the contracts read the memory on entry only within the buffers
-/

@[expose] public section

namespace VG.Proof.AesGcm

theorem init_local {M : ISA} (A : Abi M) : LocalContract A Spec.Gcm.initSig fun n => Spec.Gcm.initContract A n := by
  entry_local [Spec.Gcm.initSig, Spec.Gcm.initPre, Spec.Aes.rounds, List.length_take, List.length_drop, Spec.Aes.bytesAt, List.length_map, List.length_range]

theorem streamInit_local {M : ISA} (A : Abi M) : LocalContract A Spec.Gcm.streamInitSig fun n => Spec.Gcm.streamInitContract A n := by
  entry_local [Spec.Gcm.streamInitSig, Spec.Aes.rounds, List.length_take, List.length_drop, Spec.Aes.bytesAt, List.length_map, List.length_range]

theorem streamAad_local {M : ISA} (A : Abi M) : LocalContract A Spec.Gcm.streamAadSig fun n => Spec.Gcm.streamAadContract A n := by
  entry_local [Spec.Gcm.streamAadSig, Spec.Aes.rounds, List.length_take, List.length_drop, Spec.Aes.bytesAt, List.length_map, List.length_range]

theorem streamEncrypt_local {M : ISA} (A : Abi M) : LocalContract A Spec.Gcm.streamCryptSig fun n => Spec.Gcm.streamEncryptContract A n := by
  entry_local [Spec.Gcm.streamCryptSig, Spec.Aes.rounds, List.length_take, List.length_drop, Spec.Aes.bytesAt, List.length_map, List.length_range]

theorem streamDecrypt_local {M : ISA} (A : Abi M) : LocalContract A Spec.Gcm.streamCryptSig fun n => Spec.Gcm.streamDecryptContract A n := by
  entry_local [Spec.Gcm.streamCryptSig, Spec.Aes.rounds, List.length_take, List.length_drop, Spec.Aes.bytesAt, List.length_map, List.length_range]

theorem streamFinish_local {M : ISA} (A : Abi M) : LocalContract A Spec.Gcm.streamFinishSig fun n => Spec.Gcm.streamFinishContract A n := by
  entry_local [Spec.Gcm.streamFinishSig, Spec.Aes.rounds, List.length_take, List.length_drop, Spec.Aes.bytesAt, List.length_map, List.length_range]

theorem streamVerify_local {M : ISA} (A : Abi M) : LocalContract A Spec.Gcm.streamVerifySig fun n => Spec.Gcm.streamVerifyContract A n := by
  entry_local [Spec.Gcm.streamVerifySig, Spec.Aes.rounds, List.length_take, List.length_drop, Spec.Aes.bytesAt, List.length_map, List.length_range]

/-- A prepared key context of AArch64's layout holds 8 powers, and no more. -/
theorem preparedRepr_narrow (m : Mem) (p : Addr) : Spec.Gcm.PreparedRepr m p .narrow =
    (Spec.Gcm.powerCount m p .narrow = 8 ∧ Spec.Gcm.PreparedPowers8Repr m p) := by
  refine propext ⟨fun h => ?_, fun ⟨hc, h⟩ => ⟨fun _ => h, ?_, ?_, fun _ hn => Option.some.inj hn ▸ hc⟩⟩
  · have hc := h.2.2.2 8 rfl
    exact ⟨hc, h.1 (Nat.le_of_eq hc.symm)⟩
  all_goals rw [hc]; exact fun h => absurd h (by decide)

theorem openPrepared_local {M : ISA} (A : Abi M) :
    LocalContract A (Spec.Gcm.openPreparedSig .narrow) fun n => Spec.Gcm.openPreparedContract A n .narrow := by
  unfold Spec.Gcm.openPreparedContract Spec.Gcm.openPreparedPre
  simp only [preparedRepr_narrow]
  entry_local [Spec.Gcm.openPreparedSig, Spec.Gcm.Layout.narrow, Spec.Aes.rounds, List.length_take, List.length_drop, Spec.Aes.bytesAt, List.length_map, List.length_range]

theorem openToPrepared_local {M : ISA} (A : Abi M) :
    LocalContract A (Spec.Gcm.openToPreparedSig .narrow) fun n => Spec.Gcm.openToPreparedContract A n .narrow := by
  unfold Spec.Gcm.openToPreparedContract Spec.Gcm.openToPreparedPre
  simp only [preparedRepr_narrow]
  entry_local [Spec.Gcm.openToPreparedSig, Spec.Gcm.Layout.narrow, Spec.Aes.rounds, List.length_take, List.length_drop, Spec.Aes.bytesAt, List.length_map, List.length_range]

theorem sealContiguousPrepared_local {M : ISA} (A : Abi M) :
    LocalContract A (Spec.Gcm.sealContiguousSig 49) fun n => Spec.Gcm.sealContiguousPreparedContract A n .narrow := by
  unfold Spec.Gcm.sealContiguousPreparedContract Spec.Gcm.sealPreparedPre
  simp only [preparedRepr_narrow]
  entry_local [Spec.Gcm.sealContiguousSig, Spec.Gcm.Layout.narrow, Spec.Aes.rounds, List.length_take, List.length_drop, Spec.Aes.bytesAt, List.length_map, List.length_range]

theorem sealGatherPrepared_local {M : ISA} (A : Abi M) :
    LocalContract A (Spec.Gcm.sealGatherPreparedSig .narrow) fun n => Spec.Gcm.sealGatherPreparedContract A n .narrow := by
  unfold Spec.Gcm.sealGatherPreparedContract Spec.Gcm.sealGatherPreparedPre
  simp only [preparedRepr_narrow]
  entry_local [Spec.Gcm.sealGatherPreparedSig, Spec.Gcm.Layout.narrow, Spec.Aes.rounds, List.length_take, List.length_drop, Spec.Aes.bytesAt, List.length_map, List.length_range]

/-! On x86-64's layout (`Spec.Gcm.Layout.wide`), which a forwarding call needs. -/

theorem streamEncryptPreparedW_local {M : ISA} (A : Abi M) :
    LocalContract A Spec.Gcm.streamCryptPreparedSig fun n => Spec.Gcm.streamEncryptPreparedContract A n := by
  unfold Spec.Gcm.streamEncryptPreparedContract Spec.Gcm.streamCryptPreparedPre Spec.Gcm.streamCryptPreparedLeak
  entry_local [Spec.Gcm.streamCryptPreparedSig, Spec.Gcm.Layout.wide, Spec.Gcm.Layout.countAt, Spec.Gcm.Layout.words, Spec.Gcm.PreparedRepr, Spec.Gcm.powerCount, Spec.Gcm.PreparedPowers8Repr, Spec.Gcm.PreparedPowers16Repr, Spec.Gcm.PreparedPowersRepr, Spec.Gcm.flagLeak, Spec.Aes.rounds, List.length_take, List.length_drop, Spec.Aes.bytesAt, List.length_map, List.length_range]

theorem streamDecryptPreparedW_local {M : ISA} (A : Abi M) :
    LocalContract A Spec.Gcm.streamCryptPreparedSig fun n => Spec.Gcm.streamDecryptPreparedContract A n := by
  unfold Spec.Gcm.streamDecryptPreparedContract Spec.Gcm.streamCryptPreparedPre Spec.Gcm.streamCryptPreparedLeak
  entry_local [Spec.Gcm.streamCryptPreparedSig, Spec.Gcm.Layout.wide, Spec.Gcm.Layout.countAt, Spec.Gcm.Layout.words, Spec.Gcm.PreparedRepr, Spec.Gcm.powerCount, Spec.Gcm.PreparedPowers8Repr, Spec.Gcm.PreparedPowers16Repr, Spec.Gcm.PreparedPowersRepr, Spec.Gcm.flagLeak, Spec.Aes.rounds, List.length_take, List.length_drop, Spec.Aes.bytesAt, List.length_map, List.length_range]

theorem openPreparedW_local {M : ISA} (A : Abi M) :
    LocalContract A Spec.Gcm.openPreparedSig fun n => Spec.Gcm.openPreparedContract A n := by
  unfold Spec.Gcm.openPreparedContract Spec.Gcm.openPreparedPre Spec.Gcm.openPreparedLeak
  entry_local [Spec.Gcm.openPreparedSig, Spec.Gcm.Layout.wide, Spec.Gcm.Layout.countAt, Spec.Gcm.Layout.words, Spec.Gcm.PreparedRepr, Spec.Gcm.powerCount, Spec.Gcm.PreparedPowers8Repr, Spec.Gcm.PreparedPowers16Repr, Spec.Gcm.PreparedPowersRepr, Spec.Gcm.flagLeak, Spec.Aes.rounds, List.length_take, List.length_drop, Spec.Aes.bytesAt, List.length_map, List.length_range]

theorem openToPreparedW_local {M : ISA} (A : Abi M) :
    LocalContract A Spec.Gcm.openToPreparedSig fun n => Spec.Gcm.openToPreparedContract A n := by
  unfold Spec.Gcm.openToPreparedContract Spec.Gcm.openToPreparedPre Spec.Gcm.openToPreparedLeak
  entry_local [Spec.Gcm.openToPreparedSig, Spec.Gcm.Layout.wide, Spec.Gcm.Layout.countAt, Spec.Gcm.Layout.words, Spec.Gcm.PreparedRepr, Spec.Gcm.powerCount, Spec.Gcm.PreparedPowers8Repr, Spec.Gcm.PreparedPowers16Repr, Spec.Gcm.PreparedPowersRepr, Spec.Gcm.flagLeak, Spec.Aes.rounds, List.length_take, List.length_drop, Spec.Aes.bytesAt, List.length_map, List.length_range]

theorem sealGatherPreparedW_local {M : ISA} (A : Abi M) :
    LocalContract A Spec.Gcm.sealGatherPreparedSig fun n => Spec.Gcm.sealGatherPreparedContract A n := by
  unfold Spec.Gcm.sealGatherPreparedContract Spec.Gcm.sealGatherPreparedPre Spec.Gcm.sealGatherPreparedLeak
  entry_local [Spec.Gcm.sealGatherPreparedSig, Spec.Gcm.Layout.wide, Spec.Gcm.Layout.countAt, Spec.Gcm.Layout.words, Spec.Gcm.PreparedRepr, Spec.Gcm.powerCount, Spec.Gcm.PreparedPowers8Repr, Spec.Gcm.PreparedPowers16Repr, Spec.Gcm.PreparedPowersRepr, Spec.Gcm.flagLeak, Spec.Aes.rounds, List.length_take, List.length_drop, Spec.Aes.bytesAt, List.length_map, List.length_range]

theorem sealContiguousPreparedW_local {M : ISA} (A : Abi M) :
    LocalContract A (Spec.Gcm.sealContiguousSig Spec.Gcm.Layout.wide.words) fun n => Spec.Gcm.sealContiguousPreparedContract A n := by
  unfold Spec.Gcm.sealContiguousPreparedContract Spec.Gcm.sealPreparedPre Spec.Gcm.sealPreparedLeak
  entry_local [Spec.Gcm.sealContiguousSig, Spec.Gcm.Layout.wide, Spec.Gcm.Layout.countAt, Spec.Gcm.Layout.words, Spec.Gcm.PreparedRepr, Spec.Gcm.powerCount, Spec.Gcm.PreparedPowers8Repr, Spec.Gcm.PreparedPowers16Repr, Spec.Gcm.PreparedPowersRepr, Spec.Gcm.flagLeak, Spec.Aes.rounds, List.length_take, List.length_drop, Spec.Aes.bytesAt, List.length_map, List.length_range]

/-! The one-shot functions'. -/

theorem open_local {M : ISA} (A : Abi M) :
    LocalContract A Spec.Gcm.openSig fun n => Spec.Gcm.openContract A n := by
  entry_local [Spec.Gcm.openSig, Spec.Gcm.openPre, Spec.Gcm.openPost, Spec.Gcm.openLeak, Spec.Aes.rounds, List.length_take, List.length_drop, Spec.Aes.bytesAt, List.length_map, List.length_range]

theorem openTo_local {M : ISA} (A : Abi M) :
    LocalContract A Spec.Gcm.openToSig fun n => Spec.Gcm.openToContract A n := by
  entry_local [Spec.Gcm.openToSig, Spec.Gcm.openToPre, Spec.Gcm.openToPost, Spec.Gcm.openToLeak, Spec.Aes.rounds, List.length_take, List.length_drop, Spec.Aes.bytesAt, List.length_map, List.length_range]

theorem sealGather_local {M : ISA} (A : Abi M) :
    LocalContract A Spec.Gcm.sealGatherSig fun n => Spec.Gcm.sealGatherContract A n := by
  entry_local [Spec.Gcm.sealGatherSig, Spec.Gcm.sealGatherPre, Spec.Gcm.sealGatherPost, Spec.Aes.rounds, List.length_take, List.length_drop, Spec.Aes.bytesAt, List.length_map, List.length_range]

theorem sealContiguous_local {M : ISA} (A : Abi M) :
    LocalContract A (Spec.Gcm.sealContiguousSig 32) fun n => Spec.Gcm.sealContiguousContract A n := by
  entry_local [Spec.Gcm.sealContiguousSig, Spec.Gcm.sealPre, Spec.Aes.rounds, List.length_take, List.length_drop, Spec.Aes.bytesAt, List.length_map, List.length_range]

/-! The bitsliced functions'. -/

theorem openBitsliced_local {M : ISA} (A : Abi M) :
    LocalContract A Spec.Gcm.openBitslicedSig fun n => Spec.Gcm.openBitslicedContract A n := by
  entry_local [Spec.Gcm.openBitslicedSig, Spec.Gcm.openBitslicedPre, Spec.Gcm.openBitslicedPost, Spec.Gcm.openBitslicedLeak, Spec.Aes.rounds, List.length_take, List.length_drop, Spec.Aes.bytesAt, List.length_map, List.length_range]

theorem openToBitsliced_local {M : ISA} (A : Abi M) :
    LocalContract A Spec.Gcm.openToBitslicedSig fun n => Spec.Gcm.openToBitslicedContract A n := by
  entry_local [Spec.Gcm.openToBitslicedSig, Spec.Gcm.openToBitslicedPre, Spec.Gcm.openToPre, Spec.Gcm.openToBitslicedPost, Spec.Gcm.openToBitslicedLeak, Spec.Aes.rounds, List.length_take, List.length_drop, Spec.Aes.bytesAt, List.length_map, List.length_range]

theorem sealGatherBitsliced_local {M : ISA} (A : Abi M) :
    LocalContract A Spec.Gcm.sealGatherBitslicedSig fun n => Spec.Gcm.sealGatherBitslicedContract A n := by
  entry_local [Spec.Gcm.sealGatherBitslicedSig, Spec.Gcm.sealGatherBitslicedPre, Spec.Gcm.sealGatherBitslicedPost, Spec.Aes.rounds, List.length_take, List.length_drop, Spec.Aes.bytesAt, List.length_map, List.length_range]

theorem sealContiguousBitsliced_local {M : ISA} (A : Abi M) :
    LocalContract A (Spec.Gcm.sealContiguousAuxSig Spec.Gcm.bitslicedParam)
      fun n => Spec.Gcm.sealContiguousBitslicedContract A n := by
  entry_local [Spec.Gcm.sealContiguousAuxSig, Spec.Gcm.bitslicedParam, Spec.Gcm.sealBitslicedPre, Spec.Aes.rounds, List.length_take, List.length_drop, Spec.Aes.bytesAt, List.length_map, List.length_range]

end VG.Proof.AesGcm
