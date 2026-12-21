module

public import VerifiedGarbage.Spec.GcmSiv.Contract
public import VerifiedGarbage.Proof.AesCbc.Wipe
public import VerifiedGarbage.Proof.AesEcb.Wipe
public import VerifiedGarbage.Proof.Framework.EntryLocal
public import VerifiedGarbage.Spec.Ccm.Contract
public import VerifiedGarbage.Spec.Cfb.Contract
public import VerifiedGarbage.Spec.Cfb.Final
public import VerifiedGarbage.Spec.Cfb8.Contract
public import VerifiedGarbage.Spec.Cmac.Contract
public import VerifiedGarbage.Spec.Ctr.Contract
public import VerifiedGarbage.Spec.Ctr.Final
public import VerifiedGarbage.Spec.Ocb.Contract
public import VerifiedGarbage.Spec.Ofb.Contract
public import VerifiedGarbage.Spec.Ofb.Final
public import VerifiedGarbage.Spec.Siv.Contract
public import VerifiedGarbage.Spec.Xts.Contract

/-!
# AES's modes: the contracts read the memory on entry only within the buffers
-/

@[expose] public section

namespace VG.Proof.Modes

theorem ctr_local {M : ISA} (A : Abi M) : LocalContract A Spec.Ctr.aesSig fun n => Spec.Ctr.aesContract A n := by
  entry_local [Spec.Ctr.aesSig, Spec.Aes.rounds, List.length_take, List.length_drop, Spec.Aes.bytesAt, List.length_map, List.length_range]

theorem ctrFinal_local {M : ISA} (A : Abi M) : LocalContract A Spec.Ctr.aesFinalSig fun n => Spec.Ctr.aesFinalContract A n := by
  entry_local [Spec.Ctr.aesFinalSig, Spec.Aes.rounds, List.length_take, List.length_drop, Spec.Aes.bytesAt, List.length_map, List.length_range]

theorem ofb_local {M : ISA} (A : Abi M) : LocalContract A Spec.Ofb.aesSig fun n => Spec.Ofb.aesContract A n := by
  entry_local [Spec.Ofb.aesSig, Spec.Aes.rounds, List.length_take, List.length_drop, Spec.Aes.bytesAt, List.length_map, List.length_range]

theorem ofbFinal_local {M : ISA} (A : Abi M) : LocalContract A Spec.Ofb.aesFinalSig fun n => Spec.Ofb.aesFinalContract A n := by
  entry_local [Spec.Ofb.aesFinalSig, Spec.Aes.rounds, List.length_take, List.length_drop, Spec.Aes.bytesAt, List.length_map, List.length_range]

theorem cfbEncrypt_local {M : ISA} (A : Abi M) : LocalContract A Spec.Cfb.aesSig fun n => Spec.Cfb.aesEncryptContract A n := by
  entry_local [Spec.Cfb.aesSig, Spec.Aes.rounds, List.length_take, List.length_drop, Spec.Aes.bytesAt, List.length_map, List.length_range]

theorem cfbEncryptFinal_local {M : ISA} (A : Abi M) : LocalContract A Spec.Cfb.aesFinalSig fun n => Spec.Cfb.aesEncryptFinalContract A n := by
  entry_local [Spec.Cfb.aesFinalSig, Spec.Aes.rounds, List.length_take, List.length_drop, Spec.Aes.bytesAt, List.length_map, List.length_range]

theorem cfbDecryptFinal_local {M : ISA} (A : Abi M) : LocalContract A Spec.Cfb.aesFinalSig fun n => Spec.Cfb.aesDecryptFinalContract A n := by
  entry_local [Spec.Cfb.aesFinalSig, Spec.Aes.rounds, List.length_take, List.length_drop, Spec.Aes.bytesAt, List.length_map, List.length_range]

theorem cfb8Encrypt_local {M : ISA} (A : Abi M) : LocalContract A Spec.Cfb8.aesSig fun n => Spec.Cfb8.aesEncryptContract A n := by
  entry_local [Spec.Cfb8.aesSig, Spec.Aes.rounds, List.length_take, List.length_drop, Spec.Aes.bytesAt, List.length_map, List.length_range]

theorem cfbDecrypt_local {M : ISA} (A : Abi M) : LocalContract A Spec.Cfb.aesSig fun n => Spec.Cfb.aesDecryptContract A n := by
  entry_local [Spec.Cfb.aesSig]

theorem cfb8Decrypt_local {M : ISA} (A : Abi M) : LocalContract A Spec.Cfb8.aesSig fun n => Spec.Cfb8.aesDecryptContract A n := by
  entry_local [Spec.Cfb8.aesSig, Spec.Aes.rounds, List.length_take, List.length_drop, Spec.Aes.bytesAt, List.length_map, List.length_range]

theorem xtsEncrypt_local {M : ISA} (A : Abi M) : LocalContract A Spec.Xts.aesUnitSig fun n => Spec.Xts.aesEncryptUnitContract A n := by
  entry_local [Spec.Xts.aesUnitSig, Spec.Aes.rounds, List.length_take, List.length_drop, Spec.Aes.bytesAt, List.length_map, List.length_range]

theorem xtsDecrypt_local {M : ISA} (A : Abi M) : LocalContract A Spec.Xts.aesUnitSig fun n => Spec.Xts.aesDecryptUnitContract A n := by
  entry_local [Spec.Xts.aesUnitSig, Spec.Aes.rounds, List.length_take, List.length_drop, Spec.Aes.bytesAt, List.length_map, List.length_range]

theorem ccmSeal_local {M : ISA} (A : Abi M) : LocalContract A Spec.Ccm.sealSig fun n => Spec.Ccm.sealContract A n := by
  entry_local [Spec.Ccm.sealSig, Spec.Aes.rounds, List.length_take, List.length_drop, Spec.Aes.bytesAt, List.length_map, List.length_range]

theorem ccmOpen_local {M : ISA} (A : Abi M) : LocalContract A Spec.Ccm.openSig fun n => Spec.Ccm.openContract A n := by
  entry_local [Spec.Ccm.openSig, Spec.Aes.rounds, List.length_take, List.length_drop, Spec.Aes.bytesAt, List.length_map, List.length_range]

theorem ocbInit_local {M : ISA} (A : Abi M) : LocalContract A Spec.Ocb.initSig fun n => Spec.Ocb.initContract A n := by
  entry_local [Spec.Ocb.initSig, Spec.Ocb.initPre, Spec.Aes.rounds, List.length_take, List.length_drop, Spec.Aes.bytesAt, List.length_map, List.length_range]

theorem ocbSeal_local {M : ISA} (A : Abi M) : LocalContract A Spec.Ocb.sealSig fun n => Spec.Ocb.sealContract A n := by
  entry_local [Spec.Ocb.sealSig, Spec.Aes.rounds, List.length_take, List.length_drop, Spec.Aes.bytesAt, List.length_map, List.length_range]

theorem ocbOpen_local {M : ISA} (A : Abi M) : LocalContract A Spec.Ocb.openSig fun n => Spec.Ocb.openContract A n := by
  entry_local [Spec.Ocb.openSig, Spec.Aes.rounds, List.length_take, List.length_drop, Spec.Aes.bytesAt, List.length_map, List.length_range]

theorem sivInit_local {M : ISA} (A : Abi M) : LocalContract A Spec.Siv.initSig fun n => Spec.Siv.initContract A n := by
  entry_local [Spec.Siv.initSig, Spec.Aes.rounds, List.length_take, List.length_drop, Spec.Aes.bytesAt, List.length_map, List.length_range]

theorem sivEncrypt_local {M : ISA} (A : Abi M) : LocalContract A Spec.Siv.encryptSig fun n => Spec.Siv.encryptContract A n := by
  entry_local [Spec.Siv.encryptSig, Spec.Aes.rounds, List.length_take, List.length_drop, Spec.Aes.bytesAt, List.length_map, List.length_range]

theorem sivDecrypt_local {M : ISA} (A : Abi M) : LocalContract A Spec.Siv.decryptSig fun n => Spec.Siv.decryptContract A n := by
  entry_local [Spec.Siv.decryptSig, Spec.Aes.rounds, List.length_take, List.length_drop, Spec.Aes.bytesAt, List.length_map, List.length_range]

theorem cmacInit_local {M : ISA} (A : Abi M) : LocalContract A Spec.Cmac.aesInitSig fun n => Spec.Cmac.aesInitContract A n := by
  entry_local [Spec.Cmac.aesInitSig, Spec.Aes.rounds, List.length_take, List.length_drop, Spec.Aes.bytesAt, List.length_map, List.length_range]

theorem cmacAbsorb_local {M : ISA} (A : Abi M) : LocalContract A Spec.Cmac.aesAbsorbSig fun n => Spec.Cmac.aesAbsorbContract A n := by
  entry_local [Spec.Cmac.aesAbsorbSig, Spec.Cmac.chainedLen, Spec.Aes.rounds, List.length_take, List.length_drop, Spec.Aes.bytesAt, List.length_map, List.length_range]

theorem cmacFinish_local {M : ISA} (A : Abi M) : LocalContract A Spec.Cmac.aesFinishSig fun n => Spec.Cmac.aesFinishContract A n := by
  entry_local [Spec.Cmac.aesFinishSig, Spec.Cmac.chainedLen, Spec.Aes.rounds, List.length_take, List.length_drop, Spec.Aes.bytesAt, List.length_map, List.length_range]

theorem cbcEncrypt_local (S : Nat → Bool) {M : ISA} (A : Abi M) :
    LocalContract A Spec.Cbc.aesSig fun n => AesCbc.Wipe.wipedContract AesCbc.Wipe.encPost S A n := by
  entry_local [Spec.Cbc.aesSig, Spec.Aes.rounds, List.length_take, List.length_drop, Spec.Aes.bytesAt, List.length_map, List.length_range]

theorem cbcDecrypt_local (S : Nat → Bool) {M : ISA} (A : Abi M) :
    LocalContract A Spec.Cbc.aesSig fun n => AesCbc.Wipe.wipedContract AesCbc.Wipe.decPost S A n := by
  entry_local [Spec.Cbc.aesSig, Spec.Aes.rounds, List.length_take, List.length_drop, Spec.Aes.bytesAt, List.length_map, List.length_range]

theorem ecb_local (g : List Byte → Spec.Aes.State → Spec.Aes.State) (w : Nat) {M : ISA} (A : Abi M) :
    LocalContract A Spec.Aes.blocksSig fun n => AesEcb.wipedContract g w A n := by
  entry_local [Spec.Aes.blocksSig, Spec.Aes.rounds, List.length_take, List.length_drop, Spec.Aes.bytesAt, List.length_map, List.length_range]

theorem gcmSivSeal_local {M : ISA} (A : Abi M) : LocalContract A Spec.GcmSiv.sealSig fun n => Spec.GcmSiv.sealContract A n := by
  entry_local [Spec.GcmSiv.sealSig, Spec.Aes.rounds, List.length_take, List.length_drop, Spec.Aes.bytesAt, List.length_map, List.length_range]

theorem gcmSivOpen_local {M : ISA} (A : Abi M) : LocalContract A Spec.GcmSiv.openSig fun n => Spec.GcmSiv.openContract A n := by
  entry_local [Spec.GcmSiv.openSig, Spec.Aes.rounds, List.length_take, List.length_drop, Spec.Aes.bytesAt, List.length_map, List.length_range]

end VG.Proof.Modes
