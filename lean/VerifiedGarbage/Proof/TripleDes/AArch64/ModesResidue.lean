module

public import VerifiedGarbage.Impl.TripleDes.AArch64.Fn
public meta import VerifiedGarbage.Impl.TripleDes.AArch64.Fn
public import VerifiedGarbage.TCB.Registration
public import VerifiedGarbage.Impl.TripleDes.AArch64.BitsliceAlloc
public meta import VerifiedGarbage.Impl.TripleDes.AArch64.BitsliceAlloc
public import VerifiedGarbage.Proof.Framework.AArch64.Exec
public meta import VerifiedGarbage.Proof.Framework.AArch64.Exec
public import VerifiedGarbage.Proof.Framework.AArch64.Lit
public meta import VerifiedGarbage.Proof.Framework.AArch64.Lit
public import VerifiedGarbage.Proof.Framework.AArch64.Simd
public meta import VerifiedGarbage.Proof.Framework.AArch64.Simd
public import VerifiedGarbage.Proof.Framework.AArch64.Simd64
public meta import VerifiedGarbage.Proof.Framework.AArch64.Simd64
public import VerifiedGarbage.Proof.Framework.AArch64.StackScratch
public meta import VerifiedGarbage.Proof.Framework.AArch64.StackScratch
public import VerifiedGarbage.Proof.Framework.AddrArith
public meta import VerifiedGarbage.Proof.Framework.AddrArith
public import VerifiedGarbage.Proof.Framework.Offset
public meta import VerifiedGarbage.Proof.Framework.Offset
public import VerifiedGarbage.Proof.Framework.RegionsSub
public meta import VerifiedGarbage.Proof.Framework.RegionsSub
public import VerifiedGarbage.Proof.Rc2.AArch64.BlockIO
public meta import VerifiedGarbage.Proof.Rc2.AArch64.BlockIO
public import VerifiedGarbage.Proof.Rc2.AArch64.Cipher
public meta import VerifiedGarbage.Proof.Rc2.AArch64.Cipher
public import VerifiedGarbage.Proof.Rc2.AArch64.MemOps
public meta import VerifiedGarbage.Proof.Rc2.AArch64.MemOps
public import VerifiedGarbage.Proof.TripleDes.AArch64.Bitsliced.Verified
public meta import VerifiedGarbage.Proof.TripleDes.AArch64.Bitsliced.Verified
public import VerifiedGarbage.Proof.TripleDes.AArch64.Box
public meta import VerifiedGarbage.Proof.TripleDes.AArch64.Box
public import VerifiedGarbage.Proof.TripleDes.AArch64.CbcTables
public meta import VerifiedGarbage.Proof.TripleDes.AArch64.CbcTables
public import VerifiedGarbage.Proof.TripleDes.AArch64.CbcVerified
public meta import VerifiedGarbage.Proof.TripleDes.AArch64.CbcVerified
public import VerifiedGarbage.Proof.TripleDes.AArch64.FbFinalVerified
public meta import VerifiedGarbage.Proof.TripleDes.AArch64.FbFinalVerified
public import VerifiedGarbage.Proof.TripleDes.AArch64.FbVerified
public meta import VerifiedGarbage.Proof.TripleDes.AArch64.FbVerified
public import VerifiedGarbage.Proof.TripleDes.AArch64.Frame
public meta import VerifiedGarbage.Proof.TripleDes.AArch64.Frame
public import VerifiedGarbage.Proof.TripleDes.AArch64.Key.Correct
public meta import VerifiedGarbage.Proof.TripleDes.AArch64.Key.Correct
public import VerifiedGarbage.Proof.TripleDes.AArch64.Key.Verified
public meta import VerifiedGarbage.Proof.TripleDes.AArch64.Key.Verified
public import VerifiedGarbage.Proof.TripleDes.AArch64.Permutation
public meta import VerifiedGarbage.Proof.TripleDes.AArch64.Permutation
public import VerifiedGarbage.Proof.TripleDes.AArch64.RoundBody
public meta import VerifiedGarbage.Proof.TripleDes.AArch64.RoundBody
public import VerifiedGarbage.Proof.TripleDes.AArch64.ShortCbc
public meta import VerifiedGarbage.Proof.TripleDes.AArch64.ShortCbc
public import VerifiedGarbage.Proof.TripleDes.AArch64.ShortCfb
public meta import VerifiedGarbage.Proof.TripleDes.AArch64.ShortCfb
public import VerifiedGarbage.Proof.TripleDes.AArch64.ShortEcb
public meta import VerifiedGarbage.Proof.TripleDes.AArch64.ShortEcb
public import VerifiedGarbage.Proof.TripleDes.AArch64.VerifiedBlock
public meta import VerifiedGarbage.Proof.TripleDes.AArch64.VerifiedBlock
public import VerifiedGarbage.Proof.TripleDes.Bytes
public meta import VerifiedGarbage.Proof.TripleDes.Bytes
public import VerifiedGarbage.Proof.TripleDes.Permutation
public meta import VerifiedGarbage.Proof.TripleDes.Permutation
import VerifiedGarbage.Proof.Framework.AArch64.Framed
import VerifiedGarbage.Proof.Framework.AArch64.ScrubProved
meta import VerifiedGarbage.Proof.Framework.AArch64.ScrubProved
import VerifiedGarbage.Proof.TripleDes.AArch64.FbFinalLit
meta import VerifiedGarbage.Proof.TripleDes.AArch64.FbFinalLit
import VerifiedGarbage.Proof.TripleDes.AArch64.FbLit
meta import VerifiedGarbage.Proof.TripleDes.AArch64.FbLit
import VerifiedGarbage.Proof.TripleDes.AArch64.Bitsliced.Lit
meta import VerifiedGarbage.Proof.TripleDes.AArch64.Bitsliced.Lit

/-!
# Triple DES on AArch64 returns without secret residue

Triple DES's ECB, CBC, CFB64, CFB8 and OFB functions run in frames of 464 to
1120 bytes. They clear every register they may write, and zero those bytes by
a loop (`scrubOfC`).
-/

@[expose] public section

namespace VG.Proof.TripleDes.AArch64.ModesResidue

open VG VG.AArch64 VG.AArch64.Scrub

/-- `ecbEncryptCode_scrubbed`, before the function is put in its frame. -/
theorem _root_.VG.Proof.TripleDes.AArch64.ModesResidue.ecbEncryptCode_scrubbed.body :
    VerifiedScrubbed AArch64.target Impl.TripleDes.AArch64.Fn.ecbEncrypt.body
      (Spec.TripleDes.ecbContract AArch64.abi Spec.TripleDes.Direction.encrypt 1024) 0 :=
  verifiedScrubbedOfC (Proof.TripleDes.AArch64.ecb_framed Proof.TripleDes.AArch64.Short.ecbEncrypt_verified)
    (scrubAllOk_regs (sig := Spec.TripleDes.ecbSig) (by decide) (by decide) (Nat.le_refl _) (Proof.TripleDes.ecbPostOut_local _ .encrypt))
    (by decide) (by lit_decide) (by lit_decide) (.inl rfl)

/-- The function as its registration binds it: it meets its contract in constant time and returns
without secret residue. -/
theorem _root_.VG.Proof.TripleDes.AArch64.ModesResidue.ecbEncryptCode_scrubbed :
    VerifiedScrubbed AArch64.target Impl.TripleDes.AArch64.Fn.ecbEncrypt
      (Spec.TripleDes.ecbContract AArch64.abi Spec.TripleDes.Direction.encrypt (1024 + 16)) 0 :=
  AArch64.framed_scrubbed .abi Proof.TripleDes.AArch64.ModesResidue.ecbEncryptCode_scrubbed.body
    (by rw [Impl.TripleDes.AArch64.Fn.ecbEncrypt.body, Impl.Scrub.AArch64.scrubOfC]; exact AArch64.noIcall_scrubAllC (by lit_decide)) (by decide)
    (fun vs m m₁ m₂ r hl _ => Proof.TripleDes.ecbPostOut_local _ _ vs m m₁ m₂ r hl)
    (AArch64.sat_regsOf (List.replicate 8 0) (by decide) (by decide) (by decide +kernel) trivial)

/-- `ecbDecryptCode_scrubbed`, before the function is put in its frame. -/
theorem _root_.VG.Proof.TripleDes.AArch64.ModesResidue.ecbDecryptCode_scrubbed.body :
    VerifiedScrubbed AArch64.target Impl.TripleDes.AArch64.Fn.ecbDecrypt.body
      (Spec.TripleDes.ecbContract AArch64.abi Spec.TripleDes.Direction.decrypt 1024) 0 :=
  verifiedScrubbedOfC (Proof.TripleDes.AArch64.ecb_framed Proof.TripleDes.AArch64.Short.ecbDecrypt_verified)
    (scrubAllOk_regs (sig := Spec.TripleDes.ecbSig) (by decide) (by decide) (Nat.le_refl _) (Proof.TripleDes.ecbPostOut_local _ .decrypt))
    (by decide) (by lit_decide) (by lit_decide) (.inl rfl)

/-- The function as its registration binds it: it meets its contract in constant time and returns
without secret residue. -/
theorem _root_.VG.Proof.TripleDes.AArch64.ModesResidue.ecbDecryptCode_scrubbed :
    VerifiedScrubbed AArch64.target Impl.TripleDes.AArch64.Fn.ecbDecrypt
      (Spec.TripleDes.ecbContract AArch64.abi Spec.TripleDes.Direction.decrypt (1024 + 16)) 0 :=
  AArch64.framed_scrubbed .abi Proof.TripleDes.AArch64.ModesResidue.ecbDecryptCode_scrubbed.body
    (by rw [Impl.TripleDes.AArch64.Fn.ecbDecrypt.body, Impl.Scrub.AArch64.scrubOfC]; exact AArch64.noIcall_scrubAllC (by lit_decide)) (by decide)
    (fun vs m m₁ m₂ r hl _ => Proof.TripleDes.ecbPostOut_local _ _ vs m m₁ m₂ r hl)
    (AArch64.sat_regsOf (List.replicate 8 0) (by decide) (by decide) (by decide +kernel) trivial)

/-- `cbcEncryptChainedCode_scrubbed`, before the function is put in its frame. -/
theorem _root_.VG.Proof.TripleDes.AArch64.ModesResidue.cbcEncryptChainedCode_scrubbed.body :
    VerifiedScrubbed AArch64.target Impl.TripleDes.AArch64.Fn.cbcEncryptChained.body
      (Spec.TripleDes.cbcEncryptChainedContract AArch64.abi 464) 0 :=
  verifiedScrubbedOfC Proof.TripleDes.AArch64.TablesCbc.framed
    (scrubAllOk_regs (sig := Spec.TripleDes.cbcChainedSig) (by decide) (by decide) (Nat.le_refl _) (Proof.TripleDes.cbcEncChainedPostOut_local _))
    (by decide) (by lit_decide) (by lit_decide) (.inl rfl)

/-- The function as its registration binds it: it meets its contract in constant time and returns
without secret residue. -/
theorem _root_.VG.Proof.TripleDes.AArch64.ModesResidue.cbcEncryptChainedCode_scrubbed :
    VerifiedScrubbed AArch64.target Impl.TripleDes.AArch64.Fn.cbcEncryptChained
      (Spec.TripleDes.cbcEncryptChainedContract AArch64.abi (464 + 16)) 0 :=
  AArch64.framed_scrubbed .abi Proof.TripleDes.AArch64.ModesResidue.cbcEncryptChainedCode_scrubbed.body
    (by rw [Impl.TripleDes.AArch64.Fn.cbcEncryptChained.body, Impl.Scrub.AArch64.scrubOfC]; exact AArch64.noIcall_scrubAllC (by lit_decide)) (by decide)
    (fun vs m m₁ m₂ r hl _ => Proof.TripleDes.cbcEncChainedPostOut_local _ vs m m₁ m₂ r hl)
    (AArch64.sat_regsOf (List.replicate 8 0) (by decide) (by decide) (by decide +kernel) trivial)

/-- `cbcDecryptChainedCode_scrubbed`, before the function is put in its frame. -/
theorem _root_.VG.Proof.TripleDes.AArch64.ModesResidue.cbcDecryptChainedCode_scrubbed.body :
    VerifiedScrubbed AArch64.target Impl.TripleDes.AArch64.Fn.cbcDecryptChained.body
      (Spec.TripleDes.cbcDecryptChainedContract AArch64.abi 1120) 0 :=
  verifiedScrubbedOfC Proof.TripleDes.AArch64.Short.Cbc.cbcDecryptChained_framed
    (scrubAllOk_regs (sig := Spec.TripleDes.cbcChainedSig) (by decide) (by decide) (Nat.le_refl _) (Proof.TripleDes.cbcDecChainedPostOut_local _))
    (by decide) (by lit_decide) (by lit_decide) (.inl rfl)

/-- The function as its registration binds it: it meets its contract in constant time and returns
without secret residue. -/
theorem _root_.VG.Proof.TripleDes.AArch64.ModesResidue.cbcDecryptChainedCode_scrubbed :
    VerifiedScrubbed AArch64.target Impl.TripleDes.AArch64.Fn.cbcDecryptChained
      (Spec.TripleDes.cbcDecryptChainedContract AArch64.abi (1120 + 16)) 0 :=
  AArch64.framed_scrubbed .abi Proof.TripleDes.AArch64.ModesResidue.cbcDecryptChainedCode_scrubbed.body
    (by rw [Impl.TripleDes.AArch64.Fn.cbcDecryptChained.body, Impl.Scrub.AArch64.scrubOfC]; exact AArch64.noIcall_scrubAllC (by lit_decide)) (by decide)
    (fun vs m m₁ m₂ r hl _ => Proof.TripleDes.cbcDecChainedPostOut_local _ vs m m₁ m₂ r hl)
    (AArch64.sat_regsOf (List.replicate 8 0) (by decide) (by decide) (by decide +kernel) trivial)

/-- `cfbEncryptCode_scrubbed`, before the function is put in its frame. -/
theorem _root_.VG.Proof.TripleDes.AArch64.ModesResidue.cfbEncryptCode_scrubbed.body :
    VerifiedScrubbed AArch64.target Impl.TripleDes.AArch64.Fn.cfbEncrypt.body
      (Spec.TripleDes.cfbEncryptContract AArch64.abi 560) 0 :=
  verifiedScrubbedOfC Proof.TripleDes.AArch64.cfbEncrypt_framed
    (scrubAllOk_regs (sig := Spec.TripleDes.cfbSig) (by decide) (by decide) (Nat.le_refl _) (Proof.TripleDes.cfbEncPostOut_local _))
    (by decide) (by lit_decide) (by lit_decide) (.inl rfl)

/-- The function as its registration binds it: it meets its contract in constant time and returns
without secret residue. -/
theorem _root_.VG.Proof.TripleDes.AArch64.ModesResidue.cfbEncryptCode_scrubbed :
    VerifiedScrubbed AArch64.target Impl.TripleDes.AArch64.Fn.cfbEncrypt
      (Spec.TripleDes.cfbEncryptContract AArch64.abi (560 + 16)) 0 :=
  AArch64.framed_scrubbed .abi Proof.TripleDes.AArch64.ModesResidue.cfbEncryptCode_scrubbed.body
    (by rw [Impl.TripleDes.AArch64.Fn.cfbEncrypt.body, Impl.Scrub.AArch64.scrubOfC]; exact AArch64.noIcall_scrubAllC (by lit_decide)) (by decide)
    (fun vs m m₁ m₂ r hl _ => Proof.TripleDes.cfbEncPostOut_local _ vs m m₁ m₂ r hl)
    (AArch64.sat_regsOf (List.replicate 8 0) (by decide) (by decide) (by decide +kernel) trivial)

/-- `cfbDecryptCode_scrubbed`, before the function is put in its frame. -/
theorem _root_.VG.Proof.TripleDes.AArch64.ModesResidue.cfbDecryptCode_scrubbed.body :
    VerifiedScrubbed AArch64.target Impl.TripleDes.AArch64.Fn.cfbDecrypt.body
      (Spec.TripleDes.cfbDecryptContract AArch64.abi 1120) 0 :=
  verifiedScrubbedOfC Proof.TripleDes.AArch64.Short.Cbc.Cfb.cfb64Decrypt_framed
    (scrubAllOk_regs (sig := Spec.TripleDes.cfbSig) (by decide) (by decide) (Nat.le_refl _) (Proof.TripleDes.cfbDecPostOut_local _))
    (by decide) (by lit_decide) (by lit_decide) (.inl rfl)

/-- The function as its registration binds it: it meets its contract in constant time and returns
without secret residue. -/
theorem _root_.VG.Proof.TripleDes.AArch64.ModesResidue.cfbDecryptCode_scrubbed :
    VerifiedScrubbed AArch64.target Impl.TripleDes.AArch64.Fn.cfbDecrypt
      (Spec.TripleDes.cfbDecryptContract AArch64.abi (1120 + 16)) 0 :=
  AArch64.framed_scrubbed .abi Proof.TripleDes.AArch64.ModesResidue.cfbDecryptCode_scrubbed.body
    (by rw [Impl.TripleDes.AArch64.Fn.cfbDecrypt.body, Impl.Scrub.AArch64.scrubOfC]; exact AArch64.noIcall_scrubAllC (by lit_decide)) (by decide)
    (fun vs m m₁ m₂ r hl _ => Proof.TripleDes.cfbDecPostOut_local _ vs m m₁ m₂ r hl)
    (AArch64.sat_regsOf (List.replicate 8 0) (by decide) (by decide) (by decide +kernel) trivial)

/-- `cfbEncryptFinalCode_scrubbed`, before the function is put in its frame. -/
theorem _root_.VG.Proof.TripleDes.AArch64.ModesResidue.cfbEncryptFinalCode_scrubbed.body :
    VerifiedScrubbed AArch64.target Impl.TripleDes.AArch64.Fn.cfbEncryptFinal.body
      (Spec.TripleDes.cfbEncryptFinalContract AArch64.abi 560) 0 :=
  verifiedScrubbedOfC Proof.TripleDes.AArch64.cfbEncryptFinal_framed
    (scrubAllOk_regs (sig := Spec.TripleDes.cfbFinalSig) (by decide) (by decide) (Nat.le_refl _) (Proof.Modes.encFinalPost_local _))
    (by decide) (by lit_decide) (by lit_decide) (.inl rfl)

/-- The function as its registration binds it: it meets its contract in constant time and returns
without secret residue. -/
theorem _root_.VG.Proof.TripleDes.AArch64.ModesResidue.cfbEncryptFinalCode_scrubbed :
    VerifiedScrubbed AArch64.target Impl.TripleDes.AArch64.Fn.cfbEncryptFinal
      (Spec.TripleDes.cfbEncryptFinalContract AArch64.abi (560 + 16)) 0 :=
  AArch64.framed_scrubbed .abi Proof.TripleDes.AArch64.ModesResidue.cfbEncryptFinalCode_scrubbed.body
    (by rw [Impl.TripleDes.AArch64.Fn.cfbEncryptFinal.body, Impl.Scrub.AArch64.scrubOfC]; exact AArch64.noIcall_scrubAllC (by lit_decide)) (by decide)
    (fun vs m m₁ m₂ r hl _ => Proof.Modes.encFinalPost_local _ vs m m₁ m₂ r hl)
    (AArch64.sat_regsOf (List.replicate 8 0) (by decide) (by decide) (by decide +kernel) trivial)

/-- `cfbDecryptFinalCode_scrubbed`, before the function is put in its frame. -/
theorem _root_.VG.Proof.TripleDes.AArch64.ModesResidue.cfbDecryptFinalCode_scrubbed.body :
    VerifiedScrubbed AArch64.target Impl.TripleDes.AArch64.Fn.cfbDecryptFinal.body
      (Spec.TripleDes.cfbDecryptFinalContract AArch64.abi 560) 0 :=
  verifiedScrubbedOfC Proof.TripleDes.AArch64.cfbDecryptFinal_framed
    (scrubAllOk_regs (sig := Spec.TripleDes.cfbFinalSig) (by decide) (by decide) (Nat.le_refl _) (Proof.Modes.decFinalPost_local _))
    (by decide) (by lit_decide) (by lit_decide) (.inl rfl)

/-- The function as its registration binds it: it meets its contract in constant time and returns
without secret residue. -/
theorem _root_.VG.Proof.TripleDes.AArch64.ModesResidue.cfbDecryptFinalCode_scrubbed :
    VerifiedScrubbed AArch64.target Impl.TripleDes.AArch64.Fn.cfbDecryptFinal
      (Spec.TripleDes.cfbDecryptFinalContract AArch64.abi (560 + 16)) 0 :=
  AArch64.framed_scrubbed .abi Proof.TripleDes.AArch64.ModesResidue.cfbDecryptFinalCode_scrubbed.body
    (by rw [Impl.TripleDes.AArch64.Fn.cfbDecryptFinal.body, Impl.Scrub.AArch64.scrubOfC]; exact AArch64.noIcall_scrubAllC (by lit_decide)) (by decide)
    (fun vs m m₁ m₂ r hl _ => Proof.Modes.decFinalPost_local _ vs m m₁ m₂ r hl)
    (AArch64.sat_regsOf (List.replicate 8 0) (by decide) (by decide) (by decide +kernel) trivial)

/-- `cfb8EncryptCode_scrubbed`, before the function is put in its frame. -/
theorem _root_.VG.Proof.TripleDes.AArch64.ModesResidue.cfb8EncryptCode_scrubbed.body :
    VerifiedScrubbed AArch64.target Impl.TripleDes.AArch64.Fn.cfb8Encrypt.body
      (Spec.TripleDes.cfb8EncryptContract AArch64.abi 560) 0 :=
  verifiedScrubbedOfC Proof.TripleDes.AArch64.cfb8Encrypt_framed
    (scrubAllOk_regs (sig := Spec.TripleDes.cfb8Sig) (by decide) (by decide) (Nat.le_refl _) (Proof.TripleDes.cfb8EncPostOut_local _))
    (by decide) (by lit_decide) (by lit_decide) (.inl rfl)

/-- The function as its registration binds it: it meets its contract in constant time and returns
without secret residue. -/
theorem _root_.VG.Proof.TripleDes.AArch64.ModesResidue.cfb8EncryptCode_scrubbed :
    VerifiedScrubbed AArch64.target Impl.TripleDes.AArch64.Fn.cfb8Encrypt
      (Spec.TripleDes.cfb8EncryptContract AArch64.abi (560 + 16)) 0 :=
  AArch64.framed_scrubbed .abi Proof.TripleDes.AArch64.ModesResidue.cfb8EncryptCode_scrubbed.body
    (by rw [Impl.TripleDes.AArch64.Fn.cfb8Encrypt.body, Impl.Scrub.AArch64.scrubOfC]; exact AArch64.noIcall_scrubAllC (by lit_decide)) (by decide)
    (fun vs m m₁ m₂ r hl _ => Proof.TripleDes.cfb8EncPostOut_local _ vs m m₁ m₂ r hl)
    (AArch64.sat_regsOf (List.replicate 8 0) (by decide) (by decide) (by decide +kernel) trivial)

/-- `cfb8DecryptCode_scrubbed`, before the function is put in its frame. -/
theorem _root_.VG.Proof.TripleDes.AArch64.ModesResidue.cfb8DecryptCode_scrubbed.body :
    VerifiedScrubbed AArch64.target Impl.TripleDes.AArch64.Fn.cfb8Decrypt.body
      (Spec.TripleDes.cfb8DecryptContract AArch64.abi 560) 0 :=
  verifiedScrubbedOfC Proof.TripleDes.AArch64.cfb8Decrypt_framed
    (scrubAllOk_regs (sig := Spec.TripleDes.cfb8Sig) (by decide) (by decide) (Nat.le_refl _) (Proof.TripleDes.cfb8DecPostOut_local _))
    (by decide) (by lit_decide) (by lit_decide) (.inl rfl)

/-- The function as its registration binds it: it meets its contract in constant time and returns
without secret residue. -/
theorem _root_.VG.Proof.TripleDes.AArch64.ModesResidue.cfb8DecryptCode_scrubbed :
    VerifiedScrubbed AArch64.target Impl.TripleDes.AArch64.Fn.cfb8Decrypt
      (Spec.TripleDes.cfb8DecryptContract AArch64.abi (560 + 16)) 0 :=
  AArch64.framed_scrubbed .abi Proof.TripleDes.AArch64.ModesResidue.cfb8DecryptCode_scrubbed.body
    (by rw [Impl.TripleDes.AArch64.Fn.cfb8Decrypt.body, Impl.Scrub.AArch64.scrubOfC]; exact AArch64.noIcall_scrubAllC (by lit_decide)) (by decide)
    (fun vs m m₁ m₂ r hl _ => Proof.TripleDes.cfb8DecPostOut_local _ vs m m₁ m₂ r hl)
    (AArch64.sat_regsOf (List.replicate 8 0) (by decide) (by decide) (by decide +kernel) trivial)

/-- `ofbCode_scrubbed`, before the function is put in its frame. -/
theorem _root_.VG.Proof.TripleDes.AArch64.ModesResidue.ofbCode_scrubbed.body :
    VerifiedScrubbed AArch64.target Impl.TripleDes.AArch64.Fn.ofb.body
      (Spec.TripleDes.ofbContract AArch64.abi 560) 0 :=
  verifiedScrubbedOfC Proof.TripleDes.AArch64.ofb_framed
    (scrubAllOk_regs (sig := Spec.TripleDes.ofbSig) (by decide) (by decide) (Nat.le_refl _) (Proof.TripleDes.ofbPostOut_local _))
    (by decide) (by lit_decide) (by lit_decide) (.inl rfl)

/-- The function as its registration binds it: it meets its contract in constant time and returns
without secret residue. -/
theorem _root_.VG.Proof.TripleDes.AArch64.ModesResidue.ofbCode_scrubbed :
    VerifiedScrubbed AArch64.target Impl.TripleDes.AArch64.Fn.ofb
      (Spec.TripleDes.ofbContract AArch64.abi (560 + 16)) 0 :=
  AArch64.framed_scrubbed .abi Proof.TripleDes.AArch64.ModesResidue.ofbCode_scrubbed.body
    (by rw [Impl.TripleDes.AArch64.Fn.ofb.body, Impl.Scrub.AArch64.scrubOfC]; exact AArch64.noIcall_scrubAllC (by lit_decide)) (by decide)
    (fun vs m m₁ m₂ r hl _ => Proof.TripleDes.ofbPostOut_local _ vs m m₁ m₂ r hl)
    (AArch64.sat_regsOf (List.replicate 8 0) (by decide) (by decide) (by decide +kernel) trivial)

/-- `ofbFinalCode_scrubbed`, before the function is put in its frame. -/
theorem _root_.VG.Proof.TripleDes.AArch64.ModesResidue.ofbFinalCode_scrubbed.body :
    VerifiedScrubbed AArch64.target Impl.TripleDes.AArch64.Fn.ofbFinal.body
      (Spec.TripleDes.ofbFinalContract AArch64.abi 560) 0 :=
  verifiedScrubbedOfC Proof.TripleDes.AArch64.ofbFinal_framed
    (scrubAllOk_regs (sig := Spec.TripleDes.ofbFinalSig) (by decide) (by decide) (Nat.le_refl _) (Proof.Modes.ofbFinalPost_local _))
    (by decide) (by lit_decide) (by lit_decide) (.inl rfl)

/-- The function as its registration binds it: it meets its contract in constant time and returns
without secret residue. -/
theorem _root_.VG.Proof.TripleDes.AArch64.ModesResidue.ofbFinalCode_scrubbed :
    VerifiedScrubbed AArch64.target Impl.TripleDes.AArch64.Fn.ofbFinal
      (Spec.TripleDes.ofbFinalContract AArch64.abi (560 + 16)) 0 :=
  AArch64.framed_scrubbed .abi Proof.TripleDes.AArch64.ModesResidue.ofbFinalCode_scrubbed.body
    (by rw [Impl.TripleDes.AArch64.Fn.ofbFinal.body, Impl.Scrub.AArch64.scrubOfC]; exact AArch64.noIcall_scrubAllC (by lit_decide)) (by decide)
    (fun vs m m₁ m₂ r hl _ => Proof.Modes.ofbFinalPost_local _ vs m m₁ m₂ r hl)
    (AArch64.sat_regsOf (List.replicate 8 0) (by decide) (by decide) (by decide +kernel) trivial)

end VG.Proof.TripleDes.AArch64.ModesResidue
