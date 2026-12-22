module

public import VerifiedGarbage.Proof.Framework.AArch64.CallsFramed
public import VerifiedGarbage.Impl.AesCfb.AArch64
public import VerifiedGarbage.Impl.AesCfb.AArch64.Decrypt
public import VerifiedGarbage.Impl.AesCfb.AArch64.Neon
public import VerifiedGarbage.Proof.Aes.AArch64.BlocksVariant
public import VerifiedGarbage.Proof.AesCbc.AArch64.Block
public import VerifiedGarbage.Proof.AesCfb.AArch64.Decrypt.Verified
public import VerifiedGarbage.Proof.AesCfb.AArch64.Neon.Verified
public import VerifiedGarbage.Proof.AesCfb.Rounds
public import VerifiedGarbage.Proof.AesCfb.Spec
public import VerifiedGarbage.Proof.Framework.AArch64.SideFill
public import VerifiedGarbage.Spec.Cfb.Contract
import VerifiedGarbage.Proof.Aes.AArch64.CodeLit
import VerifiedGarbage.Proof.AesCbc.AArch64.Verified
import VerifiedGarbage.Proof.AesCfb.AArch64.Body
import VerifiedGarbage.Proof.AesCfb.AArch64.Group
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.KernelRfl


/-!
# AES-CFB128 on AArch64: `Verified`

Correctness and constant time (for any implementation `v` of the block
functions), from the loop AES-CBC's proofs share, a state satisfying the
precondition, and the shared contracts of `Spec/Cfb/Contract.lean` (with no
stack: the calls keep the return address in `x30`, which each function
saves in the scratch buffer).
-/

@[expose] public section

namespace VG.Proof.AesCfb.AArch64

open VG VG.AArch64 VG.Impl.AesCfb.AArch64
open VG.Impl.AesCbc.AArch64 (whole batched groups)
open VG.Proof.AesCbc (cts)
open VG.Proof.AesCbc.AArch64
open VG.Proof.Aes.AArch64 (BlocksImpl)

theorem encrypt_keepsV (v : BlocksImpl) : (encrypt v.enc).allInstrs keepsV = true := by
  simp only [encrypt, whole, body, Code.allInstrs, v.encKeepsV]; decide +kernel

theorem decrypt_keepsV (v : BlocksImpl) : (decrypt v.enc).allInstrs keepsV = true := by
  simp only [decrypt, batched, groups, decGroup, body, Code.allInstrs, v.encKeepsV]; decide +kernel

theorem encrypt_correct (v : BlocksImpl) (s : State) (hs : (modeAArch64 (cfbMode true)).pre s) :
    ∃ t s', Exec isa (encrypt v.enc) s t s' ∧ abiPreserved s s' ∧ (modeAArch64 (cfbMode true)).post s s' :=
  WP.withPreservedV (whole_wp (encBody_ok v) hs) (encrypt_keepsV v)

theorem decrypt_correct (v : BlocksImpl) (s : State) (hs : (modeAArch64 (cfbMode false)).pre s) :
    ∃ t s', Exec isa (decrypt v.enc) s t s' ∧ abiPreserved s s' ∧ (modeAArch64 (cfbMode false)).post s s' :=
  WP.withPreservedV (batched_wp (decGroup_ok v) (decBody_ok v) hs) (decrypt_keepsV v)

theorem decrypt_ct (v : BlocksImpl) :
    ConstantTime isa (modeAArch64 (cfbMode false)).pre (modeAArch64 (cfbMode false)).pub (decrypt v.enc) :=
  batched_ct (decGroup_ok v) (decGroup_ct v) (decBody_ok v) (decBody_ct v)

theorem encrypt_verified (v : BlocksImpl) :
    Verified AArch64.target (encrypt v.enc) (Proof.AesCfb.encryptRoundsContract AArch64.abi) :=
  Verified.of_correct (encrypt_correct v) (whole_ct (encBody_ok v) (encBody_ct v)) (by
    sig_implies [Proof.AesCfb.encryptRoundsContract, Spec.Cfb.aesSig, Spec.Cbc.aesSig, modeAArch64, cfbMode, cfb, cts,
      AArch64.abi, AArch64.argRegs] [sat] using sat)

theorem decrypt_verified (v : BlocksImpl) :
    Verified AArch64.target (decrypt v.enc) (Proof.AesCfb.decryptRoundsContract AArch64.abi) :=
  Verified.of_correct (decrypt_correct v) (decrypt_ct v) (by
    sig_implies [Proof.AesCfb.decryptRoundsContract, Spec.Cfb.aesSig, Spec.Cbc.aesSig, modeAArch64, cfbMode, cfb, cts,
      AArch64.abi, AArch64.argRegs] [sat] using sat)

end VG.Proof.AesCfb.AArch64

end

/-! # The implementations of AES-CFB128 decryption on AArch64

A `CfbImpl` is the code of `vg_aes_cfb128_decrypt`'s whole blocks with what
is proven of it, and the block functions the functions around it call
(`vg_aes_cfb128_encrypt`, and both functions of a message's last piece).
`CfbImpl.aes` decrypts with the Cryptographic Extension and
`CfbImpl.neon` in AdvSIMD registers, each its own code; `CfbImpl.ofBlocks`
calls the block functions. -/

@[expose] public section

namespace VG.Proof.AesCfb.AArch64
open VG VG.AArch64 VG.Proof.Aes.AArch64
open VG.Proof.AesCbc.AArch64 (modeAArch64)

/-- An implementation of AES-CFB128: the block functions, and the code that
decrypts whole blocks. -/
structure CfbImpl where
  /-- The block functions `vg_aes_cfb128_encrypt` and a message's last piece
  call. -/
  blocks : BlocksImpl
  /-- `vg_aes_cfb128_decrypt`'s code. -/
  dec : Prog isa
  /-- What `dec` writes of its arguments' scratch space. -/
  written : List (String × Nat)
  decVerified : Verified AArch64.target dec (Proof.AesCfb.decryptRoundsContract AArch64.abi)
  decWritten : ∀ s tr t, (Proof.AesCfb.decryptRoundsContract AArch64.abi).pre s → Exec isa dec s tr t →
    Sig.writtenWithin (AArch64.abi.withConsts []) Spec.Cfb.aesSig written s t
  decCorrect : ∀ s, (modeAArch64 (cfbMode false)).pre s →
    ∃ t s', Exec isa dec s t s' ∧ abiPreserved s s' ∧ (modeAArch64 (cfbMode false)).post s s'
  decCt : ConstantTime isa (modeAArch64 (cfbMode false)).pre (modeAArch64 (cfbMode false)).pub dec
  decNoFrames : dec.noFrames = true
  decKeepsV : dec.allInstrs keepsV = true
  /-- `dec` has no indirect call and never writes `DIT`. -/
  decSide : AArch64.Scrub.sideAll (fun i => !i.writesDit) dec = true
  /-- With the frame records `recordCalls` adds, it calls functions only in frames that hold one. -/
  decF : CallsFramed.Recordable dec false 0 := by calls_framed
  decW : CallsFramed.Within dec false 1 := by calls_framed

attribute [instance] CfbImpl.decF CfbImpl.decW

namespace CfbImpl

/-- What the names of its functions end with. -/
abbrev suffix (v : CfbImpl) : String := v.blocks.suffix

/-- The block function its functions call. -/
abbrev enc (v : CfbImpl) : Impl.Aes.AArch64.Blocks := v.blocks.enc

/-- Decryption with the Cryptographic Extension, which writes nothing in
`scratch`. -/
def aes (v : BlocksImpl) : CfbImpl where
  blocks := v
  dec := Impl.AesCfb.AArch64.Decrypt.code
  written := [("scratch", 0)]
  decVerified := Decrypt.verified
  decWritten := Decrypt.written
  decCorrect := Decrypt.correct
  decCt := Decrypt.ct
  decNoFrames := by kernel_rfl
  decKeepsV := by kernel_rfl
  decSide := by kernel_rfl

/-- Decryption in AdvSIMD registers. -/
def neon (v : BlocksImpl) : CfbImpl where
  blocks := v
  dec := Impl.AesCfb.AArch64.Neon.decrypt
  written := []
  decVerified := Neon.verified
  decWritten := fun _ _ _ _ _ => True.intro
  decCorrect := Neon.correct
  decCt := Neon.ct
  decNoFrames := Neon.decrypt_noFrames
  decKeepsV := Neon.decrypt_keepsV
  decSide := by kernel_rfl

private theorem decrypt_side0 :
    AArch64.Scrub.sideAll (fun i => !i.writesDit)
      (Impl.AesCfb.AArch64.decrypt ⟨"", .block [], ⟨[], [], []⟩, 0⟩) = true := by
  kernel_rfl

theorem decrypt_side (v : BlocksImpl) :
    AArch64.Scrub.sideAll (fun i => !i.writesDit) (Impl.AesCfb.AArch64.decrypt v.enc) = true := by
  have h0 := decrypt_side0
  have hc := AArch64.Scrub.sideAll_noDit_of_calleeSide v.encScrub
  simp only [Impl.AesCfb.AArch64.decrypt, Impl.AesCbc.AArch64.batched, Impl.AesCbc.AArch64.groups,
    Impl.AesCfb.AArch64.decGroup, Impl.AesCfb.AArch64.body, AArch64.Scrub.sideAll, Bool.and_eq_true] at h0 ⊢
  simp only [h0, hc, and_self]

theorem decrypt_noFrames (v : BlocksImpl) : (Impl.AesCfb.AArch64.decrypt v.enc).noFrames = true := by
  simp only [Impl.AesCfb.AArch64.decrypt, Impl.AesCbc.AArch64.batched, Impl.AesCbc.AArch64.groups,
    Impl.AesCfb.AArch64.decGroup, Impl.AesCfb.AArch64.body, Code.noFrames, v.encNoFrames,
    Bool.and_self]

/-- Decryption that calls the block function of `v`. -/
def ofBlocks (v : BlocksImpl)
    (decF : CallsFramed.Recordable (Impl.AesCfb.AArch64.decrypt v.enc) false 0 := by calls_framed) : CfbImpl where
  decF := decF
  blocks := v
  dec := Impl.AesCfb.AArch64.decrypt v.enc
  written := []
  decVerified := decrypt_verified v
  decWritten := fun _ _ _ _ _ => True.intro
  decCorrect := decrypt_correct v
  decCt := decrypt_ct v
  decNoFrames := decrypt_noFrames v
  decKeepsV := decrypt_keepsV v
  decSide := decrypt_side v

end CfbImpl

end VG.Proof.AesCfb.AArch64
