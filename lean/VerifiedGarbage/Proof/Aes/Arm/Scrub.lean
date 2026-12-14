module

public import VerifiedGarbage.Impl.Aes.Arm.ExpandKey
public import VerifiedGarbage.Impl.Aes.Arm.Fn
public import VerifiedGarbage.Impl.StackScratch.Arm
public import VerifiedGarbage.Proof.AesCbc.Arm.Wiped
public import VerifiedGarbage.Proof.AesCfb.Arm.Final
public import VerifiedGarbage.Proof.AesCfb.Arm.Verified
public import VerifiedGarbage.Proof.AesCfb8.Arm.Verified
public import VerifiedGarbage.Proof.AesCtr.Arm.Final
public import VerifiedGarbage.Proof.AesCtr.Arm.Verified
public import VerifiedGarbage.Proof.AesEcb.Arm
public import VerifiedGarbage.Proof.AesOfb.Arm.Final
public import VerifiedGarbage.Proof.AesOfb.Arm.Verified
public import VerifiedGarbage.Proof.AesXts.Arm.Unit.Verified
public import VerifiedGarbage.Proof.Framework.Arm.ScrubProved
public import VerifiedGarbage.Proof.Framework.Arm.ScrubSel
public import VerifiedGarbage.Proof.Framework.Registration
public import VerifiedGarbage.Spec.Aes.Contract
public import VerifiedGarbage.TCB.Arm.Target
import VerifiedGarbage.Proof.Aes.Arm.ExpandKey
import VerifiedGarbage.Proof.Aes.Scratch
import VerifiedGarbage.Proof.Aes.ScrubLocal
import VerifiedGarbage.Proof.AesCbc.Arm.Body
import VerifiedGarbage.Proof.AesCbc.Wipe
import VerifiedGarbage.Proof.AesEcb.Wipe
import VerifiedGarbage.Proof.Framework.Arm.CallFwd
import VerifiedGarbage.Proof.Framework.Arm.CallFwdReg
import VerifiedGarbage.Proof.Framework.Arm.Contract
import VerifiedGarbage.Proof.Framework.Arm.RegScratchWipe
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.Omega
meta import VerifiedGarbage.Impl.Aes.Arm.Fn
meta import VerifiedGarbage.Proof.Aes.Scratch
meta import VerifiedGarbage.Proof.Aes.ScrubLocal
meta import VerifiedGarbage.Proof.AesCbc.Arm.Body
meta import VerifiedGarbage.Proof.AesCbc.Arm.Wiped
meta import VerifiedGarbage.Proof.AesCbc.Wipe
meta import VerifiedGarbage.Proof.AesCfb.Arm.Final
meta import VerifiedGarbage.Proof.AesCfb.Arm.Verified
meta import VerifiedGarbage.Proof.AesCfb8.Arm.Verified
meta import VerifiedGarbage.Proof.AesCtr.Arm.Final
meta import VerifiedGarbage.Proof.AesCtr.Arm.Verified
meta import VerifiedGarbage.Proof.AesEcb.Arm
meta import VerifiedGarbage.Proof.AesEcb.Wipe
meta import VerifiedGarbage.Proof.AesOfb.Arm.Final
meta import VerifiedGarbage.Proof.AesOfb.Arm.Verified
meta import VerifiedGarbage.Proof.AesXts.Arm.Unit.Verified
meta import VerifiedGarbage.Proof.Framework.Arm.Lit
meta import VerifiedGarbage.Proof.Framework.Arm.ScrubProved
meta import VerifiedGarbage.Proof.Framework.Arm.ScrubSel
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.Omega
meta import VerifiedGarbage.Proof.Framework.Registration

/-!
# The AES key expansion on ARMv7, with its working space on the stack

The working space of `vg_aes_expand_key_scratch` is its fourth argument, in
`r3`: `vg_aes_expand_key` calls it, with its arguments (`callFwdReg`, 16
bytes of stack), in a frame of 512 bytes that is the working space
(`Verified.regScratch`), which its cleanup zeroes, since it may hold the key
and its schedule. The code uses no other stack.
-/

@[expose] public section

namespace VG.Proof.Aes.Arm

open VG VG.Arm

/-- A state satisfying `vg_aes_expand_key`'s precondition: a 16-byte key at
`0x1000` and the schedule at `0x2000`. -/
def expandKeyFrameSat : State where
  gpr r := match r with
    | .r0 => 0x1000 | .r1 => 16 | .r2 => 0x2000 | _ => 0
  sp := 0x8000
  n := false
  z := false
  c := false
  v := false
  mem _ := 0
  rd := [⟨0x1000, 16⟩]
  wr := [⟨0x2000, 240⟩]

theorem expandKeyFrameSat_pre : ∃ s, (Spec.Aes.expandKeyContract Arm.abi 528).pre s := by
  implies_sat [Spec.Aes.expandKeyContract, Spec.Aes.expandKeySig, Spec.Aes.expandKeyPre,
    Spec.Aes.expandKeyPost, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val, Arm.State.addr]
    [expandKeyFrameSat] using expandKeyFrameSat

/-- `expandKeyFrameSat`, with the working space at `0x4000`. -/
def expandKeyScratchSat : State :=
  { expandKeyFrameSat with
    gpr := fun r => match r with | .r0 => 0x1000 | .r1 => 16 | .r2 => 0x2000 | .r3 => 0x4000 | _ => 0
    wr := [⟨0x2000, 240⟩, ⟨0x4000, 512⟩] }

theorem expandKeyScratchSat_pre :
    ∃ s, (Sig.scratchContract Arm.abi Spec.Aes.expandKeySig "scratch" .u64 64 (Spec.Aes.expandKeyPre Arm.abi.ptrBits)
      (Spec.Aes.expandKeyPost Arm.abi.ptrBits) false 16).pre s := by
  implies_sat [Sig.scratchContract, Sig.withScratch, Curry.withScratch, Curry.app, Spec.Aes.expandKeySig,
    Spec.Aes.expandKeyPre, Spec.Aes.expandKeyPost, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val,
    Arm.State.addr] [expandKeyScratchSat, expandKeyFrameSat] using expandKeyScratchSat

/-- The key expansion's code, as `vg_aes_expand_key_scratch`, uses no stack
and makes no indirect call. -/
theorem expandKeyBody_code : VG.Arm.Scrub.CodeOk Impl.Aes.Arm.expandKey 0 := by
  lit_decide

/-- `vg_aes_expand_key`: a call of `vg_aes_expand_key_scratch` with its
arguments (`callFwdReg`), in the frame that is the working space. -/
theorem expandKeyFwd_framed :
    Verified Arm.target (Impl.StackScratch.Arm.withRegScratch 512 .r3
        (Impl.CallFwd.ArmReg.callFwdReg .r0 "vg_aes_expand_key_scratch" Impl.Aes.Arm.expandKey))
      (Spec.Aes.expandKeyContract Arm.abi 528) :=
  Arm.Verified.regScratch (sig := Spec.Aes.expandKeySig) (nm := "scratch") (e := .u64)
    (n := 64) (pre := Spec.Aes.expandKeyPre Arm.abi.ptrBits)
    (post := Spec.Aes.expandKeyPost Arm.abi.ptrBits) (wa := false) (stack := 16) (leak := none)
    (Verified.callFwdReg (sig := Spec.Aes.expandKeySig.withScratch "scratch" .u64 64) (stack := 0)
      (Proof.Aes.expandKey_scratch expandKey_verified) rfl rfl rfl expandKeyBody_code.1
      (pre_withScratch _ _ _ (Proof.Aes.expandKeyPre_local _))
      (post_withScratch _ _ _ (Proof.Aes.expandKeyPost_local _))
      (postOut_withScratch _ _ _ (Proof.Aes.expandKeyPostOut_local _)) expandKeyScratchSat_pre trivial)
    (by decide) (by decide) (by decide)
    (fun vs mm m₁ m₂ r hl _ => Proof.Aes.expandKeyPostOut_local _ vs mm m₁ m₂ r hl) expandKeyFrameSat_pre

end VG.Proof.Aes.Arm

end

/-!
# AES and its modes on ARMv7, without secret residue

`vg_aes_expand_key`, `vg_aes_ecb_encrypt`, `vg_aes_ecb_decrypt`,
`vg_aes_cbc_encrypt`, `vg_aes_cbc_decrypt`, `vg_aes_ctr`,
`vg_aes_ctr_final`, `vg_aes_cfb128_encrypt`, `vg_aes_cfb128_decrypt`, their
`_final` functions, `vg_aes_cfb8_encrypt`, `vg_aes_cfb8_decrypt`,
`vg_aes_ofb`, `vg_aes_ofb_final`, `vg_aes_xts_encrypt_unit` and
`vg_aes_xts_decrypt_unit`. Each keeps its working space in frames within
the stack its contract reserves and makes no indirect call (evaluated by
`lit_decide`), and its postcondition reads the memory on return only within
its buffers (`Arm.Scrub.PostOut`, as on RISC-V, `Proof/Aes/RISCV64/Scrub.lean`,
`Proof/AesXts/RISCV64/Scrub.lean`). Each is emitted followed by a wipe of
that stack and by instructions that set the registers a callee may change,
and the flags to constants (`Impl.Aes.Arm.Fn`), and `Fn`
below states that it returns without secret residue
(`Arm.Scrub.verifiedScrubbedAll`), which is what its registration binds.
Key expansion wipes its own working space, and the residue analysis
(`Arm.rtaint`) finds no word of its stack that may differ between two runs,
so its cleanup zeroes none (`Impl.Scrub.Arm.scrubSel`,
`Arm.Scrub.verifiedScrubbedSel`, whose analysis the kernel evaluates here:
`taint_decide_ct`).

The `_final` functions of CTR, CFB128 and OFB call the code of the
whole-block ones as it is verified, without the wipe, under names of their
own (`vg_aes_ctr_entry`, …), which the emitter writes as internal functions:
their own wipe covers the frames of that call.
-/

@[expose] public section

namespace VG.Proof.Aes.Arm.Scrub

open VG VG.Arm VG.Arm.Scrub VG.Arm.FrameStack VG.Proof.Aes.ScrubLocal

/-! ## Postconditions -/

theorem expandKeyOut (stack : Nat) :
    PostOut (Spec.Aes.expandKeyContract Arm.abi stack) (Spec.Aes.expandKeySig.retBits 32) :=
  postOut_of_local (leak := none) ScrubAbi.plain (Proof.Aes.expandKeyPostOut_local _)

theorem len_le (x : BitVec 64) (k : Nat) : ((ArgWord.int abi.ptrBits).ofRaw x).toNat * k ≤ x.toNat * k :=
  Nat.mul_le_mul_right _ (by
    show (x.setWidth 32).toNat ≤ x.toNat
    rw [BitVec.toNat_setWidth]; exact Nat.mod_le _ _)

theorem len_le1 (x : BitVec 64) : ((ArgWord.int abi.ptrBits).ofRaw x).toNat ≤ x.toNat * Elem.u8.size :=
  Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm) (len_le x 1)

/-- The postcondition of `vg_aes_ecb_encrypt` and `vg_aes_ecb_decrypt` reads the
memory on return only within the buffers. -/
theorem ecbOut (g : List Byte → Spec.Aes.State → Spec.Aes.State) (w stack : Nat) :
    PostOut (Proof.AesEcb.wipedContract g w abi stack) (Spec.Aes.blocksSig.retBits 32) :=
  postOut_of_local (leak := none) ScrubAbi.plain (Proof.AesEcb.ecbPost_out _ g w)

/-- The postcondition of `vg_aes_cbc_encrypt` reads the memory on return only
within the buffers. -/
theorem cbcEncryptOut (S : Nat → Bool) (stack : Nat) :
    PostOut (Proof.AesCbc.Wipe.wipedContract Proof.AesCbc.Wipe.encPost S abi stack) (Spec.Cbc.aesSig.retBits 32) :=
  postOut_of_local (leak := none) ScrubAbi.plain
    (Proof.AesCbc.Wipe.wipedPost_ret _ _ S (Proof.AesCbc.Wipe.encPost_ret _))

/-- The postcondition of `vg_aes_cbc_decrypt` reads the memory on return only
within the buffers. -/
theorem cbcDecryptOut (S : Nat → Bool) (stack : Nat) :
    PostOut (Proof.AesCbc.Wipe.wipedContract Proof.AesCbc.Wipe.decPost S abi stack) (Spec.Cbc.aesSig.retBits 32) :=
  postOut_of_local (leak := none) ScrubAbi.plain
    (Proof.AesCbc.Wipe.wipedPost_ret _ _ S (Proof.AesCbc.Wipe.decPost_ret _))

theorem cfb8EncryptOut (stack : Nat) :
    PostOut (Spec.Cfb8.aesEncryptContract Arm.abi stack) (Spec.Cfb8.aesSig.retBits 32) :=
  postOut_of_local (leak := none) ScrubAbi.plain fun vs m m₁ m₂ r hlen hb h => by
    match vs, hlen with
    | [sch, rd, iv, dt, ln, sc], _ =>
      simp only [Spec.Cfb8.aesSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq] at hb
      show ∀ key, Spec.Aes.KeySchedule m sch _ key → Spec.Aes.bytesAt m₂ dt _ = _ ∧ Spec.Aes.bytesAt m₂ iv 16 = _
      intro key hk
      rw [bytesAt_of0 hb.2.2.1 (len_le1 ln), bytesAt_of0 (n := 16) hb.2.1 (Nat.le_refl _)]
      exact h key hk

theorem cfb8DecryptOut (stack : Nat) :
    PostOut (Spec.Cfb8.aesDecryptContract Arm.abi stack) (Spec.Cfb8.aesSig.retBits 32) :=
  postOut_of_local (leak := none) ScrubAbi.plain fun vs m m₁ m₂ r hlen hb h => by
    match vs, hlen with
    | [sch, rd, iv, dt, ln, sc], _ =>
      simp only [Spec.Cfb8.aesSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq] at hb
      show ∀ key, Spec.Aes.KeySchedule m sch _ key → Spec.Aes.bytesAt m₂ dt _ = _ ∧ Spec.Aes.bytesAt m₂ iv 16 = _
      intro key hk
      rw [bytesAt_of0 hb.2.2.1 (len_le1 ln), bytesAt_of0 (n := 16) hb.2.1 (Nat.le_refl _)]
      exact h key hk

theorem cfbEncryptOut (stack : Nat) :
    PostOut (Spec.Cfb.aesEncryptContract Arm.abi stack) (Spec.Cfb.aesSig.retBits 32) :=
  postOut_of_local (leak := none) ScrubAbi.plain fun vs m m₁ m₂ r hlen hb h => by
    match vs, hlen with
    | [sch, rd, iv, dt, ln, sc], _ =>
      simp only [Spec.Cfb.aesSig, Spec.Cbc.aesSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq] at hb
      show ∀ key, Spec.Aes.KeySchedule m sch _ key → Spec.Cbc.blocksAt m₂ dt _ = _ ∧ Spec.Aes.bytesAt m₂ iv 16 = _
      intro key hk
      rw [blocksAt_of0 hb.2.2.1 (len_le ln 16), bytesAt_of0 (n := 16) hb.2.1 (Nat.le_refl _)]
      exact h key hk

theorem cfbDecryptOut (stack : Nat) :
    PostOut (Spec.Cfb.aesDecryptContract Arm.abi stack) (Spec.Cfb.aesSig.retBits 32) :=
  postOut_of_local (leak := none) ScrubAbi.plain fun vs m m₁ m₂ r hlen hb h => by
    match vs, hlen with
    | [sch, rd, iv, dt, ln, sc], _ =>
      simp only [Spec.Cfb.aesSig, Spec.Cbc.aesSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq] at hb
      show ∀ key, Spec.Aes.KeySchedule m sch _ key → Spec.Cbc.blocksAt m₂ dt _ = _ ∧ Spec.Aes.bytesAt m₂ iv 16 = _
      intro key hk
      rw [blocksAt_of0 hb.2.2.1 (len_le ln 16), bytesAt_of0 (n := 16) hb.2.1 (Nat.le_refl _)]
      exact h key hk

theorem ofbOut (stack : Nat) :
    PostOut (Spec.Ofb.aesContract Arm.abi stack) (Spec.Ofb.aesSig.retBits 32) :=
  postOut_of_local (leak := none) ScrubAbi.plain fun vs m m₁ m₂ r hlen hb h => by
    match vs, hlen with
    | [sch, rd, iv, dt, ln, sc], _ =>
      simp only [Spec.Ofb.aesSig, Spec.Cbc.aesSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq] at hb
      show ∀ key, Spec.Aes.KeySchedule m sch _ key → Spec.Cbc.blocksAt m₂ dt _ = _ ∧ Spec.Aes.bytesAt m₂ iv 16 = _
      intro key hk
      rw [blocksAt_of0 hb.2.2.1 (len_le ln 16), bytesAt_of0 (n := 16) hb.2.1 (Nat.le_refl _)]
      exact h key hk

theorem ctrOut (stack : Nat) :
    PostOut (Spec.Ctr.aesContract Arm.abi stack) (Spec.Ctr.aesSig.retBits 32) :=
  postOut_of_local ScrubAbi.plain fun vs m m₁ m₂ r hlen hb h => by
    match vs, hlen with
    | [sch, rd, ctr, dt, ln, sc], _ =>
      simp only [Spec.Ctr.aesSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq] at hb
      show ∀ key, Spec.Aes.KeySchedule m sch _ key → Spec.Cbc.blocksAt m₂ dt _ = _ ∧ Spec.Aes.bytesAt m₂ ctr 16 = _
      intro key hk
      rw [blocksAt_of0 hb.2.2.1 (len_le ln 16), bytesAt_of0 (n := 16) hb.2.1 (Nat.le_refl _)]
      exact h key hk

theorem ctrFinalOut (stack : Nat) :
    PostOut (Spec.Ctr.aesFinalContract Arm.abi stack) (Spec.Ctr.aesFinalSig.retBits 32) :=
  postOut_of_local ScrubAbi.plain fun vs m m₁ m₂ r hlen hb h => by
    match vs, hlen with
    | [sch, rd, ctr, dt, ln, sc], _ =>
      simp only [Spec.Ctr.aesFinalSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq] at hb
      show ∀ key, Spec.Aes.KeySchedule m sch _ key → Spec.Aes.bytesAt m₂ dt _ = _ ∧ Spec.Aes.bytesAt m₂ ctr 16 = _
      intro key hk
      rw [bytesAt_of0 hb.2.2.1 (len_le1 ln), bytesAt_of0 (n := 16) hb.2.1 (Nat.le_refl _)]
      exact h key hk

theorem cfbEncryptFinalOut (stack : Nat) :
    PostOut (Spec.Cfb.aesEncryptFinalContract Arm.abi stack) (Spec.Cfb.aesFinalSig.retBits 32) :=
  postOut_of_local (leak := none) ScrubAbi.plain fun vs m m₁ m₂ r hlen hb h => by
    match vs, hlen with
    | [sch, rd, iv, dt, ln, sc], _ =>
      simp only [Spec.Cfb.aesFinalSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq] at hb
      show ∀ key, Spec.Aes.KeySchedule m sch _ key → Spec.Aes.bytesAt m₂ dt _ = _ ∧ Spec.Aes.bytesAt m₂ iv 16 = _
      intro key hk
      rw [bytesAt_of0 hb.2.2.1 (len_le1 ln), bytesAt_of0 (n := 16) hb.2.1 (Nat.le_refl _)]
      exact h key hk

theorem cfbDecryptFinalOut (stack : Nat) :
    PostOut (Spec.Cfb.aesDecryptFinalContract Arm.abi stack) (Spec.Cfb.aesFinalSig.retBits 32) :=
  postOut_of_local (leak := none) ScrubAbi.plain fun vs m m₁ m₂ r hlen hb h => by
    match vs, hlen with
    | [sch, rd, iv, dt, ln, sc], _ =>
      simp only [Spec.Cfb.aesFinalSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq] at hb
      show ∀ key, Spec.Aes.KeySchedule m sch _ key → Spec.Aes.bytesAt m₂ dt _ = _ ∧ Spec.Aes.bytesAt m₂ iv 16 = _
      intro key hk
      rw [bytesAt_of0 hb.2.2.1 (len_le1 ln), bytesAt_of0 (n := 16) hb.2.1 (Nat.le_refl _)]
      exact h key hk

theorem ofbFinalOut (stack : Nat) :
    PostOut (Spec.Ofb.aesFinalContract Arm.abi stack) (Spec.Ofb.aesFinalSig.retBits 32) :=
  postOut_of_local (leak := none) ScrubAbi.plain fun vs m m₁ m₂ r hlen hb h => by
    match vs, hlen with
    | [sch, rd, iv, dt, ln, sc], _ =>
      simp only [Spec.Ofb.aesFinalSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq] at hb
      show ∀ key, Spec.Aes.KeySchedule m sch _ key → Spec.Aes.bytesAt m₂ dt _ = _ ∧ Spec.Aes.bytesAt m₂ iv 16 = _
      intro key hk
      rw [bytesAt_of0 hb.2.2.1 (len_le1 ln), bytesAt_of0 (n := 16) hb.2.1 (Nat.le_refl _)]
      exact h key hk

theorem xtsEncryptUnitOut (stack : Nat) :
    PostOut (Spec.Xts.aesEncryptUnitContract Arm.abi stack) (Spec.Xts.aesUnitSig.retBits 32) :=
  postOut_of_local (leak := none) ScrubAbi.plain fun vs m m₁ m₂ r hlen hb h => by
    match vs, hlen with
    | [sch, tsch, rd, iv, dt, ln, sc], _ =>
      simp only [Spec.Xts.aesUnitSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq] at hb
      show ∀ key, Spec.Xts.KeySchedules m sch tsch _ key → _ = some (Spec.Aes.bytesAt m₂ dt _)
      intro key hk
      rw [bytesAt_of0 hb.2.2.2.1 (len_le1 ln)]
      exact h key hk

theorem xtsDecryptUnitOut (stack : Nat) :
    PostOut (Spec.Xts.aesDecryptUnitContract Arm.abi stack) (Spec.Xts.aesUnitSig.retBits 32) :=
  postOut_of_local (leak := none) ScrubAbi.plain fun vs m m₁ m₂ r hlen hb h => by
    match vs, hlen with
    | [sch, tsch, rd, iv, dt, ln, sc], _ =>
      simp only [Spec.Xts.aesUnitSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq] at hb
      show ∀ key, Spec.Xts.KeySchedules m sch tsch _ key → _ = some (Spec.Aes.bytesAt m₂ dt _)
      intro key hk
      rw [bytesAt_of0 hb.2.2.2.1 (len_le1 ln)]
      exact h key hk

/-! ## The code: its frames, and no indirect call -/

theorem frameOk_8 : FrameOk 8 := by decide
theorem frameOk_16 : FrameOk 16 := by decide
theorem frameOk_24 : FrameOk 24 := by decide
theorem frameOk_32 : FrameOk 32 := by decide
theorem frameOk_72 : FrameOk 72 := by decide
theorem frameOk_88 : FrameOk 88 := by decide
theorem ecbEncrypt_code : CodeOk Impl.AesEcb.Arm.encrypt 24 := by
  lit_decide

theorem ecbDecrypt_code : CodeOk Impl.AesEcb.Arm.decrypt 24 := by
  lit_decide

theorem cbcEncrypt_code : CodeOk Impl.AesCbc.Arm.Wiped.encrypt 32 := by
  lit_decide

theorem cbcDecrypt_code : CodeOk Impl.AesCbc.Arm.Wiped.decrypt 32 := by
  lit_decide

theorem ctr_code : CodeOk Impl.AesCtr.Arm.crypt 8 := by
  lit_decide

theorem ctrFinal_code :
    CodeOk (Impl.StackScratch.Arm.withStackScratch 72 2 Impl.AesCtr.Arm.cryptFinal) 88 := by
  lit_decide

theorem cfbEncrypt_code : CodeOk Impl.AesCfb.Arm.encrypt 8 := by
  lit_decide

theorem cfbDecrypt_code : CodeOk Impl.AesCfb.Arm.decrypt 8 := by
  lit_decide

theorem cfbEncryptFinal_code :
    CodeOk (Impl.StackScratch.Arm.withStackScratch 56 2 Impl.AesCfb.Arm.encryptFinal) 72 := by
  lit_decide

theorem cfbDecryptFinal_code :
    CodeOk (Impl.StackScratch.Arm.withStackScratch 56 2 Impl.AesCfb.Arm.decryptFinal) 72 := by
  lit_decide

theorem cfb8Encrypt_code : CodeOk Impl.AesCfb8.Arm.encrypt 8 := by
  lit_decide

theorem cfb8Decrypt_code : CodeOk Impl.AesCfb8.Arm.decrypt 8 := by
  lit_decide

theorem ofb_code : CodeOk Impl.AesOfb.Arm.crypt 8 := by
  lit_decide

theorem ofbFinal_code :
    CodeOk (Impl.StackScratch.Arm.withStackScratch 56 2 Impl.AesOfb.Arm.cryptFinal) 72 := by
  lit_decide

theorem xtsEncrypt_code : CodeOk Impl.AesXts.ArmUnit.encrypt 16 := by
  lit_decide

theorem xtsDecrypt_code : CodeOk Impl.AesXts.ArmUnit.decrypt 16 := by
  lit_decide

/-! ## The stack the functions zeroed in a loop use (`scrubAll`, `Arm.Scrub.CodeOk`) -/

theorem expandKey_code :
    CodeOk (Impl.StackScratch.Arm.withRegScratch 512 .r3
      (Impl.CallFwd.ArmReg.callFwdReg .r0 "vg_aes_expand_key_scratch" Impl.Aes.Arm.expandKey)) 528 :=
  CodeOk.alloc (n := 16) (CodeOk.seq ((CodeOk.block _).mono (Nat.zero_le _))
    (CodeOk.push (n := 0) (CodeOk.seq (CodeOk.block _)
      (CodeOk.seq (CodeOk.call Proof.Aes.Arm.expandKeyBody_code) (CodeOk.block _)))))

/-! ## CFB128 decryption: a call of its code

`vg_aes_cfb128_decrypt` calls its code under the name
`vg_aes_cfb128_decrypt_final` calls it by (`callFwd`), with its arguments:
its contract reads the memory on entry only within the buffers. -/

theorem cfbDecryptFwd_code :
    CodeOk (Impl.CallFwd.Arm.callFwd 2 "vg_aes_cfb128_decrypt_entry" Impl.AesCfb.Arm.decrypt) 32 :=
  ⟨by rw [armStack_callFwd]; exact Nat.add_le_add_right (Nat.add_le_add_right cfbDecrypt_code.1 _) _,
    by simp only [Impl.CallFwd.Arm.callFwd, noIcall, cfbDecrypt_code.2, Bool.and_self]⟩

theorem cfbDecryptSat32 : ∃ s, (Spec.Cfb.aesDecryptContract abi 32).pre s := by
  implies_sat [Spec.Cfb.aesDecryptContract, Spec.Cfb.aesSig, Spec.Cbc.aesSig, Arm.abi, Arm.argRegs,
    Arm.reduceClassify, Arm.Loc.val, Arm.State.addr]
    [Proof.AesCfb.Arm.finalFrameSat, Proof.AesCfb.Arm.finalSat] using Proof.AesCfb.Arm.finalFrameSat

/-- `vg_aes_cfb128_decrypt`, by its contract: the call of its code. -/
theorem cfbDecryptFwd_verified :
    Verified Arm.target (Impl.CallFwd.Arm.callFwd 2 "vg_aes_cfb128_decrypt_entry" Impl.AesCfb.Arm.decrypt)
      (Spec.Cfb.aesDecryptContract abi 32) :=
  Verified.callFwd (sig := Spec.Cfb.aesSig) (k := 2)
    (Proof.AesCfb.decrypt_keyed Proof.AesCfb.Arm.decrypt_verified) rfl rfl rfl (by decide) cfbDecrypt_code.1
    (fun vs _ _ hl _ h => by
      match vs, hl with
      | [_, _, _, _, _, _], _ => exact h)
    (fun vs m₁ m₂ m' r hl hb h => by
      match vs, hl with
      | [sch, rd, iv, dt, ln, sc], _ =>
        simp only [Spec.Cfb.aesSig, Spec.Cbc.aesSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
          forall_eq_or_imp, forall_eq] at hb
        intro key hk
        have e := h key ((Proof.AesEcb.keySchedule_congr (agree_le hb.1 (Nat.le_refl 240))).mp hk)
        rwa [← blocksAt_of0 (p := ArgWord.addr.ofRaw dt) hb.2.2.1 (len_le ln 16),
          ← bytesAt_of0 (p := ArgWord.addr.ofRaw iv) (n := 16) hb.2.1 (Nat.le_refl _)] at e)
    (fun vs m m₁ m₂ r hl hb h => by
      match vs, hl with
      | [sch, rd, iv, dt, ln, sc], _ =>
        simp only [Spec.Cfb.aesSig, Spec.Cbc.aesSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
          forall_eq_or_imp, forall_eq] at hb
        show ∀ key, Spec.Aes.KeySchedule m sch _ key → Spec.Cbc.blocksAt m₂ dt _ = _ ∧ Spec.Aes.bytesAt m₂ iv 16 = _
        intro key hk
        rw [blocksAt_of0 hb.2.2.1 (len_le ln 16), bytesAt_of0 (n := 16) hb.2.1 (Nat.le_refl _)]
        exact h key hk)
    cfbDecryptSat32 trivial

end VG.Proof.Aes.Arm.Scrub

namespace VG.Proof.Aes.Arm.Fn

open VG VG.Arm VG.Arm.Scrub

/-- `vg_aes_expand_key`. -/
theorem expandKey : VerifiedScrubbed target Impl.Aes.Arm.Fn.expandKey (Spec.Aes.expandKeyContract abi 528) 0 :=
  verifiedScrubbedAll (api := Spec.Aes.expandKeyApi)
    { code := Impl.StackScratch.Arm.withRegScratch 512 .r3
        (Impl.CallFwd.ArmReg.callFwdReg .r0 "vg_aes_expand_key_scratch" Impl.Aes.Arm.expandKey)
      verified := Proof.Aes.Arm.expandKeyFwd_framed }
    (Scrub.expandKeyOut _)
    (scrubSideF_of Scrub.expandKey_code (by decide) _)

/-- `vg_aes_ecb_encrypt`. -/
theorem ecbEncrypt_wipes :
    VerifiedScrubbed target Impl.Aes.Arm.Fn.ecbEncrypt
      (Proof.AesEcb.wipedContract Proof.AesEcb.enc Impl.Aes.Arm.scratchUsed abi 24) 0 :=
  verifiedScrubbedAll (api := Proof.AesEcb.wipedApi Proof.AesEcb.enc Impl.Aes.Arm.scratchUsed)
    { code := Impl.AesEcb.Arm.encrypt
      verified := Proof.AesEcb.Arm.encrypt_verified }
    (Scrub.ecbOut _ _ _) (scrubSideF_of Scrub.ecbEncrypt_code Scrub.frameOk_24 _)

theorem ecbEncrypt : VerifiedScrubbed target Impl.Aes.Arm.Fn.ecbEncrypt (Spec.AesEcb.encryptContract abi 24) 0 :=
  Proof.AesEcb.encrypt_imp ecbEncrypt_wipes id

theorem ecbEncrypt_public :
    Spec.AesEcb.scratchOut.Of abi Impl.Aes.Arm.Fn.ecbEncrypt (Spec.AesEcb.encryptContract abi 24) :=
  Proof.AesEcb.scratch_public ecbEncrypt_wipes

/-- `vg_aes_ecb_decrypt`. -/
theorem ecbDecrypt_wipes :
    VerifiedScrubbed target Impl.Aes.Arm.Fn.ecbDecrypt
      (Proof.AesEcb.wipedContract Proof.AesEcb.dec Impl.Aes.Arm.scratchUsed abi 24) 0 :=
  verifiedScrubbedAll (api := Proof.AesEcb.wipedApi Proof.AesEcb.dec Impl.Aes.Arm.scratchUsed)
    { code := Impl.AesEcb.Arm.decrypt
      verified := Proof.AesEcb.Arm.decrypt_verified }
    (Scrub.ecbOut _ _ _) (scrubSideF_of Scrub.ecbDecrypt_code Scrub.frameOk_24 _)

theorem ecbDecrypt : VerifiedScrubbed target Impl.Aes.Arm.Fn.ecbDecrypt (Spec.AesEcb.decryptContract abi 24) 0 :=
  Proof.AesEcb.decrypt_imp ecbDecrypt_wipes id

theorem ecbDecrypt_public :
    Spec.AesEcb.scratchOut.Of abi Impl.Aes.Arm.Fn.ecbDecrypt (Spec.AesEcb.decryptContract abi 24) :=
  Proof.AesEcb.scratch_public ecbDecrypt_wipes

/-- `vg_aes_cbc_encrypt`. -/
theorem cbcEncrypt_wipes :
    VerifiedScrubbed target Impl.Aes.Arm.Fn.cbcEncrypt
      (Proof.AesCbc.Wipe.wipedContract Proof.AesCbc.Wipe.encPost (fun i => decide (i < 2176)) abi 32) 0 :=
  verifiedScrubbedAll (api := Proof.AesCbc.Wipe.wipedApi Proof.AesCbc.Wipe.encPost (fun i => decide (i < 2176)))
    { code := Impl.AesCbc.Arm.Wiped.encrypt
      verified := Proof.AesCbc.Arm.Wiped.encrypt_verified }
    (Scrub.cbcEncryptOut _ _) (scrubSideF_of Scrub.cbcEncrypt_code Scrub.frameOk_32 _)

theorem cbcEncrypt : VerifiedScrubbed target Impl.Aes.Arm.Fn.cbcEncrypt (Spec.Cbc.aesEncryptContract abi 32) 0 :=
  Proof.AesCbc.Wipe.encrypt_imp cbcEncrypt_wipes id

theorem cbcEncrypt_public :
    Spec.Cbc.aesScratchOut.Of abi Impl.Aes.Arm.Fn.cbcEncrypt (Spec.Cbc.aesEncryptContract abi 32) :=
  Proof.AesCbc.Wipe.scratch_public cbcEncrypt_wipes

/-- `vg_aes_cbc_decrypt`. -/
theorem cbcDecrypt_wipes :
    VerifiedScrubbed target Impl.Aes.Arm.Fn.cbcDecrypt
      (Proof.AesCbc.Wipe.wipedContract Proof.AesCbc.Wipe.decPost (fun i => decide (i < 2176)) abi 32) 0 :=
  verifiedScrubbedAll (api := Proof.AesCbc.Wipe.wipedApi Proof.AesCbc.Wipe.decPost (fun i => decide (i < 2176)))
    { code := Impl.AesCbc.Arm.Wiped.decrypt
      verified := Proof.AesCbc.Arm.Wiped.decrypt_verified }
    (Scrub.cbcDecryptOut _ _) (scrubSideF_of Scrub.cbcDecrypt_code Scrub.frameOk_32 _)

theorem cbcDecrypt : VerifiedScrubbed target Impl.Aes.Arm.Fn.cbcDecrypt (Spec.Cbc.aesDecryptContract abi 32) 0 :=
  Proof.AesCbc.Wipe.decrypt_imp cbcDecrypt_wipes id

theorem cbcDecrypt_public :
    Spec.Cbc.aesScratchOut.Of abi Impl.Aes.Arm.Fn.cbcDecrypt (Spec.Cbc.aesDecryptContract abi 32) :=
  Proof.AesCbc.Wipe.scratch_public cbcDecrypt_wipes

/-- `vg_aes_ctr`. -/
theorem ctr : VerifiedScrubbed target Impl.Aes.Arm.Fn.ctr (Spec.Ctr.aesContract abi 8) 0 :=
  verifiedScrubbedAll (api := Spec.Ctr.aesApi)
    { code := Impl.AesCtr.Arm.crypt
      verified := Proof.AesCtr.keyed Proof.AesCtr.Arm.crypt_verified }
    (Scrub.ctrOut _) (scrubSideF_of Scrub.ctr_code Scrub.frameOk_8 _)

/-- `vg_aes_ctr_final`. -/
theorem ctrFinal : VerifiedScrubbed target Impl.Aes.Arm.Fn.ctrFinal (Spec.Ctr.aesFinalContract abi 88) 0 :=
  verifiedScrubbedAll (api := Spec.Ctr.aesFinalApi)
    { code := Impl.StackScratch.Arm.withStackScratch 72 2 Impl.AesCtr.Arm.cryptFinal
      verified := Proof.AesCtr.final_keyed Proof.AesCtr.Arm.cryptFinal_framed }
    (Scrub.ctrFinalOut _) (scrubSideF_of Scrub.ctrFinal_code Scrub.frameOk_88 _)

/-- `vg_aes_cfb128_encrypt`. -/
theorem cfbEncrypt : VerifiedScrubbed target Impl.Aes.Arm.Fn.cfbEncrypt (Spec.Cfb.aesEncryptContract abi 8) 0 :=
  verifiedScrubbedAll (api := Spec.Cfb.aesEncryptApi)
    { code := Impl.AesCfb.Arm.encrypt
      verified := Proof.AesCfb.encrypt_keyed Proof.AesCfb.Arm.encrypt_verified }
    (Scrub.cfbEncryptOut _) (scrubSideF_of Scrub.cfbEncrypt_code Scrub.frameOk_8 _)

/-- `vg_aes_cfb128_decrypt`. -/
theorem cfbDecrypt : VerifiedScrubbed target Impl.Aes.Arm.Fn.cfbDecrypt (Spec.Cfb.aesDecryptContract abi 32) 0 :=
  verifiedScrubbedAll (api := Spec.Cfb.aesDecryptApi)
    { code := Impl.CallFwd.Arm.callFwd 2 "vg_aes_cfb128_decrypt_entry" Impl.AesCfb.Arm.decrypt
      verified := Scrub.cfbDecryptFwd_verified }
    (Scrub.cfbDecryptOut _) (scrubSideF_of Scrub.cfbDecryptFwd_code Scrub.frameOk_32 _)

/-- `vg_aes_cfb128_encrypt_final`. -/
theorem cfbEncryptFinal : VerifiedScrubbed target Impl.Aes.Arm.Fn.cfbEncryptFinal (Spec.Cfb.aesEncryptFinalContract abi 72) 0 :=
  verifiedScrubbedAll (api := Spec.Cfb.aesEncryptFinalApi)
    { code := Impl.StackScratch.Arm.withStackScratch 56 2 Impl.AesCfb.Arm.encryptFinal
      verified := Proof.AesCfb.encryptFinal_keyed Proof.AesCfb.Arm.encryptFinal_framed }
    (Scrub.cfbEncryptFinalOut _) (scrubSideF_of Scrub.cfbEncryptFinal_code Scrub.frameOk_72 _)

/-- `vg_aes_cfb128_decrypt_final`. -/
theorem cfbDecryptFinal : VerifiedScrubbed target Impl.Aes.Arm.Fn.cfbDecryptFinal (Spec.Cfb.aesDecryptFinalContract abi 72) 0 :=
  verifiedScrubbedAll (api := Spec.Cfb.aesDecryptFinalApi)
    { code := Impl.StackScratch.Arm.withStackScratch 56 2 Impl.AesCfb.Arm.decryptFinal
      verified := Proof.AesCfb.decryptFinal_keyed Proof.AesCfb.Arm.decryptFinal_framed }
    (Scrub.cfbDecryptFinalOut _) (scrubSideF_of Scrub.cfbDecryptFinal_code Scrub.frameOk_72 _)

/-- `vg_aes_cfb8_encrypt`. -/
theorem cfb8Encrypt : VerifiedScrubbed target Impl.Aes.Arm.Fn.cfb8Encrypt (Spec.Cfb8.aesEncryptContract abi 8) 0 :=
  verifiedScrubbedAll (api := Spec.Cfb8.aesEncryptApi)
    { code := Impl.AesCfb8.Arm.encrypt
      verified := Proof.AesCfb8.encrypt_keyed Proof.AesCfb8.Arm.encrypt_verified }
    (Scrub.cfb8EncryptOut _) (scrubSideF_of Scrub.cfb8Encrypt_code Scrub.frameOk_8 _)

/-- `vg_aes_cfb8_decrypt`. -/
theorem cfb8Decrypt : VerifiedScrubbed target Impl.Aes.Arm.Fn.cfb8Decrypt (Spec.Cfb8.aesDecryptContract abi 8) 0 :=
  verifiedScrubbedAll (api := Spec.Cfb8.aesDecryptApi)
    { code := Impl.AesCfb8.Arm.decrypt
      verified := Proof.AesCfb8.decrypt_keyed Proof.AesCfb8.Arm.decrypt_verified }
    (Scrub.cfb8DecryptOut _) (scrubSideF_of Scrub.cfb8Decrypt_code Scrub.frameOk_8 _)

/-- `vg_aes_ofb`. -/
theorem ofb : VerifiedScrubbed target Impl.Aes.Arm.Fn.ofb (Spec.Ofb.aesContract abi 8) 0 :=
  verifiedScrubbedAll (api := Spec.Ofb.aesApi)
    { code := Impl.AesOfb.Arm.crypt
      verified := Proof.AesOfb.keyed Proof.AesOfb.Arm.crypt_verified }
    (Scrub.ofbOut _) (scrubSideF_of Scrub.ofb_code Scrub.frameOk_8 _)

/-- `vg_aes_ofb_final`. -/
theorem ofbFinal : VerifiedScrubbed target Impl.Aes.Arm.Fn.ofbFinal (Spec.Ofb.aesFinalContract abi 72) 0 :=
  verifiedScrubbedAll (api := Spec.Ofb.aesFinalApi)
    { code := Impl.StackScratch.Arm.withStackScratch 56 2 Impl.AesOfb.Arm.cryptFinal
      verified := Proof.AesOfb.final_keyed Proof.AesOfb.Arm.cryptFinal_framed }
    (Scrub.ofbFinalOut _) (scrubSideF_of Scrub.ofbFinal_code Scrub.frameOk_72 _)

/-- `vg_aes_xts_encrypt_unit`. -/
theorem xtsEncrypt : VerifiedScrubbed target Impl.Aes.Arm.Fn.xtsEncrypt (Spec.Xts.aesEncryptUnitContract abi 16) 0 :=
  verifiedScrubbedAll (api := Spec.Xts.aesEncryptUnitApi)
    { code := Impl.AesXts.ArmUnit.encrypt
      verified := Proof.AesXts.Arm.Unit.encrypt_verified }
    (Scrub.xtsEncryptUnitOut _) (scrubSideF_of Scrub.xtsEncrypt_code Scrub.frameOk_16 _)

/-- `vg_aes_xts_decrypt_unit`. -/
theorem xtsDecrypt : VerifiedScrubbed target Impl.Aes.Arm.Fn.xtsDecrypt (Spec.Xts.aesDecryptUnitContract abi 16) 0 :=
  verifiedScrubbedAll (api := Spec.Xts.aesDecryptUnitApi)
    { code := Impl.AesXts.ArmUnit.decrypt
      verified := Proof.AesXts.Arm.Unit.decrypt_verified }
    (Scrub.xtsDecryptUnitOut _) (scrubSideF_of Scrub.xtsDecrypt_code Scrub.frameOk_16 _)

end VG.Proof.Aes.Arm.Fn
