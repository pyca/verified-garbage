module

public import VerifiedGarbage.Impl.AesXts.PPC64LE.Fn
public import VerifiedGarbage.Impl.AesXts.PPC64LEUnit
public import VerifiedGarbage.Proof.AesXts.PPC64LE.Unit.Dec
public import VerifiedGarbage.Proof.Framework.PPC64LE.ScrubProved
public import VerifiedGarbage.Proof.Framework.Registration
public import VerifiedGarbage.Spec.Xts.Contract
public import VerifiedGarbage.TCB.PPC64LE.Target
import VerifiedGarbage.Proof.Aes.ScrubLocal
import VerifiedGarbage.Proof.AesXts.PPC64LE.Unit.CT
import VerifiedGarbage.Proof.AesXts.PPC64LE.Verified
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.PPC64LE.Exec

/-!
# XTS-AES of data units on PPC64LE: `Verified`

`vg_aes_xts_encrypt_unit` and `vg_aes_xts_decrypt_unit` meet `unitPPC64LE`
(`encrypt_wp`, `decrypt_wp`, `encrypt_ct`, `decrypt_ct`), from the
whole-block functions' proofs (`Proof/AesXts/PPC64LE/Verified.lean`), and
so the shared contracts of `Spec/Xts/Contract.lean`.
-/

@[expose] public section

namespace VG.Proof.AesXts.PPC64LE.Unit

open VG VG.PPC64LE VG.Impl.AesXts.PPC64LEUnit

theorem encrypt_correct (s : State) (hs : (unitPPC64LE true).pre s) :
    ∃ t s', Exec isa encrypt s t s' ∧ abiPreserved s s' ∧ (unitPPC64LE true).post s s' := by
  obtain ⟨t, s', he, ⟨hg, hlr⟩, hp⟩ := encrypt_wp (UPre.of hs) Proof.AesXts.PPC64LE.encrypt_correct
    Proof.AesXts.PPC64LE.encrypt_noFrames
  exact ⟨t, s', he, ⟨hg, Exec.sp he, hlr⟩, hp⟩

theorem decrypt_correct (s : State) (hs : (unitPPC64LE false).pre s) :
    ∃ t s', Exec isa decrypt s t s' ∧ abiPreserved s s' ∧ (unitPPC64LE false).post s s' := by
  obtain ⟨t, s', he, ⟨hg, hlr⟩, hp⟩ := decrypt_wp (UPre.of hs) Proof.AesXts.PPC64LE.encrypt_correct
    Proof.AesXts.PPC64LE.encrypt_noFrames Proof.AesXts.PPC64LE.decrypt_correct
    Proof.AesXts.PPC64LE.decrypt_noFrames
  exact ⟨t, s', he, ⟨hg, Exec.sp he, hlr⟩, hp⟩

/-- A state satisfying the precondition: AES-128, a data unit of one block
at `0x4000`, and the scratch buffer at `0x5000`. -/
def unitSat : State where
  gpr r := match r with
    | .r3 => 0x1000 | .r4 => 0x2000 | .r5 => 10 | .r6 => 0x3000 | .r7 => 0x4000 | .r8 => 16 | .r9 => 0x5000
    | _ => 0
  lr := 0
  sp := 0x8000
  mem _ := 0
  rd := [⟨0x1000, 240⟩, ⟨0x2000, 240⟩, ⟨0x3000, 16⟩]
  wr := [⟨0x4000, 16⟩, ⟨0x5000, 2432⟩]

theorem encrypt_verified : Verified PPC64LE.target encrypt (Spec.Xts.aesEncryptUnitContract PPC64LE.abi) :=
  Verified.of_correct encrypt_correct
    (encrypt_ct Proof.AesXts.PPC64LE.encrypt_correct Proof.AesXts.PPC64LE.encrypt_noFrames
      Proof.AesXts.PPC64LE.encrypt_ct) (by
    sig_implies [Spec.Xts.aesEncryptUnitContract, Spec.Xts.aesUnitSig, Spec.Xts.aesUnitPre,
      Spec.Xts.aesEncryptUnitPost, unitPPC64LE, unitPre, unitPub, xtsOf, W, K, R, I, D, Len, S, schR, tschR, iR,
      dataR, scrR, PPC64LE.abi, PPC64LE.argRegs] [unitSat] using unitSat)

theorem decrypt_verified : Verified PPC64LE.target decrypt (Spec.Xts.aesDecryptUnitContract PPC64LE.abi) :=
  Verified.of_correct decrypt_correct
    (decrypt_ct Proof.AesXts.PPC64LE.encrypt_correct Proof.AesXts.PPC64LE.encrypt_noFrames
      Proof.AesXts.PPC64LE.encrypt_ct Proof.AesXts.PPC64LE.decrypt_correct Proof.AesXts.PPC64LE.decrypt_noFrames
      Proof.AesXts.PPC64LE.decrypt_ct) (by
    sig_implies [Spec.Xts.aesDecryptUnitContract, Spec.Xts.aesUnitSig, Spec.Xts.aesUnitPre,
      Spec.Xts.aesDecryptUnitPost, unitPPC64LE, unitPre, unitPub, xtsOf, W, K, R, I, D, Len, S, schR, tschR, iR,
      dataR, scrR, PPC64LE.abi, PPC64LE.argRegs] [unitSat] using unitSat)

end VG.Proof.AesXts.PPC64LE.Unit

end

/-!
# XTS-AES on PPC64LE, without secret residue

`vg_aes_xts_encrypt_unit` and `vg_aes_xts_decrypt_unit`, each followed by
`Impl.Scrub.PPC64LE.scrubTail` (`PPC64LE.Scrub.verifiedScrubbedAll`), which clears the
volatile registers they may write: they have no frames (their working space
is the caller's scratch buffer, and their calls keep the return address in
the link register), so there is no stack to wipe. Their postconditions read
the memory on return only within the data, by RISC-V's proofs
(`Proof/AesXts/RISCV64/Scrub.lean`).
-/

@[expose] public section

namespace VG.Proof.AesXts.PPC64LE.Scrub

open VG.PPC64LE VG.PPC64LE.Scrub VG.Proof.Aes.ScrubLocal

/-! ## Postconditions -/

theorem len_le1 (x : BitVec 64) : ((ArgWord.int abi.ptrBits).ofRaw x).toNat ≤ x.toNat * Elem.u8.size :=
  Nat.le_of_eq (Nat.mul_one _).symm

theorem encryptUnitOut (stack : Nat) :
    PostOut (Spec.Xts.aesEncryptUnitContract PPC64LE.abi stack) (Spec.Xts.aesUnitSig.retBits 64) :=
  postOut_of_local (leak := none) ScrubAbi.plain fun vs m m₁ m₂ r hlen hb h => by
    match vs, hlen with
    | [sch, tsch, rd, iv, dt, ln, sc], _ =>
      simp only [Spec.Xts.aesUnitSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq] at hb
      show ∀ key, Spec.Xts.KeySchedules m sch tsch _ key → _ = some (Spec.Aes.bytesAt m₂ dt _)
      intro key hk
      rw [bytesAt_of0 hb.2.2.2.1 (len_le1 ln)]
      exact h key hk

theorem decryptUnitOut (stack : Nat) :
    PostOut (Spec.Xts.aesDecryptUnitContract PPC64LE.abi stack) (Spec.Xts.aesUnitSig.retBits 64) :=
  postOut_of_local (leak := none) ScrubAbi.plain fun vs m m₁ m₂ r hlen hb h => by
    match vs, hlen with
    | [sch, tsch, rd, iv, dt, ln, sc], _ =>
      simp only [Spec.Xts.aesUnitSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq] at hb
      show ∀ key, Spec.Xts.KeySchedules m sch tsch _ key → _ = some (Spec.Aes.bytesAt m₂ dt _)
      intro key hk
      rw [bytesAt_of0 hb.2.2.2.1 (len_le1 ln)]
      exact h key hk

/-! ## The functions as emitted -/

/-- `vg_aes_xts_encrypt_unit` as emitted (`Impl.AesXts.PPC64LE.Fn.encryptUnit`)
meets its contract in constant time and returns without secret residue. -/
theorem encryptUnit_scrubbed :
    VerifiedScrubbed PPC64LE.target Impl.AesXts.PPC64LE.Fn.encryptUnit
      (Spec.Xts.aesEncryptUnitContract PPC64LE.abi) 0 :=
  verifiedScrubbedAll (api := Spec.Xts.aesEncryptUnitApi) {
      code := Impl.AesXts.PPC64LEUnit.encrypt
      verified := Proof.AesXts.PPC64LE.Unit.encrypt_verified }
    0 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false,
      [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16, .v17,
        .v18, .v19], []⟩
    (encryptUnitOut _)
    (by dsimp only; lit_decide)

/-- `vg_aes_xts_decrypt_unit` as emitted (`Impl.AesXts.PPC64LE.Fn.decryptUnit`)
meets its contract in constant time and returns without secret residue. -/
theorem decryptUnit_scrubbed :
    VerifiedScrubbed PPC64LE.target Impl.AesXts.PPC64LE.Fn.decryptUnit
      (Spec.Xts.aesDecryptUnitContract PPC64LE.abi) 0 :=
  verifiedScrubbedAll (api := Spec.Xts.aesDecryptUnitApi) {
      code := Impl.AesXts.PPC64LEUnit.decrypt
      verified := Proof.AesXts.PPC64LE.Unit.decrypt_verified }
    0 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false,
      [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16, .v17,
        .v18, .v19], []⟩
    (decryptUnitOut _)
    (by dsimp only; lit_decide)

end VG.Proof.AesXts.PPC64LE.Scrub
