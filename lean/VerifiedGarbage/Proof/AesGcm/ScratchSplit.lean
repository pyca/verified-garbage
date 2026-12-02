module
public import VerifiedGarbage.Spec.Gcm.Prepared
public import VerifiedGarbage.Proof.Gcm.PreparedContract
public import VerifiedGarbage.Proof.Gcm.OutOfPlaceContract

import VerifiedGarbage.Proof.AesGcm.ScratchPrepared
import VerifiedGarbage.Proof.AesGcm.Scratch
import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Framework.GetElem
import VerifiedGarbage.Proof.Framework.PlainSimp

/-!
# AES-GCM: a seal of a text whose prefix is elsewhere reads only its buffers

Untrusted: everything here is checked by Lean. Its postcondition reads the
memory on entry only within the key context, the nonce, the additional data,
`src` and `dst` (`post_local`).
-/

@[expose] public section

namespace VG.Proof.AesGcm

open VG.Spec.Gcm Proof.Gcm

variable (pb : Nat)

/-- The postcondition of a seal of `src` then the rest of `dst` reads the
memory on entry only within the buffers, for a key context of `cl ≥ 256`
bytes. -/
private theorem post_local {cl : Nat} (hcl : 256 ≤ cl) {m₁ m₂ m' : Mem}
    {ctx rd nonce nl aad al src sl dst len tag : BitVec 64}
    (hc : ∀ i < cl, m₂ (ctx + BitVec.ofNat 64 i) = m₁ (ctx + BitVec.ofNat 64 i))
    (hn : ∀ i < nl.toNat, m₂ (nonce + BitVec.ofNat 64 i) = m₁ (nonce + BitVec.ofNat 64 i))
    (ha : ∀ i < al.toNat, m₂ (aad + BitVec.ofNat 64 i) = m₁ (aad + BitVec.ofNat 64 i))
    (hs : ∀ i < sl.toNat, m₂ (src + BitVec.ofNat 64 i) = m₁ (src + BitVec.ofNat 64 i))
    (hd : ∀ i < len.toNat, m₂ (dst + BitVec.ofNat 64 i) = m₁ (dst + BitVec.ofNat 64 i))
    (h : ((rd.setWidth pb).toNat = 10 ∨ (rd.setWidth pb).toNat = 12 ∨ (rd.setWidth pb).toNat = 14) →
      (sl.setWidth pb).toNat ≤ (len.setWidth pb).toNat →
      encryptWith (ctxCiph m₁ ctx (rd.setWidth pb).toNat) (ctxH m₁ ctx) 16
          (Spec.Aes.bytesAt m₁ nonce (nl.setWidth pb).toNat)
          (Spec.Aes.bytesAt m₁ src (sl.setWidth pb).toNat ++
            (Spec.Aes.bytesAt m₁ dst (len.setWidth pb).toNat).drop (sl.setWidth pb).toNat)
          (Spec.Aes.bytesAt m₁ aad (al.setWidth pb).toNat) =
        (Spec.Aes.bytesAt m' dst (len.setWidth pb).toNat, Spec.Aes.bytesAt m' tag 16)) :
    ((rd.setWidth pb).toNat = 10 ∨ (rd.setWidth pb).toNat = 12 ∨ (rd.setWidth pb).toNat = 14) →
      (sl.setWidth pb).toNat ≤ (len.setWidth pb).toNat →
      encryptWith (ctxCiph m₂ ctx (rd.setWidth pb).toNat) (ctxH m₂ ctx) 16
          (Spec.Aes.bytesAt m₂ nonce (nl.setWidth pb).toNat)
          (Spec.Aes.bytesAt m₂ src (sl.setWidth pb).toNat ++
            (Spec.Aes.bytesAt m₂ dst (len.setWidth pb).toNat).drop (sl.setWidth pb).toNat)
          (Spec.Aes.bytesAt m₂ aad (al.setWidth pb).toNat) =
        (Spec.Aes.bytesAt m' dst (len.setWidth pb).toNat, Spec.Aes.bytesAt m' tag 16) := by
  intro hr hle
  have := Nat.mod_le nl.toNat (2 ^ pb)
  have := Nat.mod_le al.toNat (2 ^ pb)
  have := Nat.mod_le sl.toNat (2 ^ pb)
  have := Nat.mod_le len.toNat (2 ^ pb)
  rw [ctxCiph_congr (le15 hr) fun i hi => hc i (by omega_arith), ctxH_congr fun i hi => hc i (by omega_arith),
    bytesAt_congr (n := (nl.setWidth pb).toNat) fun i hi => hn i (by rw [BitVec.toNat_setWidth] at hi; omega_arith),
    bytesAt_congr (n := (al.setWidth pb).toNat) fun i hi => ha i (by rw [BitVec.toNat_setWidth] at hi; omega_arith),
    bytesAt_congr (p := src) (n := (sl.setWidth pb).toNat) fun i hi => hs i (by
      rw [BitVec.toNat_setWidth] at hi; omega_arith),
    bytesAt_congr (p := dst) (n := (len.setWidth pb).toNat) fun i hi => hd i (by
      rw [BitVec.toNat_setWidth] at hi; omega_arith)]
  exact h hr hle

end VG.Proof.AesGcm
