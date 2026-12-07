module

import VerifiedGarbage.Proof.Cmac.Frame
public import VerifiedGarbage.Proof.Framework.WriteBytes
public import VerifiedGarbage.Spec.Gcm
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.InstancePriority
import VerifiedGarbage.Proof.Framework.GetElem

/-!
# AES-GCM: the key context under frames

Untrusted: everything here is checked by Lean. A fact the proofs of every
target share: the key context is what it was through writes apart from it
(`ctx_frame`).
-/

@[expose] public section

namespace VG.Proof.AesGcm

open VG VG.WriteBytes
open VG.Spec.Aes (bytesAt)
open VG.Spec.Gcm (ctxCiph ctxH)

/-- The key context, through a frame of regions apart from it. -/
theorem ctx_frame {rs : List Region} {m m' : Mem} (hf : Frame rs m m') {K : Addr}
    (hd : ∀ r ∈ rs, (⟨K, 256⟩ : Region).Disjoint r) {R : Nat}
    (hR : R = 10 ∨ R = 12 ∨ R = 14) : ctxCiph m' K R = ctxCiph m K R ∧ ctxH m' K = ctxH m K := by
  have hRb : 16 * (R + 1) ≤ 256 := by rcases hR with rfl | rfl | rfl <;> decide
  refine ⟨?_, ?_⟩
  · simp only [ctxCiph]
    rw [Proof.Cmac.bytesAt_frame hf (fun r hr => (hd r hr).sub_left (Region.sub_prefix hRb)) (by omega_using [hR])]
  · simp only [ctxH, Spec.Gcm.blockAt]
    exact congrArg _ (Proof.Cmac.bytesAt_frame hf (p := K + BitVec.ofNat 64 240) (fun r hr => (hd r hr).sub_left
      (Offset.sub_base K (show 240 + 16 ≤ 256 by decide))) (by decide))

end VG.Proof.AesGcm
