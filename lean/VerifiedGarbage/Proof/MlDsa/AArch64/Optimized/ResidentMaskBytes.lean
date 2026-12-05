module

import VerifiedGarbage.Proof.MlKem.Mem
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.ResidentBytes
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.ResidentSeed66
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.ResidentMemory
public import VerifiedGarbage.Proof.MlDsa.Contract
public import VerifiedGarbage.Proof.MlKem.Bits

@[expose] public section

section

namespace VG.Proof.MlDsa.AArch64.Optimized.ResidentMask
open VG VG.AArch64
open VG.Spec.Sha3 (bytesAt)

/-- The `n` bytes SHAKE256 gives, from its blocks. -/
theorem stream_bytes {m : Mem} {o : Addr} {Bs : List Byte} {n b : Nat}
    (hb : (n+136-1)/136=b) (hlen : Bs.length=66)
    (h : Resident.StreamOutput m o 8 b (ResidentSeed66.A0 Bs)) :
    bytesAt m o n=Spec.MlDsa.H Bs n := by
  have hc : n≤136*b := by omega_using [hb]
  have he : Spec.MlDsa.H Bs n =
      (Spec.Sha3.squeezeBlocks 136 (Spec.Sha3.keccakF (ResidentSeed66.A0 Bs)) b).take n := by
    change Spec.Sha3.squeeze 136 (VG.Proof.MlKem.padded 136 Spec.Sha3.shakeSuffix Bs) n=_
    rw [ResidentSeed66.padded_A0 hlen,Spec.Sha3.squeeze,hb]
  rw [he]
  apply List.ext_getElem
  · rw [VG.Proof.MlKem.bytesAt_length,List.length_take,VG.Proof.Sha3.length_squeezeBlocks (by decide)]
    omega_using [hc]
  · intro j hj hj'
    rw [VG.Proof.MlKem.bytesAt_getElem,List.getElem_take]
    exact h.byte (by decide) (by rw [VG.Proof.MlKem.bytesAt_length] at hj; omega_using [hc, hj])

/-- Five resident SHAKE256 blocks provide exactly the 576 or 640 bytes
consumed by the corresponding ExpandMask parser. -/
theorem stream_mask_bytes {m : Mem} {o : Addr} {Bs : List Byte} {d : Nat}
    (hd : d=18 ∨ d=20) (hlen : Bs.length=66)
    (h : Resident.StreamOutput m o 8 5 (ResidentSeed66.A0 Bs)) :
    bytesAt m o (32*d)=Spec.MlDsa.H Bs (32*d) :=
  stream_bytes (by rcases hd with rfl | rfl <;> decide) hlen h

end VG.Proof.MlDsa.AArch64.Optimized.ResidentMask

end
