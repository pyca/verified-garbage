module

public import VerifiedGarbage.Proof.Gcm.Ctr
public import VerifiedGarbage.Proof.Gcm.Split
public import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Cmac.Spec
import VerifiedGarbage.Proof.AesGcm.PPC64LE.Absorb
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith

-- separate module: connect the split-block contract to the existing byte-stream seal proofs.
/-! # The plaintext assembled from source blocks and a destination suffix -/

@[expose] public section
namespace VG.Proof.AesGcm.PPC64LE.SealSplit.Input
open VG VG.PPC64LE
open VG.Spec.Aes (bytesAt)
open VG.Spec.Gcm (blocksAt toBytes)


theorem blocksAt_frame {rs : List Region} {m m' : Mem} {D : Addr} {n : Nat}
    (hf : Frame rs m m') (hd : ∀ r ∈ rs, (⟨D,16*n⟩ : Region).Disjoint r) :
    blocksAt m' D n=blocksAt m D n := by
  unfold blocksAt
  apply List.map_congr_left
  intro i hi
  have hi : i<n := List.mem_range.mp hi
  exact blockAt_frame hf (fun r hr => (hd r hr).sub_left
    (Offset.sub_base _ (d := 16*i) (n := 16) (k := 16*n) (by omega_using [hi])))


end VG.Proof.AesGcm.PPC64LE.SealSplit.Input
