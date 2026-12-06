module

public import VerifiedGarbage.Impl.MlDsa.PPC64LE.Sample.RejNtt
public import VerifiedGarbage.Impl.MlKem.PPC64LE.Pair

/-!
# ML-DSA on PPC64LE: two `RejNTTPoly`s side by side

`vg_mldsa_rej_ntt_x2(rho = r3, a0 = r4, a1 = r5, scratch = r6, idx0 = r7,
idx1 = r8) -> (r3, r4)`: `RejNTTPoly` of the seeds `ρ ‖ idx0` and
`ρ ‖ idx1` (each index two bytes, little-endian) into `a0` and `a1`,
returning in `r3` and `r4` whether each finished: ML-KEM's two-stream
sampler (`Impl/MlKem/PPC64LE/Pair.lean`) with 5 blocks of each stream, and
`vg_mldsa_rej_ntt_from` sampling from them.
-/

@[expose] public section

namespace VG.Impl.MlDsa.PPC64LE.Sample

open VG.PPC64LE

def fromName : String := "vg_mldsa_rej_ntt_from"

def rejPair : Prog isa := Impl.MlKem.PPC64LE.Pair.samplePairOf false 5 (.call fromName rejFrom)

def pairName : String := "vg_mldsa_rej_ntt_x2"

end VG.Impl.MlDsa.PPC64LE.Sample
