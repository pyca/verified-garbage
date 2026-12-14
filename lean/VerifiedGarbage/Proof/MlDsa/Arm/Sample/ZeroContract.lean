module

public import VerifiedGarbage.Proof.MlDsa.Contract

/-!
# ML-DSA on 32-bit ARM: the samplers that zero their output when they fail

Not trusted. On ARMv7, `vg_mldsa_rej_ntt_poly` and
`vg_mldsa_rej_bounded_poly` zero their output when they return 0 (on the
path of their second pass, which nearly never runs), so that key generation
and verification, which need every polynomial reduced whatever the sampler
returns, need not mask it by the result. Their contracts here are
`rejNTTContract` and `rejBoundedContract` with that added; signing, which
needs nothing of a failed sampler's output, keeps `rejNTTContract`.
-/

@[expose] public section

namespace VG.Proof.MlDsa.Arm

open VG.Spec VG.Spec.MlDsa
open VG.Proof.MlDsa
open VG.Spec.Sha3 (bytesAt)

/-- `rejNTTContract`, and `a` zero if it returns 0. -/
def rejNTTZContract {M : ISA} (A : Abi M) (stack : Nat := 0) : Contract M :=
  rejNTTSig.contract A
    (post := fun seed a _scratch m m' r =>
      ((r = 1 → Reduced m' a) ∧
        Outcome (fun b => rejNTTPoly b.rejNTT (bytesAt m seed 34)) r (polyAt m' a)) ∧
        (r = 0 → ∀ i < 256, coeffAt m' a i = 0))
    (writeArgs := true)
    (stack := stack)
    (leak := some fun seed _a _scratch m => leakBytes (bytesAt m seed 34))

/-- `rejBoundedContract`, and `a` zero if it returns 0. -/
def rejBoundedZContract {M : ISA} (A : Abi M) (stack : Nat := 0) : Contract M :=
  rejBoundedSig.contract A
    (pre := fun _seed eta _a _scratch _m => eta.toNat = 2 ∨ eta.toNat = 4)
    (post := fun seed eta a _scratch m m' r =>
      ((r = 1 → Reduced m' a) ∧
        Outcome (fun b => (rejBoundedPoly eta.toNat b.rejBounded (bytesAt m seed 66)).map toRq) r
          (polyAt m' a)) ∧
        (r = 0 → ∀ i < 256, coeffAt m' a i = 0))
    (writeArgs := true)
    (stack := stack)
    (leak := some fun seed eta _a _scratch m => rejBoundedLeak eta.toNat (bytesAt m seed 66))

end VG.Proof.MlDsa.Arm
