module

public import VerifiedGarbage.Proof.Framework.EntryLocal
public import VerifiedGarbage.Proof.MlDsa.Contract

/-!
# ML-DSA: the contracts of internal functions read the memory on entry only within the buffers
-/

@[expose] public section

namespace VG.Proof.MlDsa

/-- The bounds that `entry_local` leaves, which need the polynomials' degree. -/
local macro "bounds" : tactic => `(tactic| (
  first | (have hn : Spec.MlDsa.n = 256 := rfl; omega) | (
    simp only [show ∀ x, 4 * Spec.MlDsa.n * x = 1024 * x from fun _ => rfl] at *
    have hn : Spec.MlDsa.n = 256 := rfl
    omega)))

theorem rejNTT_local {M : ISA} (A : Abi M) : LocalContract A rejNTTSig fun n => rejNTTContract A n := by
  entry_local [rejNTTSig]
  all_goals bounds

theorem rejNTT3_local {M : ISA} (A : Abi M) : LocalContract A rejNTT3Sig fun n => rejNTT3Contract A n := by
  simp only [rejNTT3Contract, seed4, poly4]
  entry_local [rejNTT3Sig]
  all_goals bounds

theorem rejNTT2Absorb_local {M : ISA} (A : Abi M) :
    LocalContract A rejNTT2AbsorbSig fun n => rejNTT2AbsorbContract A n := by
  simp only [rejNTT2AbsorbContract, seed4, poly4]
  entry_local [rejNTT2AbsorbSig]
  all_goals bounds

theorem expandMask_local {M : ISA} (A : Abi M) : LocalContract A expandMaskSig fun n => expandMaskContract A n := by
  entry_local [expandMaskSig]
  all_goals bounds

theorem sampleInBall_local {M : ISA} (A : Abi M) : LocalContract A sampleInBallSig fun n => sampleInBallContract A n := by
  entry_local [sampleInBallSig]
  all_goals bounds

end VG.Proof.MlDsa
