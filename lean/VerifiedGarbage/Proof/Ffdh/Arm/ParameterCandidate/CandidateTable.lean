module

public import VerifiedGarbage.Impl.Ffdh.Arm.ParameterCandidate
public import VerifiedGarbage.Proof.Ffdh.Arm.ParameterCandidate.CandidateParams
public import VerifiedGarbage.Proof.Ffdh.Arm.ParameterCandidate.SieveContext
public import VerifiedGarbage.Proof.Bignum.Arm.RoundState
import VerifiedGarbage.Proof.Ffdh.Arm.ParameterCandidate.CandidateBuffers
import VerifiedGarbage.Proof.Ffdh.Arm.ParameterCandidate.CandidateFrame
import VerifiedGarbage.Proof.Bignum.Arm.PcDimensions
import VerifiedGarbage.Proof.Framework.Arm.Exec
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Ffdh.Arm.ParameterCandidate.SieveMath
import VerifiedGarbage.Spec.Ffdh
import VerifiedGarbage.Proof.Ffdh.Arm.ParameterCandidate.SieveControl

/-! Give the paired sieve access to the output and read-only prime table. -/

@[expose] public section
namespace VG.Proof.Ffdh.Arm.ParameterCandidate
open VG VG.Arm VG.Proof.Mont VG.Proof.Bignum.Arm VG.Proof.X25519.Arm

theorem CandidateContext.sieve_context {s : State} {p : CandidateParams} {consumed : Nat}
    (h : CandidateContext p consumed s) : SieveContext p.out p.trialBase p.length s := by
  refine ⟨h.read_context, p.length_bounds.2, h.trial.fit, h.trial.table, ?_, ?_, h.stackOutput.symm⟩
  · intro i hi
    exact ⟨trialRegion p.trialBase, List.mem_append_left _ h.trial.read,
      Offset.contains_base _ (by omega_using [hi]) (by omega_using [hi])⟩
  · intro i hi
    exact h.trialSeparate.locals.sub_left (Offset.sub_base _ (by omega_using [hi]))

end VG.Proof.Ffdh.Arm.ParameterCandidate
