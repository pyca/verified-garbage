module

public import VerifiedGarbage.Impl.Ffdh.Arm.ParameterCandidate
public import VerifiedGarbage.Proof.Ffdh.Arm.ParameterCandidate.PhaseInput
public import VerifiedGarbage.Proof.Ffdh.Arm.ParameterCandidate.PhaseFrame
public import VerifiedGarbage.Proof.Ffdh.Arm.ParameterCandidate.WitnessEnd
public import VerifiedGarbage.Proof.MillerRabin.Arm.Backend
import VerifiedGarbage.Proof.Ffdh.Arm.ParameterCandidate.WitnessStep
import VerifiedGarbage.Proof.Ffdh.Arm.ParameterCandidate.SaveWord
import VerifiedGarbage.Proof.Bignum.Arm.PcDimensions
import VerifiedGarbage.Proof.Framework.Arm.Exec
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Framework.Arm.Align

/-! One complete native probable-prime phase: prepare, sample, and run shared rounds. -/

-- Formerly `VerifiedGarbage/Proof/Ffdh/Arm/ParameterCandidate/WitnessLoop.lean`, which only this module imported.
section

/-! The complete native witness loop terminates by its remaining entropy bytes. -/

section
namespace VG.Proof.Ffdh.Arm.ParameterCandidate
open VG VG.Arm VG.Proof.Bignum.Arm VG.Proof.X25519.Arm
open VG.Proof.MillerRabin.Arm (RoundImpl)

theorem millerRabin_ok (b : VG.Proof.Bignum.Arm.MontBackend) (v : RoundImpl) {s : State} {p : WitnessParams} {used passed : Nat}
    (start : WitnessState p used passed s) (more : passed < p.checks) :
    WP isa (VG.Impl.Ffdh.Arm.ParameterCandidate.millerRabin (VG.Impl.Bignum.Arm.MontCall.op b.name b.mul) v.name v.code) s (WitnessEnd p used passed s) := by
  let inv := fun k t => ∃ current successes,
    k = p.bytes.length - current + 1 ∧ WitnessState p current successes t ∧ successes < p.checks ∧
    used ≤ current ∧ witnessRemaining p used passed = witnessRemaining p current successes ∧
    Frame (witnessRegions p s.sp) s.mem t.mem ∧ Rest roundClobbers s t
  unfold VG.Impl.Ffdh.Arm.ParameterCandidate.millerRabin
  refine WP.loop (M := isa) inv ?_ (p.bytes.length - used + 1) s
    ⟨used, passed, rfl, start, more, Nat.le_refl _, rfl, Frame.refl _ _, Rest.refl _ _⟩
  intro k a state
  obtain ⟨current, successes, measure, ctx, moreNow, consumed, result, changed, rest⟩ := state
  refine WP.mono (witnessStep_ok b v ctx moreNow) ?_
  rintro t ⟨nextState, status, zero, delta, restT⟩
  rw [rest.sp] at delta
  have totalFrame := changed.trans delta
  have totalRest := rest.trans restT
  have nextConsumed : used ≤ witnessNextUsed p current := by
    unfold witnessNextUsed
    split <;> omega
  have step := witnessRemaining_step ctx moreNow
  by_cases again : witnessNextStatus p current successes = 4
  · have enough : current + (p.bits + 7) / 8 ≤ p.bytes.length := by
      by_contra short
      simp only [witnessNextStatus, ite_eq_right short] at again
      contradiction
    have drawAgain : drawStatus p successes current = 4 := by
      simpa only [witnessNextStatus, ite_eq_left enough] using again
    have nextMore : witnessNextPassed p current successes < p.checks := by
      rw [witnessNextPassed, ite_eq_left enough]
      exact draw_continue moreNow drawAgain
    rw [ite_eq_left enough, ite_eq_left drawAgain] at step
    have nextResult : witnessRemaining p used passed =
        witnessRemaining p (witnessNextUsed p current) (witnessNextPassed p current successes) := by
      simpa only [witnessNextUsed, witnessNextPassed, ite_eq_left enough] using result.trans step
    right
    refine ⟨?_, p.bytes.length - witnessNextUsed p current + 1, ?_,
      witnessNextUsed p current, witnessNextPassed p current successes, rfl,
      nextState, nextMore, nextConsumed, nextResult, totalFrame, totalRest⟩
    · change some t.z = some true
      rw [zero, decide_eq_true again]
    · rw [witnessNextUsed, ite_eq_left enough]
      have := ctx.bitsPositive
      omega
  · left
    refine ⟨?_, ?_⟩
    · change some t.z = some false
      rw [zero, decide_eq_false again]
    · refine ⟨witnessNextUsed p current, witnessNextPassed p current successes,
        nextState, nextConsumed, ?_, ?_, totalFrame, totalRest⟩
      · by_cases enough : current + (p.bits + 7) / 8 ≤ p.bytes.length
        · have drawStop : drawStatus p successes current ≠ 4 := by
            simpa only [witnessNextStatus, ite_eq_left enough] using again
          rw [ite_eq_left enough, ite_eq_right drawStop] at step
          have final := result.trans step
          rw [final, terminal_draw_status drawStop]
          simpa only [witnessNextStatus, ite_eq_left enough] using status
        · rw [ite_eq_right enough] at step
          rw [result.trans step, witnessResultStatus]
          simpa only [witnessNextStatus, ite_eq_right enough] using status
      · intro pass suffix found
        by_cases enough : current + (p.bits + 7) / 8 ≤ p.bytes.length
        · have drawStop : drawStatus p successes current ≠ 4 := by
            simpa only [witnessNextStatus, ite_eq_left enough] using again
          rw [ite_eq_left enough, ite_eq_right drawStop] at step
          rw [result.trans step] at found
          have suffixEq := congrArg Prod.snd (Option.some.inj found)
          simpa only [witnessNextUsed, ite_eq_left enough] using suffixEq.symm
        · rw [ite_eq_right enough] at step
          rw [result.trans step] at found
          cases found

end VG.Proof.Ffdh.Arm.ParameterCandidate
end

end

@[expose] public section
namespace VG.Proof.Ffdh.Arm.ParameterCandidate
open VG VG.Arm VG.Proof.Bignum.Arm VG.Proof.X25519.Arm
open VG.Proof.MillerRabin.Arm (RoundImpl)

def PhaseEnd (p : WitnessParams) (used : Nat) (s t : State) : Prop :=
  ∃ nextUsed nextPassed, WitnessState p nextUsed nextPassed t ∧ used ≤ nextUsed ∧
    t.gpr .r3 = BitVec.ofNat 32 (witnessResultStatus (witnessRemaining p used 0)) ∧
    (∀ pass rest, witnessRemaining p used 0 = some (pass, rest) → rest = p.bytes.drop nextUsed) ∧
    Frame (phaseRegions p s.sp) s.mem t.mem ∧ Rest roundClobbers s t

theorem phaseRun_ok (b : VG.Proof.Bignum.Arm.MontBackend) (v : RoundImpl) {s : State} {p : WitnessParams} {src : BitVec 32} {k used : Nat}
    (h : PhaseInput p src k used s) :
    WP isa (VG.Impl.Ffdh.Arm.ParameterCandidate.phaseRun (VG.Impl.Bignum.Arm.MontCall.op b.name b.mul) v.name v.code) s (PhaseEnd p used s) := by
  rw [VG.Impl.Ffdh.Arm.ParameterCandidate.phaseRun, WP.seq_iff]
  refine WP.mono (preparedWitness_ok b h) ?_
  rintro u ⟨state, changed, rest⟩
  refine WP.mono (millerRabin_ok b v state h.checksPositive) ?_
  rintro t ⟨nextUsed, nextPassed, stateT, consumed, status, suffix, changedT, restT⟩
  have phaseFrame := phase_witness_frame state.saved.space changedT
  rw [rest.sp] at phaseFrame
  exact ⟨nextUsed, nextPassed, stateT, consumed, status, suffix,
    (phase_preparation_frame h.saved.space changed).trans phaseFrame, rest.trans restT⟩

/-! ## The phase as a function -/

/-- A call of code that ends with `lr` as the call left it, run from the call's entry state. -/
theorem callBody_wp {n : String} {body : Prog isa} {s : State} {Q : State → Prop}
    (h : WP isa body s.callEntry fun u => u.gpr .lr = s.callEntry.gpr .lr ∧ Q u) :
    WP isa (.call n body) s Q := by
  obtain ⟨t, u, he, hra, hq⟩ := h
  have hret : isa.ret s.callEntry u = some u := by simp only [isa, ret, hra, ite_true]
  exact ⟨_, u, Exec.call (call_callEntry s) he hret, hq⟩

/-- What a call of the phase function leaves: `PhaseEnd`, with the frame's word 68 among what it
writes. -/
def PhaseCallEnd (p : WitnessParams) (used : Nat) (s t : State) : Prop :=
  ∃ nextUsed nextPassed, WitnessState p nextUsed nextPassed t ∧ used ≤ nextUsed ∧
    t.gpr .r3 = BitVec.ofNat 32 (witnessResultStatus (witnessRemaining p used 0)) ∧
    (∀ pass rest, witnessRemaining p used 0 = some (pass, rest) → rest = p.bytes.drop nextUsed) ∧
    Frame (phaseCallRegions p s.sp) s.mem t.mem ∧ Rest roundClobbers s t

private theorem slot68_sub {s : State} (stack : Workspace s s.sp 72) :
    (⟨State.addr (s.sp + 68#32), 4⟩ : Region).Sub ⟨State.addr s.sp, 72⟩ := by
  rw [VG.Arm.addr_add (by have := stack.nowrap; omega_using [this])]
  exact Offset.sub_base _ (by decide)

/-- A phase's input after a write of the frame's word 68 alone. -/
theorem PhaseInput.after_lr {p : WitnessParams} {src : BitVec 32} {k used : Nat} {s t : State} {rs : List Reg}
    (h : PhaseInput p src k used s) (rest : Rest rs s t)
    (frame : Frame [⟨State.addr (s.sp + 68#32), 4⟩] s.mem t.mem) : PhaseInput p src k used t := by
  have nw := h.saved.space.nowrap
  have sub := slot68_sub h.saved.space
  have one : ∀ {r : Region}, (⟨State.addr s.sp, 72⟩ : Region).Disjoint r →
      ∀ q ∈ [(⟨State.addr (s.sp + 68#32), 4⟩ : Region)], r.Disjoint q := fun hd q hq => by
    simp only [List.mem_singleton] at hq; subst hq
    exact (hd.sub_left sub).symm
  have bytes : Spec.Rsa.bytesAt t.mem (State.addr src) k = Spec.Rsa.bytesAt s.mem (State.addr src) k :=
    rsa_bytes_frame frame (by have := h.preparation.maxLength; omega_using [this]) (one h.sourceStack)
  have tape : Spec.Rsa.bytesAt t.mem (State.addr p.tape) p.bytes.length =
      Spec.Rsa.bytesAt s.mem (State.addr p.tape) p.bytes.length :=
    rsa_bytes_frame frame (by have := h.tapeCount; omega_using [this]) (one h.tapeStack.symm)
  have pc := h.preparation.stack.after_frame frame (fun q hq => by
    simp only [List.mem_singleton] at hq; subst hq
    rw [VG.Arm.addr_add (by omega_using [nw])]
    exact Offset.base_disjoint _ (by decide : 16 ≤ 68) (by decide)) rest
  refine ⟨?_, ?_, h.words, by rw [bytes]; exact h.modulus, h.space, by rw [rest.sp]; exact h.stackScratch,
    by rw [rest.sp]; exact h.stackBelow, by rw [rest.sp]; exact h.belowScratch, h.bitsExact, h.bitsPositive,
    h.bitsBound, h.bitsFit, h.checksPositive, h.checksBound, h.usedBound, h.tapeCount, h.tapeFits,
    by rw [rest.rd, rest.wr]; exact h.tapeRead, h.tapeScratch, by rw [rest.sp]; exact h.tapeStack,
    by rw [rest.sp]; exact h.tapeBelow, by rw [tape]; exact h.tapeBytes, by rw [rest.sp]; exact h.sourceStack⟩
  · refine ⟨h.preparation.workspace.congr rest.wr, ?_, h.preparation.minLength, h.preparation.maxLength,
      h.preparation.space, h.preparation.sourceFits, by rw [rest.rd, rest.wr]; exact h.preparation.readable,
      h.preparation.separate, by rw [bytes]; exact h.preparation.large, by rw [bytes]; exact h.preparation.odd,
      by rw [bytes]; exact h.preparation.normalized, h.preparation.calls.of_rest rest⟩
    rw [pc.savedOutput]
    exact pc
  · refine h.saved.after_frame frame rest fun d hd q hq => ?_
    simp only [List.mem_singleton] at hq; subst hq
    have fit := witnessSlots_bound hd
    have hd56 : d ≤ 56 := by
      simp only [witnessSlots, List.mem_cons, List.not_mem_nil, or_false] at hd; omega_using [hd]
    rw [VG.Arm.addr_add (by omega_using [nw, fit]), VG.Arm.addr_add (by omega_using [nw])]
    exact Offset.disjoint _ (.inl (by omega_using [hd56])) (by omega_using [fit]) (by decide)

/-- The frame's word 68 is apart from what the phase writes. -/
private theorem slot68_apart {p : WitnessParams} {src : BitVec 32} {k used : Nat} {s : State}
    (h : PhaseInput p src k used s) :
    ∀ q ∈ phaseRegions p s.sp, (⟨State.addr (s.sp + 68#32), 4⟩ : Region).Disjoint q := by
  have nw := h.saved.space.nowrap
  intro q hq
  simp only [phaseRegions, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact h.stackScratch.sub_left (slot68_sub h.saved.space)
  · change (⟨State.addr (s.sp + 68#32), 4⟩ : Region).Disjoint
      ⟨State.addr (s.sp - BitVec.ofNat 32 104), 104⟩
    rw [VG.Arm.addr_add (by omega_using [nw]), FrameStack.addr_sub' h.stackBelow]
    exact Offset.disjoint_below _ (by omega_using [nw])
  · rw [VG.Arm.addr_add (by omega_using [nw]), VG.Arm.addr_add (by omega_using [nw])]
    exact Offset.disjoint _ (.inr (by decide)) (by decide) (by decide)

/-- `phaseCall`: `phaseRun` as a function, `lr` kept in the frame's word 68. -/
theorem phaseCall_ok (b : VG.Proof.Bignum.Arm.MontBackend) (v : RoundImpl) {s : State} {p : WitnessParams}
    {src : BitVec 32} {k used : Nat} (h : PhaseInput p src k used s) :
    WP isa (VG.Impl.Ffdh.Arm.ParameterCandidate.phaseCall (VG.Impl.Bignum.Arm.MontCall.op b.name b.mul)
      v.name v.code) s (PhaseCallEnd p used s) := by
  have nw := h.saved.space.nowrap
  unfold VG.Impl.Ffdh.Arm.ParameterCandidate.phaseCall VG.Impl.Ffdh.Arm.ParameterCandidate.seqs
    VG.Impl.Ffdh.Arm.ParameterCandidate.seqs VG.Impl.Ffdh.Arm.ParameterCandidate.seqs
    VG.Impl.Ffdh.Arm.ParameterCandidate.seqs VG.Impl.Ffdh.Arm.ParameterCandidate.aligned
  refine callBody_wp (VG.Arm.wp_align.mpr ?_)
  have e0 : Rest [.r12, .lr] s s.callEntry :=
    ⟨fun r hr => State.callEntry_gpr s (by simpa [linkRegs] using hr), rfl, rfl, rfl⟩
  have ws : Workspace s.callEntry s.callEntry.sp 72 := h.saved.space.congr (State.callEntry_wr s)
  refine WP.seq (WP.mono (saveLr_ok (d := 68) ws (by decide)) fun u ⟨um, ur⟩ => ?_)
  simp only [State.callEntry_mem, State.callEntry_sp] at um
  have uf : Frame [⟨State.addr (s.sp + 68#32), 4⟩] s.mem u.mem := by
    rw [um]; exact (Frame.refl _ _).writeW (List.mem_singleton_self _) _ (Region.contains_self _ _)
  have r0u : Rest [.r12, .lr] s u := e0.trans (ur.mono (by decide))
  have usp : u.sp = s.sp := r0u.sp
  have hu : PhaseInput p src k used u := h.after_lr r0u uf
  refine WP.seq (WP.mono (phaseRun_ok b v hu) fun t ⟨nU, nP, st, cu, status, suffix, fr, rt⟩ => ?_)
  rw [usp] at fr
  have tsp : t.sp = s.sp := rt.sp.trans usp
  refine WP.seq (WP.mono (loadLr_ok (d := 68) st.saved.space (by decide)) fun t' ⟨⟨lr', mt⟩, rt'⟩ =>
    WP.block_nil ⟨?_, nU, nP,
      st.after_workspace (by rw [mt]; exact st.data) (by rw [mt]; exact Frame.refl _ _) rt',
      cu, by rw [rt'.gpr _ (by decide)]; exact status, suffix, ?_, ?_⟩)
  · rw [lr', tsp, fr.readW (r := ⟨State.addr (s.sp + 68#32), 4⟩) (Region.contains_self _ _)
      (slot68_apart h) (by decide), um]
    exact Mem.readW_writeW_self32 _ _ _
  · rw [mt]
    refine Frame.trans (uf.sub fun q hq => ?_) (fr.sub fun q hq => ?_)
    · simp only [List.mem_singleton] at hq; subst hq
      refine ⟨⟨State.addr (s.sp + 40#32), 32⟩, by simp [phaseCallRegions], ?_⟩
      rw [VG.Arm.addr_add (by omega_using [nw]), VG.Arm.addr_add (by omega_using [nw])]
      exact Offset.sub _ (by decide) (by decide)
    · simp only [phaseRegions, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · exact ⟨_, by simp [phaseCallRegions], fun _ h => h⟩
      · exact ⟨_, by simp [phaseCallRegions], fun _ h => h⟩
      · exact ⟨⟨State.addr (s.sp + 40#32), 32⟩, by simp [phaseCallRegions], Region.sub_prefix (by decide)⟩
  · exact (r0u.mono (by decide)).trans (rt.trans (rt'.mono (by decide)))

end VG.Proof.Ffdh.Arm.ParameterCandidate
