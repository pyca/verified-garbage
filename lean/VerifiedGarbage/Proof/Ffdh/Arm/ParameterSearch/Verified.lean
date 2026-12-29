module

import VerifiedGarbage.Proof.Framework.Arm.CodeFp
public import Init.Data.BitVec.BasicAux
public import Init.Data.List.Basic
public import VerifiedGarbage.Impl.Ffdh.Arm.ParameterSearch
public import VerifiedGarbage.Proof.Ffdh.Arm.IncomingWord
public import VerifiedGarbage.Proof.Ffdh.Arm.KeySearch.Controller
public import VerifiedGarbage.Proof.Ffdh.Arm.Output
public import VerifiedGarbage.Proof.Ffdh.Arm.ParameterBackend
public import VerifiedGarbage.Proof.Ffdh.Arm.ParameterCandidate.CandidatePre
public import VerifiedGarbage.Proof.Ffdh.Arm.ParameterCandidate.CandidateSat
public import VerifiedGarbage.Proof.Ffdh.Arm.ParameterSearch.CTCallState
public import VerifiedGarbage.Proof.Ffdh.Arm.ParameterSearch.CTState
public import VerifiedGarbage.Proof.Ffdh.Arm.ParameterSearch.CallPost
public import VerifiedGarbage.Proof.Ffdh.Arm.ParameterSearch.State
public import VerifiedGarbage.Proof.Ffdh.Contract
public import VerifiedGarbage.Proof.Ffdh.ParameterPublic
public import VerifiedGarbage.Proof.Framework.Arm.CallF
public import VerifiedGarbage.Proof.Framework.Arm.Frame
public import VerifiedGarbage.Proof.Framework.Arm.Inline
public import VerifiedGarbage.Proof.Framework.Arm.Spill
public import VerifiedGarbage.Proof.Framework.Arm.StackRoom
public import VerifiedGarbage.Proof.Framework.Covers
public import VerifiedGarbage.Proof.Framework.Mem
public import VerifiedGarbage.Spec.Ffdh.Contract
public import VerifiedGarbage.Spec.Ffdh.SievedContract
public import VerifiedGarbage.TCB.Arm.Isa
public import VerifiedGarbage.TCB.Arm.Target
public import VerifiedGarbage.TCB.Code
import Batteries.Logic
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Nat
import VerifiedGarbage.Proof.Bignum.Arm.PcDimensions
import VerifiedGarbage.Proof.Bignum.Arm.RestoreSlots
import VerifiedGarbage.Proof.Bignum.Arm.StackCT
import VerifiedGarbage.Proof.Bignum.Octets
import VerifiedGarbage.Proof.Ffdh.Arm.Block
import VerifiedGarbage.Proof.Ffdh.Arm.KeySearch.CTAddresses
import VerifiedGarbage.Proof.Ffdh.Arm.KeySearch.CTBase
import VerifiedGarbage.Proof.Ffdh.Arm.KeySearch.CTFrames
import VerifiedGarbage.Proof.Ffdh.Arm.KeySearch.FinishHead
import VerifiedGarbage.Proof.Ffdh.Arm.KeySearch.Push
import VerifiedGarbage.Proof.Ffdh.Arm.ParameterSearch.Bounds
import VerifiedGarbage.Proof.Ffdh.Arm.ParameterSearch.CTArguments
import VerifiedGarbage.Proof.Ffdh.Arm.ParameterSearch.CTRequest
import VerifiedGarbage.Proof.Ffdh.Arm.ParameterSearch.Call
import VerifiedGarbage.Proof.Ffdh.Arm.ParameterSearch.CallParams
import VerifiedGarbage.Proof.Ffdh.Arm.ParameterSearch.CompareResult
import VerifiedGarbage.Proof.Ffdh.Arm.ParameterSearch.Live
import VerifiedGarbage.Proof.Ffdh.Arm.ParameterSearch.LivePolicy
import VerifiedGarbage.Proof.Ffdh.Arm.ParameterSearch.Memory
import VerifiedGarbage.Proof.Ffdh.Arm.ParameterSearch.Step
import VerifiedGarbage.Proof.Ffdh.SievedBounds
import VerifiedGarbage.Proof.Framework.Arm.Contract
import VerifiedGarbage.Proof.Framework.Arm.Exec
import VerifiedGarbage.Proof.Framework.Arm.RelCT
import VerifiedGarbage.Proof.Framework.Arm.Syms
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.CallLay
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.RelCTAssoc
import VerifiedGarbage.Proof.Framework.Sig
meta import VerifiedGarbage.Impl.Ffdh.Arm.ParameterSearch
meta import VerifiedGarbage.Proof.Framework.Arm.Taint
meta import VerifiedGarbage.Proof.Framework.Contract
meta import VerifiedGarbage.TCB.Arm.Target

/-! Native output clearing and terminal updates disclose only public controller addresses and lengths. -/

@[expose] public section
namespace VG.Proof.Ffdh.Arm.ParameterSearch
open VG VG.Arm
open VG.Proof.Ffdh.Arm.KeySearch (Two Pins two_piece two_taint two_post)

def ZeroCT (p : SearchParams) (s : State) : Prop :=
  AnyCT p s ∧ s.gpr .r0 = p.c.out ∧ s.gpr .lr = BitVec.ofNat 32 p.c.length

private theorem zero_header (p : SearchParams) (s : State) (h : AnyCT p s) :
    WP isa (.block [VG.Impl.Ffdh.Arm.ParameterSearch.ldf .r0 5,
      VG.Impl.Ffdh.Arm.ParameterSearch.ldf .lr 1, .mov .r2 (.imm 0)]) s (ZeroCT p) := by
  obtain ⟨used, remaining, live⟩ := h
  have pointer := live.saved 5 (by simp [searchSlots])
  have length := live.saved 1 (by simp [searchSlots])
  simp only [searchValues] at pointer length
  refine WP.mono (zeroOutArgs_ok s live.buffers.controller (by decide : 5 < 16) pointer length) ?_
  rintro t ⟨⟨ptr, count, _, mem⟩, rest⟩
  exact ⟨⟨used, remaining, live.after_read (by decide) mem rest⟩, ptr, count⟩

theorem zero_ct : RelCT isa (Two AnyCT) VG.Impl.Ffdh.Arm.ParameterSearch.zeroOut (fun _ _ => True) := by
  unfold VG.Impl.Ffdh.Arm.ParameterSearch.zeroOut
  refine RelCT.seq (two_piece [.r4] any_pins (by taint_decide) zero_header) ?_
  exact two_taint [.r0, .lr] (fun _ _ _ hs ht r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact hs.2.1.trans ht.2.1.symm
    · exact hs.2.2.trans ht.2.2.symm) (by taint_decide)

private theorem terminal_ready (p : SearchParams) (s : State) (h : AnyCT p s) :
    WP isa (.block (VG.Impl.Ffdh.Arm.ParameterSearch.terminal 3)) s (AnyCT p) := by
  obtain ⟨used, remaining, live⟩ := h
  exact WP.mono (live.terminal (Or.inr rfl)) fun _ ⟨ready, _⟩ => ⟨used, 0, ready⟩

theorem exhausted_ct : RelCT isa (Two AnyCT) VG.Impl.Ffdh.Arm.ParameterSearch.exhausted (fun _ _ => True) := by
  unfold VG.Impl.Ffdh.Arm.ParameterSearch.exhausted
  exact RelCT.seq (two_piece [.r4] any_pins (by taint_decide) terminal_ready) zero_ct

theorem accepted_ct : RelCT isa (Two AnyCT) (.block VG.Impl.Ffdh.Arm.ParameterSearch.accept) (fun _ _ => True) :=
  two_taint [.r4] any_pins (by taint_decide)

theorem rejected_ct : RelCT isa (Two AnyCT) (.block VG.Impl.Ffdh.Arm.ParameterSearch.reject) (fun _ _ => True) :=
  two_taint [.r4] any_pins (by taint_decide)

end VG.Proof.Ffdh.Arm.ParameterSearch

end

/-! ### `Ffdh.Arm.ParameterSearch.CTClassify`, which only this module used -/

section

/-! Candidate classification and entropy exhaustion branch only on the public tape and policy. -/

@[expose] public section
namespace VG.Proof.Ffdh.Arm.ParameterSearch
open VG VG.Arm
open VG.Proof.Ffdh.Arm.KeySearch (Two two_piece two_ite)

def EntropyCT (q : SearchPoint) (s : State) : Prop := LiveCT q s ∧
  isa.eval .eq s = some (decide (q.inputs.c.bytes.length - q.used < Spec.Ffdh.parameterEntropy q.inputs.c.bits))

private theorem entropy_ready (q : SearchPoint) (s : State) (h : LiveCT q s) :
    WP isa (.block ([VG.Impl.Ffdh.Arm.ParameterSearch.ldf .r9 10,
      VG.Impl.Ffdh.Arm.ParameterSearch.ldf .r10 2] ++ VG.Impl.Ffdh.Arm.ParameterSearch.less)) s (EntropyCT q) := by
  refine WP.mono h.entropy_guard ?_
  rintro t ⟨⟨live, flag, _⟩, _⟩
  exact ⟨live, by change some t.z = _; rw [flag]⟩

theorem short_ct : RelCT isa (Two LiveCT) VG.Impl.Ffdh.Arm.ParameterSearch.short (fun _ _ => True) := by
  unfold VG.Impl.Ffdh.Arm.ParameterSearch.short
  refine RelCT.seq (two_piece [.r4] live_pins (by taint_decide) entropy_ready) ?_
  refine two_ite (fun _ _ _ hs ht => hs.2.trans ht.2.symm) ?_ ?_
  · exact request_ct.mono (fun _ _ ⟨q, hs, ht, sp⟩ => ⟨q, hs.1.1, ht.1.1, sp⟩) (fun _ _ h => h)
  · exact exhausted_ct.mono (fun _ _ ⟨q, hs, ht, sp⟩ =>
      ⟨q.inputs, ⟨q.used, q.remaining, hs.1.1⟩, ⟨q.used, q.remaining, ht.1.1⟩, sp⟩) (fun _ _ h => h)

def PostCT (q : SearchPoint) (s : State) : Prop := LiveCT q s ∧ CandidatePost q.inputs q.used s

def ComparisonCT (test : Nat) (q : SearchPoint) (s : State) : Prop := PostCT q s ∧
  isa.eval .eq s = some (decide (Proof.Ffdh.candidateStatus (candidateResult q.inputs q.used) = test))

private theorem compare_ready (test : Nat) (which : test = 1 ∨ test = 2)
    (q : SearchPoint) (s : State) (h : PostCT q s) :
    WP isa (.block [.cmp .r0 (.imm (BitVec.ofNat 32 test))]) s (ComparisonCT test q) := by
  have small : Proof.Ffdh.candidateStatus (candidateResult q.inputs q.used) < 3 := by
    cases candidateResult q.inputs q.used with
    | none => decide
    | some pair => obtain ⟨prime, rand⟩ := pair; cases prime <;> simp only [Proof.Ffdh.candidateStatus] <;> decide
  have value : s.gpr .r0 = BitVec.ofNat 32 (Proof.Ffdh.candidateStatus (candidateResult q.inputs q.used)) := by
    rw [← h.2.status, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  refine WP.mono (compareResult_ok s small which value) ?_
  rintro t ⟨⟨flag, mem⟩, rest⟩
  exact ⟨⟨h.1.after_read (by decide) mem rest, h.2.after_read mem rest (by decide)⟩,
    by change some t.z = _; rw [flag]⟩

private theorem compare_ct (test : Nat) (which : test = 1 ∨ test = 2) :
    RelCT isa (Two PostCT) (.block [.cmp .r0 (.imm (BitVec.ofNat 32 test))]) (Two (ComparisonCT test)) := by
  rcases which with rfl | rfl
  all_goals exact two_piece [] (by intro _ _ _ _ _ r hr; cases hr) (by taint_decide) (compare_ready _ (by decide))

theorem classify_ct : RelCT isa (Two PostCT) VG.Impl.Ffdh.Arm.ParameterSearch.classify (fun _ _ => True) := by
  unfold VG.Impl.Ffdh.Arm.ParameterSearch.classify
  refine RelCT.seq (compare_ct 1 (Or.inl rfl)) ?_
  refine two_ite (fun _ _ _ hs ht => hs.2.trans ht.2.symm) ?_ ?_
  · exact accepted_ct.mono (fun _ _ ⟨q, hs, ht, sp⟩ =>
      ⟨q.inputs, ⟨q.used, q.remaining, hs.1.1.1⟩, ⟨q.used, q.remaining, ht.1.1.1⟩, sp⟩) (fun _ _ h => h)
  · refine RelCT.seq ((compare_ct 2 (Or.inr rfl)).mono
      (fun _ _ ⟨q, hs, ht, sp⟩ => ⟨q, hs.1.1, ht.1.1, sp⟩) (fun _ _ h => h)) ?_
    refine two_ite (fun _ _ _ hs ht => hs.2.trans ht.2.symm) ?_ ?_
    · exact rejected_ct.mono (fun _ _ ⟨q, hs, ht, sp⟩ =>
        ⟨q.inputs, ⟨q.used, q.remaining, hs.1.1.1⟩, ⟨q.used, q.remaining, ht.1.1.1⟩, sp⟩) (fun _ _ h => h)
    · exact short_ct.mono (fun _ _ ⟨q, hs, ht, sp⟩ => ⟨q, hs.1.1.1, ht.1.1.1, sp⟩) (fun _ _ h => h)

end VG.Proof.Ffdh.Arm.ParameterSearch

end

end

/-! ### `Ffdh.Arm.ParameterSearch.CTCall`, which only this module used -/

section

/-! ### `Ffdh.Arm.ParameterSearch.CallPublic`, which only this module used -/

section

/-! Equal public search positions supply equal public candidate arguments and entropy suffixes. -/

@[expose] public section
namespace VG.Proof.Ffdh.Arm.ParameterSearch
open VG VG.Arm

private theorem call_public_plain {q : SearchPoint} {s t : State} (hs : CallCT q s) (ht : CallCT q t) (sp : s.sp = t.sp) :
    (Proof.Ffdh.sievedParameterCandidateContract abi 232).pub (callState q.inputs q.used s) (callState q.inputs q.used t) := by
  obtain ⟨originalS, liveS, roomS, argsS, memS, restS, _⟩ := hs
  obtain ⟨originalT, liveT, roomT, argsT, memT, restT, _⟩ := ht
  have spS : s.sp = originalS.sp - 24#32 := restS.sp
  have spT : t.sp = originalT.sp - 24#32 := restT.sp
  have memoryS : s.mem = callMem q.inputs q.used originalS.mem s.sp := by rw [spS]; exact memS
  have memoryT : t.mem = callMem q.inputs q.used originalT.mem t.sp := by rw [spT]; exact memT
  have factsS := liveS.buffers.callFacts q.used roomS
  have factsT := liveT.buffers.callFacts q.used roomT
  rw [← spS] at factsS
  rw [← spT] at factsT
  have a0S := call_stackArg (j := 0) factsS.argsFits memoryS (by decide)
  have a1S := call_stackArg (j := 1) factsS.argsFits memoryS (by decide)
  have a2S := call_stackArg (j := 2) factsS.argsFits memoryS (by decide)
  have a3S := call_stackArg (j := 3) factsS.argsFits memoryS (by decide)
  have a4S := call_stackArg (j := 4) factsS.argsFits memoryS (by decide)
  have a0T := call_stackArg (j := 0) factsT.argsFits memoryT (by decide)
  have a1T := call_stackArg (j := 1) factsT.argsFits memoryT (by decide)
  have a2T := call_stackArg (j := 2) factsT.argsFits memoryT (by decide)
  have a3T := call_stackArg (j := 3) factsT.argsFits memoryT (by decide)
  have a4T := call_stackArg (j := 4) factsT.argsFits memoryT (by decide)
  simp only [callValue] at a0S a1S a2S a3S a4S a0T a1T a2T a3T a4T
  have bytesS := liveS.call_bytes roomS memS
  have bytesT := liveT.call_bytes roomT memT
  have tapeNat : (BitVec.ofNat 32 (q.inputs.c.bytes.length - q.used)).toNat = q.inputs.c.bytes.length - q.used := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := q.inputs.c.tapeCount; omega_using [this])]
  simp only [State.addr] at bytesS bytesT
  sig_pub [Proof.Ffdh.sievedParameterCandidateContract, Proof.Ffdh.parameterCandidateSig,
    abi, argRegs, reduceClassify, Loc.val, State.addr]
  simp only [argsS.out, argsS.width, argsS.usedPtr, argsS.bits,
    argsT.out, argsT.width, argsT.usedPtr, argsT.bits,
    a0S, a1S, a2S, a3S, a4S, a0T, a1T, a2T, a3T, a4T, tapeNat]
  rw [bytesS, bytesT]
  simp only [sp, true_and]

end VG.Proof.Ffdh.Arm.ParameterSearch

end

end

/-! The selected shared Miller–Rabin candidate is called under its complete public timing contract. -/

@[expose] public section
namespace VG.Proof.Ffdh.Arm.ParameterSearch
open VG VG.Arm
open VG.Proof.Ffdh.Arm.KeySearch (Two two_post)

open VG.Proof.Ffdh.Arm.ParameterCandidate (candidateContract)
open VG.Impl.Ffdh.Arm.ParameterCandidate (trialConsts trialSym trialWords)

theorem call_public {q : SearchPoint} {s t : State} (hs : CallCT q s) (ht : CallCT q t) (sp : s.sp = t.sp) :
    candidateContract.pub (callStateTrial q.inputs q.used s) (callStateTrial q.inputs q.used t) := by
  refine pub_consts.mpr ⟨call_public_plain hs ht sp, ?_⟩
  obtain ⟨_, _, _, _, _, _, addrS⟩ := hs
  obtain ⟨_, _, _, _, _, _, addrT⟩ := ht
  simp only [List.forall_mem_singleton]
  exact symAddr_eq_iff.mpr (addrS.trans addrT.symm)

private theorem call_ready {q : SearchPoint} {s : State} (h : CallCT q s) :
    candidateContract.pre (callStateTrial q.inputs q.used s) ∧
      Covers (callRdTrial q.inputs q.used s.sp ++ callWr q.inputs) (s.rd ++ s.wr) ∧ Covers (callWr q.inputs) s.wr := by
  obtain ⟨original, live, room, args, mem, rest, addr⟩ := h
  have sp : s.sp = original.sp - 24#32 := rest.sp
  have writes : Covers (callWr q.inputs) s.wr := call_writes
    ⟨q.inputs.c.outputFits, by rw [rest.wr]; exact List.mem_cons_of_mem _ live.buffers.output.2⟩
    args.controller.space
    ⟨q.inputs.c.scratchFits, by rw [rest.wr]; exact List.mem_cons_of_mem _ live.buffers.scratch.2⟩
  have source : InRegions (s.rd ++ s.wr) (State.addr (q.inputs.c.tape + BitVec.ofNat 32 q.used))
      (q.inputs.c.bytes.length - q.used) := by
    rw [rest.rd, rest.wr]
    exact InRegions_append_cons.mpr (.inr (live.source_read room))
  have table : InRegions (s.rd ++ s.wr) (State.addr q.inputs.c.trialBase) 4096 := by
    rw [rest.rd, rest.wr]
    exact InRegions_append_cons.mpr (.inr live.buffers.trial.readable)
  exact ⟨call_pre_trial live.buffers sp args mem room addr, call_trial_reads writes source args.stack table, writes⟩

theorem candidate_call_ct (backend : VG.Proof.Ffdh.Arm.ParameterBackend) :
    RelCT isa (Two CallCT) (.call backend.candidateName backend.candidate) (fun _ _ => True) := by
  intro s t traceS traceT u v ⟨q, hs, ht, sp⟩ runS runT
  have ct : RelCT isa (fun a b => CallCT q a ∧ CallCT q b ∧ a.sp = s.sp ∧ b.sp = s.sp)
      (.call backend.candidateName backend.candidate) (fun _ _ => True) := by
    refine VG.Arm.RelCT.call backend.candidate_verified.1 backend.candidate_verified.2.1
      (callRdTrial q.inputs q.used s.sp) (callWr q.inputs) ?_
    intro a b ⟨ha, hb, spA, spB⟩
    obtain ⟨preA, readsA, writesA⟩ := call_ready ha
    obtain ⟨preB, readsB, writesB⟩ := call_ready hb
    have pubCall := call_public ha hb (spA.trans spB.symm)
    exact ⟨by simpa only [callStateTrial, spA] using preA,
      by simpa only [callStateTrial, spB] using preB,
      by simpa only [callStateTrial, spA, spB] using pubCall,
      by simpa only [spA] using readsA, writesA, by simpa only [spB] using readsB, writesB⟩
  exact ct _ _ _ _ _ _ ⟨hs, ht, rfl, sp.symm⟩ runS runT

theorem candidate_run_ct (backend : VG.Proof.Ffdh.Arm.ParameterBackend) :
    RelCT isa (Two ReadyCT)
      (VG.Impl.Ffdh.Arm.ParameterSearch.candidateRun (.call backend.candidateName backend.candidate)) (fun _ _ => True) := by
  unfold VG.Impl.Ffdh.Arm.ParameterSearch.candidateRun
  apply VG.Proof.Ffdh.Arm.KeySearch.alloc_ct
  refine (RelCT.seq (two_post arguments_ct arguments_ready) (candidate_call_ct backend)).mono ?_ (fun _ _ h => h)
  rintro _ _ ⟨s, t, ⟨q, hs, ht, sp⟩, rfl, rfl⟩
  refine ⟨q, ⟨s, hs, rfl⟩, ⟨t, ht, rfl⟩, ?_⟩
  change s.sp - 24#32 = t.sp - 24#32
  rw [sp]

end VG.Proof.Ffdh.Arm.ParameterSearch

end

end

/-! The native search step selects its public entropy-length path and calls the proved candidate. -/

@[expose] public section
namespace VG.Proof.Ffdh.Arm.ParameterSearch
open VG VG.Arm
open VG.Proof.Ffdh.Arm.KeySearch (Two two_piece two_post two_ite)

def LengthCT (q : SearchPoint) (s : State) : Prop := LiveTrial q s ∧
  isa.eval .eq s = some (decide (q.inputs.c.bytes.length - q.used < q.inputs.c.length))

private theorem length_ready (q : SearchPoint) (s : State) (h : LiveTrial q s) :
    WP isa (.block ([VG.Impl.Ffdh.Arm.ParameterSearch.ldf .r9 10,
      VG.Impl.Ffdh.Arm.ParameterSearch.ldf .r10 1] ++ VG.Impl.Ffdh.Arm.ParameterSearch.less)) s (LengthCT q) := by
  refine WP.mono_syms h.1.length_guard ?_
  rintro t ⟨⟨live, flag, _⟩, _⟩ syms
  exact ⟨⟨live, (congrFun syms _).trans h.2⟩, by change some t.z = _; rw [flag]⟩

private theorem zero_ready (q : SearchPoint) (s : State) (h : LiveCT q s) :
    WP isa VG.Impl.Ffdh.Arm.ParameterSearch.zeroOut s (LiveCT q) :=
  WP.mono h.zero_output fun _ ⟨live, _⟩ => live

private theorem run_ready (backend : VG.Proof.Ffdh.Arm.ParameterBackend)
    (q : SearchPoint) (s : State) (h : ReadyCT q s) :
    WP isa (VG.Impl.Ffdh.Arm.ParameterSearch.candidateRun (.call backend.candidateName backend.candidate)) s (PostCT q) :=
  WP.mono (candidateRun_ok backend h.1 h.2.1 h.2.2) fun _ ⟨data, _⟩ => data

theorem step_ct (backend : VG.Proof.Ffdh.Arm.ParameterBackend) : RelCT isa (Two LiveTrial)
    (VG.Impl.Ffdh.Arm.ParameterSearch.candidateStep (.call backend.candidateName backend.candidate)) (fun _ _ => True) := by
  unfold VG.Impl.Ffdh.Arm.ParameterSearch.candidateStep
  refine RelCT.seq (two_piece [.r4] (fun q s t hs ht => live_pins q s t hs.1 ht.1) (by taint_decide) length_ready) ?_
  refine two_ite (fun _ _ _ hs ht => hs.2.trans ht.2.symm) ?_ ?_
  · have zeroTrace : RelCT isa (Two LiveCT) VG.Impl.Ffdh.Arm.ParameterSearch.zeroOut (fun _ _ => True) :=
      zero_ct.mono (fun _ _ ⟨q, hs, ht, sp⟩ =>
        ⟨q.inputs, ⟨q.used, q.remaining, hs⟩, ⟨q.used, q.remaining, ht⟩, sp⟩) (fun _ _ h => h)
    exact (RelCT.seq (two_post zeroTrace zero_ready) request_ct).mono
      (fun _ _ ⟨q, hs, ht, sp⟩ => ⟨q, hs.1.1.1, ht.1.1.1, sp⟩) (fun _ _ h => h)
  · have ready (q : SearchPoint) (s : State) (h : LengthCT q s ∧ isa.eval .eq s = some false) : ReadyCT q s := by
      have enough := of_decide_eq_false (Option.some.inj (h.1.2.symm.trans h.2))
      exact ⟨h.1.1.1, by have := h.1.1.1.usedBound; omega_using [enough, this], h.1.1.2⟩
    exact (RelCT.seq (two_post (candidate_run_ct backend) (run_ready backend)) classify_ct).mono
      (fun _ _ ⟨q, hs, ht, sp⟩ => ⟨q, ready q _ hs, ready q _ ht, sp⟩) (fun _ _ h => h)

end VG.Proof.Ffdh.Arm.ParameterSearch

end

/-! The exact next public search point is fixed by the tape and complete retry counter. -/

@[expose] public section
namespace VG.Proof.Ffdh.Arm.ParameterSearch
open VG VG.Arm
open VG.Proof.Ffdh.Arm.KeySearch (Two two_ite)

def continues (q : SearchPoint) : Prop := q.remaining ≠ 0 ∧
  match candidateResult q.inputs q.used with | some (none, _) => True | _ => False

instance (q : SearchPoint) : Decidable (continues q) := by
  unfold continues
  cases candidateResult q.inputs q.used with
  | none => infer_instance
  | some pair => obtain ⟨prime, rand⟩ := pair; cases prime <;> infer_instance

def nextPoint (q : SearchPoint) : SearchPoint :=
  ⟨q.inputs, q.used + candidateUsed q.inputs q.used, q.remaining - 1⟩

def BranchCT (q : SearchPoint) (s : State) : Prop :=
  if continues q then LiveCT (nextPoint q) s ∧ VG.Proof.Ffdh.Arm.KeySearch.lowWord s.mem q.inputs.control 13 = 4#32
  else DoneCT q.inputs s

def BudgetCT (q : SearchPoint) (s : State) : Prop := LiveTrial q s ∧
  isa.eval .eq s = some (decide (q.remaining = 0))

theorem budget_ready (q : SearchPoint) (s : State) (h : LiveTrial q s) :
    WP isa (.block ([VG.Impl.Ffdh.Arm.ParameterSearch.ldf .r9 0, .ldr .r10 .r4 4] ++
      VG.Impl.Ffdh.Arm.ParameterSearch.budgetGuard)) s (BudgetCT q) := by
  refine WP.mono_syms h.1.budget_guard ?_
  rintro t ⟨⟨live, flag, _⟩, _⟩ syms
  exact ⟨⟨live, (congrFun syms _).trans h.2⟩, by change some t.z = _; rw [flag]⟩

theorem branch_pointer {q : SearchPoint} {s : State} (h : BranchCT q s) : s.gpr .r4 = q.inputs.control := by
  by_cases again : continues q
  · simp only [BranchCT, again, ite_true] at h
    exact h.1.buffers.controller.ptr
  · simp only [BranchCT, again, ite_false] at h
    obtain ⟨_, done⟩ := h
    exact done.buffers.controller.ptr

theorem branch_ready (backend : VG.Proof.Ffdh.Arm.ParameterBackend)
    (q : SearchPoint) (s : State) (h : BudgetCT q s) :
    WP isa (.ite .eq VG.Impl.Ffdh.Arm.ParameterSearch.exhausted
      (VG.Impl.Ffdh.Arm.ParameterSearch.candidateStep (.call backend.candidateName backend.candidate))) s (BranchCT q) := by
  refine WP.ite _ h.2 ?_ ?_
  · intro zero
    have zero' := of_decide_eq_true zero
    have stop : ¬ continues q := by simp [continues, zero']
    refine WP.mono h.1.1.exhausted ?_
    rintro t ⟨done, _⟩
    exact (by simpa only [BranchCT, stop, ite_false] using (show DoneCT q.inputs t from ⟨_, done⟩))
  · intro nonzero
    have nonzero' := of_decide_eq_false nonzero
    refine WP.mono (h.1.1.step backend (Nat.pos_of_ne_zero nonzero') h.1.2) ?_
    rintro t ⟨data, _⟩
    cases result : candidateResult q.inputs q.used with
    | none =>
      have stop : ¬ continues q := by simp [continues, result]
      simp only [Classified, result] at data
      simpa only [BranchCT, stop, ite_false] using (show DoneCT q.inputs t from ⟨_, data⟩)
    | some pair =>
      obtain ⟨prime, rand⟩ := pair
      cases prime with
      | none =>
        have again : continues q := by simp [continues, nonzero', result]
        simpa only [Classified, result, BranchCT, again, ite_true, LiveCT, nextPoint] using data
      | some prime =>
        have stop : ¬ continues q := by simp [continues, result]
        simp only [Classified, result] at data
        simpa only [BranchCT, stop, ite_false] using (show DoneCT q.inputs t from ⟨_, data⟩)

theorem branch_ct (backend : VG.Proof.Ffdh.Arm.ParameterBackend) :
    RelCT isa (Two BudgetCT) (.ite .eq VG.Impl.Ffdh.Arm.ParameterSearch.exhausted
      (VG.Impl.Ffdh.Arm.ParameterSearch.candidateStep (.call backend.candidateName backend.candidate))) (fun _ _ => True) := by
  refine two_ite (fun _ _ _ hs ht => hs.2.trans ht.2.symm) ?_ ?_
  · exact exhausted_ct.mono (fun _ _ ⟨q, hs, ht, sp⟩ =>
      ⟨q.inputs, ⟨q.used, q.remaining, hs.1.1.1⟩, ⟨q.used, q.remaining, ht.1.1.1⟩, sp⟩) (fun _ _ h => h)
  · exact (step_ct backend).mono (fun _ _ ⟨q, hs, ht, sp⟩ => ⟨q, hs.1.1, ht.1.1, sp⟩) (fun _ _ h => h)

end VG.Proof.Ffdh.Arm.ParameterSearch

end

/-! The unchanged public search contract admits a concrete ARMv7 call. -/

@[expose] public section
namespace VG.Proof.Ffdh.Arm.ParameterSearch
open VG VG.Arm
open VG.Proof.Ffdh.Arm.ParameterCandidate (trialWitnessMem trialWitnessConsts)

abbrev searchAbi := abi.withConsts Impl.Ffdh.Arm.ParameterCandidate.trialConsts

abbrev searchContract := Proof.Ffdh.sievedParameterSearchAskedContract searchAbi 280

private def searchSat : State where
  gpr r := match r with | .r0 => 0x1000 | .r1 => 64 | .r2 => 0x1100 | .r3 => 512 | _ => 0
  sp := 0x8000
  n := false
  z := false
  c := false
  v := false
  syms _ := 0x100000
  mem := trialWitnessMem fun a => if a = 0x8000 then 2 else if a = 0x8005 then 0x20 else if a = 0x800d then 0x30 else
    if a = 0x8010 then 0x20 else if a = 0x8011 then 4 else if a = 0x8015 then 0x60 else
    if a = 0x6008 then 0x40 else if a = 0x6010 then 0x40 else if a = 0x6012 then 0x20 else 0
  rd := [⟨0x2000, 0⟩, ⟨0x8000, 24⟩]
  wr := [⟨0x1000, 64⟩, ⟨0x1100, 8⟩, ⟨0x3000, 8448⟩, ⟨0x6000, 128⟩]

private theorem search_sat_plain : (Proof.Ffdh.sievedParameterSearchAskedContract abi 280).pre searchSat := by
  sig_pre [Proof.Ffdh.sievedParameterSearchAskedContract, Spec.Ffdh.parameterSearchSig,
    abi, argRegs, reduceClassify, Loc.val, State.addr]
  sig_and_intros
  all_goals first | rfl | decide | exact Region.disjoint_of_sep (by decide)

theorem search_sat : ∃ s, searchContract.pre s ∧ Rec.Room 1024 s := by
  refine ⟨_, pre_consts_append search_sat_plain (trialWitnessConsts searchSat 280 _ rfl rfl ?_ ?_), ?_⟩
  · intro r hr
    simp only [searchSat, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    all_goals exact Region.disjoint_of_sep (by decide)
  · intro r hr
    obtain rfl := List.mem_singleton.mp hr
    exact Region.disjoint_of_sep (by decide)
  · decide +kernel

end VG.Proof.Ffdh.Arm.ParameterSearch

end

/-! ### `Ffdh.Arm.ParameterSearch.FinishMemory`, which this module and modules that import it used -/

section

/-! The final u64 consumption store preserves the prime, controller and saved registers. -/

@[expose] public section
namespace VG.Proof.Ffdh.Arm.ParameterSearch
open VG VG.Arm VG.Proof.Mont

def savedSlots : List (Reg × Nat) := [(.r4, 0), (.r9, 4), (.r10, 8), (.r11, 12), (.r12, 16), (.lr, 20)]

structure ResultPost (p : SearchParams) (result : Spec.Ffdh.ParameterSearchResult) (s : State) : Prop where
  status : s.gpr .r0 = BitVec.ofNat 32 result.status
  output : searchOutput p result s.mem
  used : Spec.Rsa.wordsAt s.mem (State.addr p.c.usedPtr) 1 = [BitVec.ofNat 64 result.used]
  policy : Spec.Rsa.wordsAt s.mem (State.addr p.control) 4 = searchPolicy p result

structure FinishInput (p : SearchParams) (original : State) (result : Spec.Ffdh.ParameterSearchResult)
    (s : State) : Prop extends SearchDone p result s where
  saved : Spill.Saved s.mem (State.addr s.sp) original.gpr savedSlots
  sp : s.sp = original.sp - 24#32
  stackFits : 24 ≤ original.sp.toNat
  kept : ∀ r ∈ [.r5, .r6, .r7, .r8], s.gpr r = original.gpr r

theorem SearchDone.used_buffer {p : SearchParams} {result : Spec.Ffdh.ParameterSearchResult}
    {s : State} (h : SearchDone p result s) : VG.Proof.Ffdh.Arm.OutputBuffer p.c.usedPtr 8 s :=
  ⟨p.c.usedFits, ⟨_, h.buffers.used.2, Region.contains_self _ _⟩⟩

theorem SearchDone.output_after_used {p : SearchParams} {result : Spec.Ffdh.ParameterSearchResult}
    {s : State} {m : Mem} (h : SearchDone p result s)
    (frame : Frame [⟨State.addr p.c.usedPtr, 8⟩] s.mem m) : searchOutput p result m := by
  unfold searchOutput at *
  have fit : p.c.out.toNat + p.c.length ≤ 2 ^ 32 := p.c.outputFits
  exact (VG.Proof.Bignum.Arm.rsa_bytes_frame frame (by omega_using [fit])
    (by intro r hr; obtain rfl := List.mem_singleton.mp hr; exact p.c.outputUsed)).trans h.output

theorem SearchDone.policy_after_used {p : SearchParams} {result : Spec.Ffdh.ParameterSearchResult}
    {s : State} {m : Mem} (h : SearchDone p result s)
    (frame : Frame [⟨State.addr p.c.usedPtr, 8⟩] s.mem m) :
    Spec.Rsa.wordsAt m (State.addr p.control) 4 = searchPolicy p result := by
  have same : Spec.Rsa.wordsAt m (State.addr p.control) 4 =
      Spec.Rsa.wordsAt s.mem (State.addr p.control) 4 := by
    unfold Spec.Rsa.wordsAt
    apply List.map_congr_left
    intro j hj
    have bound : j < 4 := List.mem_range.mp hj
    exact frame.readW (r := ⟨State.addr p.control, 128⟩)
      (Offset.contains_base _ (by omega_using [bound]) (by omega_using [bound]))
      (by intro r hr; obtain rfl := List.mem_singleton.mp hr; exact p.controlUsed) (by decide)
  exact same.trans h.policy

end VG.Proof.Ffdh.Arm.ParameterSearch

end

end

/-! The native controller writes its result and restores the complete AAPCS
callee-saved register set before its final frame pop. -/

-- Formerly `VerifiedGarbage/Proof/Ffdh/Arm/ParameterSearch/FinishHead.lean`, which only this module imported.
section

/-! The controller returns its status and writes a full u64 entropy-consumption count. -/

section
namespace VG.Proof.Ffdh.Arm.ParameterSearch

open VG VG.Arm VG.Proof.Mont
open VG.Proof.X25519.Arm (Rest)
open VG.Proof.Ffdh.Arm.KeySearch (Controller lowWord usedMem)

theorem finishHead_ok (s : State) {base ptr : BitVec 32} {count status : Nat}
    (h : Controller base s) (output : OutputBuffer ptr 8 s)
    (pointer : lowWord s.mem base 6 = ptr) (used : lowWord s.mem base 4 = BitVec.ofNat 32 count)
    (result : lowWord s.mem base 13 = BitVec.ofNat 32 status) :
    WP isa (.block [VG.Impl.Ffdh.Arm.ParameterSearch.ldf .r1 6, VG.Impl.Ffdh.Arm.ParameterSearch.ldf .r2 4,
      VG.Impl.Ffdh.Arm.ParameterSearch.ldf .r0 13, .mov .r3 (.imm 0), .str .r2 .r1 0, .str .r3 .r1 4]) s fun t =>
      (t.gpr .r0 = BitVec.ofNat 32 status ∧ t.mem = usedMem s.mem ptr (BitVec.ofNat 32 count)) ∧
      Rest [.r0, .r1, .r2, .r3] s t := by
  refine withRest_all [.r0, .r1, .r2, .r3] ?_ (by rfl) (by rfl)
  have write0 : InRegions s.wr (State.addr ptr) 4 := by
    simpa only [BitVec.add_zero] using
      CallLay.inRegions_sub output.writable (off := 0) (by decide : 0 + 4 ≤ 8) (by decide)
  have write4 : InRegions s.wr (off (State.addr ptr) 4) 4 :=
    CallLay.inRegions_sub output.writable (by decide : 4 + 4 ≤ 8) (by decide)
  have addr4 : State.addr (ptr + 4#32) = off (State.addr ptr) 4 := VG.Arm.addr_add (by have := output.fits; omega)
  unfold VG.Impl.Ffdh.Arm.ParameterSearch.ldf lowWord usedMem at *
  ffrun [h.addr (by decide : 6 < 16), h.addr (by decide : 4 < 16), h.addr (by decide : 13 < 16),
    h.read (by decide : 6 < 16), h.read (by decide : 4 < 16), h.read (by decide : 13 < 16),
    pointer, used, result, BitVec.add_zero, addr4, write0, write4]
  rfl

end VG.Proof.Ffdh.Arm.ParameterSearch
end

end

@[expose] public section
namespace VG.Proof.Ffdh.Arm.ParameterSearch

open VG VG.Arm VG.Proof.Mont VG.Proof.Bignum.Arm
open VG.Proof.Ffdh.Arm.KeySearch (usedMem_frame usedMem_words)

def finishRestoreSlots : List (Reg × Nat) := [(.r9, 4), (.r10, 8), (.lr, 20)]

/-- The registers `finish` keeps are not the popped one, nor restored, nor written by its head. -/
private theorem finish_kept_regs : ∀ r ∈ [Reg.r5, .r6, .r7, .r8],
    r ≠ .r4 ∧ r ∉ finishRestoreSlots.map Prod.fst ∧ r ∉ [Reg.r0, .r1, .r2, .r3] := by decide

private theorem wordsAt_lost {m m' : Mem} {rs : List Region} (frame : Frame rs m m') {a : Addr} {n : Nat}
    (hd : ∀ w ∈ rs, (⟨a, 8 * n⟩ : Region).Disjoint w) (fit : 8 * n < 2 ^ 64) :
    Spec.Rsa.wordsAt m' a n = Spec.Rsa.wordsAt m a n := by
  unfold Spec.Rsa.wordsAt
  apply List.map_congr_left
  intro j hj
  have bound : j < n := List.mem_range.mp hj
  exact frame.readW (r := ⟨a, 8 * n⟩) (Offset.contains_base _ (by omega_using [bound]) (by omega_using [bound, fit]))
    hd (by decide)

theorem finish_ok {p : SearchParams} {original s : State} {result : Spec.Ffdh.ParameterSearchResult}
    (h : FinishInput p original result s) :
    WP isa (.block VG.Impl.Ffdh.Arm.ParameterSearch.finish) s fun t =>
      ∀ m u, Frame [⟨State.addr (original.sp - BitVec.ofNat 32 24), 24⟩] t.mem m →
        t.gpr .r11 = original.gpr .r11 → abiPreserved original { popped .r4 24 t with mem := m, unknowns := u } ∧
          ResultPost p result { popped .r4 24 t with mem := m, unknowns := u } := by
  change WP isa (.block ([VG.Impl.Ffdh.Arm.ParameterSearch.ldf .r1 6, VG.Impl.Ffdh.Arm.ParameterSearch.ldf .r2 4,
    VG.Impl.Ffdh.Arm.ParameterSearch.ldf .r0 13, .mov .r3 (.imm 0), .str .r2 .r1 0, .str .r3 .r1 4] ++
    finishRestoreSlots.map (fun e => Instr.ldrSp e.1 e.2))) s _
  rw [WP.block_append_iff]
  refine WP.mono (finishHead_ok s h.buffers.controller h.toSearchDone.used_buffer h.usedPtr h.used h.status) ?_
  rintro u ⟨⟨status, mem⟩, rest⟩
  have frame : Frame [⟨State.addr p.c.usedPtr, 8⟩] s.mem u.mem := by rw [mem]; exact usedMem_frame _ _ _
  have saved : Spill.Saved u.mem (State.addr u.sp) original.gpr savedSlots := by
    rw [rest.sp]
    apply h.saved.frame (lo := 0) (hi := 24) (by decide) frame
    intro r hr
    obtain rfl := List.mem_singleton.mp hr
    simpa only [BitVec.add_zero, Nat.sub_zero] using
      (h.buffers.stackSeparate ⟨State.addr p.c.usedPtr, 8⟩ (by simp)).1
  have read : InRegions (u.rd ++ u.wr) (State.addr u.sp) 24 := by
    rw [rest.rd, rest.wr, rest.sp]
    exact h.buffers.stack
  have fit : u.sp.toNat + 24 ≤ 2 ^ 32 := by
    rw [rest.sp, h.sp, FrameStack.sub_toNat' h.stackFits]
    have := original.sp.isLt
    omega_using []
  refine WP.mono (restoreSlots_ok finishRestoreSlots u original.gpr (by decide) fit read
    (by intro e he
        simp only [finishRestoreSlots, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl <;> dsimp only <;> decide)
    (by intro e he
        apply saved e
        simp only [finishRestoreSlots, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl <;> simp [savedSlots])) ?_
  rintro t ⟨restored, memT, restT⟩ m₀ u₀ hfl hfp
  have lost : Frame [⟨State.addr s.sp, 24⟩] u.mem m₀ := by rw [← memT, h.sp]; exact hfl
  have sep := h.buffers.stackSeparate
  have popped4 : (popped .r4 24 t).gpr .r4 = original.gpr .r4 := by
    change t.mem.readW (State.addr t.sp) 32 = _
    rw [memT, restT.sp]
    simpa only [BitVec.add_zero] using saved (.r4, 0) (by simp [savedSlots])
  have kept (r : Reg) (member : r ∈ [.r5, .r6, .r7, .r8]) :
      (popped .r4 24 t).gpr r = original.gpr r := by
    obtain ⟨n4, nR, n0⟩ := finish_kept_regs r member
    rw [popped_gpr n4]
    exact (restT.gpr r nR).trans ((rest.gpr r n0).trans (h.kept r member))
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩ <;> dsimp only
  · intro r hr
    simp only [preserved, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact popped4
    · exact kept .r5 (by simp)
    · exact kept .r6 (by simp)
    · exact kept .r7 (by simp)
    · exact kept .r8 (by simp)
    · rw [popped_gpr (by decide : Reg.r9 ≠ .r4)]; exact restored (.r9, 4) (by simp [finishRestoreSlots])
    · rw [popped_gpr (by decide : Reg.r10 ≠ .r4)]; exact restored (.r10, 8) (by simp [finishRestoreSlots])
    · rw [popped_gpr (by decide : Reg.r11 ≠ .r4)]; exact hfp
    · rw [popped_gpr (by decide : Reg.lr ≠ .r4)]; exact restored (.lr, 20) (by simp [finishRestoreSlots])
  · rw [popped_sp, restT.sp, rest.sp, h.sp, BitVec.sub_add_cancel]
  · rw [popped_gpr (by decide : Reg.r0 ≠ .r4)]
    exact (restT.gpr .r0 (by simp [finishRestoreSlots])).trans status
  · have before := h.toSearchDone.output_after_used frame
    unfold searchOutput at before ⊢
    have fit : p.c.out.toNat + p.c.length ≤ 2 ^ 32 := p.c.outputFits
    exact (VG.Proof.Bignum.Arm.rsa_bytes_frame lost (by omega_using [fit])
      (by intro r hr; obtain rfl := List.mem_singleton.mp hr; exact (sep _ (by simp)).1.symm)).trans before
  · rw [wordsAt_lost (n := 1) lost
      (by intro r hr; obtain rfl := List.mem_singleton.mp hr; exact (sep _ (by simp)).1.symm) (by decide), mem]
    exact usedMem_words _ _ _ (by have := h.usedBound; have := p.c.tapeCount; omega_arith)
  · rw [wordsAt_lost (n := 4) lost (by
      intro r hr; obtain rfl := List.mem_singleton.mp hr
      exact ((sep ⟨State.addr p.control, 128⟩ (by simp)).1.symm.sub_left fun _ hc => by
        simp only [Region.Contains] at hc ⊢; omega_using [hc])) (by decide)]
    exact h.toSearchDone.policy_after_used frame

end VG.Proof.Ffdh.Arm.ParameterSearch

end

/-! The native search continues only after a complete rejected candidate. -/

@[expose] public section
namespace VG.Proof.Ffdh.Arm.ParameterSearch
open VG VG.Arm VG.Proof.Ffdh.Arm VG.Proof.X25519.Arm
open VG.Proof.Ffdh.Arm.KeySearch (Controller lowWord)

theorem statusGuard_ok (s : State) {base : BitVec 32} {status : Nat}
    (h : Controller base s) (small : status < 5)
    (value : lowWord s.mem base 13 = BitVec.ofNat 32 status) :
    WP isa (.block [VG.Impl.Ffdh.Arm.ParameterSearch.ldf .r9 13, .cmp .r9 (.imm 4)]) s fun t =>
      (t.z = decide (status = 4) ∧ t.mem = s.mem) ∧ Rest [.r9] s t := by
  refine withRest_all [.r9] ?_ (by rfl) (by rfl)
  unfold VG.Impl.Ffdh.Arm.ParameterSearch.ldf lowWord at *
  ffrun [h.addr (by decide : 13 < 16), h.read (by decide : 13 < 16), value]
  have casesStatus : status = 0 ∨ status = 1 ∨ status = 2 ∨ status = 3 ∨ status = 4 := by omega_using [small]
  rcases casesStatus with rfl | rfl | rfl | rfl | rfl <;> rfl

theorem SearchDone.after_read {p : SearchParams} {result : Spec.Ffdh.ParameterSearchResult}
    {s t : State} {rs : List Reg} (h : SearchDone p result s) (kept : .r4 ∉ rs)
    (mem : t.mem = s.mem) (rest : Rest rs s t) : SearchDone p result t := by
  have frame : Frame (searchRegions p s.sp) s.mem t.mem := by rw [mem]; exact Frame.refl _ _
  exact ⟨h.buffers.after_frame kept frame rest, h.usedBound, by rw [mem]; exact h.usedPtr,
    by rw [mem]; exact h.used, by rw [mem]; exact h.status,
    by rw [mem]; exact h.policy, by rw [mem]; exact h.output⟩

theorem SearchDone.loop_guard {p : SearchParams} {result : Spec.Ffdh.ParameterSearchResult}
    {s : State} (h : SearchDone p result s) :
    WP isa (.block [VG.Impl.Ffdh.Arm.ParameterSearch.ldf .r9 13, .cmp .r9 (.imm 4)]) s fun t =>
      (isa.eval .eq t = some false ∧ SearchDone p result t) ∧ Rest [.r9] s t := by
  have small : result.status < 5 := by cases result <;> simp only [Spec.Ffdh.ParameterSearchResult.status] <;> decide
  refine WP.mono (statusGuard_ok s h.buffers.controller small h.status) ?_
  rintro t ⟨⟨flag, mem⟩, rest⟩
  refine ⟨⟨?_, h.after_read (by decide) mem rest⟩, rest⟩
  change some t.z = some false
  rw [flag]
  cases result <;> rfl

theorem SearchLive.loop_guard {p : SearchParams} {used remaining : Nat} {s : State}
    (h : SearchLive p used remaining s) (status : lowWord s.mem p.control 13 = 4#32) :
    WP isa (.block [VG.Impl.Ffdh.Arm.ParameterSearch.ldf .r9 13, .cmp .r9 (.imm 4)]) s fun t =>
      (isa.eval .eq t = some true ∧ SearchLive p used remaining t) ∧ Rest [.r9] s t := by
  refine WP.mono (statusGuard_ok s h.buffers.controller (by decide : 4 < 5) status) ?_
  rintro t ⟨⟨flag, mem⟩, rest⟩
  exact ⟨⟨by change some t.z = some true; rw [flag]; rfl, h.after_read (by decide) mem rest⟩, rest⟩

end VG.Proof.Ffdh.Arm.ParameterSearch

end

/-! ### `Ffdh.Arm.ParameterSearch.Incoming`, which this module and modules that import it used -/

section

/-! Incoming ARM stack words remain readable while the controller retains
its arguments in separate packed-u64 workspace. -/

@[expose] public section
namespace VG.Proof.Ffdh.Arm.ParameterSearch

open VG VG.Arm VG.Proof.Mont
open VG.Proof.X25519.Arm (Rest)
open VG.Proof.Ffdh.Arm.KeySearch (Controller)

def incomingValue (p : SearchParams) (i : Nat) : BitVec 32 :=
  match i with
  | 0 => BitVec.ofNat 32 p.c.generator
  | 1 => p.c.tape
  | 2 => BitVec.ofNat 32 p.c.bytes.length
  | 3 => p.c.base
  | 4 => BitVec.ofNat 32 p.c.capacity
  | _ => p.control

structure EntryArguments (p : SearchParams) (s : State) : Prop where
  incoming : ∀ i < 6, IncomingWord (incomingValue p i) (24 + 4 * i) s
  separate : ∀ i < 6, (⟨off (State.addr s.sp) (24 + 4 * i), 4⟩ : Region).Disjoint
    ⟨State.addr p.control, 128⟩

structure EntryContext (p : SearchParams) (s : State) : Prop extends EntryArguments p s where
  controller : Controller p.control s

theorem EntryArguments.after {p : SearchParams} {s t : State} {rs : List Reg}
    (h : EntryArguments p s) (rest : Rest rs s t)
    (frame : Frame [⟨State.addr p.control, 128⟩] s.mem t.mem) : EntryArguments p t := by
  refine ⟨?_, ?_⟩
  · intro i hi
    have old := h.incoming i hi
    refine ⟨by rw [rest.sp]; exact old.fits,
      by rw [rest.rd, rest.wr, rest.sp]; exact old.readable, ?_⟩
    rw [rest.sp]
    exact (frame.readW (r := ⟨off (State.addr s.sp) (24 + 4 * i), 4⟩) (Region.contains_self _ _)
      (by simpa using h.separate i hi) (by decide)).trans old.word
  · intro i hi
    rw [rest.sp]
    exact h.separate i hi

theorem EntryContext.after {p : SearchParams} {s t : State} {rs : List Reg}
    (h : EntryContext p s) (rest : Rest rs s t)
    (kept : .r4 ∉ rs) (frame : Frame [⟨State.addr p.control, 128⟩] s.mem t.mem) : EntryContext p t :=
  ⟨h.toEntryArguments.after rest frame,
    ⟨h.controller.space.congr rest.wr, (rest.gpr .r4 kept).trans h.controller.ptr⟩⟩

theorem entryCopy_ok (s : State) {p : SearchParams} {i j : Nat}
    (h : EntryContext p s) (incoming : i < 6) (slot : j < 16) :
    WP isa (.block [.ldrSp .r3 (24 + 4 * i), VG.Impl.Ffdh.Arm.ParameterSearch.stf .r3 j]) s fun t =>
      t.mem = s.mem.writeW (off (State.addr p.control) (8 * j)) (incomingValue p i) ∧ Rest [.r3] s t := by
  refine withRest_all [.r3] ?_ (by rfl) (by rfl)
  have arg := h.incoming i incoming
  have address : State.addr (s.sp + BitVec.ofNat 32 (24 + 4 * i)) =
      off (State.addr s.sp) (24 + 4 * i) := VG.Arm.addr_add (by have := arg.fits; omega_using [this])
  unfold VG.Impl.Ffdh.Arm.ParameterSearch.stf
  ffrun [(by omega_using [incoming] : 24 + 4 * i < 4096), (by omega_using [slot] : 8 * j < 4096),
    address, arg.readable, arg.word, h.controller.addr slot, h.controller.write slot]

theorem wp_entryCopy {p : SearchParams} {s : State} {i j : Nat} {is : List Instr} {Q : State → Prop}
    (h : EntryContext p s) (incoming : i < 6) (slot : j < 16)
    (next : ∀ t, EntryContext p t →
      t.mem = s.mem.writeW (off (State.addr p.control) (8 * j)) (incomingValue p i) →
      Rest [.r3] s t → WP isa (.block is) t Q) :
    WP isa (.block (.ldrSp .r3 (24 + 4 * i) :: VG.Impl.Ffdh.Arm.ParameterSearch.stf .r3 j :: is)) s Q := by
  change WP isa (.block ([.ldrSp .r3 (24 + 4 * i), VG.Impl.Ffdh.Arm.ParameterSearch.stf .r3 j] ++ is)) s Q
  rw [WP.block_append_iff]
  refine WP.mono (entryCopy_ok s h incoming slot) ?_
  rintro t ⟨mem, rest⟩
  have frame : Frame [⟨State.addr p.control, 128⟩] s.mem t.mem := by
    rw [mem]
    exact (Frame.refl _ _).writeW (r := ⟨State.addr p.control, 128⟩) (by simp) (incomingValue p i)
      (Offset.contains_base _ (by omega_using [slot]) (by omega_using [slot]))
  exact next t (h.after rest (by simp) frame) mem rest

end VG.Proof.Ffdh.Arm.ParameterSearch

end

end

/-! ### `Ffdh.Arm.ParameterSearch.Entry`, which only this module used -/

section

/-! Exact argument snapshot made before entering the key-search loop. -/

-- Formerly `VerifiedGarbage/Proof/Ffdh/Arm/ParameterSearch/EntryBlocks.lean`, which only this module imported.
section

/-! Save the register arguments before reading and retaining the incoming stack arguments. -/

section
namespace VG.Proof.Ffdh.Arm.ParameterSearch
open VG VG.Arm VG.Proof.Mont VG.Proof.Bignum.Arm VG.Proof.Ffdh.Arm
open VG.Proof.Ffdh.Arm.KeySearch (writeLow)
open VG.Proof.X25519.Arm (Rest)

theorem entryHead_ok (s : State) {p : SearchParams} (h : EntryArguments p s)
    (space : Workspace s p.control 128) (out : s.gpr .r0 = p.c.out) (used : s.gpr .r2 = p.c.usedPtr)
    (bits : s.gpr .r3 = BitVec.ofNat 32 p.c.bits) :
    WP isa (.block [.ldrSp .r4 44, VG.Impl.Ffdh.Arm.ParameterSearch.stf .r0 5,
      VG.Impl.Ffdh.Arm.ParameterSearch.stf .r2 6, VG.Impl.Ffdh.Arm.ParameterSearch.stf .r3 7]) s fun t =>
      (t.gpr .r4 = p.control ∧ t.mem = writeLow s.mem p.control
        [(5, p.c.out), (6, p.c.usedPtr), (7, BitVec.ofNat 32 p.c.bits)]) ∧ Rest [.r4] s t := by
  refine withRest_all [.r4] ?_ (by rfl) (by rfl)
  have arg := h.incoming 5 (by decide)
  have addr44 : State.addr (s.sp + 44#32) = off (State.addr s.sp) 44 :=
    VG.Arm.addr_add (by have := arg.fits; omega)
  have addr40 : State.addr (p.control + 40#32) = off (State.addr p.control) 40 :=
    VG.Arm.addr_add (by have := space.nowrap; omega)
  have addr48 : State.addr (p.control + 48#32) = off (State.addr p.control) 48 :=
    VG.Arm.addr_add (by have := space.nowrap; omega)
  have addr56 : State.addr (p.control + 56#32) = off (State.addr p.control) 56 :=
    VG.Arm.addr_add (by have := space.nowrap; omega)
  unfold VG.Impl.Ffdh.Arm.ParameterSearch.stf writeLow
  simp only [List.foldl_cons, List.foldl_nil]
  ffrun [addr44, arg.readable, arg.word, incomingValue, addr40, addr48, addr56,
    space.write (off := 40) (by decide), space.write (off := 48) (by decide),
    space.write (off := 56) (by decide), out, used, bits]

theorem entryZero_ok (s : State) {p : SearchParams} (h : EntryContext p s) :
    WP isa (.block [.mov .r3 (.imm 0), VG.Impl.Ffdh.Arm.ParameterSearch.stf .r3 4]) s fun t =>
      t.mem = s.mem.writeW (off (State.addr p.control) 32) (0#32) ∧ Rest [.r3] s t := by
  refine withRest_all [.r3] ?_ (by rfl) (by rfl)
  unfold VG.Impl.Ffdh.Arm.ParameterSearch.stf
  ffrun [h.controller.addr (by decide : 4 < 16), h.controller.write (by decide : 4 < 16)]
  rfl

end VG.Proof.Ffdh.Arm.ParameterSearch
end

end

@[expose] public section
namespace VG.Proof.Ffdh.Arm.ParameterSearch

open VG VG.Arm VG.Proof.Mont VG.Proof.Bignum.Arm
open VG.Proof.X25519.Arm (Rest)
open VG.Proof.Ffdh.Arm.KeySearch (lowWord writeLow writeLow_frame lowWord_writeLow lowValue)

def entryValues (p : SearchParams) : List (Nat × BitVec 32) :=
  [(5, p.c.out), (6, p.c.usedPtr), (7, BitVec.ofNat 32 p.c.bits),
    (8, BitVec.ofNat 32 p.c.generator), (9, p.c.tape), (10, BitVec.ofNat 32 p.c.bytes.length),
    (11, p.c.base), (12, BitVec.ofNat 32 p.c.capacity), (4, 0)]

theorem entryValues_bound (p : SearchParams) : ∀ e ∈ entryValues p, e.1 < 16 := by
  simp only [entryValues, List.mem_cons, List.not_mem_nil, or_false]
  rintro _ (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> dsimp only <;> decide

theorem entry_ok (s : State) {p : SearchParams} (h : EntryArguments p s)
    (space : Workspace s p.control 128) (out : s.gpr .r0 = p.c.out) (used : s.gpr .r2 = p.c.usedPtr)
    (bits : s.gpr .r3 = BitVec.ofNat 32 p.c.bits) :
    WP isa (.block VG.Impl.Ffdh.Arm.ParameterSearch.entry) s fun t =>
      (EntryContext p t ∧ t.mem = writeLow s.mem p.control (entryValues p)) ∧ Rest [.r3, .r4] s t := by
  refine withRest_all [.r3, .r4] ?_ (by rfl) (by rfl)
  change WP isa (.block ([.ldrSp .r4 44, VG.Impl.Ffdh.Arm.ParameterSearch.stf .r0 5,
    VG.Impl.Ffdh.Arm.ParameterSearch.stf .r2 6, VG.Impl.Ffdh.Arm.ParameterSearch.stf .r3 7] ++ _)) s _
  rw [WP.block_append_iff]
  refine WP.mono (entryHead_ok s h space out used bits) ?_
  rintro u ⟨⟨pointer, mem⟩, rest⟩
  have frame : Frame [⟨State.addr p.control, 128⟩] s.mem u.mem := by
    rw [mem]; exact writeLow_frame _ _ _ (by simp)
  have context : EntryContext p u :=
    ⟨h.after rest frame, ⟨space.congr rest.wr, pointer⟩⟩
  refine wp_entryCopy (i := 0) (j := 8) context (by decide) (by decide) fun s1 c1 m1 _ => ?_
  refine wp_entryCopy (i := 1) (j := 9) c1 (by decide) (by decide) fun s2 c2 m2 _ => ?_
  refine wp_entryCopy (i := 2) (j := 10) c2 (by decide) (by decide) fun s3 c3 m3 _ => ?_
  refine wp_entryCopy (i := 3) (j := 11) c3 (by decide) (by decide) fun s4 c4 m4 _ => ?_
  refine wp_entryCopy (i := 4) (j := 12) c4 (by decide) (by decide) fun s5 c5 m5 _ => ?_
  refine WP.mono (entryZero_ok s5 c5) ?_
  rintro t ⟨m6, r6⟩
  have frame6 : Frame [⟨State.addr p.control, 128⟩] s5.mem t.mem := by
    rw [m6]
    exact (Frame.refl _ _).writeW (r := ⟨State.addr p.control, 128⟩) (by simp) (0#32)
      (Offset.contains_base _ (by decide : 32 + 4 ≤ 128) (by decide))
  refine ⟨c5.after r6 (by simp) frame6, ?_⟩
  rw [m6, m5, m4, m3, m2, m1, mem]
  rfl

theorem entry_fields (p : SearchParams) (m : Mem)
    (width : lowWord m p.control 1 = BitVec.ofNat 32 p.c.length)
    (entropy : lowWord m p.control 2 = BitVec.ofNat 32 (Spec.Ffdh.parameterEntropy p.c.bits)) :
    ∀ j ∈ searchSlots, lowWord (writeLow m p.control (entryValues p)) p.control j = searchValues p 0 j := by
  intro j member
  have bound : j < 16 := by
    simp only [searchSlots, List.mem_cons, List.not_mem_nil, or_false] at member
    omega_using [member]
  rw [lowWord_writeLow _ _ _ (entryValues_bound p) j bound]
  simp only [searchSlots, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp [entryValues, lowValue, searchValues, width, entropy]

end VG.Proof.Ffdh.Arm.ParameterSearch

end

end

/-! Argument capture establishes the native search invariant from the persistent public policy. -/

@[expose] public section
namespace VG.Proof.Ffdh.Arm.ParameterSearch
open VG VG.Arm VG.Proof.Mont VG.Proof.X25519.Arm
open VG.Proof.Ffdh.Arm.KeySearch (lowWord)

structure SearchStart (p : SearchParams) (s : State) : Prop where
  storage : SearchBuffers p (s.setReg .r4 p.control)
  incoming : EntryArguments p s
  out : s.gpr .r0 = p.c.out
  used : s.gpr .r2 = p.c.usedPtr
  bits : s.gpr .r3 = BitVec.ofNat 32 p.c.bits
  counter : s.mem.readW (State.addr p.control) 64 = BitVec.ofNat 64 p.attempts
  width : s.mem.readW (off (State.addr p.control) 8) 64 = BitVec.ofNat 64 p.c.length
  entropy : s.mem.readW (off (State.addr p.control) 16) 64 = BitVec.ofNat 64 (Spec.Ffdh.parameterEntropy p.c.bits)

theorem SearchStart.entry {p : SearchParams} {s : State} (h : SearchStart p s) :
    WP isa (.block VG.Impl.Ffdh.Arm.ParameterSearch.entry) s fun t =>
      SearchLive p 0 p.attempts t ∧ Rest [.r3, .r4] s t := by
  refine WP.mono (entry_ok s h.incoming (h.storage.controller.space.congr rfl) h.out h.used h.bits) ?_
  rintro t ⟨⟨context, mem⟩, rest⟩
  have frame : Frame [⟨State.addr p.control, 128⟩] s.mem t.mem := by
    rw [mem]; exact VG.Proof.Ffdh.Arm.KeySearch.writeLow_frame _ _ _ (entryValues_bound p)
  have fakeRest : Rest [.r3] (s.setReg .r4 p.control) t := by
    refine ⟨?_, rest.rd, rest.wr, rest.sp⟩
    intro r hr
    by_cases four : r = .r4
    · subst r
      simpa only [State.setReg, ite_true] using context.controller.ptr
    · rw [rest.gpr r (by simp_all), State.setReg]
      simp only [four, ite_false]
  have buffers : SearchBuffers p t := h.storage.after_frame (by decide)
    (frame.mono (by simp [searchRegions])) fakeRest
  have widthLow := packedLow s.mem p.control 1 p.c.length
    (by have := p.width_bounds; omega_using [this]) h.width
  have entropyLow := packedLow s.mem p.control 2 (Spec.Ffdh.parameterEntropy p.c.bits)
    (by have := p.entropy_bound; omega_using [this]) h.entropy
  refine ⟨⟨buffers, Nat.zero_le _, Nat.le_refl _, ?_, ?_, ?_, ?_⟩, rest⟩
  · have word := fields_word s.mem p.control (entryValues p) (entryValues_bound p)
      (j := 0) (by decide) (by simp [entryValues])
    have address : off (State.addr p.control) 0 = State.addr p.control := by simp [off]
    rw [show 8 * 0 = 0 from rfl, address] at word
    rw [mem, word]
    exact h.counter
  · rw [mem, fields_word _ _ _ (entryValues_bound p) (j := 1) (by decide) (by simp [entryValues])]
    exact h.width
  · rw [mem, fields_word _ _ _ (entryValues_bound p) (j := 2) (by decide) (by simp [entryValues])]
    exact h.entropy
  · rw [mem]
    exact entry_fields p s.mem widthLow entropyLow

end VG.Proof.Ffdh.Arm.ParameterSearch

end

/-! ### `Ffdh.Arm.ParameterSearch.CTEntry`, which only this module used -/

section

/-! Native entry reads fixed public stack positions and writes fixed controller fields. -/

@[expose] public section
namespace VG.Proof.Ffdh.Arm.ParameterSearch
open VG VG.Arm VG.Proof.Ffdh.Arm VG.Proof.Bignum.Arm
open VG.Proof.Ffdh.Arm.KeySearch (Two two_post ControlAddress controlStore_ct entryCopy_ct)

def EntryPointer (p : SearchParams) (s : State) : Prop := s.gpr .r4 = p.control

private theorem entry_pointer (p : SearchParams) (s : State) (h : SearchStart p s) :
    WP isa (.block [.ldrSp .r4 44]) s (EntryPointer p) := by
  refine wp_load_incoming .r4 (h.incoming.incoming 5 (by decide)) (by decide)
    (fun t value _ _ => WP.block_nil ?_)
  simpa only [EntryPointer, incomingValue] using value

private def entryCopies : List (Nat × Nat) := [(24, 8), (28, 9), (32, 10), (36, 11), (40, 12)]

private theorem copies_ct (copies : List (Nat × Nat)) : RelCT isa ControlAddress
    (.block (copies.flatMap (fun e => [.ldrSp .r3 e.1, VG.Impl.Ffdh.Arm.ParameterSearch.stf .r3 e.2]))) ControlAddress := by
  induction copies with
  | nil => exact RelCT.block_nil (fun _ _ h => h)
  | cons e rest ih => exact RelCT.block_append ((entryCopy_ct e.1 e.2).seq ih)

private theorem entry_tail_ct : RelCT isa ControlAddress
    (.block (VG.Impl.Ffdh.Arm.ParameterSearch.entry.drop 1)) (fun _ _ => True) := by
  have stores : RelCT isa ControlAddress (.block [VG.Impl.Ffdh.Arm.ParameterSearch.stf .r0 5,
      VG.Impl.Ffdh.Arm.ParameterSearch.stf .r2 6, VG.Impl.Ffdh.Arm.ParameterSearch.stf .r3 7]) ControlAddress :=
    RelCT.block_append ((controlStore_ct .r0 40).seq
      (RelCT.block_append ((controlStore_ct .r2 48).seq (controlStore_ct .r3 56))))
  have zero : RelCT isa ControlAddress (.block [.mov .r3 (.imm 0), VG.Impl.Ffdh.Arm.ParameterSearch.stf .r3 4])
      (fun _ _ => True) := by
    apply RelCT.taint (A := taint) (Taint.ofRegs [.r4]) _ (by taint_decide)
    intro s t h
    exact Taint.agree_ofRegs (fun r hr => by obtain rfl := List.mem_singleton.mp hr; exact h.1)
  change RelCT isa _ (.block (([VG.Impl.Ffdh.Arm.ParameterSearch.stf .r0 5,
    VG.Impl.Ffdh.Arm.ParameterSearch.stf .r2 6, VG.Impl.Ffdh.Arm.ParameterSearch.stf .r3 7] ++
    entryCopies.flatMap (fun e => [.ldrSp .r3 e.1, VG.Impl.Ffdh.Arm.ParameterSearch.stf .r3 e.2])) ++
    [.mov .r3 (.imm 0), VG.Impl.Ffdh.Arm.ParameterSearch.stf .r3 4])) _
  exact RelCT.block_append ((RelCT.block_append (stores.seq (copies_ct entryCopies))).seq zero)

theorem entry_ct : RelCT isa (Two SearchStart) (.block VG.Impl.Ffdh.Arm.ParameterSearch.entry) (fun _ _ => True) := by
  have load : RelCT isa (Two SearchStart) (.block [.ldrSp .r4 44]) (fun _ _ => True) :=
    (loadStack_ct .r4 44).mono (fun _ _ ⟨_, _, _, sp⟩ => sp) (fun _ _ _ => trivial)
  change RelCT isa _ (.block ([.ldrSp .r4 44] ++ VG.Impl.Ffdh.Arm.ParameterSearch.entry.drop 1)) _
  refine RelCT.block_append (RelCT.seq (two_post load entry_pointer) ?_)
  exact entry_tail_ct.mono (fun _ _ ⟨_, hs, ht, sp⟩ => ⟨hs.trans ht.symm, sp⟩) (fun _ _ _ => trivial)

def initialPoint (p : SearchParams) : SearchPoint := ⟨p, 0, p.attempts⟩

abbrev SearchAt (p : SearchParams) (s : State) : Prop :=
  SearchStart p s ∧ VG.Proof.Ffdh.Arm.ParameterCandidate.TrialAddr p.c s

theorem entry_ready (p : SearchParams) (s : State) (h : SearchAt p s) :
    WP isa (.block VG.Impl.Ffdh.Arm.ParameterSearch.entry) s (LiveTrial (initialPoint p)) :=
  WP.mono_syms h.1.entry fun _ ⟨live, _⟩ syms => ⟨live, (congrFun syms _).trans h.2⟩

end VG.Proof.Ffdh.Arm.ParameterSearch

end

end

/-! ### `Ffdh.Arm.ParameterSearch.CTFinish`, which only this module used -/

section

/-! The return path writes a fixed public consumption pointer and reads fixed saved-register offsets. -/

@[expose] public section
namespace VG.Proof.Ffdh.Arm.ParameterSearch
open VG VG.Arm VG.Proof.Ffdh.Arm VG.Proof.Bignum.Arm
open VG.Proof.Ffdh.Arm.KeySearch (Two two_taint two_post lowWord)

def FinishPointer (p : SearchParams) (s : State) : Prop := s.gpr .r4 = p.control ∧ s.gpr .r1 = p.c.usedPtr

private theorem finish_pointer (p : SearchParams) (s : State) (h : DoneCT p s) :
    WP isa (.block [VG.Impl.Ffdh.Arm.ParameterSearch.ldf .r1 6]) s (FinishPointer p) := by
  obtain ⟨_, done⟩ := h
  have pointer := done.usedPtr
  have context := done.buffers.controller
  unfold VG.Impl.Ffdh.Arm.ParameterSearch.ldf lowWord FinishPointer at *
  ffrun [context.addr (by decide : 6 < 16), context.read (by decide : 6 < 16), pointer]
  exact context.ptr

theorem finish_ct : RelCT isa (Two DoneCT) (.block VG.Impl.Ffdh.Arm.ParameterSearch.finish) (fun _ _ => True) := by
  change RelCT isa _ (.block ([VG.Impl.Ffdh.Arm.ParameterSearch.ldf .r1 6] ++
    ([VG.Impl.Ffdh.Arm.ParameterSearch.ldf .r2 4, VG.Impl.Ffdh.Arm.ParameterSearch.ldf .r0 13,
      .mov .r3 (.imm 0), .str .r2 .r1 0, .str .r3 .r1 4] ++
      finishRestoreSlots.map (fun e => Instr.ldrSp e.1 e.2)))) _
  refine RelCT.block_append (RelCT.seq (two_post (two_taint [.r4] done_pins (by taint_decide)) finish_pointer) ?_)
  refine RelCT.block_append (RelCT.seq (relCT_keep_sp
    (two_taint [.r4, .r1] (fun _ _ _ hs ht r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact hs.1.trans ht.1.symm
      · exact hs.2.trans ht.2.symm) (by taint_decide)) (fun _ _ ⟨_, _, _, sp⟩ => sp)) ?_)
  exact (stackLoads_ct finishRestoreSlots).mono (fun _ _ h => h) (fun _ _ _ => trivial)

end VG.Proof.Ffdh.Arm.ParameterSearch

end

end

/-! ### `Ffdh.Arm.ParameterSearch.CTLoop`, which only this module used -/

section

/-! The complete native loop's timing depends only on its public entropy tape and u64 budget. -/

@[expose] public section
namespace VG.Proof.Ffdh.Arm.ParameterSearch
open VG VG.Arm
open VG.Proof.Ffdh.Arm.KeySearch (Two two_piece two_post two_taint)

theorem iteration_ct (backend : VG.Proof.Ffdh.Arm.ParameterBackend) :
    RelCT isa (Two LiveTrial) (VG.Impl.Ffdh.Arm.ParameterSearch.iteration (.call backend.candidateName backend.candidate))
      (fun _ _ => True) := by
  unfold VG.Impl.Ffdh.Arm.ParameterSearch.iteration
  refine RelCT.seq (two_piece [.r4] (fun q s t hs ht => live_pins q s t hs.1 ht.1) (by taint_decide) budget_ready) ?_
  refine RelCT.seq (two_post (branch_ct backend) (branch_ready backend)) ?_
  exact two_taint [.r4] (fun _ _ _ hs ht r hr => by
    obtain rfl := List.mem_singleton.mp hr
    exact (branch_pointer hs).trans (branch_pointer ht).symm) (by taint_decide)

def CTStep (q : SearchPoint) (s : State) : Prop :=
  if continues q then isa.eval .eq s = some true ∧ LiveTrial (nextPoint q) s
  else isa.eval .eq s = some false

theorem ct_step (backend : VG.Proof.Ffdh.Arm.ParameterBackend) (q : SearchPoint) (s : State) (h : LiveTrial q s) :
    WP isa (VG.Impl.Ffdh.Arm.ParameterSearch.iteration (.call backend.candidateName backend.candidate)) s (CTStep q) := by
  unfold VG.Impl.Ffdh.Arm.ParameterSearch.iteration
  refine WP.seq (WP.mono (budget_ready q s h) fun u ready => ?_)
  refine WP.seq (WP.mono_syms (branch_ready backend q u ready) fun t result symsT => ?_)
  by_cases again : continues q
  · simp only [BranchCT, again, ite_true] at result
    refine WP.mono_syms (result.1.loop_guard result.2) ?_
    rintro t ⟨⟨flag, state⟩, _⟩ syms
    rw [CTStep, ite_eq_left again]
    exact ⟨flag, state, (congrFun (syms.trans symsT) _).trans ready.1.2⟩
  · simp only [BranchCT, again, ite_false] at result
    obtain ⟨_, finished⟩ := result
    refine WP.mono finished.loop_guard ?_
    rintro t ⟨⟨flag, _⟩, _⟩
    simpa only [CTStep, again, ite_false] using flag

private def LoopPair (n : Nat) (s t : State) : Prop :=
  ∃ q : SearchPoint, n = q.remaining + 1 ∧ LiveTrial q s ∧ LiveTrial q t ∧ s.sp = t.sp

private theorem iteration_pair (backend : VG.Proof.Ffdh.Arm.ParameterBackend) (n : Nat) :
    RelCT isa (LoopPair n) (VG.Impl.Ffdh.Arm.ParameterSearch.iteration (.call backend.candidateName backend.candidate)) fun s t =>
      isa.eval .eq s = isa.eval .eq t ∧ (isa.eval .eq s = some false → True) ∧
        (isa.eval .eq s = some true → ∃ m < n, LoopPair m s t) := by
  have wp (q : SearchPoint) (s : State) (h : n = q.remaining + 1 ∧ LiveTrial q s) :
      WP isa (VG.Impl.Ffdh.Arm.ParameterSearch.iteration (.call backend.candidateName backend.candidate)) s fun t =>
        n = q.remaining + 1 ∧ CTStep q t :=
    WP.mono (ct_step backend q s h.2) (fun _ result => ⟨h.1, result⟩)
  have ct := two_post ((iteration_ct backend).mono
    (fun _ _ ⟨q, hs, ht, sp⟩ => ⟨q, hs.2, ht.2, sp⟩) (fun _ _ h => h)) wp
  refine ct.mono (fun _ _ ⟨q, measure, hs, ht, sp⟩ => ⟨q, ⟨measure, hs⟩, ⟨measure, ht⟩, sp⟩) ?_
  rintro s t ⟨q, ⟨measure, hs⟩, ⟨_, ht⟩, sp⟩
  by_cases again : continues q
  · simp only [CTStep, again, ite_true] at hs ht
    refine ⟨hs.1.trans ht.1.symm, fun _ => trivial, fun _ => ?_⟩
    refine ⟨(nextPoint q).remaining + 1, ?_, nextPoint q, rfl, hs.2, ht.2, sp⟩
    have positive := again.1
    change q.remaining - 1 + 1 < n
    omega_using [measure, positive]
  · simp only [CTStep, again, ite_false] at hs ht
    exact ⟨hs.trans ht.symm, fun _ => trivial, fun next => absurd (next.symm.trans hs) (by decide)⟩

theorem loop_ct (backend : VG.Proof.Ffdh.Arm.ParameterBackend) : RelCT isa (Two LiveTrial)
    (.loop (VG.Impl.Ffdh.Arm.ParameterSearch.iteration (.call backend.candidateName backend.candidate)) .eq) (fun _ _ => True) := by
  intro s t traceS traceT u v ⟨q, hs, ht, sp⟩ runS runT
  exact RelCT.loop (M := isa)
    (body := VG.Impl.Ffdh.Arm.ParameterSearch.iteration (.call backend.candidateName backend.candidate)) (c := .eq)
    (Q := fun _ _ => True) LoopPair (iteration_pair backend) (q.remaining + 1)
    _ _ _ _ _ _ ⟨q, rfl, hs, ht, sp⟩ runS runT

end VG.Proof.Ffdh.Arm.ParameterSearch

end

end

/-! ### `Ffdh.Arm.ParameterSearch.Public`, which only this module used -/

section

/-! Read all search parameters and persistent policy from the existing public ARMv7 signature. -/

@[expose] public section
namespace VG.Proof.Ffdh.Arm.ParameterSearch
open VG VG.Arm VG.Proof.Mont

structure SearchAbi (p : SearchParams) (s : State) : Prop extends
    VG.Proof.Ffdh.Arm.ParameterCandidate.CandidateAbi p.c s where
  control : stackArg s 5 = p.control
  counter : s.mem.readW (State.addr p.control) 64 = BitVec.ofNat 64 p.attempts
  widthPolicy : s.mem.readW (off (State.addr p.control) 8) 64 = BitVec.ofNat 64 p.c.length
  entropyPolicy : s.mem.readW (off (State.addr p.control) 16) 64 = BitVec.ofNat 64 (Spec.Ffdh.parameterEntropy p.c.bits)

theorem SearchAbi.of_strip {p : SearchParams} {s : State} {K : List (String × List (BitVec 64))}
    (h : SearchAbi p (stripConsts K s)) : SearchAbi p s :=
  ⟨⟨h.out, h.width, h.used, h.bits, h.generator, h.tape, h.tapeLength, h.base, h.capacity, h.trial, h.bytes⟩,
    h.control, h.counter, h.widthPolicy, h.entropyPolicy⟩

theorem searchPublic (s : State) (pre : (Proof.Ffdh.sievedParameterSearchAskedContract abi 280).pre s) :
    ∃ p, SearchAbi p s := by
  sig_pre [Proof.Ffdh.sievedParameterSearchAskedContract, Spec.Ffdh.parameterSearchSig,
    abi, argRegs, reduceClassify, Loc.val, State.addr] at pre
  obtain ⟨_, _, _, _, outUsed, outTape, outScratch, outControl, _, usedTape, usedScratch, usedControl, _,
    tapeScratch, tapeControl, scratchControl, _, _, _, _, _, _, _, _,
    outFit, usedFit, tapeFit, scratchFit, controlFit, lower, upper, width, generator, space,
    attemptsBound, widthPolicy, entropyPolicy, tapeBound⟩ := pre
  let rb := Spec.Rsa.bytesAt s.mem (State.addr (stackArg s 1)) (stackArg s 2).toNat
  have rbLength : rb.length = (stackArg s 2).toNat := VG.Proof.Bignum.bytesAt_length _ _ _
  let q : VG.Proof.Ffdh.Arm.ParameterCandidate.CandidateParams := {
    out := s.gpr .r0, usedPtr := s.gpr .r2, tape := stackArg s 1, base := stackArg s 3
    trialBase := s.syms VG.Impl.Ffdh.Arm.ParameterCandidate.trialSym
    bits := (s.gpr .r3).toNat, generator := (stackArg s 0).toNat, capacity := (stackArg s 4).toNat, bytes := rb
    minBits := lower, maxBits := upper, generatorAllowed := generator
    space := by rw [← width]; exact space
    scratchFits := by simpa only [Nat.mul_comm 8] using scratchFit
    outputFits := by rw [← width]; exact outFit
    usedFits := usedFit
    tapeFits := by rw [rbLength]; exact tapeFit
    tapeCount := by rw [rbLength]; exact (stackArg s 2).isLt
    outputUsed := by rw [← width]; exact outUsed
    outputScratch := by rw [← width]; simpa only [Nat.mul_comm 8, State.addr] using outScratch
    outputTape := by rw [← width, rbLength]; exact outTape
    usedScratch := by simpa only [Nat.mul_comm 8, State.addr] using usedScratch
    usedTape := by rw [rbLength]; exact usedTape
    tapeScratch := by rw [rbLength]; simpa only [Nat.mul_comm 8, State.addr] using tapeScratch }
  let p : SearchParams := {
    candidate := q, control := stackArg s 5,
    attempts := (s.mem.readW (State.addr (stackArg s 5)) 64).toNat
    attemptsBound := attemptsBound
    tapeBound := by rw [rbLength]; exact tapeBound
    controlFits := controlFit
    controlOutput := by
      change (⟨State.addr (stackArg s 5), 128⟩ : Region).Disjoint
        ⟨State.addr (s.gpr .r0), ((s.gpr .r3).toNat + 7) / 8⟩
      rw [← width]
      exact outControl.symm
    controlUsed := usedControl.symm
    controlScratch := by simpa only [Nat.mul_comm 8, State.addr] using scratchControl.symm
    controlTape := by rw [rbLength]; exact tapeControl.symm }
  refine ⟨p, ⟨?_, rfl, ?_, ?_, ?_⟩⟩
  · refine ⟨rfl, ?_, rfl, ?_, ?_, rfl, ?_, rfl, ?_, rfl, ?_⟩
    · change s.gpr .r1 = BitVec.ofNat 32 (((s.gpr .r3).toNat + 7) / 8)
      rw [← width, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    · simp only [p, q, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    · simp only [p, q, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    · change stackArg s 2 = BitVec.ofNat 32 rb.length
      rw [rbLength, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    · simp only [p, q, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    · change Spec.Rsa.bytesAt s.mem (State.addr (stackArg s 1)) rb.length = rb
      rw [rbLength]
  · simp only [p, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · change s.mem.readW (off (State.addr (stackArg s 5)) 8) 64 =
      BitVec.ofNat 64 (((s.gpr .r3).toNat + 7) / 8)
    rw [← width]
    exact widthPolicy
  · exact entropyPolicy

end VG.Proof.Ffdh.Arm.ParameterSearch

end

end

/-! ### `Ffdh.Arm.ParameterSearch.Function`, which only this module used -/

section

/-! ### `Ffdh.Arm.ParameterSearch.Widen`, which this module and modules that import it used -/

section

/-! The search runs without permission to overwrite its saved registers; widening restores caller permissions. -/

@[expose] public section
namespace VG.Proof.Ffdh.Arm.ParameterSearch
open VG VG.Arm

theorem SearchBuffers.withRegions {p : SearchParams} {s : State} {rd wr : List Region}
    (h : SearchBuffers p s) (reads : Covers (s.rd ++ s.wr) (rd ++ wr))
    (writes : ∀ r ∈ s.wr, r ∈ wr) : SearchBuffers p (s.withRegions rd wr) :=
  ⟨⟨⟨h.controller.space.1, writes _ h.controller.space.2⟩, h.controller.ptr⟩,
    ⟨h.output.1, writes _ h.output.2⟩, ⟨h.used.1, writes _ h.used.2⟩,
    ⟨h.scratch.1, writes _ h.scratch.2⟩, reads _ _ h.tapeRead, h.tapeBytes,
    reads _ _ h.stack, h.below, h.stackSeparate,
    ⟨h.trial.fit, h.trial.aligned, reads _ _ h.trial.readable, h.trial.held, h.trial.separate⟩⟩

theorem SearchDone.withRegions {p : SearchParams} {result : Spec.Ffdh.ParameterSearchResult}
    {s : State} {rd wr : List Region} (h : SearchDone p result s)
    (reads : Covers (s.rd ++ s.wr) (rd ++ wr)) (writes : ∀ r ∈ s.wr, r ∈ wr) :
    SearchDone p result (s.withRegions rd wr) :=
  ⟨h.buffers.withRegions reads writes, h.usedBound, h.usedPtr, h.used, h.status, h.policy, h.output⟩

theorem SearchStart.withRegions {p : SearchParams} {s : State} {rd wr : List Region}
    (h : SearchStart p s) (reads : Covers (s.rd ++ s.wr) (rd ++ wr))
    (writes : ∀ r ∈ s.wr, r ∈ wr) : SearchStart p (s.withRegions rd wr) := by
  refine ⟨h.storage.withRegions reads writes, ⟨?_, h.incoming.separate⟩,
    h.out, h.used, h.bits, h.counter, h.width, h.entropy⟩
  intro i hi
  have old := h.incoming.incoming i hi
  exact ⟨old.fits, reads _ _ old.readable, old.word⟩

end VG.Proof.Ffdh.Arm.ParameterSearch

end

end

/-! ### `Ffdh.Arm.ParameterSearch.Body`, which this module and modules that import it used -/

section

/-! ### `Ffdh.Arm.ParameterSearch.Loop`, which only this module used -/

section

/-! Total correctness of the native safe-prime search loop, with its full u64 attempt measure. -/

@[expose] public section
namespace VG.Proof.Ffdh.Arm.ParameterSearch
open VG VG.Arm VG.Proof.X25519.Arm

def SearchInvariant (p : SearchParams) (start : State) (expected : Spec.Ffdh.ParameterSearchResult)
    (n : Nat) (s : State) : Prop :=
  ∃ used remaining, n = remaining + 1 ∧ SearchLive p used remaining s ∧
    expected = p.tail used remaining ∧ Rest searchClobbers start s ∧
    VG.Proof.Ffdh.Arm.ParameterCandidate.TrialAddr p.c s

def SearchFinished (p : SearchParams) (start : State) (expected : Spec.Ffdh.ParameterSearchResult)
    (s : State) : Prop := SearchDone p expected s ∧ Rest searchClobbers start s

theorem iteration (backend : VG.Proof.Ffdh.Arm.ParameterBackend)
    {p : SearchParams} {start s : State} {expected : Spec.Ffdh.ParameterSearchResult} {n : Nat}
    (inv : SearchInvariant p start expected n s) :
    WP isa (VG.Impl.Ffdh.Arm.ParameterSearch.iteration (.call backend.candidateName backend.candidate)) s fun t =>
      (isa.eval .eq t = some false ∧ SearchFinished p start expected t) ∨
      (isa.eval .eq t = some true ∧ ∃ m < n, SearchInvariant p start expected m t) := by
  obtain ⟨used, remaining, measure, h, same, initialRest, addr⟩ := inv
  have done : ∀ t, SearchDone p expected t → Rest searchClobbers start t →
      WP isa (.block [VG.Impl.Ffdh.Arm.ParameterSearch.ldf .r9 13, .cmp .r9 (.imm 4)]) t fun t =>
        (isa.eval .eq t = some false ∧ SearchFinished p start expected t) ∨
        (isa.eval .eq t = some true ∧ ∃ m < n, SearchInvariant p start expected m t) := by
    intro t finished rest
    refine WP.mono finished.loop_guard ?_
    rintro u ⟨⟨flag, result⟩, restU⟩
    exact Or.inl ⟨flag, result, rest.trans (restU.mono (by simp [searchClobbers]))⟩
  unfold VG.Impl.Ffdh.Arm.ParameterSearch.iteration
  refine WP.seq (WP.mono_syms h.budget_guard fun u ⟨⟨liveU, flag, _⟩, restU⟩ symsU => ?_)
  have restSU : Rest searchClobbers start u := initialRest.trans (restU.mono (by simp [searchClobbers]))
  apply WP.seq
  refine WP.ite _ (by change some u.z = _; rw [flag]) ?_ ?_
  · intro zero
    have zero' := of_decide_eq_true zero
    refine WP.mono liveU.exhausted ?_
    rintro t ⟨finished, restT⟩
    have result : expected = .exhausted used := by rw [same, zero']; rfl
    rw [← result] at finished
    exact done t finished (restSU.trans restT)
  · intro nonzero
    have positive : 0 < remaining := Nat.pos_of_ne_zero (of_decide_eq_false nonzero)
    refine WP.mono_syms (liveU.step backend positive ((congrFun symsU _).trans addr)) ?_
    rintro t ⟨classified, restT⟩ symsT
    have restST := restSU.trans restT
    cases result : candidateResult p used with
    | none =>
      simp only [Classified, result] at classified
      rw [← same] at classified
      exact done t classified restST
    | some pair =>
      obtain ⟨prime, rand⟩ := pair
      cases prime with
      | some prime =>
        simp only [Classified, result] at classified
        rw [← same] at classified
        exact done t classified restST
      | none =>
        simp only [Classified, result] at classified
        refine WP.mono_syms (classified.1.loop_guard classified.2) ?_
        rintro q ⟨⟨flagQ, liveQ⟩, restQ⟩ symsQ
        refine Or.inr ⟨flagQ, remaining, by omega_using [measure], used + candidateUsed p used, remaining - 1,
          by omega_using [positive], liveQ, same.trans (p.tail_reject positive result),
          restST.trans (restQ.mono (by simp [searchClobbers])),
          (congrFun (symsQ.trans (symsT.trans symsU)) _).trans addr⟩

theorem loop (backend : VG.Proof.Ffdh.Arm.ParameterBackend)
    {p : SearchParams} {start s : State} {expected : Spec.Ffdh.ParameterSearchResult} {n : Nat}
    (inv : SearchInvariant p start expected n s) :
    WP isa (.loop (VG.Impl.Ffdh.Arm.ParameterSearch.iteration (.call backend.candidateName backend.candidate)) .eq)
      s (SearchFinished p start expected) :=
  WP.loop (M := isa)
    (body := VG.Impl.Ffdh.Arm.ParameterSearch.iteration (.call backend.candidateName backend.candidate)) (c := .eq)
    (Q := SearchFinished p start expected) (SearchInvariant p start expected)
    (fun _ _ h => iteration backend h) n s inv

end VG.Proof.Ffdh.Arm.ParameterSearch

end

end

/-! The complete native search body preserves its caller's registers and writes only its buffers and outgoing stack. -/

-- Formerly `VerifiedGarbage/Proof/Ffdh/Arm/ParameterSearch/Stack.lean`, which only this module imported.
section

/-! The full parameter search uses 24 saved bytes and 24 outgoing bytes above the 232-byte candidate. -/

section
namespace VG.Proof.Ffdh.Arm.ParameterSearch
open VG VG.Arm

theorem iteration_stack (backend : VG.Proof.Ffdh.Arm.ParameterBackend) :
    FrameStack.armStack (VG.Impl.Ffdh.Arm.ParameterSearch.iteration
      (.call backend.candidateName backend.candidate)) ≤ 256 := by
  have bound := backend.candidateStack
  simp only [VG.Impl.Ffdh.Arm.ParameterSearch.iteration,
    VG.Impl.Ffdh.Arm.ParameterSearch.candidateStep, VG.Impl.Ffdh.Arm.ParameterSearch.candidateRun,
    VG.Impl.Ffdh.Arm.ParameterSearch.classify, VG.Impl.Ffdh.Arm.ParameterSearch.short,
    VG.Impl.Ffdh.Arm.ParameterSearch.exhausted, VG.Impl.Ffdh.Arm.ParameterSearch.zeroOut,
    VG.Impl.Ffdh.Arm.ParameterSearch.request, VG.Impl.Ffdh.Arm.ParameterSearch.select,
    VG.Impl.Ffdh.Arm.Domain.GenerateKey.zeros,
    FrameStack.armStack, Bool.false_eq_true, ite_true, ite_false, Nat.zero_max, Nat.max_zero]
  omega

end VG.Proof.Ffdh.Arm.ParameterSearch
end

end

@[expose] public section
namespace VG.Proof.Ffdh.Arm.ParameterSearch
open VG VG.Arm VG.Proof.X25519.Arm

def bodyClobbers : List Reg := [.r0, .r1, .r2, .r3, .r4, .r9, .r10, .lr, .r12, .lr]

theorem body_ok (backend : VG.Proof.Ffdh.Arm.ParameterBackend)
    {p : SearchParams} {s : State} (h : SearchAt p s) :
    WP isa (VG.Impl.Ffdh.Arm.ParameterSearch.body (.call backend.candidateName backend.candidate)) s fun t =>
      SearchDone p (p.tail 0 p.attempts) t ∧ Rest bodyClobbers s t := by
  unfold VG.Impl.Ffdh.Arm.ParameterSearch.body
  refine WP.seq (WP.mono_syms h.1.entry fun u ⟨live, rest⟩ syms => ?_)
  have inv : SearchInvariant p u (p.tail 0 p.attempts) (p.attempts + 1) u :=
    ⟨0, p.attempts, rfl, live, rfl, Rest.refl _ _, (congrFun syms _).trans h.2⟩
  refine WP.mono (loop backend inv) ?_
  rintro t ⟨finished, restT⟩
  exact ⟨finished, (rest.mono (by simp [bodyClobbers])).trans (restT.mono (by simp [bodyClobbers, searchClobbers]))⟩

theorem body_run (backend : VG.Proof.Ffdh.Arm.ParameterBackend)
    {p : SearchParams} {s : State} (h : SearchAt p s) :
    ∃ tr t, Exec isa (VG.Impl.Ffdh.Arm.ParameterSearch.body (.call backend.candidateName backend.candidate)) s tr t ∧
      SearchDone p (p.tail 0 p.attempts) t ∧ Rest bodyClobbers s t ∧
      Frame (s.wr ++ [FrameStack.belowA s.sp 256]) s.mem t.mem := by
  obtain ⟨tr, t, run, done, rest⟩ := body_ok backend h
  have bound : FrameStack.armStack (VG.Impl.Ffdh.Arm.ParameterSearch.body
      (.call backend.candidateName backend.candidate)) ≤ 256 := by
    simpa only [VG.Impl.Ffdh.Arm.ParameterSearch.body, FrameStack.armStack, Nat.zero_max] using iteration_stack backend
  have fit : 256 ≤ s.sp.toNat := h.1.storage.below
  exact ⟨tr, t, run, done, rest, FrameStack.Frame.belowA_mono (FrameStack.Exec.frameSp run (Nat.le_trans bound fit)) bound fit⟩

end VG.Proof.Ffdh.Arm.ParameterSearch

end

end

/-! ### `Ffdh.Arm.ParameterSearch.Push`, which this module and modules that import it used -/

section

/-! The parameter search reuses the established ARMv7 24-byte saved-register frame. -/

@[expose] public section
namespace VG.Proof.Ffdh.Arm.ParameterSearch
open VG VG.Arm

abbrev searchPushed (s : State) : State := pushed [.r4, .r9, .r10, .r11, .r12, .lr] s

def bodyState (s : State) : State := (searchPushed s).withRegions
  (⟨State.addr (searchPushed s).sp, 24⟩ :: s.rd) s.wr

theorem push_saved (s : State) (fit : 24 ≤ s.sp.toNat) :
    Spill.Saved (bodyState s).mem (State.addr (bodyState s).sp) s.gpr savedSlots := by
  exact VG.Proof.Ffdh.Arm.KeySearch.push_saved s fit

theorem body_writes (s : State) : Covers (bodyState s).wr (searchPushed s).wr :=
  Covers.of_mem fun _ member => List.mem_cons_of_mem _ member

theorem body_reads (s : State) :
    Covers ((bodyState s).rd ++ (bodyState s).wr) ((searchPushed s).rd ++ (searchPushed s).wr) := by
  apply Covers.of_mem
  intro r member
  change r ∈ (⟨State.addr (searchPushed s).sp, 24⟩ :: s.rd) ++ s.wr at member
  simp only [List.mem_append, List.mem_cons] at member
  rcases member with (rfl | read) | write
  · exact List.mem_append_right _ (List.mem_cons_self)
  · exact List.mem_append_left _ read
  · exact List.mem_append_right _ (List.mem_cons_of_mem _ write)

end VG.Proof.Ffdh.Arm.ParameterSearch

end

end

/-! Execute the full native function while keeping its saved frame read-only during search. -/

@[expose] public section
namespace VG.Proof.Ffdh.Arm.ParameterSearch
open VG VG.Arm VG.Proof.Mont VG.Proof.X25519.Arm

structure FunctionInput (p : SearchParams) (s : State) : Prop where
  stackFits : 280 ≤ s.sp.toNat
  start : SearchStart p (bodyState s)
  addr : VG.Proof.Ffdh.Arm.ParameterCandidate.TrialAddr p.c s
  savedWrites : ∀ r ∈ s.wr, (⟨State.addr (bodyState s).sp, 24⟩ : Region).Disjoint r

theorem function_body (backend : VG.Proof.Ffdh.Arm.ParameterBackend)
    {p : SearchParams} {s : State} (h : FunctionInput p s) :
    WP isa (VG.Impl.Ffdh.Arm.ParameterSearch.body (.call backend.candidateName backend.candidate))
      (searchPushed s) (FinishInput p s (p.tail 0 p.attempts)) := by
  obtain ⟨tr, t, run, done, rest, frame⟩ := body_run backend ⟨h.start, h.addr⟩
  have fit : 24 ≤ s.sp.toNat := by have := h.stackFits; omega_using [this]
  have saved : Spill.Saved t.mem (State.addr t.sp) s.gpr savedSlots := by
    rw [rest.sp]
    apply (push_saved s fit).frame (lo := 0) (hi := 24) (by decide) frame
    intro r member
    have separate : (⟨State.addr (bodyState s).sp, 24⟩ : Region).Disjoint r := by
      rcases List.mem_append.mp member with original | below
      · exact h.savedWrites r original
      · obtain rfl := List.mem_singleton.mp below
        have below : 256 ≤ (bodyState s).sp.toNat := h.start.storage.below
        rw [FrameStack.belowA, FrameStack.addr_sub' below]
        exact VG.Offset.base_disjoint_below _ (by decide : 256 + 24 ≤ 2 ^ 64)
    simpa only [BitVec.add_zero, Nat.sub_zero] using separate
  have widened := Exec.widen run (body_reads s) (body_writes s)
  have runWide : Exec isa (VG.Impl.Ffdh.Arm.ParameterSearch.body (.call backend.candidateName backend.candidate))
      (searchPushed s) tr (t.withRegions (searchPushed s).rd (searchPushed s).wr) := by
    simpa only [bodyState, State.withRegions_withRegions, State.withRegions_self] using widened
  refine ⟨tr, _, runWide, ?_⟩
  refine ⟨done.withRegions ?_ ?_, saved, rest.sp, fit, ?_⟩
  · rw [rest.rd, rest.wr]
    exact body_reads s
  · intro r member
    rw [rest.wr] at member
    exact List.mem_cons_of_mem _ member
  · intro r member
    exact rest.gpr r (by cases r <;> simp_all [bodyClobbers])

theorem function_ok (backend : VG.Proof.Ffdh.Arm.ParameterBackend)
    {p : SearchParams} {s : State} (h : FunctionInput p s) :
    WP isa (VG.Impl.Ffdh.Arm.ParameterSearch.code (.call backend.candidateName backend.candidate)) s
      fun t => abiPreserved s t ∧ ResultPost p (p.tail 0 p.attempts) t := by
  refine WP.of_fp (by have := backend.fp; code_fp) ?_
  unfold VG.Impl.Ffdh.Arm.ParameterSearch.code
  refine WP.frame (by decide) (by change 24 ≤ s.sp.toNat; have := h.stackFits; omega_using [this]) (by decide) ?_
  rw [WP.seq_iff]
  exact WP.mono (function_body backend h) fun _ input =>
    WP.mono (finish_ok input) fun t h m u hfl hfp => h m u hfl (by
      rwa [popped_gpr (by decide : Reg.r11 ≠ .r4)] at hfp)

end VG.Proof.Ffdh.Arm.ParameterSearch

end

end

/-! ### `Ffdh.Arm.ParameterSearch.Input`, which only this module used -/

section

/-! ### `Ffdh.Arm.ParameterSearch.Layout`, which only this module used -/

section

/-! Normalize the existing public signature's memory layout without changing its separation requirements. -/

@[expose] public section
namespace VG.Proof.Ffdh.Arm.ParameterSearch
open VG VG.Arm

def readRegions (p : SearchParams) (sp : BitVec 32) : List Region :=
  [⟨State.addr p.c.tape, p.c.bytes.length⟩, ⟨State.addr sp, 24⟩]

def writeRegions (p : SearchParams) : List Region :=
  [⟨State.addr p.c.out, p.c.length⟩, ⟨State.addr p.c.usedPtr, 8⟩,
    ⟨State.addr p.c.base, 8 * p.c.capacity⟩, ⟨State.addr p.control, 128⟩]

structure SearchLayout (p : SearchParams) (s : State) : Prop where
  stackFits : 280 ≤ s.sp.toNat
  argsFits : s.sp.toNat + 24 ≤ 2 ^ 32
  reads : s.rd = readRegions p s.sp ++ constRegs Impl.Ffdh.Arm.ParameterCandidate.trialConsts s
  writes : s.wr = writeRegions p
  controlArgs : (⟨State.addr p.control, 128⟩ : Region).Disjoint ⟨State.addr s.sp, 24⟩
  stackSeparate : ∀ r ∈ writeRegions p ++ readRegions p s.sp, (FrameStack.belowA s.sp 280).Disjoint r

theorem searchLayout {p : SearchParams} {s : State}
    (pre : searchContract.pre s) (args : SearchAbi p s) : SearchLayout p s := by
  obtain ⟨pre, consts⟩ := pre_consts.mp pre
  sig_pre [Proof.Ffdh.sievedParameterSearchAskedContract, Spec.Ffdh.parameterSearchSig,
    abi, argRegs, reduceClassify, Loc.val, State.addr] at pre
  obtain ⟨stackFit, argFit, rd, wr, _, _, _, _, _, _, _, _, _, _, _, _, _, controlArgs,
    stackOut, stackUsed, stackTape, stackScratch, stackControl, stackArgs, _⟩ := pre
  have widthNat : (s.gpr .r1).toNat = p.c.length := by
    rw [args.width, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := p.width_bounds; omega_using [this])]
  have tapeNat : (stackArg s 2).toNat = p.c.bytes.length := by
    rw [args.tapeLength, BitVec.toNat_ofNat, Nat.mod_eq_of_lt p.c.tapeCount]
  have capNat : (stackArg s 4).toNat = p.c.capacity := by
    rw [args.capacity, BitVec.toNat_ofNat, Nat.mod_eq_of_lt p.capacity_fits]
  have reserved : s.sp.setWidth 64 - 280#64 = State.addr (s.sp - 280#32) :=
    (FrameStack.addr_sub' stackFit).symm
  have base := args.base
  have tape := args.tape
  have control := args.control
  simp only [stackArg, stackArgAddr] at base tape control tapeNat capNat
  simp only [stackArg, stackArgAddr, stripConsts, State.withRegions, Nat.mul_zero,
    BitVec.add_zero] at rd wr controlArgs stackTape stackScratch stackControl stackArgs
  rw [args.out, args.used, base, control, widthNat, capNat, Nat.mul_comm p.c.capacity 8] at wr
  rw [tape, tapeNat] at rd
  have rdFull := consts.rd_strip rd
  rw [control] at controlArgs
  rw [args.out, widthNat, reserved] at stackOut
  rw [args.used, reserved] at stackUsed
  rw [tape, tapeNat, reserved] at stackTape
  rw [base, capNat, Nat.mul_comm p.c.capacity 8, reserved] at stackScratch
  rw [control, reserved] at stackControl
  rw [reserved] at stackArgs
  refine ⟨stackFit, argFit, rdFull, wr, controlArgs, ?_⟩
  intro r member
  simp only [writeRegions, readRegions, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with (rfl | rfl | rfl | rfl) | (rfl | rfl)
  · exact stackOut
  · exact stackUsed
  · exact stackScratch
  · exact stackControl
  · exact stackTape
  · exact stackArgs

end VG.Proof.Ffdh.Arm.ParameterSearch

end

end

/-! The unchanged public signature provides all inputs for the verified native search function. -/

-- Formerly `VerifiedGarbage/Proof/Ffdh/Arm/ParameterSearch/PushedArguments.lean`, which only this module imported.
section

/-! All six public ARM stack arguments survive the saved-register push and remain readable. -/

section
namespace VG.Proof.Ffdh.Arm.ParameterSearch
open VG VG.Arm VG.Proof.Mont

theorem SearchAbi.incoming_value {p : SearchParams} {s : State} (args : SearchAbi p s)
    {i : Nat} (bound : i < 6) : stackArg s i = incomingValue p i := by
  have choices : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
  rcases choices with rfl | rfl | rfl | rfl | rfl | rfl
  · exact args.generator
  · exact args.tape
  · exact args.tapeLength
  · exact args.base
  · exact args.capacity
  · exact args.control

theorem pushed_arguments {p : SearchParams} {s : State}
    (h : SearchLayout p s) (args : SearchAbi p s) : EntryArguments p (bodyState s) := by
  have fit := h.stackFits
  have argsFit := h.argsFits
  have native (i : Nat) (hi : i < 6) : stackArgAddr s i = off (State.addr s.sp) (4 * i) :=
    VG.Arm.addr_add (by omega)
  have wholeRead : InRegions (s.rd ++ s.wr) (State.addr s.sp) 24 :=
    ⟨_, List.mem_append_left _ (by rw [h.reads]; simp [readRegions]), Region.contains_self _ _⟩
  have pushedFrame : Frame [FrameStack.belowA s.sp 24] s.mem (bodyState s).mem :=
    FrameStack.pushed_frameA (rs := [.r4, .r9, .r10, .r11, .r12, .lr]) (by omega : 24 ≤ s.sp.toNat)
  have savedSub : (FrameStack.belowA s.sp 24).Sub (FrameStack.belowA s.sp 280) :=
    FrameStack.belowA_sub (by decide) fit
  have argsSaved : (⟨State.addr s.sp, 24⟩ : Region).Disjoint (FrameStack.belowA s.sp 24) :=
    ((h.stackSeparate _ (by simp [readRegions])).sub_left savedSub).symm
  have offsetAddress (i : Nat) (hi : i < 6) :
      off (State.addr (bodyState s).sp) (24 + 4 * i) = stackArgAddr s i := by
    have room : (bodyState s).sp.toNat + (24 + 4 * i) < 2 ^ 32 := by
      change (s.sp - 24#32).toNat + (24 + 4 * i) < 2 ^ 32
      rw [FrameStack.sub_toNat' (by omega : 24 ≤ s.sp.toNat)]
      omega
    change State.addr (bodyState s).sp + BitVec.ofNat 64 (24 + 4 * i) = _
    rw [← VG.Arm.addr_add room]
    change State.addr (s.sp - 24#32 + BitVec.ofNat 32 (24 + 4 * i)) = _
    rw [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel]
    rfl
  refine ⟨?_, ?_⟩
  · intro i hi
    refine ⟨?_, ?_, ?_⟩
    · change (s.sp - 24#32).toNat + (24 + 4 * i) + 4 ≤ 2 ^ 32
      rw [FrameStack.sub_toNat' (by omega : 24 ≤ s.sp.toNat)]
      omega
    · rw [offsetAddress i hi, native i hi]
      obtain ⟨r, member, contains⟩ := CallLay.inRegions_sub wholeRead (by omega : 4 * i + 4 ≤ 24) (by decide)
      refine ⟨r, ?_, contains⟩
      rcases List.mem_append.mp member with read | write
      · exact List.mem_append_left _ (List.mem_cons_of_mem _ read)
      · exact List.mem_append_right _ write
    · rw [offsetAddress i hi]
      have sub : (⟨stackArgAddr s i, 4⟩ : Region).Sub ⟨State.addr s.sp, 24⟩ := by
        rw [native i hi]
        exact Offset.sub_base _ (by omega)
      exact (pushedFrame.readW (w := 32) (a := stackArgAddr s i) (r := ⟨stackArgAddr s i, 4⟩)
        (Region.contains_self _ _) (by simpa using argsSaved.sub_left sub) (by decide)).trans (args.incoming_value hi)
  · intro i hi
    rw [offsetAddress i hi]
    apply h.controlArgs.symm.sub_left
    rw [native i hi]
    exact Offset.sub_base _ (by omega)

end VG.Proof.Ffdh.Arm.ParameterSearch
end

end

-- Formerly `VerifiedGarbage/Proof/Ffdh/Arm/ParameterSearch/PushMemory.lean`, which only this module imported.
section

/-! The native saved-register push preserves the entropy tape and every public policy word. -/

section
namespace VG.Proof.Ffdh.Arm.ParameterSearch
open VG VG.Arm VG.Proof.Mont

theorem SearchLayout.push_word {p : SearchParams} {s : State} (h : SearchLayout p s)
    {j : Nat} (bound : j < 16) :
    (bodyState s).mem.readW (off (State.addr p.control) (8 * j)) 64 =
      s.mem.readW (off (State.addr p.control) (8 * j)) 64 := by
  have frame : Frame [FrameStack.belowA s.sp 24] s.mem (bodyState s).mem :=
    FrameStack.pushed_frameA (rs := [.r4, .r9, .r10, .r11, .r12, .lr]) (by change 24 ≤ s.sp.toNat; have := h.stackFits; omega)
  have separate := (h.stackSeparate ⟨State.addr p.control, 128⟩ (by simp [writeRegions])).sub_left
    (FrameStack.belowA_sub (by decide : 24 ≤ 280) h.stackFits)
  exact frame.readW (r := ⟨State.addr p.control, 128⟩)
    (Offset.contains_base _ (by omega : 8 * j + 8 ≤ 128) (by omega))
    (by intro r hr; obtain rfl := List.mem_singleton.mp hr; exact separate.symm) (by decide)

theorem SearchLayout.push_bytes {p : SearchParams} {s : State} (h : SearchLayout p s)
    (args : SearchAbi p s) :
    Spec.Rsa.bytesAt (bodyState s).mem (State.addr p.c.tape) p.c.bytes.length = p.c.bytes := by
  have frame : Frame [FrameStack.belowA s.sp 24] s.mem (bodyState s).mem :=
    FrameStack.pushed_frameA (rs := [.r4, .r9, .r10, .r11, .r12, .lr]) (by change 24 ≤ s.sp.toNat; have := h.stackFits; omega)
  have separate := (h.stackSeparate ⟨State.addr p.c.tape, p.c.bytes.length⟩
    (by simp [readRegions])).sub_left (FrameStack.belowA_sub (by decide : 24 ≤ 280) h.stackFits)
  exact (VG.Proof.Bignum.Arm.rsa_bytes_frame frame (by have := p.c.tapeCount; omega)
    (by intro r hr; obtain rfl := List.mem_singleton.mp hr; exact separate.symm)).trans args.bytes

end VG.Proof.Ffdh.Arm.ParameterSearch
end

end

@[expose] public section
namespace VG.Proof.Ffdh.Arm.ParameterSearch
open VG VG.Arm VG.Proof.Bignum.Arm
open VG.Proof.Ffdh.Arm.ParameterCandidate (trialRegion trialRegions trialWords_length TrialWordsHeld trialWords_of_consts)

theorem searchInput {p : SearchParams} {s : State}
    (pre : searchContract.pre s) (args : SearchAbi p s) : FunctionInput p s := by
  have layout := searchLayout pre args
  have fit := layout.stackFits
  have savedSub : (⟨State.addr (bodyState s).sp, 24⟩ : Region).Sub (FrameStack.belowA s.sp 280) :=
    FrameStack.belowA_sub (by decide) fit
  have belowSub : (FrameStack.belowA (bodyState s).sp 256).Sub (FrameStack.belowA s.sp 280) :=
    FrameStack.belowA_inner (by decide) fit
  have trial : SearchTrial p ((bodyState s).setReg .r4 p.control) := by
    let K := Impl.Ffdh.Arm.ParameterCandidate.trialConsts
    let name := Impl.Ffdh.Arm.ParameterCandidate.trialSym
    let words := Impl.Ffdh.Arm.ParameterCandidate.trialWords
    have hc : (name, words) ∈ K := List.mem_cons_self
    have consts := (pre_consts.mp pre).2
    have region : trialRegion p.c.trialBase ∈ constRegs K s := by
      change trialRegion p.c.trialBase ∈ constRegs Impl.Ffdh.Arm.ParameterCandidate.trialConsts s
      rw [trialRegions, args.trial]
      exact List.mem_cons_self
    have separate := consts.2.2.1 _ region
    have stack : (trialRegion p.c.trialBase).Disjoint (FrameStack.belowA s.sp 280) := by
      apply separate.2.2
      change FrameStack.belowA s.sp 280 ∈ stackBelow (State.addr s.sp) 280
      rw [stackBelow, FrameStack.belowA, ← FrameStack.addr_sub' fit]
      exact List.mem_cons_self
    have frame : Frame [FrameStack.belowA s.sp 24] s.mem (bodyState s).mem :=
      FrameStack.pushed_frameA (rs := [.r4, .r9, .r10, .r11, .r12, .lr]) (by change 24 ≤ s.sp.toNat; omega_using [fit])
    have held : TrialWordsHeld p.c.trialBase s.mem := by
      have wordsHeld := trialWords_of_consts consts
      rwa [args.trial] at wordsHeld
    refine ⟨?_, ?_, ?_, held.after_frame frame
      (by simpa using stack.sub_right (FrameStack.belowA_sub (by decide : 24 ≤ 280) fit)), ?_⟩
    · have fits := consts.fit hc
      rw [show words.length = 512 from trialWords_length, args.trial] at fits
      exact fits
    · have aligned := consts.aligned hc
      change (State.addr (s.syms name)).toNat % 64 = 0 at aligned
      rwa [args.trial] at aligned
    · refine ⟨trialRegion p.c.trialBase, List.mem_append_left _ (List.mem_cons_of_mem _ ?_),
        Region.contains_self _ _⟩
      rw [layout.reads]
      exact List.mem_append_right _ region
    · intro r hr
      simp only [searchRegions, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact separate.2.1 _ (by rw [layout.writes]; simp [writeRegions])
      · exact separate.2.1 _ (by rw [layout.writes]; simp [writeRegions])
      · exact separate.2.1 _ (by rw [layout.writes]; simp [writeRegions])
      · exact stack.sub_right belowSub
  have storage : SearchBuffers p ((bodyState s).setReg .r4 p.control) := by
    refine ⟨⟨⟨p.controlFits, ?_⟩, ?_⟩, ⟨p.c.outputFits, ?_⟩, ⟨p.c.usedFits, ?_⟩,
      ⟨p.c.scratchFits, ?_⟩, ?_, layout.push_bytes args, ?_, ?_, ?_, trial⟩
    · change (⟨State.addr p.control, 128⟩ : Region) ∈ s.wr
      rw [layout.writes]; simp [writeRegions]
    · simp only [State.setReg, ite_true]
    · change (⟨State.addr p.c.out, p.c.length⟩ : Region) ∈ s.wr
      rw [layout.writes]; simp [writeRegions]
    · change (⟨State.addr p.c.usedPtr, 8⟩ : Region) ∈ s.wr
      rw [layout.writes]; simp [writeRegions]
    · change (⟨State.addr p.c.base, 8 * p.c.capacity⟩ : Region) ∈ s.wr
      rw [layout.writes]; simp [writeRegions]
    · refine ⟨_, List.mem_append_left _ (List.mem_cons_of_mem _ ?_), Region.contains_self _ _⟩
      rw [layout.reads]; simp [readRegions]
    · exact ⟨_, List.mem_append_left _ (List.mem_cons_self), Region.contains_self _ _⟩
    · change 256 ≤ (s.sp - 24#32).toNat
      rw [FrameStack.sub_toNat' (by omega_using [fit] : 24 ≤ s.sp.toNat)]
      omega_using [fit]
    · intro r member
      have original : r ∈ writeRegions p ++ readRegions p s.sp := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at member
        rcases member with rfl | rfl | rfl | rfl | rfl <;> simp [writeRegions, readRegions]
      exact ⟨(layout.stackSeparate r original).sub_left savedSub,
        (layout.stackSeparate r original).sub_left belowSub⟩
  have initial : SearchStart p (bodyState s) := by
    refine ⟨storage, pushed_arguments layout args, args.out, args.used, args.bits, ?_, ?_, ?_⟩
    · have word := layout.push_word (j := 0) (by decide)
      have address : VG.Proof.Mont.off (State.addr p.control) 0 = State.addr p.control := by simp [VG.Proof.Mont.off]
      rw [show 8 * 0 = 0 from rfl, address] at word
      exact word.trans args.counter
    · exact (layout.push_word (j := 1) (by decide)).trans args.widthPolicy
    · exact (layout.push_word (j := 2) (by decide)).trans args.entropyPolicy
  refine ⟨fit, initial, args.trial, ?_⟩
  intro r member
  rw [layout.writes] at member
  exact (layout.stackSeparate r (List.mem_append_left _ member)).sub_left savedSub

end VG.Proof.Ffdh.Arm.ParameterSearch

end

end

/-! Complete correctness, public timing and satisfiability for native ARMv7 parameter generation. -/

-- Formerly `VerifiedGarbage/Proof/Ffdh/Arm/ParameterSearch/Correct.lean`, which only this module imported.
section

/-! Complete native ARMv7 safe-prime parameter generation satisfies the existing public correctness contract. -/

section
namespace VG.Proof.Ffdh.Arm.ParameterSearch
open VG VG.Arm

theorem correct (backend : VG.Proof.Ffdh.Arm.ParameterBackend) (s : State)
    (pre : searchContract.pre s) :
    ∃ tr t, Exec isa (VG.Impl.Ffdh.Arm.ParameterSearch.code (.call backend.candidateName backend.candidate)) s tr t ∧
      abiPreserved s t ∧ searchContract.post s t := by
  obtain ⟨p, stripped⟩ := searchPublic _ (pre_consts.mp pre).1
  have args := stripped.of_strip
  obtain ⟨tr, t, run, abiOk, result⟩ := function_ok backend (searchInput pre args)
  have widthNat : (s.gpr .r1).toNat = p.c.length := by
    rw [args.width, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := p.width_bounds; omega)]
  have bitsNat : (s.gpr .r3).toNat = p.c.bits := by
    rw [args.bits, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := p.c.maxBits; omega)]
  have genNat : (stackArg s 0).toNat = p.c.generator := by
    rw [args.generator, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by rcases p.c.generatorAllowed with eq | eq <;> omega)]
  have tapeNat : (stackArg s 2).toNat = p.c.bytes.length := by
    rw [args.tapeLength, BitVec.toNat_ofNat, Nat.mod_eq_of_lt p.c.tapeCount]
  have attemptsNat : (s.mem.readW (State.addr p.control) 64).toNat = p.attempts := by
    rw [args.counter, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := p.attempts_bound; omega)]
  have same : p.tail 0 p.attempts = Spec.Ffdh.sievedParameterSearch p.c.bits p.c.generator p.attempts p.c.bytes := by
    rw [SearchParams.tail, List.drop_zero, VG.Proof.Ffdh.Generation.consume_zero]
  have statusFits : (p.tail 0 p.attempts).status < 2 ^ 32 := by
    cases p.tail 0 p.attempts <;> simp only [Spec.Ffdh.ParameterSearchResult.status] <;> decide
  have bytes := args.bytes
  simp only [State.addr] at bytes attemptsNat
  refine ⟨tr, t, run, abiOk, ?_⟩
  apply post_consts.mpr
  sig_post [Proof.Ffdh.sievedParameterSearchAskedContract, Spec.Ffdh.parameterSearchSig,
    abi, argRegs, reduceClassify, Loc.val, State.addr]
  rw [BitVec.setWidth_append_eq_right]
  simp only [args.out, args.used, args.tape, args.control, widthNat, bitsNat, genNat, tapeNat, bytes, attemptsNat]
  rw [← same]
  refine ⟨?_, result.output, result.used, _, result.policy,
    by rw [same]; exact SievedGeneration.search_asked _ _ _ _⟩
  rw [result.status, BitVec.toNat_ofNat, Nat.mod_eq_of_lt statusFits]

end VG.Proof.Ffdh.Arm.ParameterSearch
end

end

-- Formerly `VerifiedGarbage/Proof/Ffdh/Arm/ParameterSearch/CTFunction.lean`, which only this module imported.
section

/-! Native entry, complete bounded search, return stores and saved frame satisfy relational timing. -/

section
namespace VG.Proof.Ffdh.Arm.ParameterSearch
open VG VG.Arm
open VG.Proof.Ffdh.Arm.KeySearch (Two two_post)

theorem body_ct (backend : VG.Proof.Ffdh.Arm.ParameterBackend) : RelCT isa (Two SearchAt)
    (VG.Impl.Ffdh.Arm.ParameterSearch.body (.call backend.candidateName backend.candidate)) (fun _ _ => True) := by
  unfold VG.Impl.Ffdh.Arm.ParameterSearch.body
  refine RelCT.seq (two_post
    (entry_ct.mono (fun _ _ ⟨p, hs, ht, sp⟩ => ⟨p, hs.1, ht.1, sp⟩) (fun _ _ h => h))
    entry_ready) ?_
  exact (loop_ct backend).mono
    (fun _ _ ⟨p, hs, ht, sp⟩ => ⟨initialPoint p, hs, ht, sp⟩) (fun _ _ h => h)

private theorem body_ready (backend : VG.Proof.Ffdh.Arm.ParameterBackend)
    (p : SearchParams) (s : State) (h : SearchAt p s) :
    WP isa (VG.Impl.Ffdh.Arm.ParameterSearch.body (.call backend.candidateName backend.candidate)) s (DoneCT p) :=
  WP.mono (body_ok backend h) fun _ ⟨done, _⟩ => ⟨_, done⟩

theorem function_body_ct (backend : VG.Proof.Ffdh.Arm.ParameterBackend) : RelCT isa (Two SearchAt)
    (.seq (VG.Impl.Ffdh.Arm.ParameterSearch.body (.call backend.candidateName backend.candidate))
      (.block VG.Impl.Ffdh.Arm.ParameterSearch.finish)) (fun _ _ => True) :=
  RelCT.seq (two_post (body_ct backend) (body_ready backend)) finish_ct

private theorem pushed_start {p : SearchParams} {s : State} (h : FunctionInput p s) : SearchStart p (searchPushed s) := by
  have result := h.start.withRegions (body_reads s) (fun _ member => List.mem_cons_of_mem _ member)
  simpa only [bodyState, State.withRegions_withRegions, State.withRegions_self] using result

private theorem push_search_eq {s t : State}
    (h : isa.push (.push [.r4, .r9, .r10, .r11, .r12, .lr]) s = some t) : t = searchPushed s := by
  simp only [isa, push] at h
  split at h <;> cases h
  rfl

theorem function_ct (backend : VG.Proof.Ffdh.Arm.ParameterBackend) : RelCT isa (Two FunctionInput)
    (VG.Impl.Ffdh.Arm.ParameterSearch.code (.call backend.candidateName backend.candidate)) (fun _ _ => True) := by
  unfold VG.Impl.Ffdh.Arm.ParameterSearch.code
  refine RelCT.frame (fun _ _ ⟨_, _, _, sp⟩ => sp) ?_
  refine (function_body_ct backend).mono ?_ (fun _ _ h => h)
  rintro a b ⟨s, t, ⟨p, hs, ht, sp⟩, pushS, pushT⟩
  have first := push_search_eq pushS
  have second := push_search_eq pushT
  subst first second
  refine ⟨p, ⟨pushed_start hs, hs.addr⟩, ⟨pushed_start ht, ht.addr⟩, ?_⟩
  change s.sp - 24#32 = t.sp - 24#32
  rw [sp]

end VG.Proof.Ffdh.Arm.ParameterSearch
end

end

@[expose] public section
namespace VG.Proof.Ffdh.Arm.ParameterSearch
open VG VG.Arm

theorem constantTime (backend : VG.Proof.Ffdh.Arm.ParameterBackend) :
    ConstantTime isa searchContract.pre searchContract.pub
      (VG.Impl.Ffdh.Arm.ParameterSearch.code (.call backend.candidateName backend.candidate)) := by
  intro s t traceS traceT u v hs ht pub runS runT
  obtain ⟨p, stripped⟩ := searchPublic _ (pre_consts.mp hs).1
  have args := stripped.of_strip
  obtain ⟨pub, symbols⟩ := pub_consts.mp pub
  sig_pub [Proof.Ffdh.sievedParameterSearchAskedContract, Spec.Ffdh.parameterSearchSig,
    abi, argRegs, reduceClassify, Loc.val, State.addr] at pub
  obtain ⟨sp, leak, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9⟩ := pub
  obtain ⟨bytes, policy⟩ := List.append_inj leak (by
    simp only [List.length_map, VG.Proof.Bignum.bytesAt_length, p6])
  have byteEq := congrArg (List.map (BitVec.ofNat 8)) bytes
  simp only [List.map_map, Function.comp_def, BitVec.ofNat_toNat, BitVec.setWidth_eq, List.map_id'] at byteEq
  have policyEq := congrArg (List.map (BitVec.ofNat 64)) policy
  simp only [List.map_map, Function.comp_def, BitVec.ofNat_toNat, BitVec.setWidth_eq, List.map_id'] at policyEq
  rw [← p9, args.control] at policyEq
  simp only [Spec.Rsa.wordsAt, show List.range 4 = [0, 1, 2, 3] from rfl,
    List.map_cons, List.map_nil, Nat.mul_zero, BitVec.add_zero] at policyEq
  obtain ⟨word0, tail1⟩ := List.cons.inj policyEq
  obtain ⟨word1, tail2⟩ := List.cons.inj tail1
  obtain ⟨word2, _⟩ := List.cons.inj tail2
  have argsT : SearchAbi p t := {
    out := p0.symm.trans args.out
    width := p1.symm.trans args.width
    used := p2.symm.trans args.used
    bits := p3.symm.trans args.bits
    generator := p4.symm.trans args.generator
    tape := p5.symm.trans args.tape
    tapeLength := p6.symm.trans args.tapeLength
    base := p7.symm.trans args.base
    capacity := p8.symm.trans args.capacity
    trial := (symAddr_eq_iff.mp (symbols _ List.mem_cons_self)).symm.trans args.trial
    bytes := by
      rw [← p5, ← p6, args.tape, args.tapeLength] at byteEq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt p.c.tapeCount] at byteEq
      exact byteEq.symm.trans args.bytes
    control := p9.symm.trans args.control
    counter := word0.symm.trans args.counter
    widthPolicy := word1.symm.trans args.widthPolicy
    entropyPolicy := word2.symm.trans args.entropyPolicy }
  exact ((function_ct backend) _ _ _ _ _ _
    ⟨p, searchInput hs args, searchInput ht argsT, sp⟩ runS runT).1

theorem verified (backend : VG.Proof.Ffdh.Arm.ParameterBackend) :
    Verified target (VG.Impl.Ffdh.Arm.ParameterSearch.code (.call backend.candidateName backend.candidate))
      searchContract :=
  ⟨correct backend, constantTime backend, search_sat.imp fun _ h => h.1⟩

end VG.Proof.Ffdh.Arm.ParameterSearch
