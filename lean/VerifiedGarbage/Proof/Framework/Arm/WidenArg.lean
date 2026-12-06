module

public import VerifiedGarbage.Proof.Framework.WidenArg
public import VerifiedGarbage.Proof.Framework.Arm.Inline
public import VerifiedGarbage.Proof.Framework.Arm.CallF
import VerifiedGarbage.Proof.Framework.Arm.CallWipe
import VerifiedGarbage.Proof.Framework.Arm.StackScratch

/-!
# A longer array argument, on ARMv7

The calling convention `abi` with the regions of `regionModel`, as
`ArgRegions` needs them (`argRegions`): the arguments, the stack and what is
public do not depend on the regions a state permits. And what code changes
in memory: only its writable regions and the stack its contract reserves
(`frame_reserved`), which a contract's precondition puts above the end of
the address space (`sp_of_pre`).
-/

@[expose] public section

namespace VG.Arm

open VG.Arm.FrameStack

/-- `abi`'s arguments and stack with `regionModel`'s regions. -/
def argRegions : ArgRegions target abi where
  R := regionModel
  keep _ := []
  rd_split _ := (List.append_nil _).symm
  rd_with r _ _ := List.append_nil r
  wr_eq _ := rfl
  mem_eq _ := rfl
  args_with h _ _ _ := by simp only [abi] at h; split at h <;> cases h <;> rfl
  wf_with _ _ _ h := h
  reserved_with _ _ _ _ := rfl
  argArea_with _ _ _ _ := rfl
  pub_with _ _ _ _ h := h
  ret_with _ _ _ := rfl
  tret_with _ _ _ := rfl
  abi_with _ _ _ _ h := h

/-- A contract that reserves stack has it below the stack pointer. -/
theorem sp_of_pre {sig : Sig} {pre : Curry (sig.words abi.ptrBits) (Mem → Prop)} {post : sig.Post abi.ptrBits}
    {wa : Bool} {stack : Nat} {leak : Option (Curry (sig.words abi.ptrBits) (Mem → List Nat))} {s : State}
    (h : (sig.contract abi pre post wa stack leak).pre s) (hs : stack ≠ 0) : stack ≤ s.sp.toNat := by
  simp only [Sig.contract] at h
  split at h
  · exact h.elim
  · match stack, hs with
    | k + 1, _ => exact h.1.1

/-- Code whose frames use at most `stack` bytes, below a stack pointer at
least that high, changes memory only within its writable regions and the
stack `abi` reserves for it. -/
theorem frame_reserved {c : Prog isa} {stack : Nat} (hd : armStack c ≤ stack) {s s' : State}
    (hsp : stack ≤ s.sp.toNat) {t : List Leak} (he : Exec isa c s t s') :
    Frame (s.wr ++ abi.reserved stack s) s.mem s'.mem := by
  have h := Frame.belowA_mono (Exec.frameSp he (Nat.le_trans hd hsp)) hd hsp
  intro x hx
  refine h x fun r hr => ?_
  rcases List.mem_append.mp hr with hr | hr
  · exact hx r (List.mem_append_left _ hr)
  · simp only [List.mem_singleton] at hr; subst hr
    cases stack with
    | zero => intro hc; simp only [Region.Contains] at hc; omega
    | succ k =>
      rw [← stackBelow_belowA hsp _ (List.mem_singleton_self _)]
      exact hx _ (List.mem_append_right _ (List.mem_singleton_self _))

/-- `abi` passes a value for each argument. -/
theorem abi_args_length {ws : List Nat} {vals : State → List (BitVec 64)} (h : abi.args ws = some vals)
    (s : State) : (vals s).length = ws.length := by
  simp only [abi] at h
  split at h
  · cases h; rw [List.length_map, classify_length]
  · cases h

end VG.Arm
