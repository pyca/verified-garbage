module

public import VerifiedGarbage.Proof.Framework.WidenArg
public import VerifiedGarbage.Proof.Framework.X86_64.Inline
public import VerifiedGarbage.Proof.Framework.X86_64.Depth
import VerifiedGarbage.Proof.Framework.X86_64.Call
import VerifiedGarbage.Proof.Framework.X86_64.CallFrame

/-!
# A longer array argument, on x86-64

The calling convention `abi` with the regions of `regionModel`, as
`ArgRegions` needs them (`argRegions`): the arguments, the stack and what is
public do not depend on the regions a state permits. And what code that
never writes `rsp` changes in memory: only its writable regions and the
stack its contract reserves (`frame_reserved`).
-/

@[expose] public section

namespace VG.X86_64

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

/-- Code that never writes `rsp` and whose calls and frames use at most
`stack` bytes changes memory only within its writable regions and the stack
`abi` reserves for it. -/
theorem frame_reserved {c : Prog isa} (hc : SpSafe c) {stack : Nat} (hd : c.x86_64Depth ≤ stack)
    (hs : stack < 2 ^ 64) {s s' : State} {t : List Leak} (he : Exec isa c s t s') :
    Frame (s.wr ++ abi.reserved stack s) s.mem s'.mem := by
  have h := Frame.below_mono (Exec.stackFrame hc he (Nat.lt_of_le_of_lt hd hs)) hd hs
  refine Frame.sub h fun r hr => ?_
  rcases List.mem_append.mp hr with hr | hr
  · exact ⟨r, List.mem_append_left _ hr, fun _ h => h⟩
  · simp only [List.mem_singleton] at hr; subst hr
    cases stack with
    | zero =>
      refine ⟨_, List.mem_append_right _ (List.mem_cons_self ..), fun a ha => ?_⟩
      simp only [Region.Contains] at ha; omega
    | succ k =>
      exact ⟨_, List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_singleton_self _)),
        fun _ h => h⟩

/-- `abi` passes an argument in a register for each of at most six words. -/
theorem abi_args_length {ws : List Nat} {vals : State → List (BitVec 64)} (h : abi.args ws = some vals)
    (hl : ws.length ≤ 6) (s : State) : (vals s).length = ws.length := by
  simp only [abi] at h
  split at h
  · cases h; simp [argRegs]; omega
  · rename_i h'; exact absurd hl (by simpa [argRegs] using h')

end VG.X86_64
