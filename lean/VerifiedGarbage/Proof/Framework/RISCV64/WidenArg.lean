module

public import VerifiedGarbage.Proof.Framework.WidenArg
public import VerifiedGarbage.Proof.Framework.RISCV64.RelCT
public import VerifiedGarbage.Proof.Framework.RISCV64.Scrub

/-!
# A longer array argument, on RISC-V

The calling convention `abi` with the regions of `regionModel`, as
`ArgRegions` needs them (`argRegions`): the arguments, the stack and what is
public do not depend on the regions a state permits. And what code changes
in memory: only its writable regions and the stack its contract reserves
(`frame_reserved`).
-/

@[expose] public section

namespace VG.RISCV64

/-- `abi`'s arguments and stack with `regionModel`'s regions. -/
def argRegions : ArgRegions target abi where
  R := regionModel
  keep _ := []
  rd_split _ := (List.append_nil _).symm
  rd_with r _ _ := List.append_nil r
  wr_eq _ := rfl
  mem_eq _ := rfl
  args_with h _ _ _ := by
    simp only [abi] at h
    split at h
    · cases h; rfl
    · split at h
      · cases h; rfl
      · cases h
  wf_with _ _ _ h := h
  reserved_with _ _ _ _ := rfl
  argArea_with _ _ _ _ := rfl
  pub_with _ _ _ _ h := h
  ret_with _ _ _ := rfl
  tret_with _ _ _ := rfl
  abi_with _ _ _ _ h := h

/-- Code whose frames use at most `stack` bytes changes memory only within
its writable regions and the stack `abi` reserves for it. -/
theorem frame_reserved {c : Prog isa} {stack : Nat} (hd : c.riscv64Depth ≤ stack)
    (hs : stack < 2 ^ 64) {s s' : State} {t : List Leak} (he : Exec isa c s t s') :
    Frame (s.wr ++ abi.reserved stack s) s.mem s'.mem := by
  have h := Frame.below_mono (Scrub.Exec.stackFrame he (Nat.lt_of_le_of_lt hd hs)) hd hs
  intro x hx
  refine h x fun r hr => ?_
  rcases List.mem_append.mp hr with hr | hr
  · exact hx r (List.mem_append_left _ hr)
  · simp only [List.mem_singleton] at hr; subst hr
    cases stack with
    | zero => intro hc; simp only [Region.Contains] at hc; omega
    | succ k => exact hx _ (List.mem_append_right _ (List.mem_singleton_self _))

/-- `abi` passes an argument in a register for each of at most eight words. -/
theorem abi_args_length {ws : List Nat} {vals : State → List (BitVec 64)} (h : abi.args ws = some vals)
    (hl : ws.length ≤ 8) (s : State) : (vals s).length = ws.length := by
  simp only [abi] at h
  split at h
  · cases h; simp [argRegs]; omega
  · rename_i h'; exact absurd hl (by simpa [argRegs] using h')

end VG.RISCV64
