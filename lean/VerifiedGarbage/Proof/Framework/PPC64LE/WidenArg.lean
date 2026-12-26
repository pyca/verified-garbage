module

public import VerifiedGarbage.Proof.Framework.WidenArg
public import VerifiedGarbage.Proof.Framework.PPC64LE.RelCT
public import VerifiedGarbage.Proof.Framework.PPC64LE.CallAny
public import VerifiedGarbage.Proof.Framework.PPC64LE.ScrubProved

/-!
# A longer array argument, on PPC64LE

The calling convention `abi` with the regions of `regionModel`, as
`ArgRegions` needs them (`argRegions`): the arguments, the stack and what is
public do not depend on the regions a state permits. And what code changes
in memory: only its writable regions and the stack its contract reserves
(`frame_reserved`), as deep as the cleanup's side condition says its frames
go (`depth_of_scrubSide`).
-/

@[expose] public section

namespace VG.PPC64LE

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

/-- `sdepth` is the depth the cleanup counts. -/
theorem sdepth_eq : ∀ c : Prog isa, sdepth c = c.ppc64leDepth
  | .block _ => rfl
  | .seq a b => by simp only [sdepth, Code.ppc64leDepth, sdepth_eq a, sdepth_eq b]
  | .ite _ t e => by simp only [sdepth, Code.ppc64leDepth, sdepth_eq t, sdepth_eq e]
  | .loop b _ => by simp only [sdepth, Code.ppc64leDepth, sdepth_eq b]
  | .call _ b => by simp only [sdepth, Code.ppc64leDepth, sdepth_eq b]
  | .frame i b _ => by
    simp only [sdepth, Code.ppc64leDepth, sdepth_eq b, Nat.add_comm]
    cases i <;> rfl
  | .icall _ _ b n => by simp only [sdepth, Code.ppc64leDepth, sdepth_eq b, sdepth_eq n]

/-- The cleanup's side condition states the code's depth. -/
theorem depth_of_scrubSide {c : Prog isa} {d rb : Nat} {cl : Impl.Scrub.PPC64LE.Clear} {ts : List (String × List FnTable)}
    (h : Scrub.scrubSide c d rb cl ts = true) : c.ppc64leDepth = d := by
  simp only [Scrub.scrubSide, Bool.and_eq_true, Nat.beq_eq] at h
  rw [← Scrub.depthK_eq]; exact h.1.1.1.1.1.1

/-- Code whose frames use at most `stack` bytes changes memory only within
its writable regions and the stack `abi` reserves for it. -/
theorem frame_reserved {c : Prog isa} {stack : Nat} (hd : c.ppc64leDepth ≤ stack)
    (hs : stack < 2 ^ 64) {s s' : State} {t : List Leak} (he : Exec isa c s t s') :
    Frame (s.wr ++ abi.reserved stack s) s.mem s'.mem := by
  rw [← sdepth_eq] at hd
  have h := Frame.below_mono (Exec.frameAny he (Nat.lt_of_le_of_lt hd hs)) hd hs
  intro x hx
  refine h x fun r hr => ?_
  rcases List.mem_append.mp hr with hr | hr
  · exact hx r (List.mem_append_left _ hr)
  · simp only [List.mem_singleton] at hr; subst hr
    cases stack with
    | zero => intro hc; simp only [Region.Contains] at hc; omega
    | succ k => exact hx _ (List.mem_append_right _ (show _ ∈ stackBelow s.sp (k + 1) ++ [_] from
        List.mem_append_left _ (List.mem_singleton_self _)))

/-- `abi` passes an argument in a register for each of at most eight words. -/
theorem abi_args_length {ws : List Nat} {vals : State → List (BitVec 64)} (h : abi.args ws = some vals)
    (hl : ws.length ≤ 8) (s : State) : (vals s).length = ws.length := by
  simp only [abi] at h
  split at h
  · cases h; simp [argRegs]; omega
  · rename_i h'; exact absurd hl (by simpa [argRegs] using h')

end VG.PPC64LE
