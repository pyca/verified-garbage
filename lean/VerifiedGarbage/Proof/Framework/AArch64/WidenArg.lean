module

public import VerifiedGarbage.Proof.Framework.WidenArg
public import VerifiedGarbage.Proof.Framework.AArch64.Inline
public import VerifiedGarbage.Proof.Framework.AArch64.Depth
import VerifiedGarbage.Proof.Framework.AArch64.Call

/-!
# A longer array argument, on AArch64

The calling convention with tables of constants, `abi.withConsts`, with the
regions of `regionModel`, as `ArgRegions` needs them (`argRegionsConsts`):
narrowing keeps the tables' regions, the last the state may read, and
changes nothing else the convention reads. And what code changes in memory:
only its writable regions and the stack its contract reserves
(`frame_reserved`).
-/

@[expose] public section

namespace VG.AArch64

/-- The tables' regions are as many as the tables. -/
theorem keep_length {cs : List (String × List (BitVec 64))} {ws : List Nat} {n : Nat} {s : State}
    (h : (abi.withConsts cs).wf ws n s) (hc : cs ≠ []) :
    (s.rd.drop (s.rd.length - cs.length)).length = cs.length := by
  match cs, hc with
  | c₀ :: cs, _ => exact (congrArg List.length h.2.1).trans (List.length_map _)

/-- `abi.withConsts`'s arguments and stack with `regionModel`'s regions. -/
def argRegionsConsts (c₀ : String × List (BitVec 64)) (cs : List (String × List (BitVec 64))) :
    ArgRegions target (abi.withConsts (c₀ :: cs)) where
  R := regionModel
  keep s := s.rd.drop (s.rd.length - (c₀ :: cs).length)
  rd_split s := (List.take_append_drop _ _).symm
  rd_with {_ _ s} r w h := by
    have hk := keep_length h (List.cons_ne_nil c₀ cs)
    show (r ++ s.rd.drop (s.rd.length - (c₀ :: cs).length)).take
      ((r ++ s.rd.drop (s.rd.length - (c₀ :: cs).length)).length - (c₀ :: cs).length) = r
    rw [List.length_append, hk, Nat.add_sub_cancel]
    exact List.take_left' rfl
  wr_eq _ := rfl
  mem_eq _ := rfl
  args_with h _ _ _ := by
    simp only [Abi.withConsts, abi] at h
    split at h
    · cases h; rfl
    · split at h
      · cases h; rfl
      · split at h
        · cases h; rfl
        · cases h
  wf_with {_ _ s} r w hw h := by
    have hk := keep_length h (List.cons_ne_nil c₀ cs)
    refine ⟨h.1, ?_, h.2.2.1, fun t ht => ?_, h.2.2.2.2⟩
    · show (r ++ s.rd.drop (s.rd.length - (c₀ :: cs).length)).drop
        ((r ++ s.rd.drop (s.rd.length - (c₀ :: cs).length)).length - (c₀ :: cs).length) = _
      rw [List.length_append, hk, Nat.add_sub_cancel, List.drop_left' rfl]
      exact h.2.1
    · obtain ⟨hb, hw', hr⟩ := h.2.2.2.1 t ht
      exact ⟨hb, disjoint_of_prefixes hw hw', hr⟩
  reserved_with _ _ _ _ := rfl
  argArea_with _ _ _ _ := rfl
  pub_with _ _ _ _ h := h
  ret_with _ _ _ := rfl
  tret_with _ _ _ := rfl
  abi_with _ _ _ _ h := h

/-- Code whose frames use at most `stack` bytes changes memory only within
its writable regions and the stack `abi` reserves for it. -/
theorem frame_reserved {c : Prog isa} {stack : Nat} (hd : 16 * c.aarch64Depth ≤ stack)
    (hs : stack < 2 ^ 64) {s s' : State} {t : List Leak} (he : Exec isa c s t s') :
    Frame (s.wr ++ abi.reserved stack s) s.mem s'.mem := by
  have h := Frame.below_mono (Exec.frameSp he (Nat.lt_of_le_of_lt hd hs)) hd hs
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

end VG.AArch64
