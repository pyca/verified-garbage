module

public import VerifiedGarbage.Proof.Framework.WidenArg
public import VerifiedGarbage.Proof.Framework.X86.Inline
public import VerifiedGarbage.Proof.Framework.X86.Call
import VerifiedGarbage.Proof.Framework.Omega

/-!
# A longer array argument, on x86

The calling convention `abi` with the regions of `regionModel`, as
`ArgRegions` needs them (`argRegions`): the arguments, which it reads from
the stack, the stack and what is public do not depend on the regions a
state permits. And what code that never writes `esp` changes in memory: only
its writable regions and the stack its contract reserves
(`frame_reserved`), which a contract's precondition puts above the end of
the address space (`sp_of_pre`).
-/

@[expose] public section

namespace VG.X86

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
    (h : (sig.contract abi pre post wa stack leak).pre s) (hs : stack ≠ 0) : stack ≤ (s.gpr .esp).toNat := by
  simp only [Sig.contract] at h
  split at h
  · exact h.elim
  · match stack, hs with
    | k + 1, _ => exact h.1.1

/-- Code that never writes `esp` and whose calls and frames use at most
`stack` bytes, below a stack pointer at least that high, changes memory only
within its writable regions and the stack `abi` reserves for it. -/
theorem frame_reserved {c : Prog isa} (hc : NoSp c) {stack : Nat} (hd : stackUse c ≤ stack) {s s' : State}
    (hsp : stack ≤ (s.gpr .esp).toNat) {t : List Leak} (he : Exec isa c s t s') :
    Frame (s.wr ++ abi.reserved stack s) s.mem s'.mem := by
  have h := Frame.below_mono (Exec.frameSp he hc (Nat.le_trans hd hsp)) hd hsp
  intro x hx
  refine h x fun r hr => ?_
  rcases List.mem_append.mp hr with hr | hr
  · exact hx r (List.mem_append_left _ hr)
  · simp only [List.mem_singleton] at hr; subst hr
    cases stack with
    | zero => intro hc; simp only [Region.Contains] at hc; omega
    | succ k =>
      have e : (s.gpr .esp - BitVec.ofNat 32 (k + 1)).setWidth 64 =
          (s.gpr .esp).setWidth 64 - BitVec.ofNat 64 (k + 1) := by
        apply BitVec.eq_of_toNat_eq
        have := (s.gpr .esp).isLt
        simp only [BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (a := k + 1) (by omega_using [hsp]), Nat.mod_eq_of_lt (a := k + 1) (by omega_using [hsp]),
          Nat.mod_eq_of_lt (a := (s.gpr .esp).toNat) (by omega_using [])]
        omega_using [hsp]
      refine hx _ (List.mem_append_right _ (List.mem_cons_of_mem _ ?_))
      show below (s.gpr .esp) (k + 1) ∈ [⟨(s.gpr .esp).setWidth 64 - BitVec.ofNat 64 (k + 1), k + 1⟩]
      rw [List.mem_singleton]
      exact congrArg (Region.mk · (k + 1)) e

/-- `abi` passes a value for each argument. -/
theorem abi_args_length {ws : List Nat} {vals : State → List (BitVec 64)} (h : abi.args ws = some vals)
    (s : State) : (vals s).length = (ws.zip (argSlots ws 0)).length := by
  simp only [abi] at h
  split at h
  · cases h; rw [List.length_map]
  · cases h

end VG.X86
