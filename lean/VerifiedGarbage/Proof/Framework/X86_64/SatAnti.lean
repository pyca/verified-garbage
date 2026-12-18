module

public import VerifiedGarbage.TCB.X86_64.Target

/-!
# A contract's precondition for less stack (x86-64)

A state that meets a `Sig.contract`'s precondition for some bytes of stack
below the stack pointer meets it for fewer (`pre_anti`): the frame that
saves `rbp` and copies a function's stack arguments
(`Impl.Save.X86_64.withSaveArgs`) needs its contract satisfiable for the
frame's stack, and its code's for less.
-/

@[expose] public section

namespace VG.X86_64

theorem stackBelow_contains_mono {sp x : Addr} {k k' : Nat} (hk : k ≤ k')
    (h : Region.Contains ⟨sp - BitVec.ofNat 64 k, k⟩ x 1) : Region.Contains ⟨sp - BitVec.ofNat 64 k', k'⟩ x 1 := by
  simp only [Region.Contains] at h ⊢
  have := sp.isLt
  bv_omega

/-- A state that meets a contract's precondition for `k'` bytes of stack
meets it for fewer: the stack below the stack pointer it reserves is less. -/
theorem pre_anti {sig : Sig} {pre : Curry (sig.words abi.ptrBits) (Mem → Prop)} {post : sig.Post abi.ptrBits}
    {wa : Bool} {leak : Option (Curry (sig.words abi.ptrBits) (Mem → List Nat))} {k k' : Nat} (hk : k ≤ k')
    {s : State} (h : (sig.contract abi pre post wa k' leak).pre s) : (sig.contract abi pre post wa k leak).pre s := by
  revert h
  simp only [Sig.contract]
  split
  · exact id
  · rintro ⟨hwf, hrd, hwr, hpw, hres, hb, hal⟩
    have hk' : k ≠ 0 → k' ≤ (s.gpr .rsp).toNat := by
      intro h0
      simp only [abi] at hwf
      split at hwf
      · split at hwf
        · omega
        · exact hwf
      · obtain ⟨hw, -⟩ := hwf
        split at hw
        · omega
        · exact hw
    refine ⟨?_, hrd, hwr, hpw, ?_, hb, hal⟩
    · simp only [abi] at hwf ⊢
      split
      · split
        · trivial
        · exact Nat.le_trans hk (hk' (by assumption))
      · rename_i hl
        simp only [hl, ↓reduceIte] at hwf
        refine ⟨?_, hwf.2⟩
        split
        · trivial
        · exact Nat.le_trans hk (hk' (by assumption))
    · intro r hr a ha
      simp only [abi, List.mem_cons] at hr
      rcases hr with rfl | hr
      · exact hres _ (List.mem_cons_self ..) a ha
      · cases k with
        | zero => simp [stackBelow] at hr
        | succ n =>
          simp only [stackBelow, List.mem_singleton] at hr
          subst hr
          cases k' with
          | zero => omega
          | succ m =>
            have := hres ⟨s.gpr .rsp - BitVec.ofNat 64 (m + 1), m + 1⟩ (by simp [abi, stackBelow]) a ha
            exact fun x hx => this x (stackBelow_contains_mono hk hx)

theorem sat_anti {sig : Sig} {pre : Curry (sig.words abi.ptrBits) (Mem → Prop)} {post : sig.Post abi.ptrBits}
    {wa : Bool} {leak : Option (Curry (sig.words abi.ptrBits) (Mem → List Nat))} {k k' : Nat} (hk : k ≤ k')
    (h : ∃ s, (sig.contract abi pre post wa k' leak).pre s) : ∃ s, (sig.contract abi pre post wa k leak).pre s :=
  let ⟨s, hs⟩ := h; ⟨s, pre_anti hk hs⟩

end VG.X86_64
