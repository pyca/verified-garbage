module

public import VerifiedGarbage.Proof.Framework.AArch64.ResidueFrame

/-!
# What a function leaves in its registers, through calls (AArch64)

`rtaintCalls` is `rtaintCT` (`ResidueCT.lean`) through calls, for code without
stack frames. A call keeps memory and the vector registers, and installs
public unknowns in `x16`, `x17`, `x30` and the flags (`RTaintF.callT`).
-/

@[expose] public section

namespace VG.AArch64

/-- `rtaintCT` through calls. -/
def rtaintCalls : VG.TaintCT isa :=
  { rtaintCT with
    call := fun τ => some (RTaintF.callT (τ, [])).1
    call_sound := by
      intro τ τ' s₁ s₂ t₁ t₂ ha hs e₁ e₂ _
      obtain rfl := Option.some.inj hs
      exact (RTaintF.agree_call
        (show RTaintB.Agree (τ, []) s₁ s₂ from
          ⟨ha, (fun _ h => nomatch h), (fun _ h => nomatch h)⟩) e₁ e₂).1
    ret := fun τ => some τ
    ret_sound := by
      intro τ τ' a₁ a₂ b₁ b₂ c₁ c₂ ha hs e₁ e₂ _
      obtain rfl := Option.some.inj hs
      obtain rfl := ret_eq e₁
      obtain rfl := ret_eq e₂
      exact ha }

kernel_fn VG.TaintCT.check rtaintCalls

namespace RTaintCalls

/-- Code verified against its contract, whose analysis (`rtaintCalls`) from
everything public ends in `RTaintCT.donePres r`, returns without secret
residue, with an `r`-bit result. -/
theorem noResidue_of_verified {c : Prog isa} {k : Contract isa} {r : Nat}
    (hv : Verified target c k)
    (h : ∃ hc, (rtaintCalls.check RTaintL.init c hc).any (RTaintCT.donePres r) = true) :
    NoResidue c k r := by
  intro s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ hp ho hu _ e₁ e₂
  obtain ⟨hc, h⟩ := h
  cases hτ : rtaintCalls.check RTaintL.init c hc with
  | none => rw [hτ] at h; cases h
  | some τ' =>
    rw [hτ] at h
    obtain ⟨_, u₁, f₁, hp₁, -⟩ := hv.1 s₁ h₁
    obtain ⟨_, u₂, f₂, hp₂, -⟩ := hv.1 s₂ h₂
    obtain ⟨-, rfl⟩ := Exec.det e₁ f₁
    obtain ⟨-, rfl⟩ := Exec.det e₂ f₂
    exact RTaintCT.outside_of_donePres
      (TaintCT.agree_of_check hv.2.1 hτ h₁ h₂ hp (RTaintL.agree_init ho hu) e₁ e₂) h ho hp₁ hp₂

end RTaintCalls

end VG.AArch64
