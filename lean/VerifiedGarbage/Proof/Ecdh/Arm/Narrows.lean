module

public import VerifiedGarbage.Proof.Ecdh.Widen
public import VerifiedGarbage.TCB.Arm.Target
public import VerifiedGarbage.Proof.Framework.Arm.Inline
import VerifiedGarbage.Proof.Framework.Arm.StackScratch

/-!
# What Arm's calling convention keeps of a state whose regions change

For a working space longer or shorter than a proof's (`Proof/Ecdh/Widen.lean`,
`Proof/Ecdsa/Verify/Widen.lean`).
-/

@[expose] public section

namespace VG.Proof.Ecdh.Arm

open VG VG.Arm

/-- The calling convention keeps all but the writable regions of a state
that permits writing other regions. -/
theorem narrows : Proof.Ecdh.Narrows Arm.abi (fun s r w => s.withRegions r w) (·.rd) where
  rd _ _ := rfl
  wr _ _ _ := rfl
  mem _ _ _ := rfl
  ret _ _ _ := rfl
  args ws f h s r w := by
    simp only [Arm.abi] at h
    split at h
    · cases h; rfl
    · cases h
  len ws f h s := by
    simp only [Arm.abi] at h
    split at h
    · cases h
      simp only [List.length_map, classify_length]
    · cases h
  argArea _ _ _ _ := rfl
  reserved _ _ _ _ := rfl
  wf _ _ _ _ _ h := h
  pub _ _ _ _ _ _ h := h
  sym f h s r w := by
    simp only [Arm.abi, Option.some.injEq] at h
    subst h
    rfl

end VG.Proof.Ecdh.Arm
