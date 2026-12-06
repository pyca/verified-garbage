module

public import VerifiedGarbage.Proof.Ecdh.Widen
public import VerifiedGarbage.TCB.AArch64.Target
public import VerifiedGarbage.Proof.Framework.AArch64.Inline

/-!
# What AArch64's calling convention keeps of a state whose regions change

For a working space longer or shorter than a proof's (`Proof/Ecdh/Widen.lean`,
`Proof/Ecdsa/Verify/Widen.lean`).
-/

@[expose] public section

namespace VG.Proof.Ecdh.AArch64

open VG VG.AArch64

/-- AArch64's calling convention reads nothing of the regions a state
permits but the regions themselves. -/
theorem narrows : Proof.Ecdh.Narrows AArch64.abi (fun s r w => s.withRegions r w) (·.rd) where
  rd _ _ := rfl
  wr _ _ _ := rfl
  mem _ _ _ := rfl
  ret _ _ _ := rfl
  args ws f h s r w := by
    simp only [AArch64.abi] at h
    split at h
    · cases h; rfl
    split at h
    · cases h; rfl
    split at h
    · cases h; rfl
    · cases h
  len ws f h s := by
    simp only [AArch64.abi] at h
    split at h
    · cases h
      simp only [List.length_map, List.length_take, AArch64.argRegs, List.length_cons, List.length_nil] at *
      omega
    split at h
    · cases h
      simp only [List.length_map, List.length_append, List.length_range, AArch64.argRegs, List.length_cons,
        List.length_nil] at *
      omega
    split at h
    · cases h
      simp only [List.length_map, List.length_append, List.length_range, AArch64.argRegs, List.length_cons,
        List.length_nil] at *
      omega
    · cases h
  argArea _ _ _ _ := rfl
  reserved _ _ _ _ := rfl
  wf _ _ _ _ _ h := h
  pub _ _ _ _ _ _ h := h
  sym f h s r w := by
    simp only [AArch64.abi, Option.some.injEq] at h
    subst h
    rfl

end VG.Proof.Ecdh.AArch64
