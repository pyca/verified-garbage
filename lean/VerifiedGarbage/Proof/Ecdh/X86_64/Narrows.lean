module

public import VerifiedGarbage.Proof.Ecdh.Widen
public import VerifiedGarbage.TCB.X86_64.Target
public import VerifiedGarbage.Proof.Framework.X86_64.Inline

/-!
# What X86_64's calling convention keeps of a state whose regions change

For a working space longer or shorter than a proof's (`Proof/Ecdh/Widen.lean`,
`Proof/Ecdsa/Verify/Widen.lean`).
-/

@[expose] public section

namespace VG.Proof.Ecdh.X86_64

open VG VG.X86_64

/-- The calling convention keeps all but the writable regions of a state
that permits writing other regions. -/
theorem narrows : Proof.Ecdh.Narrows X86_64.abi (fun s r w => s.withRegions r w) (·.rd) where
  rd _ _ := rfl
  wr _ _ _ := rfl
  mem _ _ _ := rfl
  ret _ _ _ := rfl
  args ws f h s r w := by
    simp only [X86_64.abi] at h
    split at h
    · cases h; rfl
    · cases h; rfl
  len ws f h s := by
    simp only [X86_64.abi] at h
    split at h
    · cases h
      simp only [List.length_map, List.length_take, X86_64.argRegs, List.length_cons, List.length_nil] at *
      omega
    · cases h
      simp only [List.length_map, List.length_append, List.length_range, X86_64.argRegs, List.length_cons,
        List.length_nil] at *
      omega
  argArea _ _ _ _ := rfl
  reserved _ _ _ _ := rfl
  wf _ _ _ _ _ h := h
  pub _ _ _ _ _ _ h := h
  sym f h s r w := by
    simp only [X86_64.abi, Option.some.injEq] at h
    subst h
    rfl

end VG.Proof.Ecdh.X86_64
