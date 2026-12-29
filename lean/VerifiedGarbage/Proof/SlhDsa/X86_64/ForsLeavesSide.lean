module

-- separate module: the kernel's evaluation of the cleanup's side conditions, apart from the list of variants

public import VerifiedGarbage.Impl.SlhDsa.X86_64.Fors
public import VerifiedGarbage.Proof.Framework.X86_64.CalleeSide
public import VerifiedGarbage.Impl.Scrub.X86_64
import VerifiedGarbage.Proof.Framework.X86_64.ScrubCall
import VerifiedGarbage.Proof.SlhDsa.X86_64.ForsLeavesLit
import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.SlhDsa.X86_64.ForsLeavesLit
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.X86_64.Lit
meta import VerifiedGarbage.Proof.Framework.X86_64.ScrubCall

/-!
# SLH-DSA on x86-64: what the cleanup needs of the leaves of a subtree of FORS

As `WotsShakeSide.lean`, for `Fors.leaves` of each parameter set.
-/

@[expose] public section

namespace VG.Proof.SlhDsa.X86_64.Fors

open VG VG.X86_64 VG.X86_64.Scrub
open VG.Impl.Scrub.X86_64 (VecLevel)

variable {t4 : Prog isa}

theorem side_128s {v : VecLevel} (h : calleeSide t4 v.level 16 = true) (name : String) :
    calleeSide (Impl.SlhDsa.X86_64.Fors.leaves ⟨16, 35⟩ 12 name t4) v.level 24 = true := by
  have hf : Fill v.level (fun _ => 16) stub128s (Impl.SlhDsa.X86_64.Fors.leaves ⟨16, 35⟩ 12 name t4) := by fill_calls
  exact calleeSide_of_fill hf (by cases v <;> decide)
    (show stubCallee stub128s VecLevel.sse.level (fun _ => 16) 24 = true by lit_decide)

theorem side_128f {v : VecLevel} (h : calleeSide t4 v.level 16 = true) (name : String) :
    calleeSide (Impl.SlhDsa.X86_64.Fors.leaves ⟨16, 35⟩ 6 name t4) v.level 24 = true := by
  have hf : Fill v.level (fun _ => 16) stub128f (Impl.SlhDsa.X86_64.Fors.leaves ⟨16, 35⟩ 6 name t4) := by fill_calls
  exact calleeSide_of_fill hf (by cases v <;> decide)
    (show stubCallee stub128f VecLevel.sse.level (fun _ => 16) 24 = true by lit_decide)

theorem side_256s {v : VecLevel} (h : calleeSide t4 v.level 16 = true) (name : String) :
    calleeSide (Impl.SlhDsa.X86_64.Fors.leaves ⟨32, 67⟩ 14 name t4) v.level 24 = true := by
  have hf : Fill v.level (fun _ => 16) stub256s (Impl.SlhDsa.X86_64.Fors.leaves ⟨32, 67⟩ 14 name t4) := by fill_calls
  exact calleeSide_of_fill hf (by cases v <;> decide)
    (show stubCallee stub256s VecLevel.sse.level (fun _ => 16) 24 = true by lit_decide)

end VG.Proof.SlhDsa.X86_64.Fors
