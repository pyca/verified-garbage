module

-- separate module: the kernel's evaluation of the cleanup's side conditions, apart from the list of variants

public import VerifiedGarbage.Impl.SlhDsa.X86_64.WotsShake
public import VerifiedGarbage.Proof.Framework.X86_64.CalleeSide
public import VerifiedGarbage.Impl.Scrub.X86_64
import VerifiedGarbage.Proof.Framework.X86_64.ScrubCall
import VerifiedGarbage.Proof.SlhDsa.X86_64.WotsShakeLit
import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.SlhDsa.X86_64.WotsShakeLit
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.X86_64.Lit
meta import VerifiedGarbage.Proof.Framework.X86_64.ScrubCall

/-!
# SLH-DSA (SHAKE) on x86-64: what the cleanup needs of `wotsLeaves8` and `wotsLeaves4`

As `WotsSha2Side.lean`, for the SHAKE parameter sets.
-/

@[expose] public section

namespace VG.Proof.SlhDsa.X86_64.WotsShake

open VG VG.X86_64 VG.X86_64.Scrub
open VG.Impl.SlhDsa.X86_64.WotsShake
open VG.Impl.Scrub.X86_64 (VecLevel)

variable {t4 : Prog isa}

theorem side16 (h : calleeSide t4 VecLevel.evex.level 16 = true) (name : String) :
    calleeSide (wotsLeaves8 ⟨16, 35⟩ name t4) VecLevel.evex.level 24 = true := by
  have hf : Fill VecLevel.evex.level (fun _ => 16) stub16 (wotsLeaves8 ⟨16, 35⟩ name t4) := by fill_calls
  exact calleeSide_of_fill hf (Nat.le_refl _)
    (show stubCallee stub16 VecLevel.evex.level (fun _ => 16) 24 = true by lit_decide)

theorem side32 (h : calleeSide t4 VecLevel.evex.level 16 = true) (name : String) :
    calleeSide (wotsLeaves8 ⟨32, 67⟩ name t4) VecLevel.evex.level 24 = true := by
  have hf : Fill VecLevel.evex.level (fun _ => 16) stub32 (wotsLeaves8 ⟨32, 67⟩ name t4) := by fill_calls
  exact calleeSide_of_fill hf (Nat.le_refl _)
    (show stubCallee stub32 VecLevel.evex.level (fun _ => 16) 24 = true by lit_decide)

theorem side_seq16 {v : VecLevel} (h : calleeSide t4 v.level 16 = true) (name : String) :
    calleeSide (Impl.SlhDsa.X86_64.Wots.wotsLeaves4 ⟨16, 35⟩ name t4) v.level 24 = true := by
  have hf : Fill v.level (fun _ => 16) stubSeq16 (Impl.SlhDsa.X86_64.Wots.wotsLeaves4 ⟨16, 35⟩ name t4) := by fill_calls
  exact calleeSide_of_fill hf (by cases v <;> decide)
    (show stubCallee stubSeq16 VecLevel.sse.level (fun _ => 16) 24 = true by lit_decide)

theorem side_seq32 {v : VecLevel} (h : calleeSide t4 v.level 16 = true) (name : String) :
    calleeSide (Impl.SlhDsa.X86_64.Wots.wotsLeaves4 ⟨32, 67⟩ name t4) v.level 24 = true := by
  have hf : Fill v.level (fun _ => 16) stubSeq32 (Impl.SlhDsa.X86_64.Wots.wotsLeaves4 ⟨32, 67⟩ name t4) := by fill_calls
  exact calleeSide_of_fill hf (by cases v <;> decide)
    (show stubCallee stubSeq32 VecLevel.sse.level (fun _ => 16) 24 = true by lit_decide)

end VG.Proof.SlhDsa.X86_64.WotsShake
