module

-- separate module: the kernel's evaluation of the cleanup's side conditions, apart from the list of variants

public import VerifiedGarbage.Impl.SlhDsa.X86_64.WotsSha2
public import VerifiedGarbage.Proof.Framework.X86_64.CalleeSide
public import VerifiedGarbage.Impl.Scrub.X86_64
import VerifiedGarbage.Proof.Framework.X86_64.ScrubCall
import VerifiedGarbage.Proof.SlhDsa.X86_64.WotsSha2Lit
import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.SlhDsa.X86_64.WotsSha2Lit
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.X86_64.Lit
meta import VerifiedGarbage.Proof.Framework.X86_64.ScrubCall

/-!
# SLH-DSA (SHA2) on x86-64: what the cleanup needs of `wotsLeaves4`

Each implementation of `wotsLeaves4` for SHA2, over any `thash4` the cleanup
can take at a level, can be called by code whose cleanup is at that level
(`calleeSide`): its code is its code over a stub with the `thash4` where it
calls it (`Fill`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.X86_64.WotsSha2

open VG VG.X86_64 VG.X86_64.Scrub
open VG.Impl.SlhDsa.X86_64
open VG.Impl.SlhDsa.X86_64.WotsSha2
open VG.Impl.Scrub.X86_64 (VecLevel)

variable {t4 : Prog isa}

theorem side_seq {v : VecLevel} (h : calleeSide t4 v.level 16 = true) (name : String) :
    calleeSide (Wots.wotsLeaves4 ⟨16, 35⟩ name t4) v.level 24 = true := by
  have hf : Fill v.level (fun _ => 16) stubSeq (Wots.wotsLeaves4 ⟨16, 35⟩ name t4) := by fill_calls
  exact calleeSide_of_fill hf (by cases v <;> decide)
    (show stubCallee stubSeq VecLevel.sse.level (fun _ => 16) 24 = true by lit_decide)

theorem side_avx512 (h : calleeSide t4 VecLevel.evex.level 16 = true) (name : String) :
    calleeSide (avx512.wotsLeaves name t4) VecLevel.evex.level 24 = true := by
  have hf : Fill VecLevel.evex.level (fun _ => 16) stubAvx512 (avx512.wotsLeaves name t4) := by fill_calls
  exact calleeSide_of_fill hf (Nat.le_refl _)
    (show stubCallee stubAvx512 VecLevel.evex.level (fun _ => 16) 24 = true by lit_decide)

theorem side_avx2 (h : calleeSide t4 VecLevel.avx.level 16 = true) (name : String) :
    calleeSide (avx2.wotsLeaves name t4) VecLevel.avx.level 24 = true := by
  have hf : Fill VecLevel.avx.level (fun _ => 16) stubAvx2 (avx2.wotsLeaves name t4) := by fill_calls
  exact calleeSide_of_fill hf (Nat.le_refl _)
    (show stubCallee stubAvx2 VecLevel.avx.level (fun _ => 16) 24 = true by lit_decide)

end VG.Proof.SlhDsa.X86_64.WotsSha2
