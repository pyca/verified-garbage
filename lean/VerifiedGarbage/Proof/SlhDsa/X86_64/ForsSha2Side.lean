module

-- separate module: the kernel's evaluation of the cleanup's side conditions, apart from the list of variants

public import VerifiedGarbage.Impl.SlhDsa.X86_64.ForsSha2
public import VerifiedGarbage.Proof.Framework.X86_64.CalleeSide
public import VerifiedGarbage.Impl.Scrub.X86_64
import VerifiedGarbage.Proof.SlhDsa.X86_64.ForsSha2Lit
import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.SlhDsa.X86_64.ForsSha2Lit
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.X86_64.Lit

/-!
# SLH-DSA (SHA2) on x86-64: what the cleanup needs of the leaves of a subtree side by side

Each implementation of `Vec.fleaves` can be called by code whose cleanup is
at its level (`calleeSide`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.X86_64.WotsSha2.Lvs

open VG VG.X86_64 VG.X86_64.Scrub
open VG.Impl.SlhDsa.X86_64.WotsSha2
open VG.Impl.Scrub.X86_64 (VecLevel)

theorem side_avx512 : calleeSide avx512.fleaves VecLevel.evex.level 24 = true := by
  change calleeSide litAvx512 _ _ = true; lit_decide

theorem side_avx2 : calleeSide avx2.fleaves VecLevel.avx.level 24 = true := by
  change calleeSide litAvx2 _ _ = true; lit_decide

end VG.Proof.SlhDsa.X86_64.WotsSha2.Lvs
