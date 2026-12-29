module

-- separate module: the kernel's evaluation of the cleanup's side conditions, apart from the list of variants

public import VerifiedGarbage.Impl.SlhDsa.X86_64.VerifyChainsSha2
public import VerifiedGarbage.Impl.SlhDsa.X86_64.Sha2
public import VerifiedGarbage.Proof.Framework.X86_64.CalleeSide
public import VerifiedGarbage.Impl.Scrub.X86_64
import VerifiedGarbage.Proof.Framework.X86_64.ScrubCall
import VerifiedGarbage.Proof.SlhDsa.X86_64.VerifyChainsSha2Lit
import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.SlhDsa.X86_64.VerifyChainsSha2Lit
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.X86_64.Lit
meta import VerifiedGarbage.Proof.Framework.X86_64.ScrubCall

/-!
# SLH-DSA (SHA2) on x86-64: what the cleanup needs of a signature's chains

Each implementation of the chains of a signature's verification for SHA2 can
be called by code whose cleanup is at its level (`calleeSide`), the one with
`thash4` over any that the cleanup can take there (`Fill`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.X86_64.VerifyChainsSha2

open VG VG.X86_64 VG.X86_64.Scrub
open VG.Impl.SlhDsa.X86_64
open VG.Impl.SlhDsa.X86_64.WotsSha2
open VG.Impl.Scrub.X86_64 (VecLevel)

theorem side_chains4 {t4 : Prog isa} {v : VecLevel} (h : calleeSide t4 v.level 16 = true) (name : String) :
    calleeSide (Sha2.chains4 Spec.SlhDsa.sha2_128s name t4) v.level 24 = true := by
  have hf : Fill v.level (fun _ => 16) stub4 (Sha2.chains4 Spec.SlhDsa.sha2_128s name t4) := by fill_calls
  exact calleeSide_of_fill hf (by cases v <;> decide)
    (show stubCallee stub4 VecLevel.sse.level (fun _ => 16) 24 = true by lit_decide)

theorem side_avx512 : calleeSide avx512.vchains VecLevel.evex.level 24 = true := by
  change calleeSide litAvx512 _ _ = true; lit_decide

theorem side_avx2 : calleeSide avx2.vchains VecLevel.avx.level 24 = true := by
  change calleeSide litAvx2 _ _ = true; lit_decide

end VG.Proof.SlhDsa.X86_64.VerifyChainsSha2
