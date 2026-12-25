module

public import VerifiedGarbage.Impl.Ffdh.X86_64.SharedR2
public import VerifiedGarbage.Proof.Ffdh.X86_64.DomainScrub
public import VerifiedGarbage.Proof.Ffdh.X86_64.RoundScrub
public import VerifiedGarbage.Proof.Variants.MillerRabin.X86_64.Base
public import VerifiedGarbage.Proof.Variants.FfdhExp.X86_64
import VerifiedGarbage.Proof.Framework.KernelRfl
import VerifiedGarbage.Proof.Framework.X86_64.CallInlineN
import VerifiedGarbage.Proof.Framework.X86_64.CallRecut
import VerifiedGarbage.Proof.Ffdh.X86_64.ScalarPower
import VerifiedGarbage.Proof.Ffdh.X86_64.Cached.PrecomputeVerified
import VerifiedGarbage.Proof.Ffdh.X86_64.CheckPublic.Verified
import VerifiedGarbage.Proof.Bignum.X86_64.CallPost
import VerifiedGarbage.Proof.Framework.X86_64.ScrubProved
import VerifiedGarbage.Proof.Framework.X86_64.GoForwardConsts
import VerifiedGarbage.Proof.Ffdh.Local
meta import VerifiedGarbage.Impl.Ffdh.X86_64.SharedR2
meta import VerifiedGarbage.Proof.Framework.X86_64.ScrubProved
meta import VerifiedGarbage.Proof.Variants.MillerRabin.X86_64.Base
meta import VerifiedGarbage.Proof.Variants.FfdhExp.X86_64

/-! # FFDH with a shared scalar precomputation

The existing functional and constant-time proofs cover the inlined
code. The precomputation's calls of `vg_rsa_mont_mul` are two deep, so
the functions take 16 bytes of stack, which the cleanup wipes.
-/

-- separate module: the concrete cleanup certificates take longer than the registration to check

@[expose] public section

namespace VG.Proof.Ffdh.X86_64.SharedR2

open VG VG.X86_64 VG.X86_64.Scrub VG.Impl.Scrub.X86_64 VG.Proof.Bignum.X86_64

private abbrev arith := Variants.MillerRabin.X86_64.Base.variant
abbrev expBase := Variants.FfdhExp.X86_64.base

/-- The precomputation's contract, with 16 bytes of stack. -/
theorem pc_implies16 : Cached.pcContract.Implies
    (Spec.Ffdh.generationPrecomputeContract (abi.withConsts Impl.Ffdh.X86_64.VettedValidation.tableConsts) 16) where
  pre s h := by
    obtain ⟨hp, hc⟩ := pre_consts.mp (Sig.pre_stack0_16 h)
    exact ⟨Cached.pc_pre0 hp, hc⟩
  post _ _ _ h := post_consts.mpr (Cached.pc_post0 h)
  pub _ _ _ _ h := ⟨Cached.pc_pub0 (pub_consts.mp h).1, (pub_consts.mp h).2 _ List.mem_cons_self⟩
  sat := Cached.precompute_sat16

theorem precompute_code_verified : Verified target Impl.Ffdh.X86_64.SharedR2.precompute
    (Spec.Ffdh.generationPrecomputeContract (abi.withConsts Impl.Ffdh.X86_64.VettedValidation.tableConsts) 16) := by
  have hv := Cached.precomputeInline_verified arith
  have hc : Impl.Ffdh.X86_64.SharedR2.precompute.InlineOkN 2 = true := by lit_decide
  have he : Impl.Ffdh.X86_64.SharedR2.precompute.inlineAll = Cached.precomputeInline arith := by kernel_rfl
  refine Verified.recutContract (d := 2) (he ▸ ScalarPower.okN_inlineAll hc) hc
    (he.trans (by rw [← he, ScalarPower.inlineAll_inlineAll hc])) (by decide) hv pc_implies16
    (fun _ h => Sig.clearN_of_pre_consts (d := 1) h) (fun s b hv u hs hp => ?_)
    (fun s₁ s₂ h₁ h₂ hp => (pc_implies16.pub s₁ s₂ h₁ h₂ hp).1.1)
  have hcl := Sig.clearN_of_pre_consts (d := 1) hs
  obtain ⟨hpre, _⟩ := pc_implies16.pre s hs
  obtain ⟨_, _, hwr, _, _, _, _, _, nc, _⟩ := hpre
  refine pc_implies16.post s _ hs ?_
  obtain ⟨hr, hw⟩ := hp
  simp only [stripConsts_gpr] at nc
  refine ⟨hr, ?_⟩
  change _ = some (Spec.Rsa.wordsAt (overlay _ hv b.mem) (s.gpr .rdi) (s.gpr .rsi).toNat)
  rw [VG.Proof.Bignum.X86_64.wordsAt_overlay fun i hi => VG.Proof.Bignum.X86_64.Clear.wr_miss hcl
    (p := s.gpr .rdi) (n := (s.gpr .rsi).toNat * 8)
    (by change _ ∈ (stripConsts VG.Impl.Ffdh.X86_64.VettedValidation.tableConsts s).wr; rw [hwr]; simp)
    (by omega_using [nc]) (by omega_using [hi])]
  exact hw

/-- `precomputeSharedR2`, as emitted: its code called through a forwarding
call inside a frame record in Go's shape, then its cleanup
(`goVerifiedScrubbedForwardConstsSideE`), with 16 bytes of stack for the
code, 24 for the call and 16 for the record. -/
theorem precompute_verified :
    VerifiedScrubbed target Impl.Ffdh.X86_64.Fn.precomputeSharedR2
      (Spec.Ffdh.generationPrecomputeApi.contract (abi.withConsts Impl.Ffdh.X86_64.VettedValidation.tableConsts) 48) 32 := by
  obtain ⟨pre, post, wa, leak, hK, hL⟩ :=
    Proof.Ffdh.generationPrecompute_local (abi.withConsts Impl.Ffdh.X86_64.VettedValidation.tableConsts)
  dsimp only at hK
  have hv := precompute_code_verified
  have hsat := Cached.precompute_sat48
  show VerifiedScrubbed target _ (Spec.Ffdh.generationPrecomputeContract
    (abi.withConsts Impl.Ffdh.X86_64.VettedValidation.tableConsts) (16 + 8 + 8 + 16)) 32
  rw [hK] at hv hsat ⊢
  exact goVerifiedScrubbedForwardConstsSideE (lm := loopMin) (stack := 16) (bytes := 8) .sse hv
    (by decide) (by decide) ⟨by decide, by decide, by decide⟩ (by sp_safe) (by lit_decide) hL hsat (by lit_decide)

theorem public_code_verified : Verified target
    (Impl.Ffdh.X86_64.SharedR2.publicCode (expBase.code Impl.Ffdh.X86_64.SharedR2.mul))
    (Spec.Ffdh.checkPublicContract abi 16) := by
  have hv := CheckPublic.publicInline_verified arith expBase
  have hc : (Impl.Ffdh.X86_64.SharedR2.publicCode (expBase.code Impl.Ffdh.X86_64.SharedR2.mul)).InlineOkN 2 = true := by
    lit_decide
  have he : (Impl.Ffdh.X86_64.SharedR2.publicCode (expBase.code Impl.Ffdh.X86_64.SharedR2.mul)).inlineAll =
      CheckPublic.publicInline arith expBase := by kernel_rfl
  refine Verified.recutContract (d := 2) (he ▸ ScalarPower.okN_inlineAll hc) hc
    (he.trans (by rw [← he, ScalarPower.inlineAll_inlineAll hc])) (by decide) hv
    ((Contract.Implies.refl hv.2.2).stack16_abi (by
      sig_implies_sat [Spec.Ffdh.checkPublicContract, Spec.Ffdh.checkPublicSig, abi, argRegs, CheckPublic.stackArgs_one,
        List.append_eq, Spec.Ffdh.pLenValid, Spec.Ffdh.domainLenValid]
        [CheckPublic.cpSat, stackArg, stackArgAddr, Mem.readW, Mem.read] using CheckPublic.cpSat))
    (fun _ h => Sig.clearN_of_pre h) (fun s b hv u hs hp => ?_) (fun _ _ _ _ h => Sig.rsp_of_pub h)
  sig_post [Spec.Ffdh.checkPublicContract, Spec.Ffdh.checkPublicSig, abi, argRegs, CheckPublic.stackArgs_one,
    List.append_eq] at hp ⊢
  exact hp

/-- `checkPublicSharedR2` over the base exponentiation, as emitted: its code called through a
forwarding call inside a frame record in Go's shape, then its cleanup
(`goVerifiedScrubbedForwardSideK`). -/
theorem publicBase_verified :
    VerifiedScrubbed target (Impl.Ffdh.X86_64.Fn.checkPublicSharedR2 (expBase.code Impl.Ffdh.X86_64.SharedR2.mul))
      (Spec.Ffdh.checkPublicContract abi 48) 32 :=
  goVerifiedScrubbedForwardSideK (stack := 16) (bytes := 8) .sse DomainScrub.checkPublic_fwd public_code_verified
    (by decide) (by decide) ⟨by decide, by decide, by decide⟩ (by sp_safe) (by lit_decide)
    DomainScrub.public_sat48 (by lit_decide)

end VG.Proof.Ffdh.X86_64.SharedR2
