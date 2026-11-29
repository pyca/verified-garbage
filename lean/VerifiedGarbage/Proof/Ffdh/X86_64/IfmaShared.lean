module

public import VerifiedGarbage.Impl.Ffdh.X86_64.IfmaShared
public import VerifiedGarbage.Proof.Ffdh.X86_64.DomainScrub
public import VerifiedGarbage.Proof.Variants.MillerRabin.X86_64
public import VerifiedGarbage.Proof.Variants.FfdhExp.X86_64
import VerifiedGarbage.Proof.Framework.X86_64.CallRecut
import VerifiedGarbage.Proof.Framework.X86_64.Outline
import VerifiedGarbage.Proof.Ffdh.X86_64.CheckPublic.Verified
import VerifiedGarbage.Proof.Weierstrass.X86_64.CallVerified
import VerifiedGarbage.Proof.Bignum.X86_64.CallPost
import VerifiedGarbage.Proof.Framework.KernelRfl
import VerifiedGarbage.Proof.Framework.X86_64.ScrubProved
meta import VerifiedGarbage.Impl.Ffdh.X86_64.IfmaShared
meta import VerifiedGarbage.Proof.Framework.X86_64.ScrubProved
meta import VerifiedGarbage.Proof.Variants.MillerRabin.X86_64
meta import VerifiedGarbage.Proof.Variants.FfdhExp.X86_64

/-! # FFDH's domain operations with one IFMA exponentiation

The proofs of the operations with the exponentiation in place, all their
calls inlined, carry over (`Verified.recutContract`).
-/

-- separate module: the concrete cleanup certificates take longer than the registration to check

@[expose] public section

namespace VG.Proof.Ffdh.X86_64.IfmaShared

open VG VG.X86_64 VG.X86_64.Scrub VG.Impl.Scrub.X86_64 VG.Proof.Bignum.X86_64

abbrev arith := Variants.MillerRabin.X86_64.Adx.variant
abbrev ifma := Variants.FfdhExp.X86_64.ifma

theorem exchange_verified : Verified target (Impl.Ffdh.X86_64.IfmaShared.exchangeCode arith.mm)
    (Spec.Ffdh.exchangeContract abi 16) := by
  have hv := Exchange.exchangeInline_verified arith ifma
  refine Verified.recutContract (d := 2) (by lit_decide) (by lit_decide) (by kernel_rfl) (by decide) hv
    ((Contract.Implies.refl hv.2.2).stack16_abi (by
      sig_implies_sat [Spec.Ffdh.exchangeContract, Spec.Ffdh.exchangeSig, abi, argRegs, stackArgs_five, List.append_eq,
        Spec.Ffdh.pLenValid, Spec.Ffdh.domainLenValid]
        [Exchange.exSat, stackArg, stackArgAddr, Mem.readW, Mem.read] using Exchange.exSat))
    (fun _ h => Sig.clearN_of_pre h) (fun s b hv u hs hp => ?_) (fun _ _ _ _ h => Sig.rsp_of_pub h)
  have hw : s.wr = _ := (Exchange.ex_implies.pre s (Sig.pre_stack0_16_abi hs)).2.2.1
  have hb := Clear.wr_bytes (Sig.clearN_of_pre (d := 1) hs) (p := s.gpr .rdi) (n := (s.gpr .rsi).toNat)
    (by rw [hw]; simp) (Nat.le_of_lt (s.gpr .rsi).isLt)
  sig_post [Spec.Ffdh.exchangeContract, Spec.Ffdh.exchangeSig, abi, argRegs, stackArgs_five, List.append_eq] at hp ⊢
  intro h₁ h₂
  rw [written_overlay hb]
  exact hp h₁ h₂

theorem private_verified : Verified target (Impl.Ffdh.X86_64.IfmaShared.privateCode arith.mm)
    (Spec.Ffdh.checkPrivateContract abi 16) := by
  have hv := CheckPrivate.privateInline_verified arith ifma
  refine Verified.recutContract (d := 2) (by lit_decide) (by lit_decide) (by kernel_rfl) (by decide) hv
    ((Contract.Implies.refl hv.2.2).stack16_abi (by
      sig_implies_sat [Spec.Ffdh.checkPrivateContract, Spec.Ffdh.checkPrivateSig, abi, argRegs, stackArgs_three,
        List.append_eq, Spec.Ffdh.pLenValid, Spec.Ffdh.domainLenValid]
        [CheckPrivate.kpSat, stackArg, stackArgAddr, Mem.readW, Mem.read] using CheckPrivate.kpSat))
    (fun _ h => Sig.clearN_of_pre h) (fun s b hv u hs hp => ?_) (fun _ _ _ _ h => Sig.rsp_of_pub h)
  sig_post [Spec.Ffdh.checkPrivateContract, Spec.Ffdh.checkPrivateSig, abi, argRegs, stackArgs_three,
    List.append_eq] at hp ⊢
  exact hp

theorem derive_verified : Verified target (Impl.Ffdh.X86_64.IfmaShared.deriveCode arith.mm)
    (Spec.Ffdh.derivePublicContract abi 16) := by
  have hv := DerivePublic.deriveInline_verified arith ifma
  refine Verified.recutContract (d := 2) (by lit_decide) (by lit_decide) (by kernel_rfl) (by decide) hv
    ((Contract.Implies.refl hv.2.2).stack16_abi (by
      sig_implies_sat [Spec.Ffdh.derivePublicContract, Spec.Ffdh.derivePublicSig, abi, argRegs, stackArgs_three,
        List.append_eq, Spec.Ffdh.pLenValid, Spec.Ffdh.domainLenValid]
        [DerivePublic.dvSat, stackArg, stackArgAddr, Mem.readW, Mem.read] using DerivePublic.dvSat))
    (fun _ h => Sig.clearN_of_pre h) (fun s b hv u hs hp => ?_) (fun _ _ _ _ h => Sig.rsp_of_pub h)
  obtain ⟨-, -, hw, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hyl, -, -, -⟩ :=
    DerivePublic.dv_implies.pre s (Sig.pre_stack0_16_abi hs)
  have hy := Clear.wr_bytes (Sig.clearN_of_pre (d := 1) hs) (p := s.gpr .rdi) (n := (s.gpr .rsi).toNat)
    (by rw [hw]; simp) (Nat.le_of_lt (s.gpr .rsi).isLt)
  rw [hyl] at hy
  sig_post [Spec.Ffdh.derivePublicContract, Spec.Ffdh.derivePublicSig, abi, argRegs, stackArgs_three,
    List.append_eq, List.range, List.range.loop] at hp ⊢
  rw [bytesAt_overlay hy]
  exact hp

theorem public_verified : Verified target (Impl.Ffdh.X86_64.IfmaShared.publicCode arith.mm)
    (Spec.Ffdh.checkPublicContract abi 16) := by
  have hv := CheckPublic.publicInline_verified arith ifma
  refine Verified.recutContract (d := 2) (by lit_decide) (by lit_decide) (by kernel_rfl) (by decide) hv
    ((Contract.Implies.refl hv.2.2).stack16_abi (by
      sig_implies_sat [Spec.Ffdh.checkPublicContract, Spec.Ffdh.checkPublicSig, abi, argRegs, stackArgs_one,
        List.append_eq, Spec.Ffdh.pLenValid, Spec.Ffdh.domainLenValid]
        [CheckPublic.cpSat, stackArg, stackArgAddr, Mem.readW, Mem.read] using CheckPublic.cpSat))
    (fun _ h => Sig.clearN_of_pre h) (fun s b hv u hs hp => ?_) (fun _ _ _ _ h => Sig.rsp_of_pub h)
  sig_post [Spec.Ffdh.checkPublicContract, Spec.Ffdh.checkPublicSig, abi, argRegs, stackArgs_one, List.append_eq] at hp ⊢
  exact hp

theorem domain_verified : Verified target (Impl.Ffdh.X86_64.IfmaShared.domainCode arith.mm)
    (Spec.Ffdh.checkDomainContract (abi.withConsts Impl.Ffdh.X86_64.VettedValidation.tableConsts) 16) := by
  have hv := VettedValidation.verified arith ifma
  refine Verified.recutContract (d := 2) (by lit_decide) (by lit_decide) (by kernel_rfl) (by decide) hv
    ⟨fun _ h => Sig.pre_consts_mono (sig := Spec.Ffdh.checkDomainSig) (n := 8) (n' := 16)
      (post := fun _ _ _ _ _ _ _ _ => True) (by decide) (by decide)
      (by decide) (by decide) h, fun _ _ _ h => h,
      fun _ _ _ _ h => h, VettedValidation.sat16⟩
    (fun _ h => Sig.clearN_of_pre_consts (d := 1) h) (fun s b hv u hs hp => ?_)
    (fun _ _ _ _ h => Sig.rsp_of_pub (pub_consts.mp h).1)
  have hp : (Spec.Ffdh.checkDomainContract (abi.withConsts
      [(Impl.Ffdh.X86_64.VettedValidation.tableSym, Impl.Ffdh.VettedGroups.tableWords)]) 8).post s b := hp
  replace hp := post_consts.mp hp
  change (Spec.Ffdh.checkDomainContract (abi.withConsts
      [(Impl.Ffdh.X86_64.VettedValidation.tableSym, Impl.Ffdh.VettedGroups.tableWords)]) 16).post s _
  refine post_consts.mpr ?_
  sig_post [Spec.Ffdh.checkDomainContract, Spec.Ffdh.checkDomainSig, abi, argRegs, List.append_eq] at hp ⊢
  exact hp

public theorem exchange_scrubbed : VerifiedScrubbed target (Impl.Ffdh.X86_64.Fn.exchangeIfma arith.mm)
    (Spec.Ffdh.exchangeApi.contract abi 16) 32 :=
  verifiedScrubbedAll (api := Spec.Ffdh.exchangeApi)
    { code := Impl.Ffdh.X86_64.IfmaShared.exchangeCode arith.mm
      verified := exchange_verified } .evex (Proof.Ffdh.X86_64.Scrub.exchangeOut 16)

public theorem private_scrubbed : VerifiedScrubbed target (Impl.Ffdh.X86_64.Fn.checkPrivateIfma arith.mm)
    (Spec.Ffdh.checkPrivateApi.contract abi 16) 32 :=
  verifiedScrubbedAll (api := Spec.Ffdh.checkPrivateApi)
    { code := Impl.Ffdh.X86_64.IfmaShared.privateCode arith.mm
      verified := private_verified } .evex (Proof.Ffdh.X86_64.Scrub.checkPrivateOut 16)

public theorem derive_scrubbed : VerifiedScrubbed target (Impl.Ffdh.X86_64.Fn.derivePublicIfma arith.mm)
    (Spec.Ffdh.derivePublicApi.contract abi 16) 32 :=
  verifiedScrubbedAll (api := Spec.Ffdh.derivePublicApi)
    { code := Impl.Ffdh.X86_64.IfmaShared.deriveCode arith.mm
      verified := derive_verified } .evex (Proof.Ffdh.X86_64.Scrub.derivePublicOut 16)

public theorem public_scrubbed : VerifiedScrubbed target (Impl.Ffdh.X86_64.Fn.checkPublicIfma arith.mm)
    (Spec.Ffdh.checkPublicApi.contract abi 16) 32 :=
  verifiedScrubbedAll (api := Spec.Ffdh.checkPublicApi)
    { code := Impl.Ffdh.X86_64.IfmaShared.publicCode arith.mm
      verified := public_verified } .evex (Proof.Ffdh.X86_64.Scrub.checkPublicOut 16)

public theorem domain_scrubbed : VerifiedScrubbed target (Impl.Ffdh.X86_64.Fn.checkDomainIfma arith.mm)
    (Spec.Ffdh.checkDomainApi.contract (abi.withConsts Impl.Ffdh.X86_64.VettedValidation.tableConsts) 16) 32 :=
  verifiedScrubbedAll (api := Spec.Ffdh.checkDomainApi)
    { code := Impl.Ffdh.X86_64.IfmaShared.domainCode arith.mm
      verified := domain_verified } .evex
    (Proof.Ffdh.X86_64.Scrub.checkDomainOut 16 Impl.Ffdh.X86_64.VettedValidation.tableConsts)

end VG.Proof.Ffdh.X86_64.IfmaShared
