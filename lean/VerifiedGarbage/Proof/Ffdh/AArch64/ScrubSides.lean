module

public import VerifiedGarbage.Proof.Ffdh.ParameterPublic
public import VerifiedGarbage.Proof.Ffdh.AArch64.Scrub
public import VerifiedGarbage.Proof.Ffdh.AArch64.Cached.Instances
public import VerifiedGarbage.Proof.Ffdh.AArch64.CheckPublic.Verified
public import VerifiedGarbage.Proof.Ffdh.AArch64.Exchange.Verified
public import VerifiedGarbage.Proof.Ffdh.AArch64.CheckPrivate.Verified
public import VerifiedGarbage.Proof.Ffdh.AArch64.Derive.Verified
public import VerifiedGarbage.Proof.Bignum.AArch64.CrtWindowBase
public import VerifiedGarbage.Proof.Bignum.AArch64.CrtWindowVectorGuard
public import VerifiedGarbage.Proof.Bignum.AArch64.Mont
public import VerifiedGarbage.Proof.Ffdh.AArch64.KeyGeneration.Init
public import VerifiedGarbage.Proof.Ffdh.AArch64.Generation.Init
public import VerifiedGarbage.Proof.Ffdh.Local
import VerifiedGarbage.Proof.Framework.AArch64.Recorded
import VerifiedGarbage.Proof.Framework.Registration
import VerifiedGarbage.Proof.Ffdh.AArch64.ParameterCandidate.CTCode
public import VerifiedGarbage.Proof.Ffdh.AArch64.Generation.Search.Verified
public import VerifiedGarbage.Proof.Variants.MillerRabin.AArch64
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.KernelRfl
public import VerifiedGarbage.Impl.Ffdh.AArch64.Fn
public import VerifiedGarbage.Proof.Framework.AArch64.SideFill

/-!
# FFDH on AArch64: its functions return without secret residue

Each function as emitted (`Impl.Ffdh.AArch64.Fn`), cleanup included: it meets
its contract in constant time and returns without secret residue. What the
cleanup needs of the code is evaluated here, by the kernel; the search of the
parameters', for every implementation of the Miller–Rabin round, with nothing
in the place of the candidate, whose own follows from its implementation's
(`RoundImpl.side`, `RoundImpl.mmSide`).
-/

-- separate module: the kernel's evaluation of the scrub's side conditions, which a registration file may not hold

@[expose] public section

namespace VG.Proof.Ffdh.AArch64.Scrub

open VG VG.AArch64 VG.AArch64.Scrub

/-- `verifiedScrubbedOf0`, the registers cleared by a call (`scrubOfC 0`). -/
theorem verifiedScrubbedOfC0 {c : Prog isa} {k : Contract isa} {rb : Nat} (hv : Verified target c k)
    (hok : ScrubAllOk k 0 rb) (hd : c.aarch64Depth = 0)
    (hs : sideAll (fun i => !i.writesDit) c = true) (hrb : rb = 0 ∨ rb = 32 ∨ rb = 64) :
    VerifiedScrubbed target (Impl.Scrub.AArch64.scrubOfC 0 rb c) k rb :=
  ⟨Verified.scrubAllC0 (Impl.Scrub.AArch64.Clear.of_wf _) hv hrb hok,
    noResidue_scrubAllC0 (Impl.Scrub.AArch64.Clear.of_wf _) (Impl.Scrub.AArch64.Clear.of_keeps _) hv hd
      (recAll_of_sideAll hs) hrb, (fun ty _ h => by cases ty <;> cases h),
    fpSafe_scrubAllC (recAll_of_sideAll hs) hok.room (by rw [hd])⟩

/-- `vg_ffdh_generate_key_precompute`, without frame records. -/
theorem precompute_scrubbed.body :
    VerifiedScrubbed target Impl.Ffdh.AArch64.Fn.precompute.body
      (Spec.Ffdh.generationPrecomputeContract (abi.withConsts Impl.Ffdh.AArch64.Cached.Policy.tableConsts) 0) 32 :=
  verifiedScrubbedOfC0 (Proof.Ffdh.AArch64.Cached.precompute_verified Proof.Bignum.AArch64.Mont.calledProductEight)
    (generationPrecomputeOk _ _ _) (by lit_decide) (by lit_decide) (.inr (.inl rfl))

/-- `vg_ffdh_generate_key_precompute`. -/
theorem precompute_scrubbed :
    VerifiedScrubbed target Impl.Ffdh.AArch64.Fn.precompute
      (Spec.Ffdh.generationPrecomputeContract (abi.withConsts Impl.Ffdh.AArch64.Cached.Policy.tableConsts) (0 + 16 * 1 + 16)) 32 :=
  framed_recorded (d := 1) (.withConsts .abi _) (.withConsts .abi _) (Proof.Ffdh.generationPrecompute_local _) precompute_scrubbed.body
    (recordable_scrubOfC (by lit_decide) (by lit_decide)) (by decide)
    Proof.Ffdh.AArch64.Cached.precompute_shared_sat32

/-- `vg_ffdh_generate_key_search_cached`, without frame records. -/
theorem cachedKeySearch_scrubbed.body :
    VerifiedScrubbed target Impl.Ffdh.AArch64.Fn.cachedKeySearch.body (Spec.Ffdh.cachedKeySearchContract abi 64) 32 :=
  verifiedScrubbedOf (W := 64) Proof.Ffdh.AArch64.Cached.cachedSearch_verified (cachedKeySearchOk _)
    (by decide) (by lit_decide) (by lit_decide) (.inr (.inl rfl))

/-- `vg_ffdh_generate_key_search_cached`. -/
theorem cachedKeySearch_scrubbed :
    VerifiedScrubbed target Impl.Ffdh.AArch64.Fn.cachedKeySearch
      (Spec.Ffdh.cachedKeySearchContract abi (64 + 16 * 2)) 32 :=
  recorded (d := 2) .abi (Proof.Ffdh.cachedKeySearch_local _) cachedKeySearch_scrubbed.body
    (recordable_scrubOf (by lit_decide) (by lit_decide))
    (Proof.Ffdh.AArch64.Cached.SearchProof.key_sat (.inr rfl))

/-- `vg_ffdh_check_public`, without frame records. -/
theorem checkPublic_scrubbed.body :
    VerifiedScrubbed target Impl.Ffdh.AArch64.Fn.checkPublic.body (Spec.Ffdh.checkPublicContract abi 0) 32 :=
  verifiedScrubbedOfC0 (Proof.Ffdh.AArch64.CheckPublic.cp_verified
      Proof.Bignum.AArch64.WindowFive.called Proof.Bignum.AArch64.Mont.base
      Proof.Bignum.AArch64.WindowVector.selector)
    (checkPublicOk _) (by lit_decide) (by lit_decide) (.inr (.inl rfl))

/-- `vg_ffdh_check_public`. -/
theorem checkPublic_scrubbed :
    VerifiedScrubbed target Impl.Ffdh.AArch64.Fn.checkPublic
      (Spec.Ffdh.checkPublicContract abi (0 + 16 * 3 + 16)) 32 :=
  framed_recorded (d := 3) .abi .abi (Proof.Ffdh.checkPublic_local _) checkPublic_scrubbed.body
    (recordable_scrubOfC (by lit_decide) (by lit_decide)) (by decide)
    (sat_regsOf [0, 128, 64, 0, 64, 0, 1056] (by decide) (by decide) (by decide +kernel)
      (by unfold Spec.Ffdh.pLenValid Spec.Ffdh.domainLenValid; and_intros <;> decide +kernel))

/-- `vg_ffdh_check_domain`, without frame records. -/
theorem checkDomain_scrubbed.body :
    VerifiedScrubbed target Impl.Ffdh.AArch64.Fn.checkDomain.body
      (Spec.Ffdh.checkDomainContract (abi.withConsts Impl.Ffdh.AArch64.Cached.Policy.tableConsts) 0) 32 :=
  verifiedScrubbedOfC0
    (Proof.Ffdh.AArch64.VettedValidation.verified
      Proof.Bignum.AArch64.WindowFive.called Proof.Bignum.AArch64.Mont.base
      Proof.Bignum.AArch64.WindowVector.selector)
    (checkDomainOk _ _ _) (by lit_decide) (by lit_decide) (.inr (.inl rfl))

/-- `vg_ffdh_check_domain`. -/
theorem checkDomain_scrubbed :
    VerifiedScrubbed target Impl.Ffdh.AArch64.Fn.checkDomain
      (Spec.Ffdh.checkDomainContract (abi.withConsts Impl.Ffdh.AArch64.Cached.Policy.tableConsts) (0 + 16 * 3 + 16)) 32 :=
  framed_recorded (d := 3) (.withConsts .abi _) (.withConsts .abi _) (Proof.Ffdh.checkDomain_local _) checkDomain_scrubbed.body
    (recordable_scrubOfC (by lit_decide) (by lit_decide)) (by decide)
    (sat_constsOf [0, 128, 64, 0, 1056] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (tablesOk_one VG.Proof.Ffdh.AArch64.Cached.Policy.tableWords_length (by decide)) (by unfold Spec.Ffdh.pLenValid Spec.Ffdh.domainLenValid; and_intros <;> decide +kernel))

/-- `vg_ffdh_exchange`, without frame records. -/
theorem exchange_scrubbed.body :
    VerifiedScrubbed target Impl.Ffdh.AArch64.Fn.exchange.body (Spec.Ffdh.exchangeContract abi 0) 32 :=
  verifiedScrubbedOfC0 (Proof.Ffdh.AArch64.Exchange.ex_verified
      Proof.Bignum.AArch64.WindowFive.called Proof.Bignum.AArch64.Mont.base
      Proof.Bignum.AArch64.WindowVector.selector)
    (exchangeOk _) (by lit_decide) (by lit_decide) (.inr (.inl rfl))

/-- `vg_ffdh_exchange`. -/
theorem exchange_scrubbed :
    VerifiedScrubbed target Impl.Ffdh.AArch64.Fn.exchange
      (Spec.Ffdh.exchangeContract abi (0 + 16 * 3 + 16)) 32 :=
  ownRecorded (d := 3) .abi (Proof.Ffdh.exchange_local _) exchange_scrubbed.body
    (recordable_scrubOfC (by lit_decide) (by lit_decide)) (plain_scrubOfC (by lit_decide))
    (sat_argsOf (m := fun _ => 0) [0, 64, 0, 128, 64, 0, 64, 0, 64, 0, 1056] (by decide) (by decide) (by decide +kernel)
      (by unfold Spec.Ffdh.pLenValid Spec.Ffdh.domainLenValid; and_intros <;> decide +kernel))

/-- `vg_ffdh_check_private`, without frame records. -/
theorem checkPrivate_scrubbed.body :
    VerifiedScrubbed target Impl.Ffdh.AArch64.Fn.checkPrivate.body (Spec.Ffdh.checkPrivateContract abi 0) 32 :=
  verifiedScrubbedOfC0 (Proof.Ffdh.AArch64.CheckPrivate.kp_verified
      Proof.Bignum.AArch64.WindowFive.called Proof.Bignum.AArch64.Mont.base
      Proof.Bignum.AArch64.WindowVector.selector)
    (checkPrivateOk _) (by lit_decide) (by lit_decide) (.inr (.inl rfl))

/-- `vg_ffdh_check_private`. -/
theorem checkPrivate_scrubbed :
    VerifiedScrubbed target Impl.Ffdh.AArch64.Fn.checkPrivate
      (Spec.Ffdh.checkPrivateContract abi (0 + 16 * 3 + 16)) 32 :=
  ownRecorded (d := 3) .abi (Proof.Ffdh.checkPrivate_local _) checkPrivate_scrubbed.body
    (recordable_scrubOfC (by lit_decide) (by lit_decide)) (plain_scrubOfC (by lit_decide))
    (sat_argsOf (m := fun _ => 0) [0, 128, 64, 0, 64, 0, 64, 0, 1056] (by decide) (by decide) (by decide +kernel)
      (by unfold Spec.Ffdh.pLenValid Spec.Ffdh.domainLenValid; and_intros <;> decide +kernel))

/-- `vg_ffdh_derive_public`, without frame records. -/
theorem derivePublic_scrubbed.body :
    VerifiedScrubbed target Impl.Ffdh.AArch64.Fn.derivePublic.body (Spec.Ffdh.derivePublicContract abi 0) 32 :=
  verifiedScrubbedOfC0 (Proof.Ffdh.AArch64.Derive.dv_verified
      Proof.Bignum.AArch64.WindowFive.called Proof.Bignum.AArch64.Mont.base
      Proof.Bignum.AArch64.WindowVector.selector)
    (derivePublicOk _) (by lit_decide) (by lit_decide) (.inr (.inl rfl))

/-- `vg_ffdh_derive_public`. -/
theorem derivePublic_scrubbed :
    VerifiedScrubbed target Impl.Ffdh.AArch64.Fn.derivePublic
      (Spec.Ffdh.derivePublicContract abi (0 + 16 * 3 + 16)) 32 :=
  ownRecorded (d := 3) .abi (Proof.Ffdh.derivePublic_local _) derivePublic_scrubbed.body
    (recordable_scrubOfC (by lit_decide) (by lit_decide)) (plain_scrubOfC (by lit_decide))
    (sat_argsOf (m := fun _ => 0) [0, 64, 0, 128, 64, 0, 64, 0, 1056] (by decide) (by decide) (by decide +kernel)
      (by unfold Spec.Ffdh.pLenValid Spec.Ffdh.domainLenValid; and_intros <;> decide +kernel))

/-- `vg_ffdh_parameter_init`, whose code leaves nothing to clear. -/
theorem parameterInit_asked :
    VerifiedScrubbed target Impl.Ffdh.AArch64.Generation.init (Proof.Ffdh.parameterInitAskedContract abi) 32 :=
  ⟨Proof.Ffdh.AArch64.Generation.init_verified, Proof.Ffdh.AArch64.Generation.init_noResidue _ _, (fun ty _ h => by cases ty <;> cases h),
    fpSafe_of_allInstrs (by lit_decide)⟩

theorem parameterInit_scrubbed :
    VerifiedScrubbed target Impl.Ffdh.AArch64.Generation.init
      (Spec.Ffdh.parameterInitContract abi) 32 :=
  Proof.Ffdh.parameterInit_imp parameterInit_asked id

theorem parameterInit_public :
    Spec.Ffdh.parameterInitOut.Of abi Impl.Ffdh.AArch64.Generation.init
      (Spec.Ffdh.parameterInitContract abi) :=
  Proof.Ffdh.parameterInit_public parameterInit_asked

/-- `vg_ffdh_key_init`, whose code leaves nothing to clear. -/
theorem keyInit_scrubbed :
    VerifiedScrubbed target Impl.Ffdh.AArch64.KeyGeneration.init (Spec.Ffdh.keyInitContract abi) 32 :=
  ⟨Proof.Ffdh.AArch64.KeyGeneration.init_verified, Proof.Ffdh.AArch64.KeyGeneration.init_noResidue _ _, (fun ty _ h => by cases ty <;> cases h),
    fpSafe_of_allInstrs (by lit_decide)⟩

end VG.Proof.Ffdh.AArch64.Scrub

namespace VG.Proof.Ffdh.AArch64.Generation

open VG VG.AArch64 VG.AArch64.Scrub
open VG.Impl.Ffdh.AArch64.ParameterCandidate
open VG.Proof.MillerRabin.AArch64 (RoundImpl)

/-- No instruction of `vg_ffdh_parameter_candidate_sieved` writes PSTATE.DIT,
and it calls nothing indirectly. -/
theorem parameterCandidate_side (v : RoundImpl) :
    sideAll (fun i => !i.writesDit)
      (Impl.Ffdh.AArch64.Fn.parameterCandidate v.suffix v.mont.mm v.roundMont.mm) = true := by
  simp only [Impl.Ffdh.AArch64.Fn.parameterCandidate, code, main, mainQ, mainP, tests, testQ, testRest, test, phaseTail,
    firstCheck, restChecks, phase, shapeP, residue, sieve, halveQ, montPrep, millerRabin, draw, round, pResult,
    qResult, Impl.Rsa.AArch64.Keys.loadA,
    Impl.RsaKeyGen.AArch64.Candidate.halfPass, Impl.RsaKeyGen.AArch64.Candidate.subA,
    Impl.RsaKeyGen.AArch64.Candidate.expSetup, Impl.Rsa.AArch64.r2Steps, Impl.Rsa.AArch64.r2StepsOld,
    Impl.Rsa.AArch64.sqs, Impl.Bignum.AArch64.R2Div.choice, Impl.Bignum.AArch64.R2Div.fastCall, VG.AArch64.linked,
    Impl.RsaKeyGen.AArch64.Candidate.lowWord, Impl.RsaKeyGen.AArch64.Candidate.halfCond,
    Impl.MillerRabin.AArch64.Caller.call,
    List.cons_append, List.nil_append, List.append_nil, ite_true, ite_false, Bool.false_eq_true,
    Impl.Bignum.AArch64.seqs, sideAll, Bool.and_eq_true, v.mmSide, v.side, true_and]
  and_intros
  all_goals kernel_rfl

/-- The search with nothing in the place of the candidate. -/
theorem search_side_closed : sideAll (fun i => !i.writesDit)
    (Impl.Ffdh.AArch64.Generation.Search.code (.call "" (.block []))) = true := by lit_decide

/-- `vg_ffdh_generate_parameters`'s search, with each implementation of the
Miller–Rabin round. -/
theorem parameterSearch_asked (v : RoundImpl) :
    VerifiedScrubbed target (Impl.Ffdh.AArch64.Fn.parameterSearch v.suffix v.mont.mm v.roundMont.mm)
      (Proof.Ffdh.sievedParameterSearchAskedContract abi (32 + 16 * 4)) 32 := by
  obtain ⟨hs, hd⟩ := side_depth_of_fill2 (d := 2)
    (c := Impl.Ffdh.AArch64.Generation.Search.code
      (.call ("vg_ffdh_parameter_candidate_sieved" ++ v.suffix)
        (Impl.Ffdh.AArch64.Fn.parameterCandidate v.suffix v.mont.mm v.roundMont.mm)))
    (a := .call ("vg_ffdh_parameter_candidate_sieved" ++ v.suffix)
      (Impl.Ffdh.AArch64.Fn.parameterCandidate v.suffix v.mont.mm v.roundMont.mm))
    (b := .block []) (e := Impl.Ffdh.AArch64.Generation.Search.code (.call "" (.block []))) (da := 0) (db := 0)
    (by kernel_rfl) (parameterCandidate_side v) (Nat.le_of_eq (depth_of_noFrames (candidate_noFrames v)))
    (by rfl) (Nat.le_refl _) search_side_closed (Nat.le_of_ble_eq_true (by kernel_rfl))
  have hd := Nat.le_trans (Nat.mul_le_mul_left 16 hd) (show 16 * 2 ≤ 32 by decide)
  exact recorded (d := 4) (stack := 32) .abi (Proof.Ffdh.sievedParameterSearchAsked_local _)
    (verifiedScrubbedOf (W := 32) (search_verified v) (Scrub.sievedParameterSearchOk _) (by decide) hd hs (.inr (.inl rfl)))
    (recordable_scrubOf hd hs)
    (sat_argsOf (m := fun a => if a = 0xA0000000008 ∨ a = 0xA0000000010 then 0x40 else if a = 0xA0000000012 then 0x20 else 0)
      [0, 64, 0, 512, 2, 0, 0, 0, 1056] (by decide) (by decide) (by decide +kernel) (by and_intros <;> decide +kernel))

theorem parameterSearch_scrubbed (v : RoundImpl) :
    VerifiedScrubbed target (Impl.Ffdh.AArch64.Fn.parameterSearch v.suffix v.mont.mm v.roundMont.mm)
      (Spec.Ffdh.sievedParameterSearchContract abi (32 + 16 * 4)) 32 :=
  Proof.Ffdh.sievedParameterSearch_imp (parameterSearch_asked v) id

theorem parameterSearch_public (v : RoundImpl) :
    Spec.Ffdh.sievedParameterSearchOut.Of abi (Impl.Ffdh.AArch64.Fn.parameterSearch v.suffix v.mont.mm v.roundMont.mm)
      (Spec.Ffdh.sievedParameterSearchContract abi (32 + 16 * 4)) :=
  Proof.Ffdh.sievedParameterSearch_public (parameterSearch_asked v)

end VG.Proof.Ffdh.AArch64.Generation
