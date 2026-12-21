module

public import VerifiedGarbage.Impl.Rsa.AArch64.Fn
public import VerifiedGarbage.Impl.Rsa.AArch64.RecoverDet
public import VerifiedGarbage.Proof.Bignum.AArch64.Mont
public import VerifiedGarbage.Proof.Bignum.AArch64.PcVerified
public import VerifiedGarbage.Proof.Bignum.AArch64.PrivPreVerified
public import VerifiedGarbage.Proof.Framework.AArch64.ScrubProved
public import VerifiedGarbage.Proof.Framework.Contract
public import VerifiedGarbage.Proof.Rsa.AArch64.CkVerified
public import VerifiedGarbage.Proof.Rsa.AArch64.CvCode
public import VerifiedGarbage.Proof.Rsa.AArch64.InvLaw
public import VerifiedGarbage.Proof.Rsa.AArch64.RdCT6
public import VerifiedGarbage.Proof.Rsa.AArch64.Scrub
public import VerifiedGarbage.Spec.Rsa.RecoverDet
import VerifiedGarbage.Proof.Bignum.Octets
import VerifiedGarbage.Proof.Framework.AArch64.Recorded
import VerifiedGarbage.Proof.Rsa.Local
import VerifiedGarbage.Proof.Framework.AArch64.CallInline
import VerifiedGarbage.Proof.Framework.KernelRfl
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Rsa.AArch64.CodeLit
import VerifiedGarbage.Proof.Rsa.AArch64.CvCTCode

/-!
# `vg_rsa_crt_values` on AArch64: verified against the shared contract

`cvA` states the shared contract on the registers and the stack
(`cv_implies`); with correctness (`cvCode_correct`) and constant time
(`cvCode_constantTime`), `CrtValues.code` is verified (`cv_verified`).
-/

@[expose] public section

namespace VG.Proof.Rsa.AArch64

open VG VG.AArch64 VG.Impl.Rsa.AArch64.Keys

/-- A state meeting `cvA.pre`: a 512-bit modulus, one-byte factors and
exponent, and the stack arguments at `0x6000`. -/
def cvSatState : State where
  gpr r := match r with
    | .x0 => 0x1000 | .x1 => 1 | .x2 => 0x1100 | .x3 => 1 | .x4 => 0x1200 | .x5 => 1 | .x6 => 0x2000
    | .x7 => 64 | _ => 0
  sp := 0x6000
  mem a := if a = 0x6038 then 0x20
    else if a = 0x6001 then 0x30 else if a = 0x6008 then 1 else if a = 0x6011 then 0x31
    else if a = 0x6018 then 1 else if a = 0x6021 then 0x32 else if a = 0x6028 then 1
    else if a = 0x6031 then 0x80 else if a = 0x6039 then 0x04 else 0
  rd := [⟨0x2000, 64⟩, ⟨0x3000, 1⟩, ⟨0x3100, 1⟩, ⟨0x3200, 1⟩, ⟨0x6000, 64⟩]
  wr := [⟨0x1000, 1⟩, ⟨0x1100, 1⟩, ⟨0x1200, 1⟩, ⟨0x8000, 8448⟩]

theorem stackArgs_eight (s : State) :
    List.map (stackArg s) (List.range 8) = [stackArg s 0, stackArg s 1, stackArg s 2, stackArg s 3,
      stackArg s 4, stackArg s 5, stackArg s 6, stackArg s 7] := rfl

theorem cv_implies : cvA.Implies (Spec.Rsa.crtValuesContract abi) where
  pre := by
    intro s h
    -- Twice: the stack arguments' list evaluates only on the second pass.
    sig_pre [Spec.Rsa.crtValuesContract, Spec.Rsa.crtValuesSig, abi, argRegs, cvA, stackArgs_eight, List.append_eq] at h
    sig_pre [Spec.Rsa.crtValuesContract, Spec.Rsa.crtValuesSig, abi, argRegs, cvA, stackArgs_eight, List.append_eq] at h
    sig_split h
    sig_reduce [Spec.Rsa.crtValuesContract, Spec.Rsa.crtValuesSig, abi, argRegs, cvA, stackArgs_eight, List.append_eq]
    sig_and_intros
    sig_close
    all_goals with_reducible assumption
  post := by sig_implies_post [Spec.Rsa.crtValuesContract, Spec.Rsa.crtValuesSig, abi, argRegs, cvA, stackArgs_eight, List.append_eq]
  pub := by
    rintro s₁ s₂ - - h
    sig_pub [Spec.Rsa.crtValuesContract, Spec.Rsa.crtValuesSig, abi, argRegs, cvA, stackArgs_eight, List.append_eq] at h
    simp only [List.getD_cons_succ, List.getD_cons_zero] at h
    obtain ⟨hsp, hl, r0, r1, r2, r3, r4, r5, r6, r7, a0, a1, a2, a3, a4, a5, a6, a7⟩ := h
    refine ⟨?_, hsp, by rw [stackArgs_eight, stackArgs_eight, a0, a1, a2, a3, a4, a5, a6, a7],
      (List.map_inj_right (fun _ _ h => BitVec.toNat_inj.1 h)).1 hl⟩
    simp only [argRegs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨r0, r1, r2, r3, r4, r5, r6, r7⟩
  sat := by sig_implies_sat [Spec.Rsa.crtValuesContract, Spec.Rsa.crtValuesSig, abi, argRegs, cvA, stackArgs_eight,
    List.append_eq] [cvSatState, stackArg, stackArgAddr, Mem.readW, Mem.read] using cvSatState

/-- `vg_rsa_crt_values`. -/
theorem cv_verified [InvLaw] : Verified target CrtValues.code (Spec.Rsa.crtValuesContract abi) :=
  Verified.of_correct cvCode_correct cvCode_constantTime cv_implies

end VG.Proof.Rsa.AArch64

end

/-!
# `vg_rsa_recover_primes_det` on AArch64: verified against the shared contract

`rdA` states the shared contract on the registers and the stack
(`rd_implies`); with correctness (`rdCode_correct`) and constant time
(`rdCode_constantTime`), `RecoverDet.code` is verified (`rd_verified`).
-/

@[expose] public section

namespace VG.Proof.Rsa.AArch64.Rd

open VG VG.AArch64 VG.Impl.Rsa.AArch64.Keys VG.Proof.Bignum VG.Proof.Bignum.AArch64 VG.Proof.Rsa.AArch64

theorem stackArgs_four (s : State) :
    List.map (stackArg s) (List.range 4) = [stackArg s 0, stackArg s 1, stackArg s 2, stackArg s 3] := rfl

/-- A state meeting `rdA.pre`: a 512-bit modulus, one-byte exponents, and
the stack arguments at `0x6000`. -/
def rpSatState : State where
  gpr r := match r with
    | .x0 => 0x1000 | .x1 => 64 | .x2 => 0x1100 | .x3 => 64 | .x4 => 0x2000 | .x5 => 64 | .x6 => 0x3000
    | .x7 => 1 | _ => 0
  sp := 0x6000
  mem a := if a = 0x6018 then 0x20
    else if a = 0x6001 then 0x31 else if a = 0x6008 then 1 else if a = 0x6011 then 0x80
    else if a = 0x6019 then 0x04 else 0
  rd := [⟨0x2000, 64⟩, ⟨0x3000, 1⟩, ⟨0x3100, 1⟩, ⟨0x6000, 32⟩]
  wr := [⟨0x1000, 64⟩, ⟨0x1100, 64⟩, ⟨0x8000, 8448⟩]

theorem rd_implies : rdA.Implies (Spec.Rsa.recoverPrimesDetContract abi) where
  pre := by
    intro s h
    -- Twice: the stack arguments' list evaluates only on the second pass.
    sig_pre [Spec.Rsa.recoverPrimesDetContract, Spec.Rsa.recoverPrimesDetSig, abi, argRegs, rdA, rpPre, stackArgs_four,
      List.append_eq] at h
    sig_pre [Spec.Rsa.recoverPrimesDetContract, Spec.Rsa.recoverPrimesDetSig, abi, argRegs, rdA, rpPre, stackArgs_four,
      List.append_eq] at h
    sig_split h
    sig_reduce [Spec.Rsa.recoverPrimesDetContract, Spec.Rsa.recoverPrimesDetSig, abi, argRegs, rdA, rpPre, stackArgs_four,
      List.append_eq]
    sig_and_intros
    sig_close
    all_goals first | with_reducible assumption | (simp only [Spec.Rsa.lenValid] at *; omega_arith)
  post := by sig_implies_post [Spec.Rsa.recoverPrimesDetContract, Spec.Rsa.recoverPrimesDetSig, abi, argRegs, rdA,
    stackArgs_four, List.append_eq]
  pub := by
    rintro s₁ s₂ - - h
    sig_pub [Spec.Rsa.recoverPrimesDetContract, Spec.Rsa.recoverPrimesDetSig, abi, argRegs, rdA, stackArgs_four,
      List.append_eq] at h
    simp only [List.getD_cons_succ, List.getD_cons_zero] at h
    obtain ⟨hsp, hl, r0, r1, r2, r3, r4, r5, r6, r7, a0, a1, a2, a3⟩ := h
    have hm := (List.map_inj_right (fun _ _ h => BitVec.toNat_inj.1 h)).1 hl
    obtain ⟨hn, he⟩ := List.append_inj hm (by rw [bytesAt_length, bytesAt_length, r5])
    refine ⟨?_, hsp, by rw [stackArgs_four, stackArgs_four, a0, a1, a2, a3], hn, he⟩
    simp only [argRegs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨r0, r1, r2, r3, r4, r5, r6, r7⟩
  sat := by sig_implies_sat [Spec.Rsa.recoverPrimesDetContract, Spec.Rsa.recoverPrimesDetSig, abi, argRegs, rdA, rpPre,
    stackArgs_four, List.append_eq] [rpSatState, stackArg, stackArgAddr, Mem.readW, Mem.read] using rpSatState

/-- `vg_rsa_recover_primes_det`. -/
theorem rd_verified [GcdLaw VG.Impl.Rsa.AArch64.RecoverDet.gcdB] :
    Verified target VG.Impl.Rsa.AArch64.RecoverDet.code (Spec.Rsa.recoverPrimesDetContract abi) :=
  Verified.of_correct rdCode_correct rdCode_constantTime rd_implies

/-- `vg_rsa_recover_primes_det` as emitted, its pieces called. -/
theorem rd_call_verified [GcdLaw VG.Impl.Rsa.AArch64.RecoverDet.gcdB] :
    Verified target VG.Impl.Rsa.AArch64.RecoverDet.codeCall (Spec.Rsa.recoverPrimesDetContract abi) :=
  Verified.of_inl [(.v27, 0)] rd_verified (by kernel_rfl) (by lit_decide) Dirty.postOk_sig

end VG.Proof.Rsa.AArch64.Rd

end

/-!
# RSA's key functions on AArch64, as emitted

`vg_rsa_public_precompute`, `vg_rsa_private_precompute`, `vg_rsa_crt_values`,
`vg_rsa_recover_primes_det` and `vg_rsa_check_key` with their cleanup
(`Impl.Rsa.AArch64.Fn`): each meets its contract in constant time and returns
without secret residue (`VerifiedScrubbed`), which is what its registration
binds. What the cleanup needs of each function's code (`Scrub.scrubSide`)
is evaluated here, by the kernel.
-/

@[expose] public section

namespace VG.Proof.Rsa.AArch64.Fn

open VG.AArch64 VG.AArch64.Scrub

theorem publicPrecompute.body :
    VerifiedScrubbed target Impl.Rsa.AArch64.Fn.publicPrecompute.body
      (Spec.Rsa.publicPrecomputeContract abi) 32 :=
  verifiedScrubbedAllC (api := Spec.Rsa.publicPrecomputeApi)
    { code := Impl.Rsa.AArch64.Precompute.code Impl.Bignum.AArch64.SquareEightCall.mm,
      verified := Proof.Bignum.AArch64.precompute_verified Proof.Bignum.AArch64.Mont.base } _
    (Scrub.publicPrecomputeOk _) (by dsimp only; lit_decide)

theorem publicPrecompute :
    VerifiedScrubbed target Impl.Rsa.AArch64.Fn.publicPrecompute
      (Spec.Rsa.publicPrecomputeContract abi (0 + 16 * 1 + 16)) 32 :=
  framed_recorded (d := 1) .abi .abi (Proof.Rsa.publicPrecompute_local _) publicPrecompute.body
    (recordable_scrubAllC (by lit_decide) fun _ => tablesCall_of_noIcall (by lit_decide)) (by decide)
    (sat_regsOf [0, 16, 0, 64, 0, 112] (by decide) (by decide) (by decide +kernel)
      (by and_intros <;> decide +kernel))

theorem privatePrecompute.body :
    VerifiedScrubbed target Impl.Rsa.AArch64.Fn.privatePrecompute.body
      (Spec.Rsa.privatePrecomputeContract abi) 32 :=
  verifiedScrubbedAll (api := Spec.Rsa.privatePrecomputeApi)
    { code := Impl.Rsa.AArch64.PrivPre.code Impl.Bignum.AArch64.SquareEightCall.mm,
      verified := Proof.Bignum.AArch64.PrivPre.privPre_verified Proof.Bignum.AArch64.Mont.base } _
    (Scrub.privatePrecomputeOk _) (by dsimp only; lit_decide)

theorem privatePrecompute :
    VerifiedScrubbed target Impl.Rsa.AArch64.Fn.privatePrecompute
      (Spec.Rsa.privatePrecomputeContract abi (0 + 16 * 2 + 16)) 32 :=
  ownRecorded (d := 2) .abi (Proof.Rsa.privatePrecompute_local _) privatePrecompute.body
    (recordable_scrubAll (by lit_decide) fun _ => tablesCall_of_noIcall (by lit_decide)) (by lit_decide)
    (sat_argsOf (m := fun _ => 0) [0, 24, 0, 64, 0, 32, 0, 32, 0, 1056] (by decide) (by decide) (by decide +kernel)
      (by and_intros <;> decide +kernel))

theorem crtValues.body [InvLaw] :
    VerifiedScrubbed target Impl.Rsa.AArch64.Fn.crtValues.body (Spec.Rsa.crtValuesContract abi) 32 :=
  verifiedScrubbedAllC (api := Spec.Rsa.crtValuesApi)
    { code := Impl.Rsa.AArch64.Keys.CrtValues.code, verified := cv_verified } _
    (Scrub.crtValuesOk _) (by dsimp only; lit_decide)

theorem crtValues [InvLaw] :
    VerifiedScrubbed target Impl.Rsa.AArch64.Fn.crtValues (Spec.Rsa.crtValuesContract abi (0 + 16 * 1 + 16)) 32 :=
  ownRecorded (d := 1) .abi (Proof.Rsa.crtValues_local _) crtValues.body
    (recordable_scrubAllC (by lit_decide) fun _ => tablesCall_of_noIcall (by lit_decide)) (by lit_decide)
    (sat_argsOf (m := fun _ => 0) [0, 32, 0, 32, 0, 32, 0, 64, 0, 32, 0, 32, 0, 64, 0, 1056] (by decide) (by decide)
      (by decide +kernel) (by and_intros <;> decide +kernel))

theorem recoverPrimesDet.body [GcdLaw VG.Impl.Rsa.AArch64.RecoverDet.gcdB] :
    VerifiedScrubbed target Impl.Rsa.AArch64.Fn.recoverPrimesDet.body
      (Spec.Rsa.recoverPrimesDetContract abi) 32 :=
  verifiedScrubbedAllC (api := Spec.Rsa.recoverPrimesDetApi)
    { code := Impl.Rsa.AArch64.RecoverDet.codeCall, verified := Rd.rd_call_verified } _
    (Scrub.recoverPrimesDetOk _) (by dsimp only; lit_decide)

theorem recoverPrimesDet [GcdLaw VG.Impl.Rsa.AArch64.RecoverDet.gcdB] :
    VerifiedScrubbed target Impl.Rsa.AArch64.Fn.recoverPrimesDet
      (Spec.Rsa.recoverPrimesDetContract abi (0 + 16 * 2 + 16)) 32 :=
  ownRecorded (d := 2) .abi (Proof.Rsa.recoverPrimesDet_local _) recoverPrimesDet.body
    (recordable_scrubAllC (by lit_decide) fun _ => tablesCall_of_noIcall (by lit_decide)) (by lit_decide)
    (sat_argsOf (m := fun _ => 0) [0, 64, 0, 64, 0, 64, 0, 1, 0, 1, 0, 1056] (by decide) (by decide)
      (by decide +kernel) (by and_intros <;> decide +kernel))

theorem checkKey.body :
    VerifiedScrubbed target Impl.Rsa.AArch64.Fn.checkKey.body (Spec.Rsa.checkKeyContract abi) 32 :=
  verifiedScrubbedAllC (api := Spec.Rsa.checkKeyApi)
    { code := Impl.Rsa.AArch64.CheckKey.code, verified := ck_verified } _
    (Scrub.checkKeyOk _) (by dsimp only; lit_decide)

theorem checkKey :
    VerifiedScrubbed target Impl.Rsa.AArch64.Fn.checkKey (Spec.Rsa.checkKeyContract abi (0 + 16 * 2 + 16)) 32 :=
  ownRecorded (d := 2) .abi (Proof.Rsa.checkKey_local _) checkKey.body
    (recordable_scrubAllC (by lit_decide) fun _ => tablesCall_of_noIcall (by lit_decide)) (by lit_decide)
    (sat_argsOf (m := fun _ => 0) [0, 64, 0, 1, 0, 1, 0, 32, 0, 32, 0, 32, 0, 32, 0, 32, 0, 1056] (by decide) (by decide)
      (by decide +kernel) (by and_intros <;> decide +kernel))

end VG.Proof.Rsa.AArch64.Fn
