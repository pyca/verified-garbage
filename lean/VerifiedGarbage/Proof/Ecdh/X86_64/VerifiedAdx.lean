module

public import VerifiedGarbage.Proof.Framework.X86_64.InstrBits
import VerifiedGarbage.Proof.Framework.X86_64.ScrubProved
import VerifiedGarbage.Proof.Framework.X86_64.SatOf
public import VerifiedGarbage.Proof.Framework.X86_64.FramedScrub
public import VerifiedGarbage.Proof.Framework.X86_64.ScrubProved
public import VerifiedGarbage.Proof.EcKey.X86_64.Scrub.Out
public import VerifiedGarbage.Proof.Framework.X86_64.ResidueScrub
public import VerifiedGarbage.Proof.Framework.Registration
public import VerifiedGarbage.Spec.Ecdh.P256
meta import VerifiedGarbage.Proof.EcKey.X86_64.Scrub.Out
meta import VerifiedGarbage.Proof.Framework.X86_64.ResidueScrub
meta import VerifiedGarbage.Proof.Framework.Registration
meta import VerifiedGarbage.Spec.Ecdh.P256
import VerifiedGarbage.Proof.Ecdsa.X86_64.VerifiedAdx
public import VerifiedGarbage.Proof.Framework.X86_64.TaintErase
import VerifiedGarbage.Proof.Weierstrass.X86_64.CallVerified
import VerifiedGarbage.Proof.P256.X86_64.WinJac
import VerifiedGarbage.Proof.Framework.X86_64.CallInlineSig
import VerifiedGarbage.Proof.Ecdh.X86_64.LitAdx
import VerifiedGarbage.Proof.Framework.KernelRfl
public import VerifiedGarbage.Proof.Ecdh.X86_64.Verified
public import VerifiedGarbage.Proof.Ecdh.X86_64.WinJac
public import VerifiedGarbage.Impl.Ecdh.P256.X86_64
import VerifiedGarbage.Proof.Framework.LitShare
import VerifiedGarbage.Proof.Ecdh.X86_64.Lit
import VerifiedGarbage.Proof.Ecdsa.X86_64.LitAdx
import VerifiedGarbage.Proof.Ecdsa.X86_64.Verified
meta import VerifiedGarbage.Proof.Ecdsa.X86_64.VerifiedAdx
meta import VerifiedGarbage.Proof.Framework.X86_64.TaintErase
meta import VerifiedGarbage.Proof.Weierstrass.X86_64.CallVerified
meta import VerifiedGarbage.Proof.P256.X86_64.WinJac
meta import VerifiedGarbage.Proof.Framework.X86_64.CallInlineSig
meta import VerifiedGarbage.Proof.Ecdh.X86_64.LitAdx
meta import VerifiedGarbage.Proof.Framework.KernelRfl
meta import VerifiedGarbage.Proof.Ecdh.X86_64.Verified
meta import VerifiedGarbage.Proof.Ecdh.X86_64.WinJac
meta import VerifiedGarbage.Impl.Ecdh.P256.X86_64
meta import VerifiedGarbage.Proof.Framework.LitShare
meta import VerifiedGarbage.Proof.Ecdh.X86_64.Lit
meta import VerifiedGarbage.Proof.Ecdsa.X86_64.LitAdx
meta import VerifiedGarbage.Proof.Ecdsa.X86_64.Verified
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.X86_64.Lit
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.X86_64.Lit
import VerifiedGarbage.Proof.Ecdh.X86_64.WinJacOdd

/-!
# ECDH over P-256 on x86-64 with BMI2 and ADX: `Verified`

As `Verified.lean`, for `p256x` (`p256` multiplying with BMI2 and ADX): the
same curve, so the same precondition and postcondition.
-/

@[expose] public section

namespace VG.Proof.Ecdh.X86_64

open VG VG.X86_64 VG.Impl.Ecdsa.X86_64 VG.Impl.Ecdh.X86_64
open VG.Proof.Ecdsa.X86_64

theorem mulQJP256x_ok (hI : Weierstrass.X86_64.InvSounds) (hL : Weierstrass.Law Spec.P256.curve)
    (hO : Weierstrass.PrimeOrder Spec.P256.curve) (hK : Weierstrass.KilledByN Spec.P256.curve) :
    MulOk p256x (Impl.Ecdh.X86_64.Cfg.mulQJO p256x (Impl.P256.X86_64.doubleHalfCall p256x.MP' p256x.rcbSlots))
      (mulQJW p256x) :=
  mulQJO_ok (p256x_ok hI) (Or.inl rfl) hL hO hK (Proof.P256.X86_64.doubleHalfCall_dblOk rfl
    (Weierstrass.unitMod_pow_two (p256x_ok hI).p_odd _) hL (p256x_ok hI).am3 (fun _ => by kernel_rfl)) (by decide) (by decide) (by decide)
    (by decide) (by kernel_rfl)

theorem exchangeP256Adx_checks : exchangeP256Adx.InlineOkB (bMx + bNs + bFp) = true := by lit_decide

theorem ecdh_x86_adx (hL : Weierstrass.Law Spec.P256.curve) (hI : Weierstrass.X86_64.InvSounds)
    (hO : Weierstrass.PrimeOrder Spec.P256.curve) (hK : Weierstrass.KilledByN Spec.P256.curve) (s : State) (hs : ecdhX86_64.pre s) :
    ∃ t s', Exec isa exchangeP256Adx.inline s t s' ∧ abiPreserved s s' ∧ ecdhX86_64.post s s' :=
  ecdh_x86_of (p256x_ok hI) hL (mulQJP256x_ok hI hL hO hK) (mulQJ_w (p256x_ok hI))
    (fun _ h => { pre_of h with }) (fun _ _ => post_of) rfl (noSpFp_of_B rfl rfl exchangeP256Adx_checks)
    (Code.inlineOk_of_B exchangeP256Adx_checks)
    (Code.noMx_of_bits rfl (Code.allInstrs_of_inlineOkB exchangeP256Adx_checks)) (by lit_decide) s hs

/-- `exchangeP256Adx` without its displacements, as a literal of shared blocks
(`materialize_shared`): what its constant-time check analyses
(`Proof/Framework/X86_64/TaintErase.lean`). -/
def exchangeP256AdxErased : Prog isa := Code.erase exchangeP256Adx

materialize_shared exchangeP256AdxErased

theorem ecdh_ct_adx : ConstantTime isa ecdhX86_64.pre ecdhX86_64.pub exchangeP256Adx :=
  VG.Taint.constantTime_mapBlocks (c' := exchangeP256AdxErased) taintS_eraseInv
    (Taint.ofRegs [.rdi, .rsi, .rdx, .rcx, .rsp]) rfl
    (fun _ _ _ _ ⟨h0, h1, h2, h3, h4⟩ => Taint.agree_ofRegs fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl
      · exact h1
      · exact h2
      · exact h3
      · exact h4
      · exact h0)
    rfl (by taint_decide)

theorem exchangeP256AdxS_checks : exchangeP256AdxS.InlineOkNB 2 bSp = true := by lit_decide

theorem ecdh_verified_adx (hL : Weierstrass.Law Spec.P256.curve) (hI : Weierstrass.X86_64.InvSounds)
    (hO : Weierstrass.PrimeOrder Spec.P256.curve) (hK : Weierstrass.KilledByN Spec.P256.curve) :
    Verified X86_64.target exchangeP256AdxS
      (Spec.Ecdh.Instance.exchangeContract Spec.EcKey.P256.inst X86_64.abi 16) :=
  ecdhS_verified (Code.inlineOk_of_B exchangeP256Adx_checks) (Code.inlineOkN_of_B exchangeP256AdxS_checks) (ecdh_x86_adx hL hI hO hK) ecdh_ct_adx

/-! ## Without secret residue -/

theorem exchangeAdx_codeSp : exchangeP256AdxS.all (fun i => !VG.X86_64.isa.writesSp i) = true :=
  Code.spSafe_of_bits rfl (Code.allInstrs_of_inlineOkNB exchangeP256AdxS_checks)

/-- `vg_ecdh_p256_adx` as emitted (`Impl.Ecdh.X86_64.Fn.exchangeP256Adx`), its cleanup included,
meets its contract in constant time and returns without secret residue. -/
theorem exchangeAdx_scrubbed.body (hL : Weierstrass.Law Spec.P256.curve) (hI : Weierstrass.X86_64.InvSounds)
    (hO : Weierstrass.PrimeOrder Spec.P256.curve) (hK : Weierstrass.KilledByN Spec.P256.curve) :
    VerifiedScrubbed X86_64.target Impl.Ecdh.X86_64.Fn.exchangeP256Adx.body (Spec.Ecdh.P256.exchangeApi.contract X86_64.abi 16) 32 :=
  X86_64.Scrub.verifiedScrubbedAll (api := Spec.Ecdh.P256.exchangeApi)
    { code := exchangeP256AdxS
      stack := 16
      verified := ecdh_verified_adx hL hI hO hK
      spSafe := exchangeAdx_codeSp } .avx (VG.Proof.EcKey.X86_64.Scrub.exchangeOut _ _)

/-- `exchangeAdx_scrubbed.body` in a frame with a record. -/
theorem exchangeAdx_scrubbed (hL : Weierstrass.Law Spec.P256.curve) (hI : Weierstrass.X86_64.InvSounds)
    (hO : Weierstrass.PrimeOrder Spec.P256.curve) (hK : Weierstrass.KilledByN Spec.P256.curve) :
    VerifiedScrubbed X86_64.target Impl.Ecdh.X86_64.Fn.exchangeP256Adx (Spec.Ecdh.P256.exchangeApi.contract X86_64.abi (16 + 16)) 32 :=
  X86_64.Scrub.framed_scrubKs (c := exchangeP256AdxS) (n := 16) (exchangeAdx_scrubbed.body hL hI hO hK)
    ((VG.Proof.EcKey.X86_64.Scrub.exchangeOut _ _)) (exchangeAdx_codeSp) (by lit_decide) (Nat.le_refl _) (by lit_decide)
    (hsat := by exact VG.X86_64.sat_regsOf [] (by decide) (by decide) (by decide +kernel) (by first | trivial | (rw [Curry.apply_const]; trivial)))

theorem exchangeAdx_spSafe :
    Impl.Ecdh.X86_64.Fn.exchangeP256Adx.all (fun i => !VG.X86_64.isa.writesSp i) = true := by
  unfold Impl.Ecdh.X86_64.Fn.exchangeP256Adx
  refine VG.X86_64.Scrub.framed_spSafe ?_
  unfold Impl.Ecdh.X86_64.Fn.exchangeP256Adx.body
  exact X86_64.Scrub.scrubKs_spSafe exchangeAdx_codeSp

end VG.Proof.Ecdh.X86_64
