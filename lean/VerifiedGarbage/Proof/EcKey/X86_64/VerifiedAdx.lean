module

public import VerifiedGarbage.Proof.Framework.X86_64.InstrBits
import VerifiedGarbage.Proof.Framework.X86_64.SatOf
public import VerifiedGarbage.Proof.Framework.X86_64.FramedScrub
public import VerifiedGarbage.Proof.Framework.X86_64.CallInlineN
meta import VerifiedGarbage.Proof.Framework.X86_64.CallInlineN
import VerifiedGarbage.Proof.Framework.KernelRfl
meta import VerifiedGarbage.Proof.Framework.KernelRfl
public import VerifiedGarbage.TCB.Registration
import VerifiedGarbage.Proof.EcKey.X86_64.Scrub.Out
import VerifiedGarbage.Proof.Framework.X86_64.ScrubProved
import VerifiedGarbage.Proof.Ecdsa.X86_64.VerifiedAdx
public import VerifiedGarbage.Proof.Framework.X86_64.TaintErase
import VerifiedGarbage.Proof.Weierstrass.X86_64.CallVerified
import VerifiedGarbage.Proof.Weierstrass.X86_64.CodeErase
import VerifiedGarbage.Proof.Ecdsa.X86_64.Verified
import VerifiedGarbage.Proof.EcKey.X86_64.LitAdx
public import VerifiedGarbage.Impl.EcKey.P256.X86_64
public import VerifiedGarbage.Proof.EcKey.X86_64.Verified
import VerifiedGarbage.Proof.Framework.LitShare
public import VerifiedGarbage.Proof.Weierstrass.X86_64.InvSpec
public import VerifiedGarbage.Proof.Weierstrass.CombW
import VerifiedGarbage.Impl.Weierstrass.X86_64.WinJacA
import VerifiedGarbage.Proof.EcKey.X86_64.Lit
import VerifiedGarbage.Proof.Ecdsa.X86_64.LitAdx
meta import VerifiedGarbage.Proof.Ecdsa.X86_64.VerifiedAdx
meta import VerifiedGarbage.Proof.Framework.X86_64.TaintErase
meta import VerifiedGarbage.Proof.Weierstrass.X86_64.CallVerified
meta import VerifiedGarbage.Proof.Weierstrass.X86_64.CodeErase
meta import VerifiedGarbage.Proof.Ecdsa.X86_64.Verified
meta import VerifiedGarbage.Proof.EcKey.X86_64.LitAdx
meta import VerifiedGarbage.Proof.EcKey.X86_64.Verified
meta import VerifiedGarbage.Impl.EcKey.P256.X86_64
meta import VerifiedGarbage.Proof.Framework.LitShare
meta import VerifiedGarbage.Proof.Weierstrass.X86_64.InvSpec
meta import VerifiedGarbage.Proof.Weierstrass.CombW
meta import VerifiedGarbage.Impl.Weierstrass.X86_64.WinJacA
meta import VerifiedGarbage.Proof.EcKey.X86_64.Lit
meta import VerifiedGarbage.Proof.Ecdsa.X86_64.LitAdx
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.X86_64.Lit
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.X86_64.Lit
import VerifiedGarbage.Proof.P256.X86_64.Shared
import VerifiedGarbage.Proof.Framework.X86_64.OutlineVerified

/-!
# P-256 public keys on x86-64 with BMI2 and ADX: `Verified`

As `Verified.lean`, for `p256x` (`p256` multiplying with BMI2 and ADX): the
same curve, so the same precondition and postcondition.
-/

@[expose] public section

namespace VG.Proof.EcKey.X86_64

open VG VG.X86_64 VG.Impl.Ecdsa.X86_64 VG.Impl.EcKey.X86_64
open VG.Proof.Ecdsa.X86_64

/-- `publicKeyP256Adx` without its displacements, as a literal of shared blocks
(`materialize_shared`): what its constant-time check analyses
(`Proof/Framework/X86_64/TaintErase.lean`), and its checks of every
instruction (`Proof/Weierstrass/X86_64/CodeErase.lean`). -/
def publicKeyP256AdxErased : Prog isa := Code.erase publicKeyP256Adx

materialize_shared publicKeyP256AdxErased

theorem pk_checks_adx : publicKeyP256Adx.InlineOkNB 2 bSp = true := by lit_decide

/-- `InlineOkN`, calls nested two deep (`vg_p256_mul_base_adx` calls the comb's
additions and doubling), checked once for every theorem that needs it. -/
theorem pk_inlineOk_adx : publicKeyP256Adx.InlineOkN 2 = true := Code.inlineOkN_of_B pk_checks_adx

/-- The public key inlined at every depth is the code the proofs run. -/
theorem pk_inlineAll_adx : publicKeyP256Adx.inlineAll = publicKeyI p256x := by kernel_rfl

theorem pk_x86_adx (hL : Weierstrass.Law Spec.P256.curve)
    (hI : Weierstrass.X86_64.InvSounds)
    (s : State) (hs : pkX86_64.pre s) :
    ∃ t s', Exec isa publicKeyP256Adx.inlineAll s t s' ∧ abiPreserved s s' ∧ pkX86_64.post s s' :=
  pk_x86_of (p256x_ok hI) hL ⟨fun _ h => (by cases h), fun _ h => by cases h⟩ (p256x_mulBase hL hI)
    (fun _ h => { pre_of h with }) (fun _ _ => post_of rfl) pk_inlineAll_adx
    pk_inlineOk_adx (by
      rw [← Code.allInstrs_mapBlocks (f := Instr.erase) fun i => by rw [loadsMxcsr_erase]]
      show publicKeyP256AdxErased.allInstrs _ = true
      lit_decide) (by
      rw [← Code.allInstrs_mapBlocks (f := Instr.erase) fun i => by rw [Taint.clobbers_erase]]
      show publicKeyP256AdxErased.allInstrs _ = true
      lit_decide) (by lit_decide) s hs


theorem pk_ct_adx : ConstantTime isa pkX86_64.pre pkX86_64.pub publicKeyP256Adx :=
  VG.Taint.constantTime_mapBlocks (c' := publicKeyP256AdxErased) (taintSym_eraseInv ["VG_P256_COMB", "VG_P256_COMB_TOP"])
    (Taint.ofRegs [.rdi, .rsi, .rdx, .rsp]) rfl
    (fun _ _ _ _ ⟨h0, h1, h2, h3, hsy, hsyT⟩ => ⟨Taint.agree_ofRegs fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact h1
      · exact h2
      · exact h3
      · exact h0, fun n hn => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
        rcases hn with rfl | rfl
        · exact hsy
        · exact hsyT⟩)
    rfl (by taint_decide)

theorem pkS_checks_adx : publicKeyP256AdxS.InlineOkNB 3 bSp = true := by lit_decide

theorem pkS_inlineOk_adx : publicKeyP256AdxS.InlineOkN 3 = true := Code.inlineOkN_of_B pkS_checks_adx

theorem pk_verified_adx (hL : Weierstrass.Law Spec.P256.curve)
    (hI : Weierstrass.X86_64.InvSounds) :
    Verified X86_64.target publicKeyP256AdxS
      (Spec.EcKey.P256.inst.publicKeyContract (X86_64.abi.withConsts p256.combConsts) 24) :=
  Verified.outlined (Code.OkN_succ pk_inlineOk_adx) pkS_inlineOk_adx (Proof.P256.X86_64.Shared.same publicKeyP256Adx) (by decide)
    (pk_x86_adx hL hI) pk_ct_adx implies24 (fun _ h => Sig.clearN_of_pre_consts (d := 2) h) pk_patch
    fun s₁ s₂ h₁ h₂ hp => (implies.pub s₁ s₂ (Sig.pre_stack0_le h₁) (Sig.pre_stack0_le h₂) hp).1


theorem publicKeyAdx_codeSp : (publicKeyP256AdxS).all (fun i => !VG.X86_64.isa.writesSp i) = true :=
  Code.spSafe_of_bits rfl (Code.allInstrs_of_inlineOkNB pkS_checks_adx)

/-- `vg_ec_p256_public_key_adx` as emitted (`Impl.EcKey.X86_64.Fn.publicKeyP256Adx`), its cleanup included, meets its contract in
constant time and returns without secret residue. -/
theorem publicKeyAdx_scrubbed.body (hL : Weierstrass.Law Spec.P256.curve)
    (hI : Weierstrass.X86_64.InvSounds) :
    VerifiedScrubbed X86_64.target Impl.EcKey.X86_64.Fn.publicKeyP256Adx.body
      (Spec.EcKey.P256.publicKeyApi.contract (X86_64.abi.withConsts Impl.Ecdsa.X86_64.p256.combConsts) 24) 32 :=
  X86_64.Scrub.verifiedScrubbedAll (api := Spec.EcKey.P256.publicKeyApi)
    { code := publicKeyP256AdxS
      stack := 24
      verified := pk_verified_adx hL hI
      spSafe := publicKeyAdx_codeSp } .avx (EcKey.X86_64.Scrub.publicKeyOut_consts Spec.EcKey.P256.inst 24 Impl.Ecdsa.X86_64.p256.combConsts)

/-- `publicKeyAdx_scrubbed.body` in a frame with a record. -/
theorem publicKeyAdx_scrubbed (hL : Weierstrass.Law Spec.P256.curve)
    (hI : Weierstrass.X86_64.InvSounds) :
    VerifiedScrubbed X86_64.target Impl.EcKey.X86_64.Fn.publicKeyP256Adx (Spec.EcKey.P256.publicKeyApi.contract (X86_64.abi.withConsts Impl.Ecdsa.X86_64.p256.combConsts) (24 + 16)) 32 :=
  X86_64.Scrub.framed_scrubKs (c := publicKeyP256AdxS) (n := 24) (publicKeyAdx_scrubbed.body hL hI)
    ((EcKey.X86_64.Scrub.publicKeyOut_consts Spec.EcKey.P256.inst 24 Impl.Ecdsa.X86_64.p256.combConsts)) (publicKeyAdx_codeSp) (by lit_decide) (Nat.le_refl _) (by lit_decide)
    (hsat := by exact VG.X86_64.sat_constsOf [] (by decide) (by decide) (by decide +kernel) (by decide +kernel) (VG.X86_64.tablesOk_two (by decide) p256W_length p256TW_length (by decide)) (by first | trivial | (rw [Curry.apply_const]; trivial)))

theorem publicKeyAdx_spSafe : Impl.EcKey.X86_64.Fn.publicKeyP256Adx.all (fun i => !VG.X86_64.isa.writesSp i) = true := by
  unfold Impl.EcKey.X86_64.Fn.publicKeyP256Adx
  refine VG.X86_64.Scrub.framed_spSafe ?_
  unfold Impl.EcKey.X86_64.Fn.publicKeyP256Adx.body
  exact X86_64.Scrub.scrubKs_spSafe publicKeyAdx_codeSp

end VG.Proof.EcKey.X86_64
