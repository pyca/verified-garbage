module

public import VerifiedGarbage.Proof.Framework.X86_64.InstrBits
import VerifiedGarbage.Proof.Framework.X86_64.ScrubProved
import VerifiedGarbage.Proof.Framework.X86_64.SatOf
public import VerifiedGarbage.Proof.Framework.X86_64.FramedScrub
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
import VerifiedGarbage.Proof.Ecdh.X86_64.LitIfma
import VerifiedGarbage.Proof.Framework.KernelRfl
public import VerifiedGarbage.Proof.Ecdh.X86_64.Verified
public import VerifiedGarbage.Proof.Ecdh.X86_64.WinJac
public import VerifiedGarbage.Impl.Ecdh.P256.X86_64.Ifma
import VerifiedGarbage.Proof.Framework.LitShare
import VerifiedGarbage.Proof.Ecdh.X86_64.Lit
import VerifiedGarbage.Proof.Ecdsa.X86_64.LitAdx
import VerifiedGarbage.Proof.Ecdsa.X86_64.Verified
meta import VerifiedGarbage.Proof.Ecdsa.X86_64.VerifiedAdx
meta import VerifiedGarbage.Proof.Framework.X86_64.TaintErase
meta import VerifiedGarbage.Proof.Weierstrass.X86_64.CallVerified
meta import VerifiedGarbage.Proof.P256.X86_64.WinJac
meta import VerifiedGarbage.Proof.Framework.X86_64.CallInlineSig
meta import VerifiedGarbage.Proof.Ecdh.X86_64.LitIfma
meta import VerifiedGarbage.Proof.Framework.KernelRfl
meta import VerifiedGarbage.Proof.Ecdh.X86_64.Verified
meta import VerifiedGarbage.Proof.Ecdh.X86_64.WinJac
meta import VerifiedGarbage.Impl.Ecdh.P256.X86_64.Ifma
meta import VerifiedGarbage.Proof.Framework.LitShare
meta import VerifiedGarbage.Proof.Ecdh.X86_64.Lit
meta import VerifiedGarbage.Proof.Ecdsa.X86_64.LitAdx
meta import VerifiedGarbage.Proof.Ecdsa.X86_64.Verified
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.X86_64.Lit
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.X86_64.Lit
import VerifiedGarbage.Proof.Ecdh.X86_64.WinJacOdd
public import VerifiedGarbage.Proof.P256.X86_64.Ifma.EcdhLoop
import VerifiedGarbage.Proof.Weierstrass.X86_64.MxcsrInline

/-!
# ECDH over P-256 on x86-64 with AVX512_IFMA: `Verified`

As `VerifiedAdx.lean`, for the code whose window method's loop is in vectors
(`Impl/P256/X86_64/Ifma/Ecdh.lean`): `mulQP256Ifma_ok` is `mulQJO_with`
(`WinJacOdd.lean`) with `vwindowO_ok` (`Proof/P256/X86_64/Ifma/EcdhLoop.lean`)
for its window method, which also writes the vectors' part of the working
space (`eV`), apart from what the exchange keeps (`mulQP256Ifma_w`). The code
loads MXCSR, and loads the caller's back (`exchangeP256Ifma_ctl`), so the
calling convention's obligations are `ecdh_x86_of_ctl`'s.
-/

@[expose] public section

namespace VG.Proof.Ecdh.X86_64

open VG VG.X86_64 VG.Impl.Ecdsa.X86_64 VG.Impl.Ecdh.X86_64
open VG.Proof.Ecdsa.X86_64

/-- The window method's working space for P-256 leaves the vectors' part (`EVLay`). -/
theorem evLay (hI : Weierstrass.X86_64.InvSounds) :
    Proof.P256.X86_64.Ifma.EVLay (Impl.Ecdh.X86_64.Cfg.jwinCfgO p256x) wide where
  lay := jwLayQO (p256x_ok hI) (Or.inl rfl)
  n4 := rfl
  sz := by decide
  below := by decide
  ro := by decide
  bits := by decide
  mo := by decide
  T := by decide

/-- The window method's selection of an entry does not write `r12`, where MXCSR is saved. -/
theorem digitSel_r12 : ((Impl.Ecdh.X86_64.Cfg.jwinCfgO p256x).digitO ++
    (Impl.Ecdh.X86_64.Cfg.jwinCfgO p256x).select).all (fun i => !Taint.clobbers i .r12) = true := by
  decide +kernel

theorem negY_r12 : (Impl.Ecdh.X86_64.Cfg.jwinCfgO p256x).tc.negY.all (fun i => !Taint.clobbers i .r12) = true := by
  decide +kernel

theorem noR12_of_all {l : List Instr} (h : l.all (fun i => !Taint.clobbers i .r12) = true) :
    ∀ i ∈ instrs (Code.block (C := Cond) l), Taint.clobbers i .r12 = false := fun i hi => by
  have := List.all_eq_true.mp h i hi
  simpa using this

/-- The window method with its loop in vectors computes `[d]P` on P-256 (`mulQJO_with`,
`vwindowO_ok`), writing the vectors' part of the working space too. -/
theorem mulQP256Ifma_ok (hI : Weierstrass.X86_64.InvSounds) (hL : Weierstrass.Law Spec.P256.curve)
    (hO : Weierstrass.PrimeOrder Spec.P256.curve) (hK : Weierstrass.KilledByN Spec.P256.curve) :
    MulOk p256x mulQP256Ifma (mulQJW p256x ++ Proof.P256.X86_64.Ifma.eV) :=
  mulQJO_with (p256x_ok hI) (Or.inl rfl) hL hK (by decide) (by decide)
    (fun w hw => Or.inr (by rw [List.mem_singleton.mp hw]; decide))
    (fun w hw => Or.inl (by rw [List.mem_singleton.mp hw]; decide))
    (fun hP _ hkJ _ _ hs hM hF => Proof.P256.X86_64.Ifma.vwindowO_ok (evLay hI)
      (Weierstrass.unitMod_pow_two (p256x_ok hI).p_odd _) hL (p256x_ok hI).am3 hO (p256x_ok hI).p_lt
      (show p256x.mont 1 < p256x.C.p from Nat.mod_lt _ (by decide))
      (show Weierstrass.toM p256x.C.p (2 ^ (64 * p256x.n)) (p256x.mont 1) = 1 by
        rw [toM_cmont (p256x_ok hI)]; rfl)
      (by decide) (by decide) (by decide) (noR12_of_all digitSel_r12) (noR12_of_all negY_r12) hP hkJ hs hM hF
      (by kernel_rfl))

/-- What the multiplication writes keeps the constants, `d` and the flag (`MulW`). -/
theorem mulQP256Ifma_w (hI : Weierstrass.X86_64.InvSounds) :
    MulW p256x (mulQJW p256x ++ Proof.P256.X86_64.Ifma.eV) where
  fixed := (mulQJ_w (p256x_ok hI)).fixed.append fun w hw =>
    Or.inr (by rw [List.mem_singleton.mp hw]; decide)
  d := apart_append (mulQJ_w (p256x_ok hI)).d fun w hw =>
    Or.inl (by rw [List.mem_singleton.mp hw]; decide)
  flag := apart_append (mulQJ_w (p256x_ok hI)).flag fun w hw =>
    Or.inl (by rw [List.mem_singleton.mp hw]; decide)

/-- What `ecdh_x86_of_ctlV` asks of the code, in one evaluation. -/
theorem exchangeP256Ifma_checks :
    exchangeP256Ifma.InlineOkB (bNs + bFp) = true ∧ ctlOk exchangeP256Ifma = true ∧
      exchangeParkM exchangeP256Ifma.inline = true ∧ exchangeTailK exchangeP256Ifma.inline = true := by
  lit_decide

theorem exchangeP256Ifma_ctl : ctlOk exchangeP256Ifma = true := exchangeP256Ifma_checks.2.1

theorem ecdh_x86_ifma (hL : Weierstrass.Law Spec.P256.curve) (hI : Weierstrass.X86_64.InvSounds)
    (hO : Weierstrass.PrimeOrder Spec.P256.curve) (hK : Weierstrass.KilledByN Spec.P256.curve) (s : State)
    (hs : ecdhX86_64.pre s) :
    ∃ t s', Exec isa exchangeP256Ifma.inline s t s' ∧ abiPreserved s s' ∧ ecdhX86_64.post s s' :=
  ecdh_x86_of_ctlV (p256x_ok hI) hL (mulQP256Ifma_ok hI hL hO hK) (mulQP256Ifma_w hI)
    (fun _ h => { pre_of h with }) (fun _ _ => post_of) rfl (noSpFp_of_B rfl rfl exchangeP256Ifma_checks.1)
    (Code.inlineOk_of_B exchangeP256Ifma_checks.1) exchangeP256Ifma_checks.2.1 exchangeP256Ifma_checks.2.2.1
    exchangeP256Ifma_checks.2.2.2 s hs

/-- `exchangeP256Ifma` without its displacements, as a literal of shared blocks
(`materialize_shared`): what its constant-time check analyses
(`Proof/Framework/X86_64/TaintErase.lean`). -/
def exchangeP256IfmaErased : Prog isa := Code.erase exchangeP256Ifma

materialize_shared exchangeP256IfmaErased

theorem ecdh_ct_ifma : ConstantTime isa ecdhX86_64.pre ecdhX86_64.pub exchangeP256Ifma :=
  VG.Taint.constantTime_mapBlocks (c' := exchangeP256IfmaErased) taintS_eraseInv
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

theorem exchangeP256IfmaS_checks : exchangeP256IfmaS.InlineOkNB 2 bSp = true := by lit_decide

theorem ecdh_verified_ifma (hL : Weierstrass.Law Spec.P256.curve) (hI : Weierstrass.X86_64.InvSounds)
    (hO : Weierstrass.PrimeOrder Spec.P256.curve) (hK : Weierstrass.KilledByN Spec.P256.curve) :
    Verified X86_64.target exchangeP256IfmaS
      (Spec.Ecdh.Instance.exchangeContract Spec.EcKey.P256.inst X86_64.abi 16) :=
  ecdhS_verified (Code.inlineOk_of_B exchangeP256Ifma_checks.1) (Code.inlineOkN_of_B exchangeP256IfmaS_checks) (ecdh_x86_ifma hL hI hO hK) ecdh_ct_ifma

/-! ## Without secret residue -/

theorem exchangeIfma_codeSp : exchangeP256IfmaS.all (fun i => !VG.X86_64.isa.writesSp i) = true :=
  Code.spSafe_of_bits rfl (Code.allInstrs_of_inlineOkNB exchangeP256IfmaS_checks)

/-- `vg_ecdh_p256_ifma` as emitted (`Impl.Ecdh.X86_64.Fn.exchangeP256Ifma`), its cleanup
included, meets its contract in constant time and returns without secret residue. -/
theorem exchangeIfma_scrubbed.body (hL : Weierstrass.Law Spec.P256.curve) (hI : Weierstrass.X86_64.InvSounds)
    (hO : Weierstrass.PrimeOrder Spec.P256.curve) (hK : Weierstrass.KilledByN Spec.P256.curve) :
    VerifiedScrubbed X86_64.target Impl.Ecdh.X86_64.Fn.exchangeP256Ifma.body
      (Spec.Ecdh.P256.exchangeApi.contract X86_64.abi 16) 32 :=
  X86_64.Scrub.verifiedScrubbedAll (api := Spec.Ecdh.P256.exchangeApi)
    { code := exchangeP256IfmaS
      stack := 16
      verified := ecdh_verified_ifma hL hI hO hK
      spSafe := exchangeIfma_codeSp } .evex (VG.Proof.EcKey.X86_64.Scrub.exchangeOut _ _)

/-- `exchangeIfma_scrubbed.body` in a frame with a record. -/
theorem exchangeIfma_scrubbed (hL : Weierstrass.Law Spec.P256.curve) (hI : Weierstrass.X86_64.InvSounds)
    (hO : Weierstrass.PrimeOrder Spec.P256.curve) (hK : Weierstrass.KilledByN Spec.P256.curve) :
    VerifiedScrubbed X86_64.target Impl.Ecdh.X86_64.Fn.exchangeP256Ifma (Spec.Ecdh.P256.exchangeApi.contract X86_64.abi (16 + 16)) 32 :=
  X86_64.Scrub.framed_scrubKs (c := exchangeP256IfmaS) (n := 16) (exchangeIfma_scrubbed.body hL hI hO hK)
    ((VG.Proof.EcKey.X86_64.Scrub.exchangeOut _ _)) (exchangeIfma_codeSp) (by lit_decide) (Nat.le_refl _) (by lit_decide)
    (hsat := by exact VG.X86_64.sat_regsOf [] (by decide) (by decide) (by decide +kernel) (by first | trivial | (rw [Curry.apply_const]; trivial)))

theorem exchangeIfma_spSafe :
    Impl.Ecdh.X86_64.Fn.exchangeP256Ifma.all (fun i => !VG.X86_64.isa.writesSp i) = true := by
  unfold Impl.Ecdh.X86_64.Fn.exchangeP256Ifma
  refine VG.X86_64.Scrub.framed_spSafe ?_
  unfold Impl.Ecdh.X86_64.Fn.exchangeP256Ifma.body
  exact X86_64.Scrub.scrubKs_spSafe exchangeIfma_codeSp

end VG.Proof.Ecdh.X86_64
