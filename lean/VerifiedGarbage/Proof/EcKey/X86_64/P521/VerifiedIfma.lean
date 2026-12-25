module

import VerifiedGarbage.Proof.Framework.X86_64.SatOf
public import VerifiedGarbage.Proof.Framework.X86_64.GoFramed
public import VerifiedGarbage.Proof.Framework.X86_64.Parts
meta import VerifiedGarbage.Proof.Framework.X86_64.Parts
public import VerifiedGarbage.TCB.Registration
import VerifiedGarbage.Proof.Framework.KernelRfl
import VerifiedGarbage.Proof.EcKey.X86_64.Scrub.Out
import VerifiedGarbage.Proof.Framework.X86_64.ScrubProved
import VerifiedGarbage.Proof.Ecdsa.X86_64.P521.VerifiedAdx
import VerifiedGarbage.Proof.Ecdsa.X86_64.P521.VerifiedIfma
import VerifiedGarbage.Proof.EcKey.X86_64.P521.VerifiedAdx
import VerifiedGarbage.Proof.Weierstrass.X86_64.CodeErase
public import VerifiedGarbage.Proof.Framework.X86_64.TaintErase
import VerifiedGarbage.Proof.P521.X86_64.TaintSumsAdx
import VerifiedGarbage.Proof.Weierstrass.X86_64.CallVerified
import VerifiedGarbage.Proof.EcKey.X86_64.P521.LitIfma
public import VerifiedGarbage.Impl.EcKey.P521.X86_64.Ifma
public import VerifiedGarbage.Proof.EcKey.X86_64.P521.Verified
import VerifiedGarbage.Proof.Framework.LitShare
public import VerifiedGarbage.Proof.EcKey.X86_64.Main
import VerifiedGarbage.Proof.EcKey.X86_64.P521.Lit
import VerifiedGarbage.Proof.Ecdsa.X86_64.P521.LitIfma
import VerifiedGarbage.Proof.Weierstrass.X86_64.FieldErase
meta import VerifiedGarbage.Proof.Ecdsa.X86_64.P521.VerifiedAdx
meta import VerifiedGarbage.Proof.Weierstrass.X86_64.CodeErase
meta import VerifiedGarbage.Proof.Framework.X86_64.TaintErase
meta import VerifiedGarbage.Proof.P521.X86_64.TaintSumsAdx
meta import VerifiedGarbage.Proof.Weierstrass.X86_64.CallVerified
meta import VerifiedGarbage.Proof.EcKey.X86_64.P521.LitIfma
meta import VerifiedGarbage.Proof.EcKey.X86_64.P521.Verified
meta import VerifiedGarbage.Impl.EcKey.P521.X86_64.Ifma
meta import VerifiedGarbage.Proof.Framework.LitShare
meta import VerifiedGarbage.Proof.EcKey.X86_64.Main
meta import VerifiedGarbage.Proof.EcKey.X86_64.P521.Lit
meta import VerifiedGarbage.Proof.Ecdsa.X86_64.P521.LitIfma
meta import VerifiedGarbage.Proof.Weierstrass.X86_64.FieldErase

/-!
# P-521 public keys on x86-64 with AVX512_IFMA: `Verified`

As `VerifiedAdx.lean`, with `[d]G` by the comb in vectors.
-/

@[expose] public section

namespace VG.Proof.EcKey.X86_64.P521

open VG VG.X86_64 VG.Impl.Ecdsa.X86_64 VG.Impl.EcKey.X86_64
open VG.Proof.Ecdsa.X86_64 VG.Proof.Ecdsa.X86_64.P521

/-- `publicKeyP521Ifma` without its displacements, as a literal of shared blocks
(`materialize_shared`): what its checks of every instruction evaluate
(`Proof/Weierstrass/X86_64/CodeErase.lean`). -/
def publicKeyP521IfmaErased : Prog isa := Code.erase publicKeyP521Ifma

materialize_shared publicKeyP521IfmaErased

/-- `InlineOkN`, calls nested two deep, checked once for every theorem that
needs it. -/
theorem pk_inlineOk_ifma : publicKeyP521Ifma.InlineOkN 2 = true := by lit_decide

theorem pk_inlineAll_ifma : (publicKeyP521Ifma.joinCallsTo "vg_divsteps14").inlineAll = publicKeyP p521xs mulBaseP521Ifma.inline := by kernel_rfl

private theorem pk_parkP_ifma : pkParkP (publicKeyP521Ifma.joinCallsTo "vg_divsteps14").inlineAll = true := by lit_decide

private theorem pk_tailXP_ifma : pkTailXP (publicKeyP521Ifma.joinCallsTo "vg_divsteps14").inlineAll = true := by lit_decide

theorem pre_ofXS {s : State} (h : pkX86_64S.pre s) : PkPre p521xs s := by
  obtain ⟨h1, h2, h3, h4, h5, -, -, h8, h9, held, fit, hdw⟩ := h
  refine ⟨by rw [h1, p521xs_combConsts, p521s_constRegions, show p521xs.C.len = 66 from rfl]; simp only [
    List.cons_append, List.nil_append], h2, h3, h4, h5, h8, h9, ?_⟩
  rw [TblsHeld, p521xs_combConsts]
  refine ⟨fun c hc => ?_, fun t ht => ?_⟩
  · simp only [List.mem_singleton] at hc; subst hc; exact held
  · simp only [p521s_constRegions, List.mem_singleton] at ht; subst ht
    refine ⟨fit, fun r hr => hdw r ?_⟩
    rw [h2] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
    rcases hr with h | h <;> simp [h]

theorem post_ofXS {s s' : State} (h : PkPost p521xs s s') : pkX86_64S.post s s' := by
  unfold PkPost at h
  dsimp only [pkX86_64S, pkX86_64]
  revert h
  generalize hq : pk s.mem (s.gpr .rsi) = q
  rw [show Spec.EcKey.publicKey p521xs.C (dk p521xs s) = pk s.mem (s.gpr .rsi) from rfl, hq]
  rcases q with _ | _ | ⟨x, y⟩ <;> exact id

theorem pk_x86_ifma (hL : Weierstrass.Law Spec.P521.curve) (hO : Weierstrass.PrimeOrder Spec.P521.curve)
    (hI : Weierstrass.X86_64.InvSounds) (hII : Weierstrass.X86_64.InvSoundsI9) (s : State) (hs : pkX86_64S.pre s) :
    ∃ t s', Exec isa publicKeyP521Ifma.inlineAll s t s' ∧ abiPreserved s s' ∧ pkX86_64S.post s s' := by
  obtain ⟨t, s', he, hsv, hpost⟩ := publicKey_okV (p521xs_ok hI hII).toBaseCfgOk hL (mulBaseIfma_gMul hI hII hL hO)
    (by have h := pk_parkP_ifma; rw [pk_inlineAll_ifma] at h; exact h)
    (by have h := pk_tailXP_ifma; rw [pk_inlineAll_ifma] at h; exact h) (pre_ofXS hs)
  replace he := SameRuns.of_joinCallsTo pk_inlineAll_ifma _ _ _ he
  have hsp := Code.clobbers_rsp_of_inlineOkN pk_inlineOk_ifma
  have F := (Exec.regions he (Code.noCalls_inlineAll pk_inlineOk_ifma)).2.2
  obtain ⟨-, hwr, -, -, -, hro, hrs, -, -, -⟩ := hs
  refine ⟨t, s', he, abiPreserved_of_exec (by
    refine Code.allInstrs_inlineAll ?_
    rw [← Code.allInstrs_mapBlocks (f := Instr.erase) fun i => by rw [loadsMxcsr_erase]]
    show publicKeyP521IfmaErased.allInstrs _ = true
    lit_decide) he
    ⟨fun r hr => ?_, ?_⟩, post_ofXS hpost⟩
  · simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hsv _ (by decide)
    · exact Exec.gpr (Code.clobbers_of_allInstrs (Code.allInstrs_inlineAll (by
        rw [← Code.allInstrs_mapBlocks (f := Instr.erase) fun i => by rw [Taint.clobbers_erase]]
        show publicKeyP521IfmaErased.allInstrs _ = true
        lit_decide))) he
    · exact Exec.gpr hsp he
    · exact hsv _ (by decide)
    · exact hsv _ (by decide)
    · exact hsv _ (by decide)
    · exact hsv _ (by decide)
  · rw [hwr] at F
    exact F.readW (r := ⟨s.gpr .rsp, 8⟩) (Region.contains_self _ _) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro r (rfl | rfl)
      · exact hro
      · exact hrs) (by decide)

theorem pk_ct_ifma : ConstantTime isa pkX86_64S.pre pkX86_64S.pub publicKeyP521Ifma := by
  obtain ⟨_, hc⟩ : ∃ h, ((taintSym ["VG_P521_HCOMB6"]).check
      (Taint.ofRegs [.rdi, .rsi, .rdx, .rsp]) publicKeyP521Ifma h).isSome = true := by
    taint_decide_sum [Proof.P521.X86_64.invPXSumS]
  refine VG.Taint.constantTime (A := taintSym ["VG_P521_HCOMB6"]) (Taint.ofRegs [.rdi, .rsi, .rdx, .rsp]) ?_ hc
  exact fun _ _ _ _ ⟨h0, h1, h2, h3, hsy⟩ => ⟨Taint.agree_ofRegs fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact h1
      · exact h2
      · exact h3
      · exact h0, fun n hn => by simp only [List.mem_singleton] at hn; subst hn; exact hsy⟩

theorem pk_verified_ifma (hL : Weierstrass.Law Spec.P521.curve) (hO : Weierstrass.PrimeOrder Spec.P521.curve)
    (hI : Weierstrass.X86_64.InvSounds) (hII : Weierstrass.X86_64.InvSoundsI9) :
    Verified X86_64.target publicKeyP521Ifma
      (Spec.EcKey.P521.inst.publicKeyContract (X86_64.abi.withConsts p521s.combConsts) 16) :=
  Verified.of_inlineAll_ct pk_inlineOk_ifma (by decide) (pk_x86_ifma hL hO hI hII) pk_ct_ifma implies16S
    (fun _ h => Sig.clearN_of_pre_consts (d := 1) h) pk_patchS

theorem publicKeyIfma_codeSp : (publicKeyP521Ifma).all (fun i => !VG.X86_64.isa.writesSp i) = true := by
  sp_safe

/-- `vg_ec_p521_public_key_ifma` as emitted (`Impl.EcKey.X86_64.Fn.publicKeyP521Ifma`), its cleanup included, meets its contract in
constant time and returns without secret residue. -/
theorem publicKeyIfma_scrubbed.body (hL : Weierstrass.Law Spec.P521.curve) (hO : Weierstrass.PrimeOrder Spec.P521.curve)
    (hI : Weierstrass.X86_64.InvSounds) (hII : Weierstrass.X86_64.InvSoundsI9) :
    VerifiedScrubbed X86_64.target Impl.EcKey.X86_64.Fn.publicKeyP521Ifma.body (Spec.EcKey.P521.publicKeyApi.contract (X86_64.abi.withConsts Impl.Ecdsa.X86_64.p521s.combConsts) 16) 32 :=
  X86_64.Scrub.verifiedScrubbedAll (api := Spec.EcKey.P521.publicKeyApi)
    { code := publicKeyP521Ifma
      stack := 16
      verified := pk_verified_ifma hL hO hI hII
      spSafe := publicKeyIfma_codeSp } .evex (EcKey.X86_64.Scrub.publicKeyOut_consts Spec.EcKey.P521.inst 16 Impl.Ecdsa.X86_64.p521s.combConsts)

/-- `publicKeyIfma_scrubbed.body` in a frame record of Go's shape. -/
theorem publicKeyIfma_scrubbed (hL : Weierstrass.Law Spec.P521.curve) (hO : Weierstrass.PrimeOrder Spec.P521.curve)
    (hI : Weierstrass.X86_64.InvSounds) (hII : Weierstrass.X86_64.InvSoundsI9) :
    VerifiedScrubbed X86_64.target Impl.EcKey.X86_64.Fn.publicKeyP521Ifma
      (Spec.EcKey.P521.publicKeyApi.contract (X86_64.abi.withConsts Impl.Ecdsa.X86_64.p521s.combConsts) (16 + 16)) 32 :=
  VG.X86_64.goFramed_scrubKs (c := publicKeyP521Ifma) (n := 16) (publicKeyIfma_scrubbed.body hL hO hI hII)
    ((EcKey.X86_64.Scrub.publicKeyOut_consts Spec.EcKey.P521.inst 16 Impl.Ecdsa.X86_64.p521s.combConsts)) (publicKeyIfma_codeSp) (by lit_decide) (Nat.le_refl _) (by lit_decide)
    (hsat := by exact VG.X86_64.sat_constsOf [] (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by first | trivial | (rw [Curry.apply_const]; trivial)))

theorem publicKeyIfma_spSafe : Impl.EcKey.X86_64.Fn.publicKeyP521Ifma.all (fun i => !VG.X86_64.isa.writesSp i) = true := by
  unfold Impl.EcKey.X86_64.Fn.publicKeyP521Ifma
  refine VG.X86_64.goFramed_spSafe ?_
  unfold Impl.EcKey.X86_64.Fn.publicKeyP521Ifma.body
  exact X86_64.Scrub.scrubKs_spSafe publicKeyIfma_codeSp

end VG.Proof.EcKey.X86_64.P521
