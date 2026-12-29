module

public import VerifiedGarbage.Proof.Framework.X86_64.InstrBits
public import VerifiedGarbage.Proof.P521.X86_64.Shared
import VerifiedGarbage.Proof.Framework.X86_64.OutlineVerified
meta import VerifiedGarbage.Proof.P521.X86_64.Shared
import VerifiedGarbage.Proof.Framework.X86_64.SatOf
public import VerifiedGarbage.Proof.Framework.X86_64.GoFramed
public import VerifiedGarbage.Proof.Framework.X86_64.Parts
meta import VerifiedGarbage.Proof.Framework.X86_64.Parts
public import VerifiedGarbage.TCB.Registration
import VerifiedGarbage.Proof.Framework.KernelRfl
import VerifiedGarbage.Proof.EcKey.X86_64.Scrub.Out
import VerifiedGarbage.Proof.Framework.X86_64.ScrubProved
import VerifiedGarbage.Proof.Ecdsa.X86_64.P521.VerifiedAdx
import VerifiedGarbage.Proof.Ecdsa.X86_64.P521.VerifiedAvx2
import VerifiedGarbage.Proof.EcKey.X86_64.P521.VerifiedAdx
import VerifiedGarbage.Proof.Weierstrass.X86_64.CodeErase
public import VerifiedGarbage.Proof.Framework.X86_64.TaintErase
import VerifiedGarbage.Proof.P521.X86_64.TaintSumsAdx
import VerifiedGarbage.Proof.P521.X86_64.TaintSums
import VerifiedGarbage.Proof.Weierstrass.X86_64.CallVerified
import VerifiedGarbage.Proof.EcKey.X86_64.P521.LitAvx2
public import VerifiedGarbage.Impl.EcKey.P521.X86_64.Avx2
public import VerifiedGarbage.Proof.EcKey.X86_64.P521.Verified
import VerifiedGarbage.Proof.Framework.LitShare
public import VerifiedGarbage.Proof.EcKey.X86_64.Main
import VerifiedGarbage.Proof.EcKey.X86_64.P521.Lit
import VerifiedGarbage.Proof.Ecdsa.X86_64.P521.LitAvx2
import VerifiedGarbage.Proof.Weierstrass.X86_64.FieldErase
meta import VerifiedGarbage.Proof.Ecdsa.X86_64.P521.VerifiedAdx
meta import VerifiedGarbage.Proof.Weierstrass.X86_64.CodeErase
meta import VerifiedGarbage.Proof.Framework.X86_64.TaintErase
meta import VerifiedGarbage.Proof.P521.X86_64.TaintSumsAdx
meta import VerifiedGarbage.Proof.P521.X86_64.TaintSums
meta import VerifiedGarbage.Proof.Weierstrass.X86_64.CallVerified
meta import VerifiedGarbage.Proof.EcKey.X86_64.P521.LitAvx2
meta import VerifiedGarbage.Proof.EcKey.X86_64.P521.Verified
meta import VerifiedGarbage.Impl.EcKey.P521.X86_64.Avx2
meta import VerifiedGarbage.Proof.Framework.LitShare
meta import VerifiedGarbage.Proof.EcKey.X86_64.Main
meta import VerifiedGarbage.Proof.EcKey.X86_64.P521.Lit
meta import VerifiedGarbage.Proof.Ecdsa.X86_64.P521.LitAvx2
meta import VerifiedGarbage.Proof.Weierstrass.X86_64.FieldErase

/-!
# P-521 public keys on x86-64 with AVX2: `Verified`

As `VerifiedAdx.lean`, with `[d]G` by the comb in vectors.
-/

@[expose] public section

namespace VG.Proof.EcKey.X86_64.P521

open VG VG.X86_64 VG.Impl.Ecdsa.X86_64 VG.Impl.EcKey.X86_64
open VG.Proof.Ecdsa.X86_64 VG.Proof.Ecdsa.X86_64.P521


namespace NoAdx

/-! ## Without ADX: the comb in vectors with the baseline's products (`p521`) -/

/-- `publicKeyP521Avx2NoAdx` without its displacements, as a literal of shared blocks
(`materialize_shared`): what its checks of every instruction evaluate
(`Proof/Weierstrass/X86_64/CodeErase.lean`). -/
def publicKeyP521Avx2NoAdxErased : Prog isa := Code.erase publicKeyP521Avx2NoAdx

materialize_shared publicKeyP521Avx2NoAdxErased

/-- `InlineOkN`, calls nested three deep, checked once for every theorem that
needs it. -/
theorem pk_inlineOk_avx2 : publicKeyP521Avx2NoAdx.InlineOkN 4 = true := by lit_decide

theorem pk_inlineAll_avx2 : (publicKeyP521Avx2NoAdx.joinCallsTo "vg_divsteps14").inlineAll = publicKeyP p521s mulBaseP521Avx2NoAdx.inlineAll := by kernel_rfl

private theorem pk_parkP_avx2 : pkParkP (publicKeyP521Avx2NoAdx.joinCallsTo "vg_divsteps14").inlineAll = true := by lit_decide

private theorem pk_tailXP_avx2 : pkTailXP (publicKeyP521Avx2NoAdx.joinCallsTo "vg_divsteps14").inlineAll = true := by lit_decide

theorem pk_x86_avx2 (hL : Weierstrass.Law Spec.P521.curve)
    (hO : Weierstrass.PrimeOrder Spec.P521.curve)
    (hI : Weierstrass.X86_64.InvSounds) (s : State) (hs : pkX86_64S.pre s) :
    ∃ t s', Exec isa publicKeyP521Avx2NoAdx.inlineAll s t s' ∧ abiPreserved s s' ∧ pkX86_64S.post s s' := by
  obtain ⟨t, s', he, hsv, hpost⟩ := publicKey_okV (Proof.Ecdsa.X86_64.P521.p521s_ok hI).toBaseCfgOk hL (Proof.Ecdsa.X86_64.P521.NoAdx.mulBaseAvx2_gMul hI hL hO)
    (by have h := pk_parkP_avx2; rw [pk_inlineAll_avx2] at h; exact h)
    (by have h := pk_tailXP_avx2; rw [pk_inlineAll_avx2] at h; exact h) (VG.Proof.EcKey.X86_64.P521.pre_ofS hs)
  replace he := SameRuns.of_joinCallsTo pk_inlineAll_avx2 _ _ _ he
  have hsp := Code.clobbers_rsp_of_inlineOkN pk_inlineOk_avx2
  have F := (Exec.regions he (Code.noCalls_inlineAll pk_inlineOk_avx2)).2.2
  obtain ⟨-, hwr, -, -, -, hro, hrs, -, -, -⟩ := hs
  refine ⟨t, s', he, abiPreserved_of_exec (by
    refine Code.allInstrs_inlineAll ?_
    rw [← Code.allInstrs_mapBlocks (f := Instr.erase) fun i => by rw [loadsMxcsr_erase]]
    show publicKeyP521Avx2NoAdxErased.allInstrs _ = true
    lit_decide) he
    ⟨fun r hr => ?_, ?_⟩, VG.Proof.EcKey.X86_64.P521.post_ofS hpost⟩
  · simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hsv _ (by decide)
    · exact Exec.gpr (Code.clobbers_of_allInstrs (Code.allInstrs_inlineAll (by
        rw [← Code.allInstrs_mapBlocks (f := Instr.erase) fun i => by rw [Taint.clobbers_erase]]
        show publicKeyP521Avx2NoAdxErased.allInstrs _ = true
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

theorem pk_ct_avx2 : ConstantTime isa pkX86_64S.pre pkX86_64S.pub publicKeyP521Avx2NoAdx := by
  obtain ⟨_, hc⟩ : ∃ h, ((taintSym ["VG_P521_HCOMB64"]).check
      (Taint.ofRegs [.rdi, .rsi, .rdx, .rsp]) publicKeyP521Avx2NoAdx h).isSome = true := by
    taint_decide_sum [Proof.P521.X86_64.invPSumS]
  refine VG.Taint.constantTime (A := taintSym ["VG_P521_HCOMB64"]) (Taint.ofRegs [.rdi, .rsi, .rdx, .rsp]) ?_ hc
  exact fun _ _ _ _ ⟨h0, h1, h2, h3, hsy⟩ => ⟨Taint.agree_ofRegs fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact h1
      · exact h2
      · exact h3
      · exact h0, fun n hn => by simp only [List.mem_singleton] at hn; subst hn; exact hsy⟩

theorem pkS_checks_avx2 : publicKeyP521Avx2NoAdxS.InlineOkNB 4 bSp = true := by lit_decide

theorem pkS_inlineOk_avx2 : publicKeyP521Avx2NoAdxS.InlineOkN 4 = true := Code.inlineOkN_of_B pkS_checks_avx2

theorem sat_spec32S :
    (Spec.EcKey.P521.inst.publicKeyContract (X86_64.abi.withConsts p521s.combConsts) 32).pre satStateS := by
  have held : ∀ i < p521sW.length, satStateS.mem.readW (satStateS.syms "VG_P521_HCOMB64" +
      BitVec.ofNat 64 (8 * i)) 64 = p521sW.getD i 0 := satMemS_held
  sig_pre [Spec.EcKey.P521.inst, Spec.EcKey.Instance.publicKeyContract,
    Spec.EcKey.Instance.publicKeySig, Spec.P521.curve, Spec.EcKey.scratchWords, X86_64.abi,
    X86_64.argRegs, p521s_combConsts, Abi.withConsts, p521s_constRegions, Abi.constsHeld, stackBelow]
  sig_and_intros
  all_goals first | exact Region.disjoint_of_sep (by decide) | rfl | exact held | decide

/-- The contract with 32 bytes of stack, for the calls' return addresses (`vg_p521_mul_base_avx2_noadx`'s calls nest
three deep). -/
theorem implies32S :
    pkX86_64S.Implies (Spec.EcKey.P521.inst.publicKeyContract (X86_64.abi.withConsts p521s.combConsts) 32) :=
  impliesS.stackS ⟨satStateS, sat_spec32S⟩

/-- The output is apart from the calls' return addresses. -/
theorem pk_patch32S (s b : State) (hv : Mem) (u : Nat → BitVec 64)
    (hs : (Spec.EcKey.P521.inst.publicKeyContract (X86_64.abi.withConsts p521s.combConsts) 32).pre s)
    (hp : pkX86_64S.post s b) : pkX86_64S.post s (b.patch (holeN (s.gpr .rsp) 4) hv u) := by
  obtain ⟨-, hwr, -⟩ := implies32S.pre s hs
  have hb := Clear.wr_bytes (Sig.clearN_of_pre_consts (d := 3) hs) (p := s.gpr .rdi) (n := 133)
    (by rw [hwr]; simp) (by decide)
  simpa only [pkX86_64S, pkX86_64, State.patch_gpr, EcKey.bytesAt_patch hb] using hp

theorem pk_verified_avx2 (hL : Weierstrass.Law Spec.P521.curve)
    (hO : Weierstrass.PrimeOrder Spec.P521.curve)
    (hI : Weierstrass.X86_64.InvSounds) :
    Verified X86_64.target publicKeyP521Avx2NoAdxS
      (Spec.EcKey.P521.inst.publicKeyContract (X86_64.abi.withConsts p521s.combConsts) 32) :=
  Verified.outlined pk_inlineOk_avx2 pkS_inlineOk_avx2 (Proof.P521.X86_64.Shared.same publicKeyP521Avx2NoAdx)
    (by decide) (pk_x86_avx2 hL hO hI) pk_ct_avx2 implies32S
    (fun _ h => Sig.clearN_of_pre_consts (d := 3) h) pk_patch32S
    fun _ _ _ _ h => Sig.rsp_of_pub (pub_consts.mp h).1


theorem publicKeyAvx2_codeSp : publicKeyP521Avx2NoAdxS.all (fun i => !VG.X86_64.isa.writesSp i) = true :=
  Code.spSafe_of_bits rfl (Code.allInstrs_of_inlineOkNB pkS_checks_avx2)

/-- `vg_ec_p521_public_key_avx2` without ADX as emitted (`Impl.EcKey.X86_64.Fn.publicKeyP521Avx2NoAdx`), its cleanup included, meets its contract in
constant time and returns without secret residue. -/
theorem publicKeyAvx2_scrubbed.body (hL : Weierstrass.Law Spec.P521.curve)
    (hO : Weierstrass.PrimeOrder Spec.P521.curve)
    (hI : Weierstrass.X86_64.InvSounds) :
    VerifiedScrubbed X86_64.target Impl.EcKey.X86_64.Fn.publicKeyP521Avx2NoAdx.body ((Spec.EcKey.P521.publicKeyApi Spec.EcKey.P521.wideScratchWords).contract (X86_64.abi.withConsts Impl.Ecdsa.X86_64.p521s.combConsts) 32) 32 :=
  X86_64.Scrub.verifiedScrubbedAll (api := Spec.EcKey.P521.publicKeyApi Spec.EcKey.P521.wideScratchWords)
    { code := publicKeyP521Avx2NoAdxS
      stack := 32
      verified := pk_widen (pk_verified_avx2 hL hO hI)
      spSafe := publicKeyAvx2_codeSp } .avx (EcKey.X86_64.Scrub.publicKeyOut_consts Spec.EcKey.P521.inst 32 Impl.Ecdsa.X86_64.p521s.combConsts
        Spec.EcKey.P521.wideScratchWords)

/-- `publicKeyAvx2_scrubbed.body` in a frame record of Go's shape. -/
theorem publicKeyAvx2_scrubbed (hL : Weierstrass.Law Spec.P521.curve)
    (hO : Weierstrass.PrimeOrder Spec.P521.curve)
    (hI : Weierstrass.X86_64.InvSounds) :
    VerifiedScrubbed X86_64.target Impl.EcKey.X86_64.Fn.publicKeyP521Avx2NoAdx
      ((Spec.EcKey.P521.publicKeyApi Spec.EcKey.P521.wideScratchWords).contract (X86_64.abi.withConsts Impl.Ecdsa.X86_64.p521s.combConsts) (32 + 16)) 32 :=
  VG.X86_64.goFramed_scrubKs (c := publicKeyP521Avx2NoAdxS) (n := 32) (publicKeyAvx2_scrubbed.body hL hO hI)
    ((EcKey.X86_64.Scrub.publicKeyOut_consts Spec.EcKey.P521.inst 32 Impl.Ecdsa.X86_64.p521s.combConsts
        Spec.EcKey.P521.wideScratchWords)) (publicKeyAvx2_codeSp) (by lit_decide) (Nat.le_refl _) (by lit_decide)
    (hsat := by exact VG.X86_64.sat_constsOf [] (by decide) (by decide) (by decide +kernel) (by decide +kernel) (VG.X86_64.tablesOk_one p521sW_length (by decide)) (by first | trivial | (rw [Curry.apply_const]; trivial)))

theorem publicKeyAvx2_spSafe : Impl.EcKey.X86_64.Fn.publicKeyP521Avx2NoAdx.all (fun i => !VG.X86_64.isa.writesSp i) = true := by
  unfold Impl.EcKey.X86_64.Fn.publicKeyP521Avx2NoAdx
  refine VG.X86_64.goFramed_spSafe ?_
  unfold Impl.EcKey.X86_64.Fn.publicKeyP521Avx2NoAdx.body
  exact X86_64.Scrub.scrubKs_spSafe publicKeyAvx2_codeSp

end NoAdx

end VG.Proof.EcKey.X86_64.P521
