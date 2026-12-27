module

import VerifiedGarbage.Proof.Framework.X86_64.SatOf
public import VerifiedGarbage.Proof.Framework.X86_64.GoFramed
public import VerifiedGarbage.Proof.Framework.X86_64.Parts
meta import VerifiedGarbage.Proof.Framework.X86_64.Parts
public import VerifiedGarbage.TCB.Registration
import VerifiedGarbage.Proof.Framework.KernelRfl
import VerifiedGarbage.Proof.EcKey.X86_64.Scrub.Out
import VerifiedGarbage.Proof.Framework.X86_64.ScrubProved
import VerifiedGarbage.Proof.Ecdsa.X86_64.P384.VerifiedAdx
import VerifiedGarbage.Proof.Ecdsa.X86_64.P384.VerifiedAvx2
import VerifiedGarbage.Proof.EcKey.X86_64.P384.VerifiedAdx
import VerifiedGarbage.Proof.Weierstrass.X86_64.CodeErase
public import VerifiedGarbage.Proof.Framework.X86_64.TaintErase
import VerifiedGarbage.Proof.Weierstrass.X86_64.CallVerified
import VerifiedGarbage.Proof.EcKey.X86_64.P384.LitAvx2
public import VerifiedGarbage.Impl.EcKey.P384.X86_64.Avx2
public import VerifiedGarbage.Proof.EcKey.X86_64.P384.Verified
import VerifiedGarbage.Proof.Framework.LitShare
public import VerifiedGarbage.Proof.EcKey.X86_64.Main
import VerifiedGarbage.Proof.EcKey.X86_64.P384.Lit
import VerifiedGarbage.Proof.Ecdsa.X86_64.P384.LitAvx2
import VerifiedGarbage.Proof.Weierstrass.X86_64.FieldErase
meta import VerifiedGarbage.Proof.Ecdsa.X86_64.P384.VerifiedAdx
meta import VerifiedGarbage.Proof.Weierstrass.X86_64.CodeErase
meta import VerifiedGarbage.Proof.Framework.X86_64.TaintErase
meta import VerifiedGarbage.Proof.Weierstrass.X86_64.CallVerified
meta import VerifiedGarbage.Proof.EcKey.X86_64.P384.LitAvx2
meta import VerifiedGarbage.Proof.EcKey.X86_64.P384.Verified
meta import VerifiedGarbage.Impl.EcKey.P384.X86_64.Avx2
meta import VerifiedGarbage.Proof.Framework.LitShare
meta import VerifiedGarbage.Proof.EcKey.X86_64.Main
meta import VerifiedGarbage.Proof.EcKey.X86_64.P384.Lit
meta import VerifiedGarbage.Proof.Ecdsa.X86_64.P384.LitAvx2
meta import VerifiedGarbage.Proof.Weierstrass.X86_64.FieldErase

/-!
# P-384 public keys on x86-64 with AVX2: `Verified`

As `VerifiedAdx.lean`, with `[d]G` by the comb in vectors.
-/

@[expose] public section

namespace VG.Proof.EcKey.X86_64.P384

open VG VG.X86_64 VG.Impl.Ecdsa.X86_64 VG.Impl.EcKey.X86_64
open VG.Proof.Ecdsa.X86_64 VG.Proof.Ecdsa.X86_64.P384


namespace NoAdx

/-! ## Without ADX: the signed comb in vectors with the baseline's products (`p384s`) -/

/-- `publicKeyP384Avx2NoAdx` without its displacements, as a literal of shared blocks
(`materialize_shared`): what its checks of every instruction evaluate
(`Proof/Weierstrass/X86_64/CodeErase.lean`). -/
def publicKeyP384Avx2NoAdxErased : Prog isa := Code.erase publicKeyP384Avx2NoAdx

materialize_shared publicKeyP384Avx2NoAdxErased

/-- `InlineOkN`, calls nested two deep, checked once for every theorem that
needs it. -/
theorem pk_inlineOk_avx2 : publicKeyP384Avx2NoAdx.InlineOkN 4 = true := by lit_decide

theorem pk_inlineAll_avx2 : (publicKeyP384Avx2NoAdx.joinCallsTo "vg_divsteps14").inlineAll = publicKeyP p384sv mulBaseP384Avx2NoAdx.inlineAll := by kernel_rfl

private theorem pk_parkP_avx2 : pkParkP (publicKeyP384Avx2NoAdx.joinCallsTo "vg_divsteps14").inlineAll = true := by lit_decide

private theorem pk_tailXP_avx2 : pkTailXP (publicKeyP384Avx2NoAdx.joinCallsTo "vg_divsteps14").inlineAll = true := by lit_decide

/-- `pre_ofS` for `p384sv`. -/
theorem pre_ofSV {s : State} (h : pkX86_64S.pre s) : PkPre p384sv s := by
  obtain ⟨h1, h2, h3, h4, h5, -, -, h8, h9, held, fit, hdw⟩ := h
  have hcc : p384sv.combConsts = [("VG_P384_HCOMB64", p384sW)] := by
    show [("VG_P384_HCOMB64", p384sv.combWords p384h4.d)] = [("VG_P384_HCOMB64", p384s.combWords p384h4.d)]
    rw [Proof.Ecdsa.X86_64.P384.NoAdx.wordsP, p384s_combWords]
  refine ⟨by rw [h1, hcc, show p384sv.C.len = 48 from rfl]; simp only [Abi.constRegions_cons,
    Abi.constRegions_nil, List.cons_append, List.nil_append], h2, h3, h4, h5, h8, h9, ?_⟩
  rw [TblsHeld, hcc, Abi.constRegions_cons, Abi.constRegions_nil, Sig.forall_mem_const_single]
  refine ⟨fun c hc => ?_, fit, fun r hr => hdw r ?_⟩
  · simp only [List.mem_singleton] at hc; subst hc; exact held
  · rw [h2] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
    rcases hr with h | h <;> simp [h]

/-- `post_ofS` for `p384sv`. -/
theorem post_ofSV {s s' : State} (h : PkPost p384sv s s') : pkX86_64S.post s s' := by
  unfold PkPost at h
  dsimp only [pkX86_64S]
  revert h
  generalize hq : pk s.mem (s.gpr .rsi) = q
  rw [show Spec.EcKey.publicKey p384sv.C (dk p384sv s) = pk s.mem (s.gpr .rsi) from rfl, hq]
  rcases q with _ | _ | ⟨x, y⟩ <;> exact id

theorem pk_x86_avx2 (hL : Weierstrass.Law Spec.P384.curve) (hO : Weierstrass.PrimeOrder Spec.P384.curve)
    (hI : Weierstrass.X86_64.InvSounds) (hIA : Weierstrass.X86_64.InvSoundsA) (s : State) (hs : pkX86_64S.pre s) :
    ∃ t s', Exec isa publicKeyP384Avx2NoAdx.inlineAll s t s' ∧ abiPreserved s s' ∧ pkX86_64S.post s s' := by
  obtain ⟨t, s', he, hsv, hpost⟩ := publicKey_okV (Proof.Ecdsa.X86_64.P384.NoAdx.p384sv_ok hI hIA).toBaseCfgOk hL (Proof.Ecdsa.X86_64.P384.NoAdx.mulBaseAvx2_gMul hI hIA hL hO)
    (by have h := pk_parkP_avx2; rw [pk_inlineAll_avx2] at h; exact h)
    (by have h := pk_tailXP_avx2; rw [pk_inlineAll_avx2] at h; exact h) (pre_ofSV hs)
  replace he := SameRuns.of_joinCallsTo pk_inlineAll_avx2 _ _ _ he
  have hsp := Code.clobbers_rsp_of_inlineOkN pk_inlineOk_avx2
  have F := (Exec.regions he (Code.noCalls_inlineAll pk_inlineOk_avx2)).2.2
  obtain ⟨-, hwr, -, -, -, hro, hrs, -, -, -⟩ := hs
  refine ⟨t, s', he, abiPreserved_of_exec (by
    refine Code.allInstrs_inlineAll ?_
    rw [← Code.allInstrs_mapBlocks (f := Instr.erase) fun i => by rw [loadsMxcsr_erase]]
    show publicKeyP384Avx2NoAdxErased.allInstrs _ = true
    lit_decide) he
    ⟨fun r hr => ?_, ?_⟩, post_ofSV hpost⟩
  · simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hsv _ (by decide)
    · exact Exec.gpr (Code.clobbers_of_allInstrs (Code.allInstrs_inlineAll (by
        rw [← Code.allInstrs_mapBlocks (f := Instr.erase) fun i => by rw [Taint.clobbers_erase]]
        show publicKeyP384Avx2NoAdxErased.allInstrs _ = true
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

/-- Constant time, with the writable regions in the taint: the inversion keeps its pass count in a
scratch slot. -/
theorem pk_ct_avx2 : ConstantTime isa pkX86_64S.pre pkX86_64S.pub publicKeyP384Avx2NoAdx :=
  VG.Taint.constantTime (A := taintSym ["VG_P384_HCOMB64"]) pkTB
    (fun _ _ h₁ h₂ hp => ⟨pkTB_agree h₁ h₂ hp, fun n hn => by
      simp only [List.mem_singleton] at hn; subst hn; exact hp.2.2.2.2⟩) (by taint_decide)

theorem sat_spec32S :
    (Spec.EcKey.P384.inst.publicKeyContract (X86_64.abi.withConsts p384s.combConsts) 32).pre satStateS := by
  have held : ∀ i < p384sW.length, satStateS.mem.readW (satStateS.syms "VG_P384_HCOMB64" +
      BitVec.ofNat 64 (8 * i)) 64 = p384sW.getD i 0 := satMemS_held
  sig_pre [Spec.EcKey.P384.inst, Spec.EcKey.Instance.publicKeyContract,
    Spec.EcKey.Instance.publicKeySig, Spec.P384.curve, Spec.EcKey.scratchWords, X86_64.abi,
    X86_64.argRegs, p384s_combConsts, Abi.withConsts, p384s_constRegions, Abi.constsHeld, stackBelow]
  sig_and_intros
  all_goals first | exact Region.disjoint_of_sep (by decide) | rfl | exact held | decide

/-- The contract with 32 bytes of stack, for the calls' return addresses (`vg_p384_mul_base_avx2_noadx`'s calls nest
three deep). -/
theorem implies32S :
    pkX86_64S.Implies (Spec.EcKey.P384.inst.publicKeyContract (X86_64.abi.withConsts p384s.combConsts) 32) :=
  Proof.Ecdsa.X86_64.P384.NoAdx.implies_stack impliesS ⟨satStateS, sat_spec32S⟩

/-- The output is apart from the calls' return addresses. -/
theorem pk_patch32S (s b : State) (hv : Mem) (u : Nat → BitVec 64)
    (hs : (Spec.EcKey.P384.inst.publicKeyContract (X86_64.abi.withConsts p384s.combConsts) 32).pre s)
    (hp : pkX86_64S.post s b) : pkX86_64S.post s (b.patch (holeN (s.gpr .rsp) 4) hv u) := by
  obtain ⟨-, hwr, -⟩ := implies32S.pre s hs
  have hb := Clear.wr_bytes (Sig.clearN_of_pre_consts (d := 3) hs) (p := s.gpr .rdi) (n := 97)
    (by rw [hwr]; simp) (by decide)
  simpa only [pkX86_64S, State.patch_gpr, EcKey.bytesAt_patch hb] using hp

theorem pk_verified_avx2 (hL : Weierstrass.Law Spec.P384.curve) (hO : Weierstrass.PrimeOrder Spec.P384.curve)
    (hI : Weierstrass.X86_64.InvSounds) (hIA : Weierstrass.X86_64.InvSoundsA) :
    Verified X86_64.target publicKeyP384Avx2NoAdx
      (Spec.EcKey.P384.inst.publicKeyContract (X86_64.abi.withConsts p384s.combConsts) 32) :=
  Verified.of_inlineAll_ct pk_inlineOk_avx2 (by decide) (pk_x86_avx2 hL hO hI hIA) pk_ct_avx2 implies32S
    (fun _ h => Sig.clearN_of_pre_consts (d := 3) h) pk_patch32S


theorem publicKeyAvx2_codeSp : (publicKeyP384Avx2NoAdx).all (fun i => !VG.X86_64.isa.writesSp i) = true := by
  sp_safe

/-- `vg_ec_p384_public_key_avx2` without ADX as emitted (`Impl.EcKey.X86_64.Fn.publicKeyP384Avx2NoAdx`), its cleanup included, meets its contract in
constant time and returns without secret residue. -/
theorem publicKeyAvx2_scrubbed.body (hL : Weierstrass.Law Spec.P384.curve) (hO : Weierstrass.PrimeOrder Spec.P384.curve)
    (hI : Weierstrass.X86_64.InvSounds) (hIA : Weierstrass.X86_64.InvSoundsA) :
    VerifiedScrubbed X86_64.target Impl.EcKey.X86_64.Fn.publicKeyP384Avx2NoAdx.body (Spec.EcKey.P384.publicKeyApi.contract (X86_64.abi.withConsts Impl.Ecdsa.X86_64.p384s.combConsts) 32) 32 :=
  X86_64.Scrub.verifiedScrubbedAll (api := Spec.EcKey.P384.publicKeyApi)
    { code := publicKeyP384Avx2NoAdx
      stack := 32
      verified := pk_verified_avx2 hL hO hI hIA
      spSafe := publicKeyAvx2_codeSp } .avx (EcKey.X86_64.Scrub.publicKeyOut_consts Spec.EcKey.P384.inst 32 Impl.Ecdsa.X86_64.p384s.combConsts)

/-- `publicKeyAvx2_scrubbed.body` in a frame record of Go's shape. -/
theorem publicKeyAvx2_scrubbed (hL : Weierstrass.Law Spec.P384.curve) (hO : Weierstrass.PrimeOrder Spec.P384.curve)
    (hI : Weierstrass.X86_64.InvSounds) (hIA : Weierstrass.X86_64.InvSoundsA) :
    VerifiedScrubbed X86_64.target Impl.EcKey.X86_64.Fn.publicKeyP384Avx2NoAdx
      (Spec.EcKey.P384.publicKeyApi.contract (X86_64.abi.withConsts Impl.Ecdsa.X86_64.p384s.combConsts) (32 + 16)) 32 :=
  VG.X86_64.goFramed_scrubKs (c := publicKeyP384Avx2NoAdx) (n := 32) (publicKeyAvx2_scrubbed.body hL hO hI hIA)
    ((EcKey.X86_64.Scrub.publicKeyOut_consts Spec.EcKey.P384.inst 32 Impl.Ecdsa.X86_64.p384s.combConsts)) (publicKeyAvx2_codeSp) (by lit_decide) (Nat.le_refl _) (by lit_decide)
    (hsat := by exact VG.X86_64.sat_constsOf [] (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by first | trivial | (rw [Curry.apply_const]; trivial)))

theorem publicKeyAvx2_spSafe : Impl.EcKey.X86_64.Fn.publicKeyP384Avx2NoAdx.all (fun i => !VG.X86_64.isa.writesSp i) = true := by
  unfold Impl.EcKey.X86_64.Fn.publicKeyP384Avx2NoAdx
  refine VG.X86_64.goFramed_spSafe ?_
  unfold Impl.EcKey.X86_64.Fn.publicKeyP384Avx2NoAdx.body
  exact X86_64.Scrub.scrubKs_spSafe publicKeyAvx2_codeSp

end NoAdx

end VG.Proof.EcKey.X86_64.P384
