module

public import VerifiedGarbage.Proof.Framework.X86_64.InstrBits
public import VerifiedGarbage.Proof.P384.X86_64.Shared
meta import VerifiedGarbage.Proof.P384.X86_64.Shared
import VerifiedGarbage.Proof.Framework.X86_64.SatOf
public import VerifiedGarbage.Proof.Framework.X86_64.GoFramed
public import VerifiedGarbage.Proof.Framework.X86_64.Parts
meta import VerifiedGarbage.Proof.Framework.X86_64.Parts
public import VerifiedGarbage.Spec.Ecdsa.Verify.P384
public import VerifiedGarbage.TCB.Registration
public import VerifiedGarbage.Impl.Ecdsa.Verify.P384.X86_64.Ifma
public import VerifiedGarbage.Proof.Fe48.X86_64.P384Joint
public import VerifiedGarbage.Proof.Ecdsa.Verify.X86_64.P384.JointCT
public import VerifiedGarbage.Proof.Ecdsa.Verify.X86_64.P384.JointVerified
public import VerifiedGarbage.Proof.Ecdsa.Verify.X86_64.JointMain
public import VerifiedGarbage.Proof.Ecdsa.Verify.X86_64.JointIfma
public import VerifiedGarbage.Proof.Ecdsa.Verify.X86_64.JointTiming
public import VerifiedGarbage.Proof.Ecdsa.Verify.X86_64.JointPublic
public import VerifiedGarbage.Proof.Ecdsa.Verify.X86_64.Hash
public import VerifiedGarbage.Proof.Ecdsa.Verify.X86_64.P384.JointChecks
public import VerifiedGarbage.Proof.Framework.X86_64.CallInlineN
public import VerifiedGarbage.Proof.Ecdh.X86_64.P384.VerifiedIfma
public import VerifiedGarbage.Proof.Ecdh.X86_64.WinJacOdd
public import VerifiedGarbage.Proof.Ecdsa.Verify.X86_64.P384.CombVerify
meta import VerifiedGarbage.Proof.Ecdsa.Verify.X86_64.P384.CombVerify
import VerifiedGarbage.Proof.P384.X86_64.JointLayout
import VerifiedGarbage.Proof.P384.Prime
import VerifiedGarbage.Proof.Ecdsa.Verify.X86_64.PubVerify
import VerifiedGarbage.Proof.Ecdsa.X86_64.P384.VerifiedAdx
import VerifiedGarbage.Proof.Ecdsa.Verify.X86_64.JointInput
import VerifiedGarbage.Proof.Ecdsa.X86_64.CombLays
import VerifiedGarbage.Proof.Weierstrass.TCombWords
import VerifiedGarbage.Proof.Ecdsa.Verify.X86_64.Main
import VerifiedGarbage.Proof.Ecdh.X86_64.Main
import VerifiedGarbage.Proof.Ecdsa.Verify.Curves
import VerifiedGarbage.Proof.Ecdsa.Verify.X86_64.EraseChecks
import VerifiedGarbage.Proof.EcKey.X86_64.Scrub.Out
import VerifiedGarbage.Proof.Framework.X86_64.ScrubProved
import VerifiedGarbage.Proof.Ecdsa.Verify.X86_64.P384.JointIfmaLit
import VerifiedGarbage.Proof.Framework.KernelRfl
import VerifiedGarbage.Proof.Framework.LitShare
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.X86_64.Lit
import VerifiedGarbage.Proof.Framework.Apart
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
meta import VerifiedGarbage.Proof.Fe48.X86_64.P384Joint
public meta import VerifiedGarbage.Proof.Ecdh.X86_64.WinJacOdd
meta import VerifiedGarbage.Proof.Ecdsa.Verify.X86_64.P384.JointCT
meta import VerifiedGarbage.Proof.Ecdsa.Verify.X86_64.P384.JointVerified
meta import VerifiedGarbage.Proof.Ecdsa.Verify.X86_64.EraseChecks
meta import VerifiedGarbage.Proof.Ecdsa.Verify.X86_64.P384.JointIfmaLit
meta import VerifiedGarbage.Proof.Framework.KernelRfl
meta import VerifiedGarbage.Proof.Framework.LitShare
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.X86_64.Lit

/-!
# ECDSA verification over P-384 on x86-64 with AVX512_IFMA and AVX2: `Verified`

The verifier with AVX512_IFMA, its points by ECDH's comb (`CombVerify.lean`), and the one in AVX2 without ADX,
with `jwindowP` for its points, meet the contract of `vg_ecdsa_p384_verify`, as the other
joint verifiers do (`JointVerified.lean`).
-/

@[expose] public section

namespace VG.Proof.Ecdsa.Verify.X86_64.P384

open VG VG.X86_64 VG.Impl.Mont VG.Impl.Weierstrass VG.Impl.Weierstrass.X86_64 VG.Impl.Ecdsa.X86_64
open VG.Proof.Mont VG.Proof.Mont.X86_64 VG.Proof.Weierstrass VG.Proof.Weierstrass.X86_64
open VG.Proof.Ecdsa.X86_64 VG.Proof.Ecdsa.X86_64.P384 VG.Proof.Ecdh.X86_64 Spec.Weierstrass
open VG.Impl.Ecdh.X86_64 (PX PY BP)
open VG.Impl.Fe48.X86_64.P384 (rInv jwindowP atP moves mvTo mvBack)
open VG.Impl.Ecdsa.Verify.X86_64 (U V p384vxi)
open VG.Impl.P384.X86_64 VG.Proof.P384.X86_64
open VG.Proof.Fe48.X86_64 (JSt GTab)
open VG.Proof.Fe48.X86_64.P384 (JWLay JChecks Cv jwpWr JPLay ofNat_rinv)
open VG.Proof.Ecdh.X86_64.P384 (eV)

variable {A : Impl.Fe48.X86_64.Vec}


section
variable (hL : Law Spec.P384.curve)
    (hT : CombOkW Spec.P384.curve 9 1 Impl.P384.p384G9 Impl.P384.p384G9Start)
    (hI : InvSounds) (hO : PrimeOrder Spec.P384.curve)

include hL hI hO in
/-- The baseline's loop over the digits, from where the code in vectors leaves it. -/
theorem winOk_base {base T : Addr} {u v : Nat} {Q : Point Cv}
    {row : JointGeneratorRow publicJointF.K.M.n Cv (G Cv) (jointGTop publicJointF)} (hQ : onCurve Cv Q = true)
    (hu : u < 2 ^ Joint.sbits publicJointF) (hv : v < 2 ^ Joint.sbits publicJointF) :
    Fe48.X86_64.P384.WinOk publicJointF base T wide u v Q row (Joint.window publicJointF (jointDouble publicJointF.K)) := by
  have hcc := p384v_ok hI
  have hc := hcc.toBaseCfgOk
  have hm : UnitMod p384v.C.p (2 ^ (64 * publicJointF.K.M.n)) := unitMod_pow_two hc.p_odd _
  have hone : publicJointF.K.one < p384v.C.p := Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne p384v.C.p))
  have honeval : toM p384v.C.p (2 ^ (64 * publicJointF.K.M.n)) publicJointF.K.one = 1 := toM_mont_one hc rfl
  exact Fe48.X86_64.P384.winOk_window joint_add_layout joint_init_layout hm hL (hcc.jdbl hL)
    (joint_doubler hcc hL) hone honeval hc.onG hQ
    (fun _ => ⟨hO, by decide, hcc.am3⟩) hu hv

include hL hI hO in
/-- Its timing. -/
theorem winCT_base {base T : Addr} {u v : Nat} {Q : Point Cv}
    {row : JointGeneratorRow publicJointF.K.M.n Cv (G Cv) (jointGTop publicJointF)} (hQ : onCurve Cv Q = true)
    (hu : u < 2 ^ Joint.sbits publicJointF) (hv : v < 2 ^ Joint.sbits publicJointF) :
    Fe48.X86_64.P384.WinCT publicJointF base T wide u v Q row (Joint.window publicJointF (jointDouble publicJointF.K)) := by
  have hcc := p384v_ok hI
  have hc := hcc.toBaseCfgOk
  have hm : UnitMod p384v.C.p (2 ^ (64 * publicJointF.K.M.n)) := unitMod_pow_two hc.p_odd _
  have hone : publicJointF.K.one < p384v.C.p := Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne p384v.C.p))
  have honeval : toM p384v.C.p (2 ^ (64 * publicJointF.K.M.n)) publicJointF.K.one = 1 := toM_mont_one hc rfl
  have checks := joint_mul_checks
  exact Fe48.X86_64.P384.winCT_window joint_add_layout joint_init_layout hm hL (hcc.jdbl hL)
    (joint_doubler hcc hL) hone honeval hc.onG hQ
    (fun _ => ⟨hO, by decide, hcc.am3⟩) checks.cached checks.fixed checks.table checks.cache checks.seed checks.counter hu hv


end

/-! ## `Verified`

`jointVerifyP384IfmaS` finds its points by ECDH's comb and `vg_p384_mul_base_ifma` (`CombVerify.lean`). -/

open VG.Proof.Ecdsa.Verify.X86_64.P384.Comb (verifyX86_64C verifyK₀C impliesC implies40C sat_specC40 pre_ofC
  verify_abi_of_wpC jointVerify_comb_ok jointVerify_comb_ct points384C_ok points384CZ_ok points_ct pointsZ_ct
  points384CombZ)
open VG.Impl.Ecdsa.Verify.X86_64 (p384vxc points384Comb jointVerifyP384Ifma jointVerifyP384IfmaS jointVerifyP384Zmm
  jointVerifyP384ZmmS)

/-- `jointVerifyP384IfmaS` without its displacements, as a literal of shared blocks. -/
def jointVerifyP384IfmaErased : Prog isa := Code.erase jointVerifyP384IfmaS

materialize_shared jointVerifyP384IfmaErased

/-- `jointVerifyP384ZmmS` without its displacements, as a literal of shared blocks. -/
def jointVerifyP384ZmmErased : Prog isa := Code.erase jointVerifyP384ZmmS

materialize_shared jointVerifyP384ZmmErased

/-- The code the proofs run, with every call inlined. -/
abbrev jointVerifyP384CombF : Prog isa :=
  Impl.Ecdsa.Verify.X86_64.Cfg.jointVerifyU p384vxc points384Comb.inlineAll true

/-- What the proof of `Verified` needs of the verifier's code: its calls nest five deep (the verifier calls the comb,
whose chain calls its step, which calls the products' wrappers, which call the products). -/
structure CombCodeG (pts : Prog isa) (core : Prog isa) : Prop where
  ok : core.InlineOkN 5 = true
  same : SameRuns (Impl.Ecdsa.Verify.X86_64.Cfg.jointVerifyU p384vxc pts.inlineAll true).inline core.inlineAll
  rsp : core.allInstrs (fun i => !Taint.clobbers i .rsp && !Taint.clobbers i .rbp && !loadsMxcsr i) = true

/-- `CombCodeG` for the points by the comb with the 256-bit doublings. -/
abbrev CombCode (core : Prog isa) : Prop := CombCodeG points384Comb core

theorem jointVerifyP384Ifma_all :
    (jointVerifyP384Ifma.joinCallsTo "vg_inv_ifma_pass").inlineAll = jointVerifyP384CombF.inline := by kernel_rfl

theorem combCode_ifma_checks :
    jointVerifyP384IfmaS.InlineOkN 5 = true ∧
      jointVerifyP384IfmaS.allInstrs (fun i => !Taint.clobbers i .rsp && !Taint.clobbers i .rbp && !loadsMxcsr i) = true :=
  Code.checks_of_erase (show jointVerifyP384IfmaErased.InlineOkNB 5 _ = true by lit_decide)

theorem combCode_ifma : CombCode jointVerifyP384IfmaS where
  ok := combCode_ifma_checks.1
  same := (SameRuns.of_joinCallsTo jointVerifyP384Ifma_all).trans (Proof.P384.X86_64.Shared.same jointVerifyP384Ifma)
  rsp := combCode_ifma_checks.2

theorem jointVerifyP384Zmm_all : (jointVerifyP384Zmm.joinCallsTo "vg_inv_ifma_pass").inlineAll =
    (Impl.Ecdsa.Verify.X86_64.Cfg.jointVerifyU p384vxc points384CombZ.inlineAll true).inline := by kernel_rfl

theorem combCode_zmm_checks :
    jointVerifyP384ZmmS.InlineOkN 5 = true ∧
      jointVerifyP384ZmmS.allInstrs (fun i => !Taint.clobbers i .rsp && !Taint.clobbers i .rbp && !loadsMxcsr i) = true :=
  Code.checks_of_erase (show jointVerifyP384ZmmErased.InlineOkNB 5 _ = true by lit_decide)

theorem combCode_zmm : CombCodeG points384CombZ jointVerifyP384ZmmS where
  ok := combCode_zmm_checks.1
  same := (SameRuns.of_joinCallsTo jointVerifyP384Zmm_all).trans (Proof.P384.X86_64.Shared.same jointVerifyP384Zmm)
  rsp := combCode_zmm_checks.2

section
variable (hL : Law Spec.P384.curve) (hI : InvSounds) (hII : InvSoundsI) (hO : PrimeOrder Spec.P384.curve)
    (hK : KilledByN Spec.P384.curve)
include hL hI hII hO hK

omit hO hK in
theorem jointVerify_verified_combG {pts core : Prog isa} (h : CombCodeG pts core) (hok : VG.Proof.Ecdsa.Verify.X86_64.P384.Comb.PtsOk pts)
    (hct : VG.Proof.Ecdsa.Verify.X86_64.P384.Comb.PtsCT pts) : Verified X86_64.target core
    (Proof.Ecdsa.verifyContract Spec.Ecdsa.P384.inst (X86_64.abi.withConsts p384vxc.combConsts) 40) :=
  Verified.of_inlineAll (k₀ := verifyK₀C) h.ok (by decide)
    (fun s hs => by
      exact verify_abi_of_wpC (impliesC.pre _ hs)
        (WP.same h.same (jointVerify_comb_ok hok hL hI hII (pre_ofC (impliesC.pre _ hs))))
        (Code.allInstrs_inlineAll h.rsp) (Code.noCalls_inlineAll h.ok))
    (ConstantTime.of_same h.same
      (fun s hs => let ⟨t, s', he, _⟩ := jointVerify_comb_ok hok hL hI hII (pre_ofC (impliesC.pre _ hs)); ⟨t, s', he⟩)
      (jointVerify_comb_ct hok hct hL hI hII)) implies40C
    (fun _ h => VG.X86_64.Sig.clearN_of_pre_consts (d := 4) h) (fun _ _ _ _ _ hp => hp)
    fun s₁ s₂ h₁ h₂ hp => (impliesC.pub s₁ s₂ (VG.X86_64.Sig.pre_stack0_le h₁) (VG.X86_64.Sig.pre_stack0_le h₂) hp).1

theorem jointVerify_verified_comb {core : Prog isa} (h : CombCode core) : Verified X86_64.target core
    (Proof.Ecdsa.verifyContract Spec.Ecdsa.P384.inst (X86_64.abi.withConsts p384vxc.combConsts) 40) :=
  jointVerify_verified_combG hL hI hII h (points384C_ok hL hI hII hO hK) points_ct

theorem jointVerify_verified_zmm : Verified X86_64.target jointVerifyP384ZmmS
    (Proof.Ecdsa.verifyContract Spec.Ecdsa.P384.inst (X86_64.abi.withConsts p384vxc.combConsts) 40) :=
  jointVerify_verified_combG hL hI hII combCode_zmm (points384CZ_ok hL hI hII hO hK) pointsZ_ct

/-- `vg_ecdsa_p384_verify_ifma`, taking the hash function's output: `jointVerify_verified_comb`,
run on the `len` bytes of the hash (`verifyHash_verified_cons`). -/
theorem verifyHash_verified_ifma : Verified X86_64.target
    (Impl.Ecdsa.X86_64.VerifyHash.verifyHash Spec.Ecdsa.P384.inst.curve.len false jointVerifyP384IfmaS)
    (Spec.Ecdsa.P384.inst.verifyHashContract (X86_64.abi.withConsts p384vxc.combConsts) 128) :=
  Hash.verifyHash_verified_cons Proof.Ecdsa.Verify.p384_len (by decide)
    (jointVerify_verified_comb hL hI hII hO hK combCode_ifma)
    (Code.spSafe_of_checks combCode_ifma_checks.2) (by lit_decide) (by taint_decide)
    (Hash.hashSat_cons (by decide) sat_specC40 (by decide) fun r hr => by
      simp only [Comb.satStateC, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact Region.disjoint_of_sep (by decide))

omit hL hI hII hO hK in
theorem verifyHashIfma_codeSp : (Impl.Ecdsa.X86_64.VerifyHash.verifyHash Spec.Ecdsa.P384.inst.curve.len false jointVerifyP384IfmaS).all (fun i => !VG.X86_64.isa.writesSp i) = true :=
  Hash.verifyHash_codeSp_of (Code.spSafe_of_checks combCode_ifma_checks.2)

/-- `vg_ecdsa_p384_verify_ifma` as emitted (`Impl.Ecdsa.X86_64.VerifyHash.Fn.verifyHashEvex`), its cleanup included,
meets its contract in constant time and returns without secret residue. -/
theorem verifyHashIfma_scrubbed.body :
    VerifiedScrubbed X86_64.target (Impl.Ecdsa.X86_64.VerifyHash.Fn.verifyHashEvex.body Spec.Ecdsa.P384.inst.curve.len false Impl.Ecdsa.Verify.X86_64.jointVerifyP384IfmaS 128) (Spec.Ecdsa.P384.verifyHashApi.contract (X86_64.abi.withConsts p384vxc.combConsts) 128) 32 :=
  X86_64.Scrub.verifiedScrubbedAll (api := Spec.Ecdsa.P384.verifyHashApi)
    { code := Impl.Ecdsa.X86_64.VerifyHash.verifyHash Spec.Ecdsa.P384.inst.curve.len false jointVerifyP384IfmaS
      stack := 128
      verified := verifyHash_verified_ifma hL hI hII hO hK
      spSafe := verifyHashIfma_codeSp } .evex (VG.Proof.EcKey.X86_64.Scrub.verifyHashOut_consts 128 Spec.Ecdsa.P384.inst p384vxc.combConsts)

/-- `verifyHashIfma_scrubbed.body` in a frame record of Go's shape. -/
theorem verifyHashIfma_scrubbed :
    VerifiedScrubbed X86_64.target (Impl.Ecdsa.X86_64.VerifyHash.Fn.verifyHashEvex Spec.Ecdsa.P384.inst.curve.len false Impl.Ecdsa.Verify.X86_64.jointVerifyP384IfmaS 128)
      (Spec.Ecdsa.P384.verifyHashApi.contract (X86_64.abi.withConsts p384vxc.combConsts) (128 + 16)) 32 :=
  VG.X86_64.goFramed_scrubKs (c := Impl.Ecdsa.X86_64.VerifyHash.verifyHash Spec.Ecdsa.P384.inst.curve.len false jointVerifyP384IfmaS) (n := 128) (verifyHashIfma_scrubbed.body ‹_› ‹_› ‹_› ‹_› ‹_›)
    ((VG.Proof.EcKey.X86_64.Scrub.verifyHashOut_consts 128 Spec.Ecdsa.P384.inst p384vxc.combConsts)) (verifyHashIfma_codeSp) (by lit_decide) (Nat.le_refl _) (by lit_decide)
    (hsat := by exact VG.X86_64.sat_constsOf [] (by decide) (by decide) (by decide +kernel) (by decide +kernel) (VG.X86_64.tablesOk_three (by decide) VG.Proof.Fe48.X86_64.P384.Comb8.words_len VG.Proof.Fe48.X86_64.P384EcdhWin.constsWords_length VG.Proof.Fe48.X86_64.P384Half.cwords_len (by decide +kernel)) (by first | trivial | (rw [Curry.apply_const]; trivial)))

omit hL hI hII hO hK in
theorem verifyHashIfma_spSafe : (Impl.Ecdsa.X86_64.VerifyHash.Fn.verifyHashEvex Spec.Ecdsa.P384.inst.curve.len false Impl.Ecdsa.Verify.X86_64.jointVerifyP384IfmaS 128).all (fun i => !VG.X86_64.isa.writesSp i) = true := by
  unfold Impl.Ecdsa.X86_64.VerifyHash.Fn.verifyHashEvex
  refine VG.X86_64.goFramed_spSafe ?_
  unfold Impl.Ecdsa.X86_64.VerifyHash.Fn.verifyHashEvex.body
  exact X86_64.Scrub.scrubKs_spSafe verifyHashIfma_codeSp

/-- `vg_ecdsa_p384_verify_ifma_zmm`, taking the hash function's output: `jointVerify_verified_comb`,
run on the `len` bytes of the hash (`verifyHash_verified_cons`). -/
theorem verifyHash_verified_zmm : Verified X86_64.target
    (Impl.Ecdsa.X86_64.VerifyHash.verifyHash Spec.Ecdsa.P384.inst.curve.len false jointVerifyP384ZmmS)
    (Spec.Ecdsa.P384.inst.verifyHashContract (X86_64.abi.withConsts p384vxc.combConsts) 128) :=
  Hash.verifyHash_verified_cons Proof.Ecdsa.Verify.p384_len (by decide)
    (jointVerify_verified_zmm hL hI hII hO hK)
    (Code.spSafe_of_checks combCode_zmm_checks.2) (by lit_decide) (by taint_decide)
    (Hash.hashSat_cons (by decide) sat_specC40 (by decide) fun r hr => by
      simp only [Comb.satStateC, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact Region.disjoint_of_sep (by decide))

omit hL hI hII hO hK in
theorem verifyHashZmm_codeSp : (Impl.Ecdsa.X86_64.VerifyHash.verifyHash Spec.Ecdsa.P384.inst.curve.len false jointVerifyP384ZmmS).all (fun i => !VG.X86_64.isa.writesSp i) = true :=
  Hash.verifyHash_codeSp_of (Code.spSafe_of_checks combCode_zmm_checks.2)

/-- `vg_ecdsa_p384_verify_ifma_zmm` as emitted (`Impl.Ecdsa.X86_64.VerifyHash.Fn.verifyHashEvex`), its cleanup included,
meets its contract in constant time and returns without secret residue. -/
theorem verifyHashZmm_scrubbed.body :
    VerifiedScrubbed X86_64.target (Impl.Ecdsa.X86_64.VerifyHash.Fn.verifyHashEvex.body Spec.Ecdsa.P384.inst.curve.len false Impl.Ecdsa.Verify.X86_64.jointVerifyP384ZmmS 128) (Spec.Ecdsa.P384.verifyHashApi.contract (X86_64.abi.withConsts p384vxc.combConsts) 128) 32 :=
  X86_64.Scrub.verifiedScrubbedAll (api := Spec.Ecdsa.P384.verifyHashApi)
    { code := Impl.Ecdsa.X86_64.VerifyHash.verifyHash Spec.Ecdsa.P384.inst.curve.len false jointVerifyP384ZmmS
      stack := 128
      verified := verifyHash_verified_zmm hL hI hII hO hK
      spSafe := verifyHashZmm_codeSp } .evex (VG.Proof.EcKey.X86_64.Scrub.verifyHashOut_consts 128 Spec.Ecdsa.P384.inst p384vxc.combConsts)

/-- `verifyHashZmm_scrubbed.body` in a frame record of Go's shape. -/
theorem verifyHashZmm_scrubbed :
    VerifiedScrubbed X86_64.target (Impl.Ecdsa.X86_64.VerifyHash.Fn.verifyHashEvex Spec.Ecdsa.P384.inst.curve.len false Impl.Ecdsa.Verify.X86_64.jointVerifyP384ZmmS 128)
      (Spec.Ecdsa.P384.verifyHashApi.contract (X86_64.abi.withConsts p384vxc.combConsts) (128 + 16)) 32 :=
  VG.X86_64.goFramed_scrubKs (c := Impl.Ecdsa.X86_64.VerifyHash.verifyHash Spec.Ecdsa.P384.inst.curve.len false jointVerifyP384ZmmS) (n := 128) (verifyHashZmm_scrubbed.body ‹_› ‹_› ‹_› ‹_› ‹_›)
    ((VG.Proof.EcKey.X86_64.Scrub.verifyHashOut_consts 128 Spec.Ecdsa.P384.inst p384vxc.combConsts)) (verifyHashZmm_codeSp) (by lit_decide) (Nat.le_refl _) (by lit_decide)
    (hsat := by exact VG.X86_64.sat_constsOf [] (by decide) (by decide) (by decide +kernel) (by decide +kernel) (VG.X86_64.tablesOk_three (by decide) VG.Proof.Fe48.X86_64.P384.Comb8.words_len VG.Proof.Fe48.X86_64.P384EcdhWin.constsWords_length VG.Proof.Fe48.X86_64.P384Half.cwords_len (by decide +kernel)) (by first | trivial | (rw [Curry.apply_const]; trivial)))

omit hL hI hII hO hK in
theorem verifyHashZmm_spSafe : (Impl.Ecdsa.X86_64.VerifyHash.Fn.verifyHashEvex Spec.Ecdsa.P384.inst.curve.len false Impl.Ecdsa.Verify.X86_64.jointVerifyP384ZmmS 128).all (fun i => !VG.X86_64.isa.writesSp i) = true := by
  unfold Impl.Ecdsa.X86_64.VerifyHash.Fn.verifyHashEvex
  refine VG.X86_64.goFramed_spSafe ?_
  unfold Impl.Ecdsa.X86_64.VerifyHash.Fn.verifyHashEvex.body
  exact X86_64.Scrub.scrubKs_spSafe verifyHashZmm_codeSp

end

/-! ## In vectors without ADX

The verifier in AVX2 for CPUs without ADX (`jointVerifyP384Avx2NoAdxS`): the proofs above, for ECDH's configuration
without ADX (`p384xNoAdx`) and the baseline's (`p384v`, `publicJointF`), whose loop is then the baseline's itself. -/

namespace NoAdx

open VG.Impl.Ecdh.X86_64 (p384xNoAdx)

/-- The points' code, with its calls inlined but those of the products. -/
abbrev pointsI : Prog isa :=
  jwindowP (jwQO p384xNoAdx) publicJointF (p384v.sl D) (p384v.sl E) (Impl.Ecdh.X86_64.Cfg.invJACall p384xNoAdx)
    (2 * (2 ^ (64 * publicJointF.K.M.n) * 2 ^ (64 * publicJointF.K.M.n)) % Cv.p) rInv
    (p384v.sl U) (p384v.sl V) (Joint.window publicJointF (jointDouble publicJointF.K)) .avx2

/-- The loops' configurations, with `Q` in the slots `D` and `E`. -/
abbrev cM : Joint.Cfg := atP publicJointF (p384v.sl D) (p384v.sl E)

abbrev jM : JacWinCfg := { jwQO p384xNoAdx with P := cM.K.P }

theorem mv_ct : RegCT [.rdi] (.block (moves publicJointF.K.M.n (mvTo publicJointF (p384v.sl D) (p384v.sl E)))) :=
  VG.Taint.constantTime (A := taint) (Taint.ofRegs [.rdi]) (fun _ _ _ _ h => h) (by taint_decide)

theorem mv_back_ct : RegCT [.rdi] (.block (moves publicJointF.K.M.n (mvBack publicJointF (p384v.sl D) (p384v.sl E)))) :=
  VG.Taint.constantTime (A := taint) (Taint.ofRegs [.rdi]) (fun _ _ _ _ h => h) (by taint_decide)

/-- The inversion with the point it does not read elsewhere. -/
theorem invSpecJ_at {K : JacWinCfg} {C : Curve} {base : Addr} {size : Nat} {inv : Prog isa} {IW : List (Nat × Nat)} {P : Pt}
    (h : InvSpecJ K C base size inv IW) (hw : ∀ w ∈ IW, w = (K.E.x, 8 * K.M.n) ∨ w = (K.M.tmp, 8 * K.M.n) ∨
      ((K.M.mo + 8 * K.M.n ≤ w.1 ∨ w.1 + w.2 ≤ K.M.mo) ∧
        ∀ x ∈ jwSlots { K with P := P }, x + 8 * K.M.n ≤ w.1 ∨ w.1 + w.2 ≤ x) ∨
      w = (K.D.x, 8 * K.M.n) ∨ w = (K.D.y, 8 * K.M.n)) : InvSpecJ { K with P := P } C base size inv IW :=
  ⟨h.ok, hw, h.bits⟩

theorem jM_vLay (hI : InvSounds) : Fe48.X86_64.P384.VLay jM wide .avx2 where
  lay := by
    have h := Ecdh.X86_64.P384.NoAdx.vLay (A := .avx2) hI |>.lay
    exact ⟨h.n46, ⟨by decide +kernel, fun x y hx hy => (apart_of (by decide +kernel) : ∀ x ∈ jwSlots jM, ∀ y ∈ jwSlots jM, x ≠ y →
      x + 8 * jM.M.n ≤ y ∨ y + 8 * jM.M.n ≤ x) x hx y hy, by decide +kernel, by decide +kernel⟩, by decide +kernel, h.nodup, by decide +kernel, h.T, h.J, h.tbl31, h.bits, h.bits_w⟩
  n6 := rfl
  sz := by decide
  sl := by decide +kernel
  tmp := by decide
  mo := by decide
  bits := by decide
  ry := by decide
  dy := by decide
  imm := by decide
  tv := by decide
  tt := by decide
  mt := by decide
  wz := by decide
  xmo := by decide +kernel
  xzero := by decide +kernel
  xbits := by decide +kernel
  xtbl := by decide +kernel
  xr := by decide +kernel

theorem jM_vW : Fe48.X86_64.P384.VW jM (Ecdh.X86_64.P384.NoAdx.eV .avx2) (Ecdh.X86_64.invJACallW p384xNoAdx) .avx2 :=
  let h := Ecdh.X86_64.P384.NoAdx.vW (A := .avx2)
  { h with }

theorem jM_layout : JointLayout cM wide :=
  ⟨⟨by decide +kernel, fun x y hx hy => (apart_of (by decide +kernel) : ∀ x ∈ jointSlots cM, ∀ y ∈ jointSlots cM, x ≠ y →
      x + 8 * cM.K.M.n ≤ y ∨ y + 8 * cM.K.M.n ≤ x) x hx y hy, by decide +kernel, by decide +kernel⟩,
    joint_layout.n, by decide +kernel, by decide +kernel, joint_layout.gw⟩

theorem jM_naf : NafLay cM.K wide :=
  have hs : ∀ x ∈ nafSlots cM.K, x ∈ jointSlots cM := fun _ hx => List.mem_append_left _ (List.mem_append_left _ hx)
  have h := joint_naf_layout
  { h with
    lay := ⟨fun x hx => jM_layout.lay.le x (hs x hx), fun x y hx hy => jM_layout.lay.apart x y (hs x hx) (hs y hy),
      fun x hx => jM_layout.lay.mo x (hs x hx), fun x hx => jM_layout.lay.tmp x (hs x hx)⟩
    ro := by decide +kernel
    tbl := by decide +kernel }

theorem jM_init : JointInitLayout cM wide :=
  have h := joint_init_layout
  { h with layout := jM_layout, naf := jM_naf, cacheFar := by decide +kernel, tableCall := fun h => absurd h (by decide) }

theorem jM_prep : JointPrepLayout cM wide (p384v.sl U) (p384v.sl V) := by
  constructor <;> decide +kernel

theorem jw_lay (hI : InvSounds) :
    JWLay jM cM wide (p384v.sl U) (p384v.sl V) (Ecdh.X86_64.P384.NoAdx.eV .avx2) .avx2 where
  vl := jM_vLay hI
  jl :=
    { n := rfl, g9 := rfl, sz := by decide, tbl := by decide, wz := by decide, xt := by decide
      xr := by decide, ap := { live := by decide +kernel, mo := by decide +kernel, bits := by decide +kernel, sz := by decide +kernel } }
  zero := rfl
  pt := rfl
  res := rfl
  tmp := rfl
  mod := fun h => ModOkW.of_inl (b := false) h
  live := by decide +kernel
  mo := by decide +kernel
  sz := by decide +kernel
  prep := by decide +kernel
  ri := { live := by decide +kernel, mo := by decide +kernel, bits := by decide +kernel, sz := by decide +kernel }
  tri := by decide
  out := { live := by decide +kernel, mo := by decide +kernel, bits := by decide +kernel, sz := by decide +kernel }

theorem jp_lay (hI : InvSounds) : JPLay (jwQO p384xNoAdx) publicJointF (p384v.sl D) (p384v.sl E) wide (p384v.sl U) (p384v.sl V)
    (Ecdh.X86_64.P384.NoAdx.eV .avx2) (Ecdh.X86_64.invJACallW p384xNoAdx) .avx2 where
  lay := jw_lay hI
  vw := jM_vW
  init := jM_init
  prep := jM_prep
  mvTo := by constructor <;> decide +kernel
  mvBack := by constructor <;> decide +kernel
  src := by decide +kernel

theorem jw_frame : FrameLayout p384v (jwpWr (jwQO p384xNoAdx) publicJointF (p384v.sl D) (p384v.sl E) (Ecdh.X86_64.P384.NoAdx.eV .avx2) .avx2) := by
  constructor
  all_goals first | (unfold VG.Proof.Ecdsa.X86_64.FixedOk; decide +kernel) | decide +kernel

/-! The code whose timing `jw_checks` checks, which the literals of the whole function hold only as part of others. -/

materialize_code mul4L := Impl.Fe48.X86_64.P384.mul4 .avx2
materialize_code addOrSetL := Impl.Fe48.X86_64.P384.addOrSet .avx2
materialize_code dblL := Impl.Fe48.X86_64.P384.dbl .avx2
materialize_code vtabL := Impl.Fe48.X86_64.P384.vtab jM 7 (Impl.Ecdh.X86_64.Cfg.invJACall p384xNoAdx) rInv .avx2
materialize_code outRL := Impl.Fe48.X86_64.P384.outR jM (2 * (2 ^ (64 * publicJointF.K.M.n) * 2 ^ (64 * publicJointF.K.M.n)) % Cv.p) .avx2

theorem jw_checks : JChecks .avx2 jM cM (Impl.Ecdh.X86_64.Cfg.invJACall p384xNoAdx)
    (2 * (2 ^ (64 * publicJointF.K.M.n) * 2 ^ (64 * publicJointF.K.M.n)) % Cv.p) rInv where
  tab := VG.Taint.constantTime (A := taint) (Taint.ofRegs [.rdi]) (fun _ _ _ _ h => h) (by taint_decide)
  init := VG.Taint.constantTime (A := taint) (Taint.ofRegs [.rdi]) (fun _ _ _ _ h => h) (by taint_decide)
  head := VG.Taint.constantTime (A := taint) (Taint.ofRegs [.rdi, .r10, .rbx]) (fun _ _ _ _ h => h) (by taint_decide)
  qRead := VG.Taint.constantTime (A := taint) (Taint.ofRegs [.rdi, .rbx]) (fun _ _ _ _ h => h) (by taint_decide)
  qBody := VG.Taint.constantTime (A := taint) (Taint.ofRegs [.rdi, .r10, .r8, .r15]) (fun _ _ _ _ h => h) (by taint_decide)
  gRead := VG.Taint.constantTime (A := taint) (Taint.ofRegs [.rdi, .rbx]) (fun _ _ _ _ h => h) (by taint_decide)
  gBody := VG.Taint.constantTime (A := taintSym ["VG_P384_GTAB"]) (Taint.ofRegs [.rdi, .r10, .r8, .r15]) (fun _ _ _ _ h => h) (by taint_decide)
  test := VG.Taint.constantTime (A := taint) (Taint.ofRegs [.rbx]) (fun _ _ _ _ h => h) (by taint_decide)
  out := VG.Taint.constantTime (A := taint) (Taint.ofRegs [.rdi, .r10]) (fun _ _ _ _ h => h) (by taint_decide)
  zero := VG.Taint.constantTime (A := taint) (Taint.ofRegs [.rdi]) (fun _ _ _ _ h => h) (by taint_decide)

section
variable (hL : Law Spec.P384.curve)
    (hT : CombOkW Spec.P384.curve 9 1 Impl.P384.p384G9 Impl.P384.p384G9Start)
    (hI : InvSounds) (hO : PrimeOrder Spec.P384.curve)

theorem jw_gtab {s₀ s : State} {g : Reg → BitVec 64} (hp : VPre p384v s₀) (h : Mid p384v s₀ (s₀.gpr .rcx) g s) :
    GTab publicJointF (s₀.gpr .rcx) (s₀.syms p384GTab.tsym) wide s := by
  refine gtab_of (gtab_mem_consts rfl) ?_ hp h
  rw [show (p384v.combWords p384GTab).length = 1536 from p384GW_length]
  decide

include hL

theorem jw_start {s₀ s : State} {g : Reg → BitVec 64} (hp : VPre p384v s₀) (h : Mid p384v s₀ (s₀.gpr .rcx) g s)
    (hG : JointGTable p384v publicJointF p384GTab 1) (hc : BaseCfgOk p384v) :
    JSt publicJointF (s₀.gpr .rcx) (s₀.syms p384GTab.tsym) wide (p384v.sl U) (p384v.sl V) (sv p384v (s₀.gpr .rcx) s U)
      (sv p384v (s₀.gpr .rcx) s V) (jointCombRow hc hL hG) (tmv Cv publicJointF.K.M.n (s₀.gpr .rcx) s) s :=
  ⟨jointMid_field hc rfl (by decide +kernel) h, jointMid_generator hc hL hG rfl hp h, rfl, rfl, jw_gtab hp h⟩

include hT hI hO

theorem points_ok {s₀ s : State} {g : Reg → BitVec 64} (hp : VPre p384v s₀)
    (h : Mid p384v s₀ (s₀.gpr .rcx) g s) {Q : Point p384v.C} (hQ : onCurve p384v.C Q = true)
    (hq : Rep p384v.C (tmv p384v.C p384v.n (s₀.gpr .rcx) s (p384v.sl PX))
      (tmv p384v.C p384v.n (s₀.gpr .rcx) s (p384v.sl PY)) (tmv p384v.C p384v.n (s₀.gpr .rcx) s (p384v.sl ONEP)) Q) :
    WP isa pointsI.inlineAll s (JointPointsPost p384v s₀ s g Q) := by
  have hcc := p384v_ok hI
  have hc := hcc.toBaseCfgOk
  have hG : JointGTable p384v publicJointF p384GTab 1 := .ofGTab rfl hT (by decide) (by decide) rfl rfl rfl rfl
  have hm : UnitMod p384v.C.p (2 ^ (64 * publicJointF.K.M.n)) := unitMod_pow_two hc.p_odd _
  have r1 := Fe48.X86_64.P384.toM_ri hm (ri := rInv) (by decide +kernel)
  have r2 := ofNat_rinv (m := Spec.P384.p) (unitMod_pow_two (by decide +kernel) (64 * publicJointF.K.M.n)) (ri := rInv) (by decide +kernel)
  have nlt : p384v.C.n < 2 ^ Joint.sbits publicJointF := n_ltJ hc rfl rfl
  have mp := mid_pt (j := publicJointF) hc hL rfl h hq
  have st := jw_start hL hp h hG hc
  have iv₀ := Ecdh.X86_64.P384.invSpecJO (Ecdh.X86_64.P384.NoAdx.p384xNoAdx_ok hI) rfl nofun (base := s₀.gpr .rcx) (by decide +kernel)
  have iv : InvSpecJ jM p384v.C (s₀.gpr .rcx) wide (Impl.Ecdh.X86_64.Cfg.invJACall p384xNoAdx) (Ecdh.X86_64.invJACallW p384xNoAdx) :=
    invSpecJ_at iv₀ (by decide +kernel)
  have ul := Nat.lt_trans h.u_lt nlt
  have vl := Nat.lt_trans h.v_lt nlt
  have hW := winOk_base hL hI hO (base := s₀.gpr .rcx) (T := s₀.syms p384GTab.tsym) (row := jointCombRow hc hL hG) hQ ul vl
  refine WP.mono (Fe48.X86_64.P384.jwindowP_ok (jp_lay hI) hm hL
    hcc.am3 hO (by decide +kernel) (by decide +kernel) (by decide +kernel) r1 r2
    (by decide +kernel) (by decide +kernel) hW hc.onG hQ ul vl mp iv (by kernel_rfl) (by kernel_rfl) st) fun t ⟨ft, ut⟩ => ?_
  exact jfin_post hc rfl jw_frame h ft ut

theorem points_relCT {s₀ t₀ : State} (ps : VPre p384v s₀) (pt : VPre p384v t₀)
    (pub : JointPublic p384v p384GTab s₀ t₀) :
    RelCT isa (fun s t => (∃ g, Mid p384v s₀ (s₀.gpr .rcx) g s) ∧ (∃ h, Mid p384v t₀ (t₀.gpr .rcx) h t))
      pointsI.inlineAll (fun s t => X86_64.Taint.Agree (Taint.ofRegs [.rdi]) s t) := by
  intro s t ls lt s' t' ⟨⟨g, hs⟩, ⟨h, ht⟩⟩ es et
  have hcc := p384v_ok hI
  have hc := hcc.toBaseCfgOk
  have hG : JointGTable p384v publicJointF p384GTab 1 := .ofGTab rfl hT (by decide) (by decide) rfl rfl rfl rfl
  have hm : UnitMod p384v.C.p (2 ^ (64 * publicJointF.K.M.n)) := unitMod_pow_two hc.p_odd _
  have r1 := Fe48.X86_64.P384.toM_ri hm (ri := rInv) (by decide +kernel)
  have r2 := ofNat_rinv (m := Spec.P384.p) (unitMod_pow_two (by decide +kernel) (64 * publicJointF.K.M.n)) (ri := rInv) (by decide +kernel)
  have nlt : p384v.C.n < 2 ^ Joint.sbits publicJointF := n_ltJ hc rfl rfl
  have base : s₀.gpr .rcx = t₀.gpr .rcx := pub.regs.rf.1 .rcx (by decide)
  have ht' : Mid p384v t₀ (s₀.gpr .rcx) h t := by rw [base]; exact ht
  have fields := jointMid_field_pair (j := publicJointF) hc rfl (by decide +kernel) pub hs ht'
  have one := (consts_tmv hc hs.fixed).2.2
  let Q := peerPt p384v (s₀.mem (s₀.gpr .rdi) = 4) (keyX p384v s₀) (keyY p384v s₀)
  have hQ : onCurve p384v.C Q = true := peerPt_onCurve hc _ _ _
  have rep : Rep p384v.C (tmv p384v.C p384v.n (s₀.gpr .rcx) s (p384v.sl PX))
      (tmv p384v.C p384v.n (s₀.gpr .rcx) s (p384v.sl PY))
      (tmv p384v.C p384v.n (s₀.gpr .rcx) s (p384v.sl ONEP)) Q := by
    rw [one]
    exact peerPt_rep hL _ _ _ hs.px hs.py
  have js := jw_start hL ps hs hG hc
  have u : sv p384v (s₀.gpr .rcx) t U = sv p384v (s₀.gpr .rcx) s U :=
    (mid_publicU ht').trans (pub.u.symm.trans (mid_publicU hs).symm)
  have v : sv p384v (s₀.gpr .rcx) t V = sv p384v (s₀.gpr .rcx) s V :=
    (mid_publicV ht').trans (pub.v.symm.trans (mid_publicV hs).symm)
  have genT : JointGenerator publicJointF p384v.C (s₀.gpr .rcx) (s₀.syms p384GTab.tsym) wide (jointCombRow hc hL hG) t := by
    rw [base, pub.sym]
    exact jointMid_generator hc hL hG rfl pt ht
  have tabT : GTab publicJointF (s₀.gpr .rcx) (s₀.syms p384GTab.tsym) wide t := by
    rw [base, pub.sym]
    exact jw_gtab pt ht
  have mp := mid_pt (j := publicJointF) hc hL rfl hs rep
  have iv₀ := Ecdh.X86_64.P384.invSpecJO (Ecdh.X86_64.P384.NoAdx.p384xNoAdx_ok hI) rfl nofun (base := s₀.gpr .rcx) (by decide +kernel)
  have iv : InvSpecJ jM p384v.C (s₀.gpr .rcx) wide (Impl.Ecdh.X86_64.Cfg.invJACall p384xNoAdx) (Ecdh.X86_64.invJACallW p384xNoAdx) :=
    invSpecJ_at iv₀ (by decide +kernel)
  have ul := Nat.lt_trans hs.u_lt nlt
  have vl := Nat.lt_trans hs.v_lt nlt
  have hW := winCT_base hL hI hO (base := s₀.gpr .rcx) (T := s₀.syms p384GTab.tsym) (row := jointCombRow hc hL hG) hQ ul vl
  obtain ⟨trace, post⟩ := Fe48.X86_64.P384.jwindowP_relCT (jp_lay hI) hm hL
    hcc.am3 hO (by decide +kernel) (by decide +kernel) r1 r2
    (by decide +kernel) (by decide +kernel) hQ jw_checks (fastGenerator16_checks : JointPrepGChecks publicJointF (p384v.sl U))
    (fastPeer_checks : JointPrepQChecks publicJointF (p384v.sl V)) mv_ct mv_back_ct hW mp iv (by kernel_rfl) (by kernel_rfl) _ _ _ _ _ _
    ⟨js, ⟨fields.2, genT, u, v, tabT⟩⟩ es et
  refine ⟨trace, Taint.agree_ofRegs fun r hr => ?_⟩
  rw [List.mem_singleton] at hr; subst hr
  exact post.1.trans post.2.symm

theorem public_ct :
    ConstantTime isa (VPre p384v) (JointPublic p384v p384GTab) (Impl.Ecdsa.Verify.X86_64.Cfg.jointVerifyU p384v pointsI.inlineAll true).inline := by
  refine jointVerifyWith_ct_of_points (p384v_ok hI) joint_before_ct ?_ joint_after_ct
  intro s₀ t₀ ps pt pub
  rw [Fe48.X86_64.P384.inline_inlineAll]
  exact points_relCT hL hT hI hO ps pt pub

theorem verify_ok {s : State} (hp : VPre p384v s) :
    WP isa (Impl.Ecdsa.Verify.X86_64.Cfg.jointVerifyU p384v pointsI.inlineAll true).inline s fun t =>
      (∀ r ∈ Cfg.saved.map Prod.fst, t.gpr r = s.gpr r) ∧ VPost p384v s t := by
  refine jointVerifyWith_ok (p384v_ok hI).toBaseCfgOk hL rfl (by decide +kernel) (by decide +kernel) hp ?_ true
  intro a g hM Q hQ hRep
  rw [Fe48.X86_64.P384.inline_inlineAll]
  exact points_ok hL hT hI hO hp hM hQ hRep

end

open VG.Impl.Ecdsa.Verify.X86_64 (jointVerifyP384Avx2NoAdx jointVerifyP384Avx2NoAdxS)

/-- `jointVerifyP384Avx2NoAdxS` without its displacements, as a literal of shared blocks. -/
def erased : Prog isa := Code.erase jointVerifyP384Avx2NoAdxS

materialize_shared erased

theorem sat_spec40 :
    (Proof.Ecdsa.verifyContract Spec.Ecdsa.P384.inst (X86_64.abi.withConsts p384v.combConsts) 40).pre satState := by
  have held : ∀ i < p384GW.length, satState.mem.readW (satState.syms "VG_P384_GTAB" +
      BitVec.ofNat 64 (8 * i)) 64 = p384GW.getD i 0 := satMemG_held
  sig_pre [Spec.Ecdsa.P384.inst, Proof.Ecdsa.verifyContract, Proof.Ecdsa.verifySig,
    Spec.P384.curve, Spec.Ecdsa.scratchWords, X86_64.abi, X86_64.argRegs, p384v_combConsts,
    Abi.withConsts, p384G_constRegions, Abi.constsHeld, stackBelow]
  sig_and_intros
  all_goals first | exact Region.disjoint_of_sep (by decide) | rfl | exact held | decide

/-- The contract with 40 bytes of stack, for the calls' return addresses (the products call their tiles). -/
theorem implies40 :
    verifyK₀.Implies (Proof.Ecdsa.verifyContract Spec.Ecdsa.P384.inst (X86_64.abi.withConsts p384v.combConsts) 40) :=
  ⟨fun _ hs => Sig.pre_stack0_le hs, fun s s' hs hp => implies.post s s' (Sig.pre_stack0_le hs) hp,
    fun _ _ _ _ hp => hp, ⟨satState, sat_spec40⟩⟩

theorem code_checks :
    jointVerifyP384Avx2NoAdxS.InlineOkN 5 = true ∧
      jointVerifyP384Avx2NoAdxS.allInstrs (fun i => !Taint.clobbers i .rsp && !Taint.clobbers i .rbp && !loadsMxcsr i) = true :=
  Code.checks_of_erase (show erased.InlineOkNB 5 _ = true by lit_decide)

theorem code_ok : jointVerifyP384Avx2NoAdxS.InlineOkN 5 = true :=
  code_checks.1

theorem code_all : (jointVerifyP384Avx2NoAdx.joinCallsTo "vg_divsteps14").inlineAll = (Impl.Ecdsa.Verify.X86_64.Cfg.jointVerifyU p384v pointsI.inlineAll true).inline := by
  kernel_rfl

/-- With its calls inlined, `jointVerifyP384Avx2NoAdxS` runs as the code its proofs run. -/
theorem code_same : SameRuns (Impl.Ecdsa.Verify.X86_64.Cfg.jointVerifyU p384v pointsI.inlineAll true).inline
    jointVerifyP384Avx2NoAdxS.inlineAll :=
  (SameRuns.of_joinCallsTo code_all).trans (Proof.P384.X86_64.Shared.same jointVerifyP384Avx2NoAdx "vg_ecdsa_p384_verify_avx2")

theorem code_rsp : jointVerifyP384Avx2NoAdxS.allInstrs (fun i => !Taint.clobbers i .rsp && !Taint.clobbers i .rbp && !loadsMxcsr i) = true :=
  code_checks.2

section
variable (hL : Law Spec.P384.curve)
    (hT : CombOkW Spec.P384.curve 9 1 Impl.P384.p384G9 Impl.P384.p384G9Start)
    (hI : InvSounds) (hO : PrimeOrder Spec.P384.curve)
include hL hT hI hO

theorem verify_ct :
    ConstantTime isa
      (Proof.Ecdsa.verifyContract Spec.Ecdsa.P384.inst (X86_64.abi.withConsts p384v.combConsts)).pre
      (Proof.Ecdsa.verifyContract Spec.Ecdsa.P384.inst (X86_64.abi.withConsts p384v.combConsts)).pub
      (Impl.Ecdsa.Verify.X86_64.Cfg.jointVerifyU p384v pointsI.inlineAll true).inline := by
  intro s₁ s₂ t₁ t₂ s₁' s₂' pre₁ pre₂ pub e₁ e₂
  exact public_ct hL hT hI hO _ _ _ _ _ _
    (pre_of (implies.pre _ pre₁)) (pre_of (implies.pre _ pre₂))
    (show JointPublic p384v p384GTab s₁ s₂ from { jointPublic_of_spec pub with }) e₁ e₂

theorem verified : Verified X86_64.target jointVerifyP384Avx2NoAdxS
    (Proof.Ecdsa.verifyContract Spec.Ecdsa.P384.inst (X86_64.abi.withConsts p384v.combConsts) 40) :=
  Verified.of_inlineAll (k₀ := verifyK₀) code_ok (by decide)
    (fun s hs => by
      exact verify_abi_of_wp (implies.pre _ hs)
        (WP.same code_same (verify_ok hL hT hI hO (pre_of (implies.pre _ hs))))
        (Code.allInstrs_inlineAll code_rsp) (Code.noCalls_inlineAll code_ok))
    (ConstantTime.of_same code_same
      (fun s hs => let ⟨t, s', he, _⟩ := verify_ok hL hT hI hO (pre_of (implies.pre _ hs)); ⟨t, s', he⟩)
      (verify_ct hL hT hI hO)) implies40
    (fun _ h => Sig.clearN_of_pre_consts (d := 4) h) (fun _ _ _ _ _ hp => hp)
    fun s₁ s₂ h₁ h₂ hp => (implies.pub s₁ s₂ (Sig.pre_stack0_le h₁) (Sig.pre_stack0_le h₂) hp).1

/-- `vg_ecdsa_p384_verify_avx2` without ADX, taking the hash function's output. -/
theorem verifyHash_verified : Verified X86_64.target
    (Impl.Ecdsa.X86_64.VerifyHash.verifyHash Spec.Ecdsa.P384.inst.curve.len false jointVerifyP384Avx2NoAdxS)
    (Spec.Ecdsa.P384.inst.verifyHashContract (X86_64.abi.withConsts p384v.combConsts) 128) :=
  Hash.verifyHash_verified_cons Proof.Ecdsa.Verify.p384_len (by decide) (verified hL hT hI hO)
    (Code.spSafe_of_checks code_checks.2) (by lit_decide) (by taint_decide)
    (Hash.hashSat_cons (by decide) sat_spec40 (by decide) fun r hr => by
      simp only [satState, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl <;> exact Region.disjoint_of_sep (by decide))

omit hL hT hI hO in
theorem verifyHash_codeSp : (Impl.Ecdsa.X86_64.VerifyHash.verifyHash Spec.Ecdsa.P384.inst.curve.len false jointVerifyP384Avx2NoAdxS).all (fun i => !VG.X86_64.isa.writesSp i) = true :=
  Hash.verifyHash_codeSp_of (Code.spSafe_of_checks code_checks.2)

/-- `vg_ecdsa_p384_verify_avx2` without ADX as emitted (`Impl.Ecdsa.X86_64.VerifyHash.Fn.verifyHashAvx`), its cleanup
included, meets its contract in constant time and returns without secret residue. -/
theorem verifyHashAvx2_scrubbed.body :
    VerifiedScrubbed X86_64.target (Impl.Ecdsa.X86_64.VerifyHash.Fn.verifyHashAvx.body Spec.Ecdsa.P384.inst.curve.len false Impl.Ecdsa.Verify.X86_64.jointVerifyP384Avx2NoAdxS 128) (Spec.Ecdsa.P384.verifyHashApi.contract (X86_64.abi.withConsts Impl.P384.X86_64.p384v.combConsts) 128) 32 :=
  X86_64.Scrub.verifiedScrubbedAll (api := Spec.Ecdsa.P384.verifyHashApi)
    { code := Impl.Ecdsa.X86_64.VerifyHash.verifyHash Spec.Ecdsa.P384.inst.curve.len false jointVerifyP384Avx2NoAdxS
      stack := 128
      verified := verifyHash_verified hL hT hI hO
      spSafe := verifyHash_codeSp } .avx (VG.Proof.EcKey.X86_64.Scrub.verifyHashOut_consts 128 Spec.Ecdsa.P384.inst Impl.P384.X86_64.p384v.combConsts)

/-- `verifyHashAvx2_scrubbed.body` in a frame record of Go's shape. -/
theorem verifyHashAvx2_scrubbed :
    VerifiedScrubbed X86_64.target (Impl.Ecdsa.X86_64.VerifyHash.Fn.verifyHashAvx Spec.Ecdsa.P384.inst.curve.len false Impl.Ecdsa.Verify.X86_64.jointVerifyP384Avx2NoAdxS 128)
      (Spec.Ecdsa.P384.verifyHashApi.contract (X86_64.abi.withConsts Impl.P384.X86_64.p384v.combConsts) (128 + 16)) 32 :=
  VG.X86_64.goFramed_scrubKs (c := Impl.Ecdsa.X86_64.VerifyHash.verifyHash Spec.Ecdsa.P384.inst.curve.len false jointVerifyP384Avx2NoAdxS) (n := 128) (verifyHashAvx2_scrubbed.body ‹_› ‹_› ‹_› ‹_›)
    ((VG.Proof.EcKey.X86_64.Scrub.verifyHashOut_consts 128 Spec.Ecdsa.P384.inst Impl.P384.X86_64.p384v.combConsts)) (verifyHash_codeSp) (by lit_decide) (Nat.le_refl _) (by lit_decide)
    (hsat := by exact VG.X86_64.sat_constsOf [] (by decide) (by decide) (by decide +kernel) (by decide +kernel) (VG.X86_64.tablesOk_one p384GW_length (by decide)) (by first | trivial | (rw [Curry.apply_const]; trivial)))

omit hL hT hI hO in
theorem verifyHashAvx2_spSafe : (Impl.Ecdsa.X86_64.VerifyHash.Fn.verifyHashAvx Spec.Ecdsa.P384.inst.curve.len false Impl.Ecdsa.Verify.X86_64.jointVerifyP384Avx2NoAdxS 128).all (fun i => !VG.X86_64.isa.writesSp i) = true := by
  unfold Impl.Ecdsa.X86_64.VerifyHash.Fn.verifyHashAvx
  refine VG.X86_64.goFramed_spSafe ?_
  unfold Impl.Ecdsa.X86_64.VerifyHash.Fn.verifyHashAvx.body
  exact X86_64.Scrub.scrubKs_spSafe verifyHash_codeSp

end

end NoAdx

end VG.Proof.Ecdsa.Verify.X86_64.P384
