module

public import VerifiedGarbage.Proof.Framework.X86_64.InstrBits
public import VerifiedGarbage.Proof.P521.X86_64.Shared
meta import VerifiedGarbage.Proof.P521.X86_64.Shared
import VerifiedGarbage.Proof.Framework.X86_64.SatOf
import VerifiedGarbage.Proof.Ecdsa.Verify.X86_64.PubVerify
public import VerifiedGarbage.Proof.Framework.X86_64.GoFramed
public import VerifiedGarbage.Proof.Framework.X86_64.Parts
meta import VerifiedGarbage.Proof.Framework.X86_64.Parts
public import VerifiedGarbage.Spec.Ecdsa.Verify.P521
public import VerifiedGarbage.TCB.Registration
public import VerifiedGarbage.Impl.Ecdsa.Verify.P521.X86_64.Ifma
public import VerifiedGarbage.Proof.Fe48.X86_64.P521Joint
public import VerifiedGarbage.Proof.Fe48.X86_64.P521JointAvx2
public import VerifiedGarbage.Proof.Ecdsa.Verify.X86_64.P521.JointCT
public import VerifiedGarbage.Proof.Ecdsa.Verify.X86_64.P521.JointVerified
public import VerifiedGarbage.Proof.Ecdsa.Verify.X86_64.JointMain
public import VerifiedGarbage.Proof.Ecdsa.Verify.X86_64.JointIfma
public import VerifiedGarbage.Proof.Ecdsa.Verify.X86_64.JointTiming
public import VerifiedGarbage.Proof.Ecdsa.Verify.X86_64.JointPublic
public import VerifiedGarbage.Proof.Ecdsa.Verify.X86_64.Hash
public import VerifiedGarbage.Proof.Ecdsa.Verify.X86_64.P521.JointChecks
public import VerifiedGarbage.Proof.Framework.X86_64.CallInlineN
public import VerifiedGarbage.Proof.Ecdh.X86_64.P521.VerifiedIfma
public import VerifiedGarbage.Proof.Ecdsa.Verify.X86_64.P521.CombVerify
meta import VerifiedGarbage.Proof.Ecdsa.Verify.X86_64.P521.CombVerify
import VerifiedGarbage.Proof.Fe48.X86_64.P521C6Win
import VerifiedGarbage.Proof.P521.X86_64.JointLayout
import VerifiedGarbage.Proof.Ecdsa.X86_64.P521.VerifiedAdx
import VerifiedGarbage.Proof.Ecdsa.Verify.X86_64.JointInput
import VerifiedGarbage.Proof.Ecdsa.Verify.X86_64.Main
import VerifiedGarbage.Proof.Ecdh.X86_64.Main
import VerifiedGarbage.Proof.Ecdsa.Verify.Curves
import VerifiedGarbage.Proof.Ecdsa.Verify.X86_64.EraseChecks
import VerifiedGarbage.Proof.EcKey.X86_64.Scrub.Out
import VerifiedGarbage.Proof.Framework.X86_64.ScrubProved
import VerifiedGarbage.Proof.Ecdsa.Verify.X86_64.P521.JointIfmaLit
import VerifiedGarbage.Proof.Framework.KernelRfl
import VerifiedGarbage.Proof.Framework.LitShare
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.X86_64.Lit
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
meta import VerifiedGarbage.Proof.Fe48.X86_64.P521Joint
meta import VerifiedGarbage.Proof.Fe48.X86_64.P521JointAvx2
meta import VerifiedGarbage.Proof.Ecdsa.Verify.X86_64.P521.JointCT
meta import VerifiedGarbage.Proof.Ecdsa.Verify.X86_64.P521.JointVerified
meta import VerifiedGarbage.Proof.Ecdsa.Verify.X86_64.EraseChecks
meta import VerifiedGarbage.Proof.Ecdsa.Verify.X86_64.P521.JointIfmaLit
meta import VerifiedGarbage.Proof.Framework.KernelRfl
meta import VerifiedGarbage.Proof.Framework.LitShare
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.X86_64.Lit

/-!
# ECDSA verification over P-521 on x86-64 with AVX512_IFMA and AVX2: `Verified`

The verifier with AVX512_IFMA, its points by ECDH's comb (`CombVerify.lean`), and the one in AVX2 without ADX,
with `jwindow` for its points, meet the contract of `vg_ecdsa_p521_verify`, as the other joint verifiers do
(`JointVerified.lean`).
-/

@[expose] public section

namespace VG.Proof.Ecdsa.Verify.X86_64.P521

open VG VG.X86_64 VG.Impl.Mont VG.Impl.Weierstrass VG.Impl.Weierstrass.X86_64 VG.Impl.Ecdsa.X86_64
open VG.Proof.Mont VG.Proof.Mont.X86_64 VG.Proof.Weierstrass VG.Proof.Weierstrass.X86_64
open VG.Proof.Ecdsa.X86_64 VG.Proof.Ecdsa.X86_64.P521 VG.Proof.Ecdh.X86_64 Spec.Weierstrass
open VG.Impl.Ecdh.X86_64 (PX PY BP)
open VG.Impl.Ecdsa.Verify.X86_64 (U V p521vxi)
open VG.Impl.P521.X86_64 VG.Proof.P521.X86_64
open VG.Impl.Fe48.X86_64.P521 (digitsAt)
open VG.Proof.Fe48.X86_64 (JSt JFin GTab)
open VG.Proof.Fe48.X86_64.P521 (JWLay JS Cv WinOk)

variable {A : Impl.Fe48.X86_64.Vec}

/-- The other method's code, where the vectors leave `Z` zero: the baseline's points
(`pointsP521`, its calls inlined). -/
abbrev winBase : Prog isa := Impl.Ecdsa.Verify.X86_64.Cfg.jointPoints p521v publicJoint (Joint.jacDouble publicJoint.K)

attribute [local irreducible] VG.Spec.P521.p

/-- The modulus that may have its products written out (`Cfg.MH`), as the one whose products are calls. -/
theorem modOkW_MP {c : Cfg} {size m : Nat} {mem : Mem} {base : Addr} (h : ModOkW c.MH size m mem base) : ModOkW c.MP' size m mem base :=
  modOkW_of (M := c.MH) (M' := c.MP') rfl rfl rfl rfl (fun _ h => h) h

/-- `ModOkW` over fewer bytes that still hold the modulus and the temporaries. -/
theorem ModOkW.shrink {M : Mod} {size size' m : Nat} {mem : Mem} {base : Addr} (h : ModOkW M size m mem base)
    (hmo : M.mo + 8 * M.n ≤ size') (ht : M.tmp + 8 * M.n ≤ size') : ModOkW M size' m mem base :=
  ⟨h.n0, hmo, ht, h.sep, h.val, h.inv, h.red⟩

/-- The checks of the generator's recoding. -/
theorem jw_prepG : JointPrepGChecks (digitsAt publicJointAdx) 3016 := by
  show FastPrepChecks16 9 3016 8192
  constructor
  · exact VG.Taint.constantTime (A := taint) (Taint.ofRegs [.rdi]) (fun _ _ _ _ h => h) (by taint_decide)
  · exact VG.Taint.constantTime (A := taint) (Taint.ofRegs (nafPrepPublicN 9)) (fun _ _ _ _ h => h) (by taint_decide)

/-- The checks of the recoding of `Q`'s scalar. -/
theorem jw_prepQ : JointPrepQChecks (digitsAt publicJointAdx) 3088 := by
  show FastPrepChecks 9 3088 1656 5
  constructor
  · exact VG.Taint.constantTime (A := taint) (Taint.ofRegs [.rdi]) (fun _ _ _ _ h => h) (by taint_decide)
  · exact VG.Taint.constantTime (A := taint) (Taint.ofRegs (nafPrepPublicN 9)) (fun _ _ _ _ h => h) (by taint_decide)

theorem n_lt521 : p521vx.C.n < 2 ^ 521 := by decide +kernel

section
variable (hL : Law Spec.P521.curve) (hI : InvSounds)
include hL hI

/-- The baseline's points, from where the code in vectors starts. -/
theorem win_base {base T : Addr} {u v : Nat} {Q : Point Cv}
    (row : JointGeneratorRow publicJoint.K.M.n Cv (G Cv) (jointGTop publicJoint)) (E : Nat → Fe Cv) (hQ : onCurve Cv Q = true)
    (hQp : Fe48.X86_64.JPt publicJoint E Q) (hu : u < 2 ^ Joint.sbits publicJoint) (hv : v < 2 ^ Joint.sbits publicJoint) :
    WinOk publicJoint base T u v Q row E (jointRanges publicJoint) winBase.inline := by
  intro s h
  have hcc := p521v_ok hI
  have hc := hcc.toBaseCfgOk
  have hm : UnitMod p521v.C.p (2 ^ (64 * publicJoint.K.M.n)) := unitMod_pow_two hc.p_odd _
  have hone : publicJoint.K.one < p521v.C.p := Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne p521v.C.p))
  have honeval : toM p521v.C.p (2 ^ (64 * publicJoint.K.M.n)) publicJoint.K.one = 1 := toM_mont_one hc rfl
  refine WP.mono (jointMul_ok joint_add_layout joint_init_layout joint_prep_layout hm hL (hcc.jdbl hL) (joint_doubler hcc hL) hone honeval
    hc.onG hQ hQp.inv hQp.one hQp.zero (fun h => absurd h (by decide)) hu hv h.field h.gen h.u h.v) fun t ⟨ct, _, _, _, ut⟩ => ⟨⟨ct.field.scr, ?_, ?_, ct.point⟩, ut⟩
  · exact ct.field.lt _ (jointLive_R _ _ (by simp [jacCoords]))
  · exact ct.field.lt _ (jointLive_R _ _ (by simp [jacCoords]))

/-- The baseline's points' timing. -/
theorem win_baseCT {base T : Addr} {u v : Nat} {Q : Point Cv}
    (row : JointGeneratorRow publicJoint.K.M.n Cv (G Cv) (jointGTop publicJoint)) (E : Nat → Fe Cv) (hQ : onCurve Cv Q = true)
    (hQp : Fe48.X86_64.JPt publicJoint E Q) (hu : u < 2 ^ Joint.sbits publicJoint) (hv : v < 2 ^ Joint.sbits publicJoint) :
    RelCT isa (fun s t => JS publicJoint base T 2512 2584 u v row E s ∧ JS publicJoint base T 2512 2584 u v row E t) winBase.inline
      fun s t => s.gpr .rdi = base ∧ t.gpr .rdi = base := by
  have hcc := p521v_ok hI
  have hc := hcc.toBaseCfgOk
  have hm : UnitMod p521v.C.p (2 ^ (64 * publicJoint.K.M.n)) := unitMod_pow_two hc.p_odd _
  have hone : publicJoint.K.one < p521v.C.p := Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne p521v.C.p))
  have honeval : toM p521v.C.p (2 ^ (64 * publicJoint.K.M.n)) publicJoint.K.one = 1 := toM_mont_one hc rfl
  have checks := joint_mul_checks
  refine (jointMul_relCT (base := base) (T := T) (row := row) (E := E) joint_add_layout joint_init_layout joint_prep_layout hm hL (hcc.jdbl hL)
    (joint_doubler hcc hL) hone honeval hc.onG hQ hQp.inv hQp.one hQp.zero (fun h => absurd h (by decide)) hu hv checks.cached checks.fixed
    checks.table checks.cache checks.seed checks.counter checks.prepG checks.prepQ).mono (fun s t h => ?_) (fun s t h => ?_)
  · exact ⟨⟨h.1.field, h.2.field⟩, h.1.gen, h.2.gen, h.1.u, h.1.v, h.2.u, h.2.v⟩
  · exact ⟨h.2.1.field.scr.rdi, h.2.2.1.field.scr.rdi⟩

end

/-! ## `Verified`

`jointVerifyP521IfmaS` finds its points by ECDH's comb and `vg_p521_mul_base_ifma` (`CombVerify.lean`). -/

open VG.Proof.Ecdsa.Verify.X86_64.P521.Comb (verifyX86_64C specC wide_impliesC wide_clearC verified_narrowC
  sat_specC32 satStateC rsp_of_pubC verify_abi_of_wpC jointVerify_comb_ok jointVerify_comb_ct)
open VG.Impl.Ecdsa.Verify.X86_64 (p521vxc points521Comb jointVerifyP521Ifma jointVerifyP521IfmaS)

/-- `jointVerifyP521IfmaS` without its displacements, as a literal of shared blocks. -/
def jointVerifyP521IfmaErased : Prog isa := Code.erase jointVerifyP521IfmaS

materialize_shared jointVerifyP521IfmaErased

/-- The code the proofs run, with every call inlined. -/
abbrev jointVerifyP521CombF : Prog isa :=
  Impl.Ecdsa.Verify.X86_64.Cfg.jointVerifyU p521vxc points521Comb.inlineAll true

/-- What the proof of `Verified` needs of the verifier's code: its calls nest four deep (the verifier calls the comb,
which calls the products and the plane doubling, which call the carries). -/
structure CombCode (core : Prog isa) : Prop where
  ok : core.InlineOkN 4 = true
  same : SameRuns jointVerifyP521CombF.inline core.inlineAll
  rsp : core.allInstrs (fun i => !Taint.clobbers i .rsp && !Taint.clobbers i .rbp && !loadsMxcsr i) = true

theorem jointVerifyP521Ifma_all :
    (jointVerifyP521Ifma.joinCallsTo "vg_inv_ifma_pass").inlineAll = jointVerifyP521CombF.inline := by kernel_rfl

theorem combCode_ifma_checks :
    jointVerifyP521IfmaS.InlineOkN 4 = true ∧
      jointVerifyP521IfmaS.allInstrs (fun i => !Taint.clobbers i .rsp && !Taint.clobbers i .rbp && !loadsMxcsr i) = true :=
  Code.checks_of_erase (show jointVerifyP521IfmaErased.InlineOkNB 4 _ = true by lit_decide)

theorem combCode_ifma : CombCode jointVerifyP521IfmaS where
  ok := combCode_ifma_checks.1
  same := (SameRuns.of_joinCallsTo jointVerifyP521Ifma_all).trans (Proof.P521.X86_64.Shared.same jointVerifyP521Ifma)
  rsp := combCode_ifma_checks.2

theorem sat_hashC : (Spec.Ecdsa.P521.inst.verifyHashContract (X86_64.abi.withConsts p521vxc.combConsts) 120
    Spec.EcKey.P521.wideScratchWords).pre (Hash.hashSatState Spec.Ecdsa.P521.inst.curve.len satStateC) :=
  Hash.hashSat_cons_at (by decide) sat_specC32 (by decide) fun r hr => by
    simp only [Comb.satStateC, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> exact Region.disjoint_of_sep (by decide)

section
variable (hL : Law Spec.P521.curve) (hI : InvSounds) (hII : InvSoundsI) (hO : PrimeOrder Spec.P521.curve)
    (hK : KilledByN Spec.P521.curve)
include hL hI hII hO hK

theorem jointVerify_verified_comb {core : Prog isa} (h : CombCode core) : Verified X86_64.target core (specC 32) :=
  verified_narrowC (fun _ h => Sig.pre_stack0_le h) ⟨satStateC, sat_specC32⟩ <|
    Verified.of_inlineAll (k₀ := verifyX86_64C) h.ok (by decide)
      (fun s hs => by
        exact verify_abi_of_wpC hs
          (WP.same h.same (jointVerify_comb_ok hL hI hII hO hK hs))
          (Code.allInstrs_inlineAll h.rsp) (Code.noCalls_inlineAll h.ok))
      (ConstantTime.of_same h.same
        (fun s hs => let ⟨t, s', he, _⟩ := jointVerify_comb_ok hL hI hII hO hK hs; ⟨t, s', he⟩)
        (jointVerify_comb_ct hL hI hII hO hK))
      (wide_impliesC (fun _ h => Sig.pre_stack0_le h) ⟨satStateC, sat_specC32⟩)
      (wide_clearC (fun _ h => Sig.pre_stack0_le h) (fun _ h => Sig.clearN_of_pre_consts (d := 3) h) fun _ => rfl)
      (fun _ _ _ _ _ hp => hp) fun _ _ _ _ hp => rsp_of_pubC hp

/-- `vg_ecdsa_p521_verify_ifma`, taking the hash function's output: `jointVerify_verified_comb`,
run on the `len` bytes of the hash (`verifyHash_verified_cons`). -/
theorem verifyHash_verified_ifma : Verified X86_64.target
    (Impl.Ecdsa.X86_64.VerifyHash.verifyHash Spec.Ecdsa.P521.inst.curve.len true jointVerifyP521IfmaS)
    (Spec.Ecdsa.P521.inst.verifyHashContract (X86_64.abi.withConsts p521vxc.combConsts) 120
      Spec.EcKey.P521.wideScratchWords) :=
  Hash.verifyHash_verified_cons Proof.Ecdsa.Verify.p521_len (by decide)
    (jointVerify_verified_comb hL hI hII hO hK combCode_ifma)
    (Code.spSafe_of_checks combCode_ifma_checks.2) (by lit_decide) (by taint_decide) ⟨_, sat_hashC⟩

omit hL hI hII hO hK in
theorem verifyHashIfma_codeSp : (Impl.Ecdsa.X86_64.VerifyHash.verifyHash Spec.Ecdsa.P521.inst.curve.len true jointVerifyP521IfmaS).all (fun i => !VG.X86_64.isa.writesSp i) = true :=
  Hash.verifyHash_codeSp_of (Code.spSafe_of_checks combCode_ifma_checks.2)

/-- `vg_ecdsa_p521_verify_ifma` as emitted (`Impl.Ecdsa.X86_64.VerifyHash.Fn.verifyHashEvex`), its cleanup included,
meets its contract in constant time and returns without secret residue. -/
theorem verifyHashIfma_scrubbed.body :
    VerifiedScrubbed X86_64.target (Impl.Ecdsa.X86_64.VerifyHash.Fn.verifyHashEvex.body Spec.Ecdsa.P521.inst.curve.len true Impl.Ecdsa.Verify.X86_64.jointVerifyP521IfmaS 120) ((Spec.Ecdsa.P521.verifyHashApi Spec.EcKey.P521.wideScratchWords).contract (X86_64.abi.withConsts p521vxc.combConsts) 120) 32 :=
  X86_64.Scrub.verifiedScrubbedAll (api := Spec.Ecdsa.P521.verifyHashApi Spec.EcKey.P521.wideScratchWords)
    { code := Impl.Ecdsa.X86_64.VerifyHash.verifyHash Spec.Ecdsa.P521.inst.curve.len true jointVerifyP521IfmaS
      stack := 120
      verified := verifyHash_verified_ifma hL hI hII hO hK
      spSafe := verifyHashIfma_codeSp } .evex (VG.Proof.EcKey.X86_64.Scrub.verifyHashOut_consts 120 Spec.Ecdsa.P521.inst p521vxc.combConsts Spec.EcKey.P521.wideScratchWords)

/-- `verifyHashIfma_scrubbed.body` in a frame record of Go's shape. -/
theorem verifyHashIfma_scrubbed :
    VerifiedScrubbed X86_64.target (Impl.Ecdsa.X86_64.VerifyHash.Fn.verifyHashEvex Spec.Ecdsa.P521.inst.curve.len true Impl.Ecdsa.Verify.X86_64.jointVerifyP521IfmaS 120)
      ((Spec.Ecdsa.P521.verifyHashApi Spec.EcKey.P521.wideScratchWords).contract (X86_64.abi.withConsts p521vxc.combConsts) (120 + 16)) 32 :=
  VG.X86_64.goFramed_scrubKs (c := Impl.Ecdsa.X86_64.VerifyHash.verifyHash Spec.Ecdsa.P521.inst.curve.len true jointVerifyP521IfmaS) (n := 120) (verifyHashIfma_scrubbed.body ‹_› ‹_› ‹_› ‹_› ‹_›)
    ((VG.Proof.EcKey.X86_64.Scrub.verifyHashOut_consts 120 Spec.Ecdsa.P521.inst p521vxc.combConsts Spec.EcKey.P521.wideScratchWords)) (verifyHashIfma_codeSp) (by lit_decide) (Nat.le_refl _) (by lit_decide)
    (hsat := by exact VG.X86_64.sat_constsOf [] (by decide) (by decide) (by decide +kernel) (by decide +kernel) (VG.X86_64.tablesOk_two (by decide) p521sW_length VG.Proof.Fe48.X86_64.P521C6.constsWords_len (by decide)) (by first | trivial | (rw [Curry.apply_const]; trivial)))

omit hL hI hII hO hK in
theorem verifyHashIfma_spSafe : (Impl.Ecdsa.X86_64.VerifyHash.Fn.verifyHashEvex Spec.Ecdsa.P521.inst.curve.len true Impl.Ecdsa.Verify.X86_64.jointVerifyP521IfmaS 120).all (fun i => !VG.X86_64.isa.writesSp i) = true := by
  unfold Impl.Ecdsa.X86_64.VerifyHash.Fn.verifyHashEvex
  refine VG.X86_64.goFramed_spSafe ?_
  unfold Impl.Ecdsa.X86_64.VerifyHash.Fn.verifyHashEvex.body
  exact X86_64.Scrub.scrubKs_spSafe verifyHashIfma_codeSp

end


/-! ## In vectors without ADX

The verifier in AVX2 for CPUs without ADX (`jointVerifyP521Avx2NoAdxS`): the proofs above, for the baseline's
configuration (`p521v`, `publicJoint`), whose fallback is then the baseline's points themselves. -/

namespace NoAdx

/-- The points' code, with its calls inlined but those of the products. -/
def pointsI : Prog isa :=
  Impl.Fe48.X86_64.P521.Avx2.jwindow publicJoint p521v.MP' p521v.pPow 2512 2584 3016 3088 winBase

theorem mp : Fe48.X86_64.P521.MP p521v.MP' := ⟨rfl, rfl, rfl⟩

theorem n9 : p521v.n = 9 := rfl

theorem cp : p521v.C.p = VG.Spec.P521.p := rfl

theorem invOk (hI : InvSounds) (base : Addr) : Fe48.X86_64.P521.InvOk p521v.MP' p521v.pPow base := by
  intro s hs hM hB hO
  refine WP.mono (pPow_ok (c := p521v) (p521v_ok hI).toBaseCfgOk hs (modP_of (p521v_ok hI).toBaseCfgOk hM.val) hB) fun t ⟨k, U, l, v⟩ => ?_
  exact ⟨k, U.cover (by decide), l, Ecdh.X86_64.P521.pow9 n9 cp v⟩

/-- The working space. -/
theorem jw_lay : JWLay publicJoint p521v.MP' where
  n := rfl
  mp := mp
  mod h := ModOkW.shrink (modOkW_MP (c := p521v) h) (by decide +kernel) (by decide +kernel)
  mo := rfl
  ro := by decide +kernel
  pt := ⟨rfl, rfl, rfl⟩
  res := ⟨rfl, rfl, rfl⟩
  jl := { n := rfl, g9 := rfl, ap := { live := by decide +kernel, mo := by decide +kernel, bits := by decide +kernel, sz := by decide +kernel }, sc := by decide +kernel }
  prep := by constructor <;> decide +kernel
  rng := by decide +kernel
  naf := joint_naf_layout.lay

theorem jw_frame : FrameLayout p521v (Fe48.X86_64.P521.jwW ++ jointRanges publicJoint) := by
  constructor
  · unfold VG.Proof.Ecdsa.X86_64.FixedOk
    decide +kernel
  · decide +kernel
  · decide +kernel

/-! The code its checks evaluate more than a field operation of, as literals. -/

section
open Impl.Fe48.X86_64.P521

def jwTab : Prog isa := .seq (Avx2.vtab p521v.MP' p521v.pPow 7).inline (Avx2.ent0 p521v.MP').inline
def jwDbl : Prog isa := .seq (.block [.alu .sub .rbx (.imm 1)]) Avx2.dbl.inline
def jwAdd : Prog isa := Avx2.addOrSet.inline
def jwOut : Prog isa :=
  .seq (.seq (.block (Impl.Fe48.X86_64.out1 9 SLOTS .avx2)) (Avx2.toW p521v.MP').inline)
    (.block (Jacobian.zeroTest (digitsAt publicJoint).K.M.n 1216))

end

materialize_code jwTab
materialize_code jwDbl
materialize_code jwAdd
materialize_code jwOut

theorem jw_checks : Fe48.X86_64.P521.Avx2.JChecks (digitsAt publicJoint) p521v.MP' p521v.pPow where
  copy := VG.Taint.constantTime (A := taint) (Taint.ofRegs [.rdi]) (fun _ _ _ _ h => h) (by taint_decide)
  tab := by
    change VG.Proof.Weierstrass.X86_64.RegCT [.rdi] jwTab
    exact VG.Taint.constantTime (A := taint) (Taint.ofRegs [.rdi]) (fun _ _ _ _ h => h) (by taint_decide)
  init := VG.Taint.constantTime (A := taint) (Taint.ofRegs [.rdi]) (fun _ _ _ _ h => h) (by taint_decide)
  head := by
    change VG.Proof.Weierstrass.X86_64.RegCT [.rdi, .r10, .rbx] jwDbl
    exact VG.Taint.constantTime (A := taint) (Taint.ofRegs [.rdi, .r10, .rbx]) (fun _ _ _ _ h => h) (by taint_decide)
  qRead := VG.Taint.constantTime (A := taint) (Taint.ofRegs [.rdi, .rbx]) (fun _ _ _ _ h => h) (by taint_decide)
  qBody := by
    change VG.Proof.Weierstrass.X86_64.RegCT [.rdi, .r10, .r8, .r15] (.seq _ jwAdd)
    exact VG.Taint.constantTime (A := taint) (Taint.ofRegs [.rdi, .r10, .r8, .r15]) (fun _ _ _ _ h => h) (by taint_decide)
  gRead := VG.Taint.constantTime (A := taint) (Taint.ofRegs [.rdi, .rbx]) (fun _ _ _ _ h => h) (by taint_decide)
  gBody := by
    change ConstantTime isa _ _ (.seq _ jwAdd)
    exact VG.Taint.constantTime (A := taintSym ["VG_P521_GTAB"]) (Taint.ofRegs [.rdi, .r10, .r8, .r15]) (fun _ _ _ _ h => h) (by taint_decide)
  test := VG.Taint.constantTime (A := taint) (Taint.ofRegs [.rbx]) (fun _ _ _ _ h => h) (by taint_decide)
  out := by
    change VG.Proof.Weierstrass.X86_64.RegCT [.rdi, .r10] jwOut
    exact VG.Taint.constantTime (A := taint) (Taint.ofRegs [.rdi, .r10]) (fun _ _ _ _ h => h) (by taint_decide)
  back := VG.Taint.constantTime (A := taint) (Taint.ofRegs [.rdi]) (fun _ _ _ _ h => h) (by taint_decide)

theorem jw_prepG : JointPrepGChecks (digitsAt publicJoint) 3016 := P521.jw_prepG

theorem jw_prepQ : JointPrepQChecks (digitsAt publicJoint) 3088 := P521.jw_prepQ

section
variable (hL : Law Spec.P521.curve)
    (hT : CombOkW Spec.P521.curve 9 1 Impl.P521.p521G9 Impl.P521.p521G9Start)
    (hI : InvSounds) (hO : PrimeOrder Spec.P521.curve)

theorem jw_gtab {s₀ s : State} {g : Reg → BitVec 64} (hp : VPre p521v s₀) (h : Mid p521v s₀ (s₀.gpr .rcx) g s)
    (hW : (⟨s₀.gpr .rcx, 24576⟩ : Region) ∈ s₀.wr) :
    GTab publicJoint (s₀.gpr .rcx) (s₀.syms p521GTab.tsym) 24576 s := by
  refine gtab_ofS (ws := p521GW) (by rw [p521v_combConsts]; exact List.mem_singleton.mpr rfl) ?_ hp h hW
  rw [p521GW_length]
  decide

include hL

theorem jw_start {s₀ s : State} {g : Reg → BitVec 64} (hs : verifyX86_64.pre s₀) (h : Mid p521v s₀ (s₀.gpr .rcx) g s)
    (hG : JointGTable p521v publicJoint p521GTab 1) (hc : BaseCfgOk p521v) :
    JS publicJoint (s₀.gpr .rcx) (s₀.syms p521GTab.tsym) 2512 2584 (sv p521v (s₀.gpr .rcx) s U)
      (sv p521v (s₀.gpr .rcx) s V) (jointCombRow hc hL hG) (tmv Cv publicJoint.K.M.n (s₀.gpr .rcx) s) s :=
  ⟨⟨Inv.widenS (jointMid_field hc rfl (by decide +kernel) h) (by rw [h.wr]; exact wr24 hs) (fit24 hs) (by decide),
    jointMid_generatorS hc hL hG rfl (pre_of hs) h (wr24 hs), rfl, rfl, jw_gtab (pre_of hs) h (wr24 hs)⟩, h.scr⟩

set_option exponentiation.threshold 1024

include hI hT hO

theorem points_ok {s₀ s : State} {g : Reg → BitVec 64} (hs : verifyX86_64.pre s₀)
    (h : Mid p521v s₀ (s₀.gpr .rcx) g s) {Q : Point p521v.C} (hQ : onCurve p521v.C Q = true)
    (hq : Rep p521v.C (tmv p521v.C p521v.n (s₀.gpr .rcx) s (p521v.sl PX))
      (tmv p521v.C p521v.n (s₀.gpr .rcx) s (p521v.sl PY)) (tmv p521v.C p521v.n (s₀.gpr .rcx) s (p521v.sl ONEP)) Q) :
    WP isa pointsI.inline s (JointPointsPost p521v s₀ s g Q) := by
  have hcc := p521v_ok hI
  have hc := hcc.toBaseCfgOk
  have hG : JointGTable p521v publicJoint p521GTab 1 := .ofGTab rfl hT (by decide) (by decide) rfl rfl rfl rfl
  have nlt : p521v.C.n < 2 ^ Joint.sbits publicJoint := by decide +kernel
  have mp := mid_pt (j := publicJoint) hc hL rfl h hq
  have st := jw_start hL hs h hG hc
  have hw := win_base hL hI (base := s₀.gpr .rcx) (T := s₀.syms p521GTab.tsym) (jointCombRow hc hL hG) _ hQ mp
    (Nat.lt_trans h.u_lt nlt) (Nat.lt_trans h.v_lt nlt)
  have ul := Nat.lt_trans h.u_lt n_lt521
  have vl := Nat.lt_trans h.v_lt n_lt521
  rw [pointsI, Fe48.X86_64.P521.Avx2.jwindow_inline]
  obtain ⟨tr, t, he, ft, ut⟩ := Fe48.X86_64.P521.Avx2.jwI_ok jw_lay hL hcc.am3 hO (by decide +kernel) (by decide +kernel)
    hc.onG hQ ul vl mp (invOk hI _) hw st
  exact ⟨tr, t, he, jfin_postS hc rfl jw_frame h ft (Exec.rdwr he).2 ut⟩

theorem points_relCT {s₀ t₀ : State} (ps : verifyX86_64.pre s₀) (pt : verifyX86_64.pre t₀)
    (pub : JointPublic p521v p521GTab s₀ t₀) :
    RelCT isa (fun s t => (∃ g, Mid p521v s₀ (s₀.gpr .rcx) g s) ∧ (∃ h, Mid p521v t₀ (t₀.gpr .rcx) h t))
      pointsI.inline (fun s t => X86_64.Taint.Agree (Taint.ofRegs [.rdi]) s t) := by
  intro s t ls lt s' t' ⟨⟨g, hs⟩, ⟨h, ht⟩⟩ es et
  have hcc := p521v_ok hI
  have hc := hcc.toBaseCfgOk
  have hG : JointGTable p521v publicJoint p521GTab 1 := .ofGTab rfl hT (by decide) (by decide) rfl rfl rfl rfl
  have nlt : p521v.C.n < 2 ^ Joint.sbits publicJoint := by decide +kernel
  have base : s₀.gpr .rcx = t₀.gpr .rcx := pub.regs.rf.1 .rcx (by decide)
  have ht' : Mid p521v t₀ (s₀.gpr .rcx) h t := by rw [base]; exact ht
  have fields := jointMid_field_pair (j := publicJoint) hc rfl (by decide +kernel) pub hs ht'
  have fieldT := Inv.widenS fields.2 (by rw [ht.wr, base]; exact wr24 pt) (fit24 ps) (by decide)
  have one := (consts_tmv hc hs.fixed).2.2
  let Q := peerPt p521v (s₀.mem (s₀.gpr .rdi) = 4) (keyX p521v s₀) (keyY p521v s₀)
  have hQ : onCurve p521v.C Q = true := peerPt_onCurve hc _ _ _
  have rep : Rep p521v.C (tmv p521v.C p521v.n (s₀.gpr .rcx) s (p521v.sl PX))
      (tmv p521v.C p521v.n (s₀.gpr .rcx) s (p521v.sl PY))
      (tmv p521v.C p521v.n (s₀.gpr .rcx) s (p521v.sl ONEP)) Q := by
    rw [one]
    exact peerPt_rep hL _ _ _ hs.px hs.py
  have js := jw_start hL ps hs hG hc
  have u : sv p521v (s₀.gpr .rcx) t U = sv p521v (s₀.gpr .rcx) s U :=
    (mid_publicU ht').trans (pub.u.symm.trans (mid_publicU hs).symm)
  have v : sv p521v (s₀.gpr .rcx) t V = sv p521v (s₀.gpr .rcx) s V :=
    (mid_publicV ht').trans (pub.v.symm.trans (mid_publicV hs).symm)
  have genT : JointGenerator publicJoint p521v.C (s₀.gpr .rcx) (s₀.syms p521GTab.tsym) 24576 (jointCombRow hc hL hG) t := by
    rw [base, pub.sym]
    exact jointMid_generatorS hc hL hG rfl (pre_of pt) ht (wr24 pt)
  have tabT : GTab publicJoint (s₀.gpr .rcx) (s₀.syms p521GTab.tsym) 24576 t := by
    rw [base, pub.sym]
    exact jw_gtab (pre_of pt) ht (wr24 pt)
  have mp := mid_pt (j := publicJoint) hc hL rfl hs rep
  have hw := win_baseCT hL hI (base := s₀.gpr .rcx) (T := s₀.syms p521GTab.tsym) (jointCombRow hc hL hG) _ hQ mp
    (Nat.lt_trans hs.u_lt nlt) (Nat.lt_trans hs.v_lt nlt)
  have jt : JS publicJoint (s₀.gpr .rcx) (s₀.syms p521GTab.tsym) 2512 2584 (sv p521v (s₀.gpr .rcx) s U)
      (sv p521v (s₀.gpr .rcx) s V) (jointCombRow hc hL hG) (tmv Cv publicJoint.K.M.n (s₀.gpr .rcx) s) t :=
    ⟨⟨fieldT, genT, u, v, tabT⟩, ht'.scr⟩
  have key : ls = lt ∧ s'.gpr .rdi = s₀.gpr .rcx ∧ t'.gpr .rdi = s₀.gpr .rcx := by
    rw [pointsI, Fe48.X86_64.P521.Avx2.jwindow_inline] at es et
    exact Fe48.X86_64.P521.Avx2.jwI_relCT jw_lay hL hcc.am3 hO (by decide +kernel) (by decide +kernel) hQ mp
      (invOk hI _) jw_checks jw_prepG jw_prepQ hw
        (Nat.lt_trans hs.u_lt n_lt521) (Nat.lt_trans hs.v_lt n_lt521) _ _ _ _ _ _ ⟨js, jt⟩ es et
  obtain ⟨trace, post⟩ := key
  refine ⟨trace, Taint.agree_ofRegs fun r hr => ?_⟩
  rw [List.mem_singleton] at hr; subst hr
  exact post.1.trans post.2.symm

theorem public_ct :
    ConstantTime isa verifyX86_64.pre (JointPublic p521v p521GTab)
      (Impl.Ecdsa.Verify.X86_64.Cfg.jointVerifyU p521v pointsI true).inline := by
  refine jointVerifyWith_ct_of_pointsP pre_of (p521v_ok hI).toBaseCfgOk joint_before_ct ?_ joint_after_ct
  intro s₀ t₀ ps pt pub
  exact points_relCT hL hT hI hO ps pt pub

theorem verify_ok {s : State} (hs : verifyX86_64.pre s) :
    WP isa (Impl.Ecdsa.Verify.X86_64.Cfg.jointVerifyU p521v pointsI true).inline s fun t =>
      (∀ r ∈ Cfg.saved.map Prod.fst, t.gpr r = s.gpr r) ∧ VPost p521v s t := by
  refine jointVerifyWith_ok (p521v_ok hI).toBaseCfgOk hL rfl (by decide +kernel) (by decide +kernel) (pre_of hs) ?_ true
  intro a g hM Q hQ hRep
  exact points_ok hL hT hI hO hs hM hQ hRep

end

open VG.Impl.Ecdsa.Verify.X86_64 (jointVerifyP521Avx2NoAdx jointVerifyP521Avx2NoAdxS)

/-- `jointVerifyP521Avx2NoAdxS` without its displacements, as a literal of shared blocks. -/
def erased : Prog isa := Code.erase jointVerifyP521Avx2NoAdxS

materialize_shared erased

theorem code_checks :
    jointVerifyP521Avx2NoAdxS.InlineOkN 4 = true ∧
      jointVerifyP521Avx2NoAdxS.allInstrs (fun i => !Taint.clobbers i .rsp && !Taint.clobbers i .rbp && !loadsMxcsr i) = true :=
  Code.checks_of_erase (show erased.InlineOkNB 4 _ = true by lit_decide)

theorem code_ok : jointVerifyP521Avx2NoAdxS.InlineOkN 4 = true :=
  code_checks.1

theorem code_all : (jointVerifyP521Avx2NoAdx.joinCallsTo "vg_divsteps14").inlineAll = (Impl.Ecdsa.Verify.X86_64.Cfg.jointVerifyU p521v pointsI true).inline := by
  kernel_rfl

/-- With its calls inlined, `jointVerifyP521Avx2NoAdxS` runs as the code its proofs run. -/
theorem code_same : SameRuns (Impl.Ecdsa.Verify.X86_64.Cfg.jointVerifyU p521v pointsI true).inline
    jointVerifyP521Avx2NoAdxS.inlineAll :=
  (SameRuns.of_joinCallsTo code_all).trans (Proof.P521.X86_64.Shared.same jointVerifyP521Avx2NoAdx Impl.Ecdsa.Verify.X86_64.hotP521)

theorem code_rsp : jointVerifyP521Avx2NoAdxS.allInstrs (fun i => !Taint.clobbers i .rsp && !Taint.clobbers i .rbp && !loadsMxcsr i) = true :=
  code_checks.2

section
variable (hL : Law Spec.P521.curve)
    (hT : CombOkW Spec.P521.curve 9 1 Impl.P521.p521G9 Impl.P521.p521G9Start)
    (hI : InvSounds) (hO : PrimeOrder Spec.P521.curve)
include hL hT hI hO

theorem verify_ct :
    ConstantTime isa verifyX86_64.pre verifyX86_64.pub (Impl.Ecdsa.Verify.X86_64.Cfg.jointVerifyU p521v pointsI true).inline :=
  fun _ _ _ _ _ _ pre₁ pre₂ pub e₁ e₂ =>
    public_ct hL hT hI hO _ _ _ _ _ _ pre₁ pre₂ (jointPublic_of_spec pub) e₁ e₂

theorem verified : Verified X86_64.target jointVerifyP521Avx2NoAdxS (spec 32) :=
  verified_narrow (fun _ h => Sig.pre_stack0_le h) ⟨satState, sat_spec32⟩ <|
    Verified.of_inlineAll (k₀ := verifyX86_64) code_ok (by decide)
      (fun s hs => by
        exact verify_abi_of_wp hs (WP.same code_same (verify_ok hL hT hI hO hs))
          (Code.allInstrs_inlineAll code_rsp) (Code.noCalls_inlineAll code_ok))
      (ConstantTime.of_same code_same
        (fun s hs => let ⟨t, s', he, _⟩ := verify_ok hL hT hI hO hs; ⟨t, s', he⟩)
        (verify_ct hL hT hI hO))
      (wide_implies (fun _ h => Sig.pre_stack0_le h) ⟨satState, sat_spec32⟩)
      (wide_clear (fun _ h => Sig.pre_stack0_le h) (fun _ h => Sig.clearN_of_pre_consts (d := 3) h) fun _ => rfl)
      (fun _ _ _ _ _ hp => hp) fun _ _ _ _ hp => rsp_of_pub hp

/-- `vg_ecdsa_p521_verify_avx2` without ADX, taking the hash function's output. -/
theorem verifyHash_verified : Verified X86_64.target
    (Impl.Ecdsa.X86_64.VerifyHash.verifyHash Spec.Ecdsa.P521.inst.curve.len true jointVerifyP521Avx2NoAdxS)
    (Spec.Ecdsa.P521.inst.verifyHashContract (X86_64.abi.withConsts p521v.combConsts) 120
      Spec.EcKey.P521.wideScratchWords) :=
  Hash.verifyHash_verified_cons Proof.Ecdsa.Verify.p521_len (by decide) (verified hL hT hI hO)
    (Code.spSafe_of_checks code_checks.2) (by lit_decide) (by taint_decide) ⟨_, sat_hash32⟩

omit hL hT hI hO in
theorem verifyHash_codeSp : (Impl.Ecdsa.X86_64.VerifyHash.verifyHash Spec.Ecdsa.P521.inst.curve.len true jointVerifyP521Avx2NoAdxS).all (fun i => !VG.X86_64.isa.writesSp i) = true :=
  Hash.verifyHash_codeSp_of (Code.spSafe_of_checks code_checks.2)

/-- `vg_ecdsa_p521_verify_avx2` without ADX as emitted (`Impl.Ecdsa.X86_64.VerifyHash.Fn.verifyHashAvx`), its cleanup
included, meets its contract in constant time and returns without secret residue. -/
theorem verifyHashAvx2_scrubbed.body :
    VerifiedScrubbed X86_64.target (Impl.Ecdsa.X86_64.VerifyHash.Fn.verifyHashAvx.body Spec.Ecdsa.P521.inst.curve.len true Impl.Ecdsa.Verify.X86_64.jointVerifyP521Avx2NoAdxS 120) ((Spec.Ecdsa.P521.verifyHashApi Spec.EcKey.P521.wideScratchWords).contract (X86_64.abi.withConsts Impl.P521.X86_64.p521v.combConsts) 120) 32 :=
  X86_64.Scrub.verifiedScrubbedAll (api := Spec.Ecdsa.P521.verifyHashApi Spec.EcKey.P521.wideScratchWords)
    { code := Impl.Ecdsa.X86_64.VerifyHash.verifyHash Spec.Ecdsa.P521.inst.curve.len true jointVerifyP521Avx2NoAdxS
      stack := 120
      verified := verifyHash_verified hL hT hI hO
      spSafe := verifyHash_codeSp } .avx (VG.Proof.EcKey.X86_64.Scrub.verifyHashOut_consts 120 Spec.Ecdsa.P521.inst Impl.P521.X86_64.p521v.combConsts Spec.EcKey.P521.wideScratchWords)

/-- `verifyHashAvx2_scrubbed.body` in a frame record of Go's shape. -/
theorem verifyHashAvx2_scrubbed :
    VerifiedScrubbed X86_64.target (Impl.Ecdsa.X86_64.VerifyHash.Fn.verifyHashAvx Spec.Ecdsa.P521.inst.curve.len true Impl.Ecdsa.Verify.X86_64.jointVerifyP521Avx2NoAdxS 120)
      ((Spec.Ecdsa.P521.verifyHashApi Spec.EcKey.P521.wideScratchWords).contract (X86_64.abi.withConsts Impl.P521.X86_64.p521v.combConsts) (120 + 16)) 32 :=
  VG.X86_64.goFramed_scrubKs (c := Impl.Ecdsa.X86_64.VerifyHash.verifyHash Spec.Ecdsa.P521.inst.curve.len true jointVerifyP521Avx2NoAdxS) (n := 120) (verifyHashAvx2_scrubbed.body ‹_› ‹_› ‹_› ‹_›)
    ((VG.Proof.EcKey.X86_64.Scrub.verifyHashOut_consts 120 Spec.Ecdsa.P521.inst Impl.P521.X86_64.p521v.combConsts Spec.EcKey.P521.wideScratchWords)) (verifyHash_codeSp) (by lit_decide) (Nat.le_refl _) (by lit_decide)
    (hsat := by exact VG.X86_64.sat_constsOf [] (by decide) (by decide) (by decide +kernel) (by decide +kernel) (VG.X86_64.tablesOk_one p521GW_length (by decide)) (by first | trivial | (rw [Curry.apply_const]; trivial)))

omit hL hT hI hO in
theorem verifyHashAvx2_spSafe : (Impl.Ecdsa.X86_64.VerifyHash.Fn.verifyHashAvx Spec.Ecdsa.P521.inst.curve.len true Impl.Ecdsa.Verify.X86_64.jointVerifyP521Avx2NoAdxS 120).all (fun i => !VG.X86_64.isa.writesSp i) = true := by
  unfold Impl.Ecdsa.X86_64.VerifyHash.Fn.verifyHashAvx
  refine VG.X86_64.goFramed_spSafe ?_
  unfold Impl.Ecdsa.X86_64.VerifyHash.Fn.verifyHashAvx.body
  exact X86_64.Scrub.scrubKs_spSafe verifyHash_codeSp

end

end NoAdx

end VG.Proof.Ecdsa.Verify.X86_64.P521
