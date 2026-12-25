module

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

The joint verifiers with `jwindow` for its points meet the contract of `vg_ecdsa_p384_verify`, as the other
joint verifiers do (`JointVerified.lean`).
-/

@[expose] public section

namespace VG.Proof.Ecdsa.Verify.X86_64.P384

open VG VG.X86_64 VG.Impl.Mont VG.Impl.Weierstrass VG.Impl.Weierstrass.X86_64 VG.Impl.Ecdsa.X86_64
open VG.Proof.Mont VG.Proof.Mont.X86_64 VG.Proof.Weierstrass VG.Proof.Weierstrass.X86_64
open VG.Proof.Ecdsa.X86_64 VG.Proof.Ecdsa.X86_64.P384 VG.Proof.Ecdh.X86_64 Spec.Weierstrass
open VG.Impl.Ecdh.X86_64 (PX PY BP)
open VG.Impl.Fe48.X86_64.P384 (rInv jwindow)
open VG.Impl.Ecdsa.Verify.X86_64 (U V p384vxi)
open VG.Impl.P384.X86_64 VG.Proof.P384.X86_64
open VG.Proof.Fe48.X86_64 (JSt GTab)
open VG.Proof.Fe48.X86_64.P384 (JWLay JChecks Cv jwWr ofNat_rinv)
open VG.Proof.Ecdh.X86_64.P384 (eV)

variable {A : Impl.Fe48.X86_64.Vec}

/-- The points' code, with its calls inlined but those of the products: where the vectors
leave `Z` zero, the baseline verification's loop over the digits (`windowP384`). -/
abbrev points384VecI (A : Impl.Fe48.X86_64.Vec) : Prog isa :=
  jwindow (jwQO Impl.Ecdh.X86_64.p384xi) publicJointAdxF (Impl.Ecdh.X86_64.Cfg.invJACall Impl.Ecdh.X86_64.p384xi)
    (2 * (2 ^ (64 * publicJointAdxF.K.M.n) * 2 ^ (64 * publicJointAdxF.K.M.n)) % Cv.p) rInv
    (p384vx.sl U) (p384vx.sl V) (Joint.window publicJointF (jointDouble publicJointF.K)) A

/-- `c` with or without BMI2 and ADX in its products (`Mod.adx`), which change none of its layout. -/
abbrev withAdx (c : Joint.Cfg) (b : Bool) : Joint.Cfg := { c with K := { c.K with M := { c.K.M with adx := b } } }

theorem publicJointAdxF_false : withAdx publicJointAdxF false = publicJointF := by kernel_rfl

section
variable {c c' : Joint.Cfg} {b : Bool} {base T : Addr} {size u v : Nat} {G Q : Point Cv} {win : Prog isa}

theorem inv_withAdx (b : Bool) {E : Nat → Fe Cv} {s : State}
    (h : Weierstrass.X86_64.Inv c.K.M base size Cv.p (· ∈ nafSlots c.K) (winRo c.K) E s) :
    Weierstrass.X86_64.Inv (withAdx c b).K.M base size Cv.p (· ∈ nafSlots (withAdx c b).K) (winRo (withAdx c b).K) E s :=
  ⟨h.scr, h.mod.adx b, h.sl, h.lt, h.val⟩

theorem input_withAdx (b : Bool) {row : JointGeneratorRow c.K.M.n Cv G (jointGTop c)} {s : State}
    (h : JointWindowInput c Cv base T size u v Q row s) : JointWindowInput (withAdx c b) Cv base T size u v Q row s :=
  ⟨h.point, h.affine, h.zero, h.peer, h.generator, h.external⟩

/-- `WinOk` of the loop with the products of `withAdx c b`, for `c`. -/
theorem winOk_withAdx (hc : withAdx c b = c')
    (H : ∀ row : JointGeneratorRow c'.K.M.n Cv G (jointGTop c'), u < 2 ^ Joint.sbits c' → v < 2 ^ Joint.sbits c' →
      Fe48.X86_64.P384.WinOk c' base T size u v Q row win)
    {row : JointGeneratorRow c.K.M.n Cv G (jointGTop c)} (hu : u < 2 ^ Joint.sbits c) (hv : v < 2 ^ Joint.sbits c) :
    Fe48.X86_64.P384.WinOk c base T size u v Q row win := by
  subst hc
  intro s hi hw
  exact WP.mono (H row hu hv s (inv_withAdx b hi) (input_withAdx b hw)) fun _ ⟨f, un⟩ => ⟨⟨f.scr, f.x, f.z, f.point⟩, un⟩

/-- `WinCT` of the loop with the products of `withAdx c b`, for `c`. -/
theorem winCT_withAdx (hc : withAdx c b = c')
    (H : ∀ row : JointGeneratorRow c'.K.M.n Cv G (jointGTop c'), u < 2 ^ Joint.sbits c' → v < 2 ^ Joint.sbits c' →
      Fe48.X86_64.P384.WinCT c' base T size u v Q row win)
    {row : JointGeneratorRow c.K.M.n Cv G (jointGTop c)} (hu : u < 2 ^ Joint.sbits c) (hv : v < 2 ^ Joint.sbits c) :
    Fe48.X86_64.P384.WinCT c base T size u v Q row win := by
  subst hc
  intro E
  exact (H row hu hv E).mono (fun _ _ h => ⟨⟨inv_withAdx b h.1.1, inv_withAdx b h.1.2⟩, input_withAdx b h.2.1, input_withAdx b h.2.2⟩)
    fun _ _ h => h

end

/-- The working space. -/
theorem jw_lay (hI : InvSounds) (hII : InvSoundsI) : JWLay (jwQO Impl.Ecdh.X86_64.p384xi) publicJointAdxF size (p384vx.sl U) (p384vx.sl V) (Ecdh.X86_64.P384.eVI A) A where
  vl := Ecdh.X86_64.P384.vLayI hI hII
  jl :=
    { n := rfl, g9 := rfl, sz := by decide, tbl := by decide, wz := by cases A <;> decide, xt := by cases A <;> decide
      xr := by cases A <;> decide, ap := by cases A <;> exact { live := by decide +kernel, mo := by decide +kernel, bits := by decide +kernel, sz := by decide +kernel } }
  zero := rfl
  pt := rfl
  res := rfl
  tmp := rfl
  mod := modOkW_of rfl rfl rfl rfl fun _ h => h
  live := by cases A <;> decide +kernel
  mo := by cases A <;> decide +kernel
  sz := by cases A <;> decide +kernel
  prep := by decide +kernel
  ri := { live := by decide +kernel, mo := by decide +kernel, bits := by decide +kernel, sz := by decide +kernel }
  tri := by decide
  out := by cases A <;> exact { live := by decide +kernel, mo := by decide +kernel, bits := by decide +kernel, sz := by decide +kernel }

/-- `p384vxi` is `p384vx` but for `invIfma`, whose facts are `p384xi`'s. -/
theorem p384vxi_ok (hI : InvSounds) (hII : InvSoundsI) : CfgOk p384vxi :=
  cfgOk_invIfma (p384vx_ok hI) ⟨rfl, by decide +kernel, by decide +kernel,
    @hII _ _ (by
      show IsPrime Spec.P384.curve.p
      rw [show Spec.P384.curve.p =
        39402006196394479212279040100143613805079739270465446667948293404245721771496870329047266088258938001861606973112319
        by decide +kernel]
      exact Proof.P384.prime_39402006196394479212279040100143613805079739270465446667948293404245721771496870329047266088258938001861606973112319),
    @hII _ p384vx.C.n_ne_zero Proof.P384.n_prime⟩

theorem p384vxi_winCfg : publicJointAdxF.K = p384vxi.winCfg PX PY BP :=
  (show publicJointAdxF.K = p384vx.winCfg PX PY BP from rfl).trans (winCfg_invIfma p384vx true PX PY BP).symm

/-- `jointPrefix p384vxi` without its displacements, as a literal of shared blocks (`materialize_shared`): what its
constant-time check analyses (`Proof/Framework/X86_64/TaintErase.lean`). -/
def jointPrefixIfmaErased : Prog isa := Code.erase (jointPrefix Impl.Ecdsa.Verify.X86_64.p384vxi true)

materialize_shared jointPrefixIfmaErased

/-- The verifier's steps before its points, with `s⁻¹ mod n` by `vg_inv6_ifma`, are constant time. -/
theorem joint_ifma_before_ct : ConstantTime isa (fun _ => True)
    (X86_64.Taint.Agree (Taint.ofRegs [.rdi,.rsi,.rdx,.rcx])) (jointPrefix Impl.Ecdsa.Verify.X86_64.p384vxi true) :=
  VG.Taint.constantTime_mapBlocks (c' := jointPrefixIfmaErased) taint_eraseInv (Taint.ofRegs [.rdi,.rsi,.rdx,.rcx])
    rfl (fun _ _ _ _ h => h) rfl (by taint_decide)

theorem p384vxi_combWords : p384vxi.combWords p384GTab = p384GW := by
  unfold p384GW Cfg.combWords Cfg.R
  rw [show p384vxi.C = p384v.C from rfl, show p384vxi.n = p384v.n from rfl, show p384vxi.colsH = p384v.colsH from rfl]

theorem p384vxi_combConsts : p384vxi.combConsts = [("VG_P384_GTAB", p384GW)] := by
  unfold Cfg.combConsts
  rw [show p384vxi.comb = none from rfl, show p384vxi.gtab = some p384GTab from rfl]
  exact congrArg (fun w => [("VG_P384_GTAB", w)]) p384vxi_combWords

theorem pre_of_xi {s : State} (h : verifyX86_64.pre s) : VPre p384vxi s := by
  obtain ⟨h1, h2, h3, h4, h5, -, h7, held, fit, hdw⟩ := h
  refine ⟨by rw [h1, p384vxi_combConsts, show p384vxi.C.len = 48 from rfl]; simp only [Abi.constRegions_cons,
    Abi.constRegions_nil, List.cons_append, List.nil_append], (by rw [h2]; simp), h3, h4, h5, h7, ?_⟩
  rw [TblsHeld, p384vxi_combConsts, Abi.constRegions_cons, Abi.constRegions_nil, Sig.forall_mem_const_single]
  refine ⟨fun c hc => ?_, fit, fun r hr => hdw r ?_⟩
  · simp only [List.mem_singleton] at hc; subst hc; exact held
  · rw [h2] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
    simp [hr]

theorem jw_frame : FrameLayout p384vxi (jwWr (jwQO Impl.Ecdh.X86_64.p384xi) publicJointAdxF (Ecdh.X86_64.P384.eVI A) A) := by
  cases A <;> constructor
  all_goals first | (unfold VG.Proof.Ecdsa.X86_64.FixedOk; decide +kernel) | decide +kernel

/-- The taint checks of the loop in vectors and what is around it. -/
theorem jw_checks : JChecks A (jwQO Impl.Ecdh.X86_64.p384xi) publicJointAdxF (Impl.Ecdh.X86_64.Cfg.invJACall Impl.Ecdh.X86_64.p384xi)
    (2 * (2 ^ (64 * publicJointAdxF.K.M.n) * 2 ^ (64 * publicJointAdxF.K.M.n)) % Cv.p) rInv where
  tab := by cases A <;> exact VG.Taint.constantTime (A := taint) (Taint.ofRegs [.rdi]) (fun _ _ _ _ h => h) (by taint_decide)
  init := by cases A <;> exact VG.Taint.constantTime (A := taint) (Taint.ofRegs [.rdi]) (fun _ _ _ _ h => h) (by taint_decide)
  head := by cases A <;> exact VG.Taint.constantTime (A := taint) (Taint.ofRegs [.rdi, .r10, .rbx]) (fun _ _ _ _ h => h) (by taint_decide)
  qRead := by cases A <;> exact VG.Taint.constantTime (A := taint) (Taint.ofRegs [.rdi, .rbx]) (fun _ _ _ _ h => h) (by taint_decide)
  qBody := by cases A <;> exact VG.Taint.constantTime (A := taint) (Taint.ofRegs [.rdi, .r10, .r8, .r15]) (fun _ _ _ _ h => h) (by taint_decide)
  gRead := by cases A <;> exact VG.Taint.constantTime (A := taint) (Taint.ofRegs [.rdi, .rbx]) (fun _ _ _ _ h => h) (by taint_decide)
  gBody := by cases A <;> exact VG.Taint.constantTime (A := taintSym ["VG_P384_GTAB"]) (Taint.ofRegs [.rdi, .r10, .r8, .r15]) (fun _ _ _ _ h => h) (by taint_decide)
  test := by cases A <;> exact VG.Taint.constantTime (A := taint) (Taint.ofRegs [.rbx]) (fun _ _ _ _ h => h) (by taint_decide)
  out := by cases A <;> exact VG.Taint.constantTime (A := taint) (Taint.ofRegs [.rdi, .r10]) (fun _ _ _ _ h => h) (by taint_decide)
  zero := by cases A <;> exact VG.Taint.constantTime (A := taint) (Taint.ofRegs [.rdi]) (fun _ _ _ _ h => h) (by taint_decide)

section
variable (hL : Law Spec.P384.curve)
    (hT : CombOkW Spec.P384.curve 9 1 Impl.P384.p384G9 Impl.P384.p384G9Start)
    (hI : InvSounds) (hO : PrimeOrder Spec.P384.curve)

/-- The generator's table, from what the calling convention gives of it. -/
theorem jw_gtab {s₀ s : State} {g : Reg → BitVec 64} (hp : VPre p384vxi s₀) (h : Mid p384vxi s₀ (s₀.gpr .rcx) g s) :
    GTab publicJointAdxF (s₀.gpr .rcx) (s₀.syms p384GTab.tsym) size s := by
  refine gtab_of (gtab_mem_consts rfl) ?_ hp h
  rw [show (p384vxi.combWords p384GTab).length = 1536 by rw [p384vxi_combWords]; exact p384GW_length]
  decide

include hL

/-- What the points' code starts from. -/
theorem jw_start {s₀ s : State} {g : Reg → BitVec 64} (hp : VPre p384vxi s₀) (h : Mid p384vxi s₀ (s₀.gpr .rcx) g s)
    (hG : JointGTable p384vxi publicJointAdxF p384GTab 1) (hc : BaseCfgOk p384vxi) :
    JSt publicJointAdxF (s₀.gpr .rcx) (s₀.syms p384GTab.tsym) size (p384vxi.sl U) (p384vxi.sl V) (sv p384vxi (s₀.gpr .rcx) s U)
      (sv p384vxi (s₀.gpr .rcx) s V) (jointCombRow hc hL hG) (tmv Cv publicJointAdxF.K.M.n (s₀.gpr .rcx) s) s :=
  ⟨jointMid_field hc p384vxi_winCfg (by decide +kernel) h, jointMid_generator hc hL hG p384vxi_winCfg hp h, rfl, rfl, jw_gtab hp h⟩

include hI hO in
/-- The baseline's loop over the digits, from where the code in vectors leaves it. -/
theorem winOk_base {base T : Addr} {u v : Nat} {Q : Point Cv}
    {row : JointGeneratorRow publicJointF.K.M.n Cv (G Cv) (jointGTop publicJointF)} (hQ : onCurve Cv Q = true)
    (hu : u < 2 ^ Joint.sbits publicJointF) (hv : v < 2 ^ Joint.sbits publicJointF) :
    Fe48.X86_64.P384.WinOk publicJointF base T size u v Q row (Joint.window publicJointF (jointDouble publicJointF.K)) := by
  have hcc := p384v_ok hI
  have hc := hcc.toBaseCfgOk
  have hm : UnitMod p384v.C.p (2 ^ (64 * publicJointF.K.M.n)) := unitMod_pow_two hc.p_odd _
  have hone : publicJointF.K.one < p384v.C.p := Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne p384v.C.p))
  have honeval : toM p384v.C.p (2 ^ (64 * publicJointF.K.M.n)) publicJointF.K.one = 1 := toM_mont_one hc rfl
  exact Fe48.X86_64.P384.winOk_window joint_add_layout joint_init_layout hm hL (hcc.jdbl hL)
    (joint_doubler hcc hL) hone honeval hc.onG hQ
    (fun _ => ⟨hO, by decide, hcc.am3⟩) hu hv

include hI hO in
/-- Its timing. -/
theorem winCT_base {base T : Addr} {u v : Nat} {Q : Point Cv}
    {row : JointGeneratorRow publicJointF.K.M.n Cv (G Cv) (jointGTop publicJointF)} (hQ : onCurve Cv Q = true)
    (hu : u < 2 ^ Joint.sbits publicJointF) (hv : v < 2 ^ Joint.sbits publicJointF) :
    Fe48.X86_64.P384.WinCT publicJointF base T size u v Q row (Joint.window publicJointF (jointDouble publicJointF.K)) := by
  have hcc := p384v_ok hI
  have hc := hcc.toBaseCfgOk
  have hm : UnitMod p384v.C.p (2 ^ (64 * publicJointF.K.M.n)) := unitMod_pow_two hc.p_odd _
  have hone : publicJointF.K.one < p384v.C.p := Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne p384v.C.p))
  have honeval : toM p384v.C.p (2 ^ (64 * publicJointF.K.M.n)) publicJointF.K.one = 1 := toM_mont_one hc rfl
  have checks := joint_mul_checks
  exact Fe48.X86_64.P384.winCT_window joint_add_layout joint_init_layout hm hL (hcc.jdbl hL)
    (joint_doubler hcc hL) hone honeval hc.onG hQ
    (fun _ => ⟨hO, by decide, hcc.am3⟩) checks.cached checks.fixed checks.table checks.cache checks.seed checks.counter hu hv

include hT hI hO

variable (hII : InvSoundsI)
include hII

/-- `R = [u]G + [v]Q` from the verifier's scalars. -/
theorem points384_ok {s₀ s : State} {g : Reg → BitVec 64} (hp : VPre p384vxi s₀)
    (h : Mid p384vxi s₀ (s₀.gpr .rcx) g s) {Q : Point p384vxi.C} (hQ : onCurve p384vxi.C Q = true)
    (hq : Rep p384vxi.C (tmv p384vxi.C p384vxi.n (s₀.gpr .rcx) s (p384vxi.sl PX))
      (tmv p384vxi.C p384vxi.n (s₀.gpr .rcx) s (p384vxi.sl PY)) (tmv p384vxi.C p384vxi.n (s₀.gpr .rcx) s (p384vxi.sl ONEP)) Q) :
    WP isa (points384VecI A).inlineAll s (JointPointsPost p384vxi s₀ s g Q) := by
  have hcc := p384vxi_ok hI hII
  have hc := hcc.toBaseCfgOk
  have hG : JointGTable p384vxi publicJointAdxF p384GTab 1 := .ofGTab rfl hT (by decide) (by decide) rfl rfl rfl rfl
  have hm : UnitMod p384vxi.C.p (2 ^ (64 * publicJointAdxF.K.M.n)) := unitMod_pow_two hc.p_odd _
  have r1 := Fe48.X86_64.P384.toM_ri hm (ri := rInv) (by decide +kernel)
  have r2 := ofNat_rinv (m := Spec.P384.p) (unitMod_pow_two (by decide +kernel) (64 * publicJointAdxF.K.M.n)) (ri := rInv) (by decide +kernel)
  have nlt : p384vxi.C.n < 2 ^ Joint.sbits publicJointAdxF := n_ltJ hc p384vxi_winCfg rfl
  have mp := mid_pt (j := publicJointAdxF) hc hL p384vxi_winCfg h hq
  have st := jw_start hL hp h hG hc
  have iv := Ecdh.X86_64.P384.invSpecJO (Ecdh.X86_64.P384.p384xi_ok hI hII) rfl nofun (base := s₀.gpr .rcx) (by decide +kernel)
  have ul := Nat.lt_trans h.u_lt nlt
  have vl := Nat.lt_trans h.v_lt nlt
  have hW := winOk_withAdx publicJointAdxF_false (base := s₀.gpr .rcx) (T := s₀.syms p384GTab.tsym) (size := size) (Q := Q)
    (win := Joint.window publicJointF (jointDouble publicJointF.K))
    (fun row hu hv => winOk_base hL hI hO hQ hu hv) (row := jointCombRow hc hL hG) ul vl
  refine WP.mono (Fe48.X86_64.P384.jwindow_ok (jw_lay hI hII) Ecdh.X86_64.P384.vWI joint_adx_init_layout joint_adx_prep_layout hm hL
    hcc.am3 hO (by decide +kernel) (by decide +kernel) (by decide +kernel) r1 r2
    (by decide +kernel) (by decide +kernel) hW hc.onG hQ ul vl mp iv (by kernel_rfl) (by kernel_rfl) st) fun t ⟨ft, ut⟩ => ?_
  exact jfin_post hc p384vxi_winCfg jw_frame h ft ut

/-- `jwindow` leaks only the public verification inputs. -/
theorem points384_relCT {s₀ t₀ : State} (ps : VPre p384vxi s₀) (pt : VPre p384vxi t₀)
    (pub : JointPublic p384vxi p384GTab s₀ t₀) :
    RelCT isa (fun s t => (∃ g, Mid p384vxi s₀ (s₀.gpr .rcx) g s) ∧ (∃ h, Mid p384vxi t₀ (t₀.gpr .rcx) h t))
      (points384VecI A).inlineAll (fun s t => X86_64.Taint.Agree (Taint.ofRegs [.rdi]) s t) := by
  intro s t ls lt s' t' ⟨⟨g, hs⟩, ⟨h, ht⟩⟩ es et
  have hcc := p384vxi_ok hI hII
  have hc := hcc.toBaseCfgOk
  have hG : JointGTable p384vxi publicJointAdxF p384GTab 1 := .ofGTab rfl hT (by decide) (by decide) rfl rfl rfl rfl
  have hm : UnitMod p384vxi.C.p (2 ^ (64 * publicJointAdxF.K.M.n)) := unitMod_pow_two hc.p_odd _
  have r1 := Fe48.X86_64.P384.toM_ri hm (ri := rInv) (by decide +kernel)
  have r2 := ofNat_rinv (m := Spec.P384.p) (unitMod_pow_two (by decide +kernel) (64 * publicJointAdxF.K.M.n)) (ri := rInv) (by decide +kernel)
  have nlt : p384vxi.C.n < 2 ^ Joint.sbits publicJointAdxF := n_ltJ hc p384vxi_winCfg rfl
  have base : s₀.gpr .rcx = t₀.gpr .rcx := pub.regs.rf.1 .rcx (by decide)
  have ht' : Mid p384vxi t₀ (s₀.gpr .rcx) h t := by rw [base]; exact ht
  have fields := jointMid_field_pair (j := publicJointAdxF) hc p384vxi_winCfg (by decide +kernel) pub hs ht'
  have one := (consts_tmv hc hs.fixed).2.2
  let Q := peerPt p384vxi (s₀.mem (s₀.gpr .rdi) = 4) (keyX p384vxi s₀) (keyY p384vxi s₀)
  have hQ : onCurve p384vxi.C Q = true := peerPt_onCurve hc _ _ _
  have rep : Rep p384vxi.C (tmv p384vxi.C p384vxi.n (s₀.gpr .rcx) s (p384vxi.sl PX))
      (tmv p384vxi.C p384vxi.n (s₀.gpr .rcx) s (p384vxi.sl PY))
      (tmv p384vxi.C p384vxi.n (s₀.gpr .rcx) s (p384vxi.sl ONEP)) Q := by
    rw [one]
    exact peerPt_rep hL _ _ _ hs.px hs.py
  have js := jw_start hL ps hs hG hc
  have u : sv p384vxi (s₀.gpr .rcx) t U = sv p384vxi (s₀.gpr .rcx) s U :=
    (mid_publicU ht').trans (pub.u.symm.trans (mid_publicU hs).symm)
  have v : sv p384vxi (s₀.gpr .rcx) t V = sv p384vxi (s₀.gpr .rcx) s V :=
    (mid_publicV ht').trans (pub.v.symm.trans (mid_publicV hs).symm)
  have genT : JointGenerator publicJointAdxF p384vxi.C (s₀.gpr .rcx) (s₀.syms p384GTab.tsym) size (jointCombRow hc hL hG) t := by
    rw [base, pub.sym]
    exact jointMid_generator hc hL hG p384vxi_winCfg pt ht
  have tabT : GTab publicJointAdxF (s₀.gpr .rcx) (s₀.syms p384GTab.tsym) size t := by
    rw [base, pub.sym]
    exact jw_gtab pt ht
  have mp := mid_pt (j := publicJointAdxF) hc hL p384vxi_winCfg hs rep
  have iv := Ecdh.X86_64.P384.invSpecJO (Ecdh.X86_64.P384.p384xi_ok hI hII) rfl nofun (base := s₀.gpr .rcx) (by decide +kernel)
  have ul := Nat.lt_trans hs.u_lt nlt
  have vl := Nat.lt_trans hs.v_lt nlt
  have hW := winCT_withAdx publicJointAdxF_false (base := s₀.gpr .rcx) (T := s₀.syms p384GTab.tsym) (size := size) (Q := Q)
    (win := Joint.window publicJointF (jointDouble publicJointF.K))
    (fun row hu hv => winCT_base hL hI hO hQ hu hv) (row := jointCombRow hc hL hG) ul vl
  obtain ⟨trace, post⟩ := Fe48.X86_64.P384.jwindow_relCT (jw_lay hI hII) Ecdh.X86_64.P384.vWI joint_adx_init_layout joint_adx_prep_layout hm hL
    hcc.am3 hO (by decide +kernel) (by decide +kernel) r1 r2
    (by decide +kernel) (by decide +kernel) hQ jw_checks (fastGenerator16_adx_checks : JointPrepGChecks publicJointAdxF (p384vxi.sl U))
    (fastPeer_adx_checks : JointPrepQChecks publicJointAdxF (p384vxi.sl V)) hW mp iv (by kernel_rfl) (by kernel_rfl) _ _ _ _ _ _
    ⟨js, ⟨fields.2, genT, u, v, tabT⟩⟩ es et
  refine ⟨trace, Taint.agree_ofRegs fun r hr => ?_⟩
  rw [List.mem_singleton] at hr; subst hr
  exact post.1.trans post.2.symm

/-- The joint verifier with `jwindow` is constant time between runs from the same public inputs. -/
theorem jointVerify_p384_vec_public_ct :
    ConstantTime isa (VPre p384vxi) (JointPublic p384vxi p384GTab) (Impl.Ecdsa.Verify.X86_64.Cfg.jointVerifyU p384vxi (points384VecI A).inlineAll true).inline := by
  refine jointVerifyWith_ct_of_points (p384vxi_ok hI hII).toBaseCfgOk joint_ifma_before_ct ?_ (by exact joint_adx_after_ct)
  intro s₀ t₀ ps pt pub
  rw [Fe48.X86_64.P384.inline_inlineAll]
  exact points384_relCT hL hT hI hO hII ps pt pub

/-- The joint verifier with `jwindow` meets the verifier's functional specification. -/
theorem jointVerify_p384_vec_ok {s : State} (hp : VPre p384vxi s) :
    WP isa (Impl.Ecdsa.Verify.X86_64.Cfg.jointVerifyU p384vxi (points384VecI A).inlineAll true).inline s fun t =>
      (∀ r ∈ Cfg.saved.map Prod.fst, t.gpr r = s.gpr r) ∧ VPost p384vxi s t := by
  refine jointVerifyWith_ok (p384vxi_ok hI hII).toBaseCfgOk hL rfl (by decide +kernel) (by decide +kernel) hp ?_ true
  intro a g hM Q hQ hRep
  rw [Fe48.X86_64.P384.inline_inlineAll]
  exact points384_ok hL hT hI hO hII hp hM hQ hRep

end

/-! ## `Verified` -/

open VG.Impl.Ecdsa.Verify.X86_64 (jointVerifyP384Ifma)

/-- `jointVerifyP384Ifma` without its displacements, as a literal of shared blocks. -/
def jointVerifyP384IfmaErased : Prog isa := Code.erase jointVerifyP384Ifma

materialize_shared jointVerifyP384IfmaErased

/-- The code the proofs run, with every call inlined. -/
abbrev jointVerifyP384VecF (A : Impl.Fe48.X86_64.Vec) : Prog isa :=
  Impl.Ecdsa.Verify.X86_64.Cfg.jointVerifyU p384vxi (points384VecI A).inlineAll true

/-- What the proof of `Verified` needs of a verifier's code. -/
structure VecCode (A : Impl.Fe48.X86_64.Vec) (core : Prog isa) : Prop where
  ok : core.InlineOkN 4 = true
  all : (core.joinCallsTo "vg_divsteps14").inlineAll = (jointVerifyP384VecF A).inline
  rsp : core.allInstrs (fun i => !Taint.clobbers i .rsp && !Taint.clobbers i .rbp && !loadsMxcsr i) = true

theorem vecCode_ifma : VecCode .ifma jointVerifyP384Ifma where
  ok := Code.inlineOkN_of_erase (show jointVerifyP384IfmaErased.InlineOkN 4 = true by lit_decide)
  all := by kernel_rfl
  rsp := Code.rspMxcsr_of_erase (show jointVerifyP384IfmaErased.allInstrs _ = true by lit_decide)

section
variable (hL : Law Spec.P384.curve)
    (hT : CombOkW Spec.P384.curve 9 1 Impl.P384.p384G9 Impl.P384.p384G9Start)
    (hI : InvSounds) (hO : PrimeOrder Spec.P384.curve) (hII : InvSoundsI)
include hL hT hI hO hII

theorem jointVerify_vec_ct :
    ConstantTime isa
      (Proof.Ecdsa.verifyContract Spec.Ecdsa.P384.inst (X86_64.abi.withConsts p384v.combConsts)).pre
      (Proof.Ecdsa.verifyContract Spec.Ecdsa.P384.inst (X86_64.abi.withConsts p384v.combConsts)).pub
      (jointVerifyP384VecF A).inline := by
  intro s₁ s₂ t₁ t₂ s₁' s₂' pre₁ pre₂ pub e₁ e₂
  exact jointVerify_p384_vec_public_ct hL hT hI hO hII _ _ _ _ _ _
    (pre_of_xi (implies.pre _ pre₁)) (pre_of_xi (implies.pre _ pre₂))
    (show JointPublic p384vxi p384GTab s₁ s₂ from { jointPublic_of_spec pub with }) e₁ e₂

theorem jointVerify_verified_vec {core : Prog isa} (h : VecCode A core) : Verified X86_64.target core
    (Proof.Ecdsa.verifyContract Spec.Ecdsa.P384.inst (X86_64.abi.withConsts p384v.combConsts) 32) :=
  Verified.of_inlineAll (k₀ := verifyK₀) h.ok (by decide)
    (fun s hs => by
      exact verify_abi_of_wp (implies.pre _ hs)
        (WP.same (SameRuns.of_joinCallsTo h.all) (jointVerify_p384_vec_ok hL hT hI hO hII (pre_of_xi (implies.pre _ hs))))
        (Code.allInstrs_inlineAll h.rsp) (Code.noCalls_inlineAll h.ok))
    (ConstantTime.of_same (SameRuns.of_joinCallsTo h.all)
      (fun s hs => let ⟨t, s', he, _⟩ := jointVerify_p384_vec_ok hL hT hI hO hII (pre_of_xi (implies.pre _ hs)); ⟨t, s', he⟩)
      (jointVerify_vec_ct hL hT hI hO hII)) implies32
    (fun _ h => Sig.clearN_of_pre_consts (d := 3) h) (fun _ _ _ _ _ hp => hp)
    fun s₁ s₂ h₁ h₂ hp => (implies.pub s₁ s₂ (Sig.pre_stack0_le h₁) (Sig.pre_stack0_le h₂) hp).1

/-- `vg_ecdsa_p384_verify_ifma`, taking the hash function's output: `jointVerify_verified_vec`,
run on the `len` bytes of the hash (`verifyHash_verified_cons`). -/
theorem verifyHash_verified_ifma : Verified X86_64.target
    (Impl.Ecdsa.X86_64.VerifyHash.verifyHash Spec.Ecdsa.P384.inst.curve.len false jointVerifyP384Ifma)
    (Spec.Ecdsa.P384.inst.verifyHashContract (X86_64.abi.withConsts p384v.combConsts) 120) :=
  Hash.verifyHash_verified_cons Proof.Ecdsa.Verify.p384_len (by decide) (jointVerify_verified_vec hL hT hI hO hII vecCode_ifma)
    (Code.all_of_spTest (by lit_decide)) (by lit_decide) (by taint_decide)
    (Hash.hashSat_cons (by decide) sat_spec32 (by decide) fun r hr => by
      simp only [satState, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl <;> exact Region.disjoint_of_sep (by decide))

omit hL hT hI hO hII in
theorem verifyHashIfma_codeSp : (Impl.Ecdsa.X86_64.VerifyHash.verifyHash Spec.Ecdsa.P384.inst.curve.len false jointVerifyP384Ifma).all (fun i => !VG.X86_64.isa.writesSp i) = true := by
  sp_safe

/-- `vg_ecdsa_p384_verify_ifma` as emitted (`Impl.Ecdsa.X86_64.VerifyHash.Fn.verifyHashEvex`), its cleanup included,
meets its contract in constant time and returns without secret residue. -/
theorem verifyHashIfma_scrubbed.body :
    VerifiedScrubbed X86_64.target (Impl.Ecdsa.X86_64.VerifyHash.Fn.verifyHashEvex.body Spec.Ecdsa.P384.inst.curve.len false Impl.Ecdsa.Verify.X86_64.jointVerifyP384Ifma 120) (Spec.Ecdsa.P384.verifyHashApi.contract (X86_64.abi.withConsts Impl.P384.X86_64.p384v.combConsts) 120) 32 :=
  X86_64.Scrub.verifiedScrubbedAll (api := Spec.Ecdsa.P384.verifyHashApi)
    { code := Impl.Ecdsa.X86_64.VerifyHash.verifyHash Spec.Ecdsa.P384.inst.curve.len false jointVerifyP384Ifma
      stack := 120
      verified := verifyHash_verified_ifma hL hT hI hO hII
      spSafe := verifyHashIfma_codeSp } .evex (VG.Proof.EcKey.X86_64.Scrub.verifyHashOut_consts 120 Spec.Ecdsa.P384.inst Impl.P384.X86_64.p384v.combConsts)

/-- `verifyHashIfma_scrubbed.body` in a frame record of Go's shape. -/
theorem verifyHashIfma_scrubbed :
    VerifiedScrubbed X86_64.target (Impl.Ecdsa.X86_64.VerifyHash.Fn.verifyHashEvex Spec.Ecdsa.P384.inst.curve.len false Impl.Ecdsa.Verify.X86_64.jointVerifyP384Ifma 120)
      (Spec.Ecdsa.P384.verifyHashApi.contract (X86_64.abi.withConsts Impl.P384.X86_64.p384v.combConsts) (120 + 16)) 32 :=
  VG.X86_64.goFramed_scrubKs (c := Impl.Ecdsa.X86_64.VerifyHash.verifyHash Spec.Ecdsa.P384.inst.curve.len false jointVerifyP384Ifma) (n := 120) (verifyHashIfma_scrubbed.body ‹_› ‹_› ‹_› ‹_› ‹_›)
    ((VG.Proof.EcKey.X86_64.Scrub.verifyHashOut_consts 120 Spec.Ecdsa.P384.inst Impl.P384.X86_64.p384v.combConsts)) (verifyHashIfma_codeSp) (by lit_decide) (Nat.le_refl _) (by lit_decide)
    (hsat := by exact VG.X86_64.sat_constsOf [] (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by first | trivial | (rw [Curry.apply_const]; trivial)))

omit hL hT hI hO hII in
theorem verifyHashIfma_spSafe : (Impl.Ecdsa.X86_64.VerifyHash.Fn.verifyHashEvex Spec.Ecdsa.P384.inst.curve.len false Impl.Ecdsa.Verify.X86_64.jointVerifyP384Ifma 120).all (fun i => !VG.X86_64.isa.writesSp i) = true := by
  unfold Impl.Ecdsa.X86_64.VerifyHash.Fn.verifyHashEvex
  refine VG.X86_64.goFramed_spSafe ?_
  unfold Impl.Ecdsa.X86_64.VerifyHash.Fn.verifyHashEvex.body
  exact X86_64.Scrub.scrubKs_spSafe verifyHashIfma_codeSp

end

/-! ## In vectors without ADX

The verifier in AVX2 for CPUs without ADX (`jointVerifyP384Avx2NoAdx`): the proofs above, for ECDH's configuration
without ADX (`p384xNoAdx`) and the baseline's (`p384v`, `publicJointF`), whose loop is then the baseline's itself. -/

namespace NoAdx

open VG.Impl.Ecdh.X86_64 (p384xNoAdx)

/-- The points' code, with its calls inlined but those of the products. -/
abbrev pointsI : Prog isa :=
  jwindow (jwQO p384xNoAdx) publicJointF (Impl.Ecdh.X86_64.Cfg.invJACall p384xNoAdx)
    (2 * (2 ^ (64 * publicJointF.K.M.n) * 2 ^ (64 * publicJointF.K.M.n)) % Cv.p) rInv
    (p384v.sl U) (p384v.sl V) (Joint.window publicJointF (jointDouble publicJointF.K)) .avx2

theorem jw_lay (hI : InvSounds) :
    JWLay (jwQO p384xNoAdx) publicJointF size (p384v.sl U) (p384v.sl V) (Ecdh.X86_64.P384.NoAdx.eV .avx2) .avx2 where
  vl := Ecdh.X86_64.P384.NoAdx.vLay hI
  jl :=
    { n := rfl, g9 := rfl, sz := by decide, tbl := by decide, wz := by decide, xt := by decide
      xr := by decide, ap := { live := by decide +kernel, mo := by decide +kernel, bits := by decide +kernel, sz := by decide +kernel } }
  zero := rfl
  pt := rfl
  res := rfl
  tmp := rfl
  mod := modOkW_of rfl rfl rfl rfl fun _ h => h
  live := by decide +kernel
  mo := by decide +kernel
  sz := by decide +kernel
  prep := by decide +kernel
  ri := { live := by decide +kernel, mo := by decide +kernel, bits := by decide +kernel, sz := by decide +kernel }
  tri := by decide
  out := { live := by decide +kernel, mo := by decide +kernel, bits := by decide +kernel, sz := by decide +kernel }

theorem jw_frame : FrameLayout p384v (jwWr (jwQO p384xNoAdx) publicJointF (Ecdh.X86_64.P384.NoAdx.eV .avx2) .avx2) := by
  constructor
  all_goals first | (unfold VG.Proof.Ecdsa.X86_64.FixedOk; decide +kernel) | decide +kernel

theorem jw_checks : JChecks .avx2 (jwQO p384xNoAdx) publicJointF (Impl.Ecdh.X86_64.Cfg.invJACall p384xNoAdx)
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
    GTab publicJointF (s₀.gpr .rcx) (s₀.syms p384GTab.tsym) size s := by
  refine gtab_of (gtab_mem_consts rfl) ?_ hp h
  rw [show (p384v.combWords p384GTab).length = 1536 from p384GW_length]
  decide

include hL

theorem jw_start {s₀ s : State} {g : Reg → BitVec 64} (hp : VPre p384v s₀) (h : Mid p384v s₀ (s₀.gpr .rcx) g s)
    (hG : JointGTable p384v publicJointF p384GTab 1) (hc : BaseCfgOk p384v) :
    JSt publicJointF (s₀.gpr .rcx) (s₀.syms p384GTab.tsym) size (p384v.sl U) (p384v.sl V) (sv p384v (s₀.gpr .rcx) s U)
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
  have iv := Ecdh.X86_64.P384.invSpecJO (Ecdh.X86_64.P384.NoAdx.p384xNoAdx_ok hI) rfl nofun (base := s₀.gpr .rcx) (by decide +kernel)
  have ul := Nat.lt_trans h.u_lt nlt
  have vl := Nat.lt_trans h.v_lt nlt
  have hW := winOk_base hL hI hO (base := s₀.gpr .rcx) (T := s₀.syms p384GTab.tsym) (row := jointCombRow hc hL hG) hQ ul vl
  refine WP.mono (Fe48.X86_64.P384.jwindow_ok (jw_lay hI) Ecdh.X86_64.P384.NoAdx.vW joint_init_layout joint_prep_layout hm hL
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
  have genT : JointGenerator publicJointF p384v.C (s₀.gpr .rcx) (s₀.syms p384GTab.tsym) size (jointCombRow hc hL hG) t := by
    rw [base, pub.sym]
    exact jointMid_generator hc hL hG rfl pt ht
  have tabT : GTab publicJointF (s₀.gpr .rcx) (s₀.syms p384GTab.tsym) size t := by
    rw [base, pub.sym]
    exact jw_gtab pt ht
  have mp := mid_pt (j := publicJointF) hc hL rfl hs rep
  have iv := Ecdh.X86_64.P384.invSpecJO (Ecdh.X86_64.P384.NoAdx.p384xNoAdx_ok hI) rfl nofun (base := s₀.gpr .rcx) (by decide +kernel)
  have ul := Nat.lt_trans hs.u_lt nlt
  have vl := Nat.lt_trans hs.v_lt nlt
  have hW := winCT_base hL hI hO (base := s₀.gpr .rcx) (T := s₀.syms p384GTab.tsym) (row := jointCombRow hc hL hG) hQ ul vl
  obtain ⟨trace, post⟩ := Fe48.X86_64.P384.jwindow_relCT (jw_lay hI) Ecdh.X86_64.P384.NoAdx.vW joint_init_layout joint_prep_layout hm hL
    hcc.am3 hO (by decide +kernel) (by decide +kernel) r1 r2
    (by decide +kernel) (by decide +kernel) hQ jw_checks (fastGenerator16_checks : JointPrepGChecks publicJointF (p384v.sl U))
    (fastPeer_checks : JointPrepQChecks publicJointF (p384v.sl V)) hW mp iv (by kernel_rfl) (by kernel_rfl) _ _ _ _ _ _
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

open VG.Impl.Ecdsa.Verify.X86_64 (jointVerifyP384Avx2NoAdx)

/-- `jointVerifyP384Avx2NoAdx` without its displacements, as a literal of shared blocks. -/
def erased : Prog isa := Code.erase jointVerifyP384Avx2NoAdx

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

theorem code_ok : jointVerifyP384Avx2NoAdx.InlineOkN 5 = true :=
  Code.inlineOkN_of_erase (show erased.InlineOkN 5 = true by lit_decide)

theorem code_all : (jointVerifyP384Avx2NoAdx.joinCallsTo "vg_divsteps14").inlineAll = (Impl.Ecdsa.Verify.X86_64.Cfg.jointVerifyU p384v pointsI.inlineAll true).inline := by
  kernel_rfl

theorem code_rsp : jointVerifyP384Avx2NoAdx.allInstrs (fun i => !Taint.clobbers i .rsp && !Taint.clobbers i .rbp && !loadsMxcsr i) = true :=
  Code.rspMxcsr_of_erase (show erased.allInstrs _ = true by lit_decide)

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

theorem verified : Verified X86_64.target jointVerifyP384Avx2NoAdx
    (Proof.Ecdsa.verifyContract Spec.Ecdsa.P384.inst (X86_64.abi.withConsts p384v.combConsts) 40) :=
  Verified.of_inlineAll (k₀ := verifyK₀) code_ok (by decide)
    (fun s hs => by
      exact verify_abi_of_wp (implies.pre _ hs)
        (WP.same (SameRuns.of_joinCallsTo code_all) (verify_ok hL hT hI hO (pre_of (implies.pre _ hs))))
        (Code.allInstrs_inlineAll code_rsp) (Code.noCalls_inlineAll code_ok))
    (ConstantTime.of_same (SameRuns.of_joinCallsTo code_all)
      (fun s hs => let ⟨t, s', he, _⟩ := verify_ok hL hT hI hO (pre_of (implies.pre _ hs)); ⟨t, s', he⟩)
      (verify_ct hL hT hI hO)) implies40
    (fun _ h => Sig.clearN_of_pre_consts (d := 4) h) (fun _ _ _ _ _ hp => hp)
    fun s₁ s₂ h₁ h₂ hp => (implies.pub s₁ s₂ (Sig.pre_stack0_le h₁) (Sig.pre_stack0_le h₂) hp).1

/-- `vg_ecdsa_p384_verify_avx2` without ADX, taking the hash function's output. -/
theorem verifyHash_verified : Verified X86_64.target
    (Impl.Ecdsa.X86_64.VerifyHash.verifyHash Spec.Ecdsa.P384.inst.curve.len false jointVerifyP384Avx2NoAdx)
    (Spec.Ecdsa.P384.inst.verifyHashContract (X86_64.abi.withConsts p384v.combConsts) 128) :=
  Hash.verifyHash_verified_cons Proof.Ecdsa.Verify.p384_len (by decide) (verified hL hT hI hO)
    (Code.all_of_spTest (by lit_decide)) (by lit_decide) (by taint_decide)
    (Hash.hashSat_cons (by decide) sat_spec40 (by decide) fun r hr => by
      simp only [satState, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl <;> exact Region.disjoint_of_sep (by decide))

omit hL hT hI hO in
theorem verifyHash_codeSp : (Impl.Ecdsa.X86_64.VerifyHash.verifyHash Spec.Ecdsa.P384.inst.curve.len false jointVerifyP384Avx2NoAdx).all (fun i => !VG.X86_64.isa.writesSp i) = true := by
  sp_safe

/-- `vg_ecdsa_p384_verify_avx2` without ADX as emitted (`Impl.Ecdsa.X86_64.VerifyHash.Fn.verifyHashAvx`), its cleanup
included, meets its contract in constant time and returns without secret residue. -/
theorem verifyHashAvx2_scrubbed.body :
    VerifiedScrubbed X86_64.target (Impl.Ecdsa.X86_64.VerifyHash.Fn.verifyHashAvx.body Spec.Ecdsa.P384.inst.curve.len false Impl.Ecdsa.Verify.X86_64.jointVerifyP384Avx2NoAdx 128) (Spec.Ecdsa.P384.verifyHashApi.contract (X86_64.abi.withConsts Impl.P384.X86_64.p384v.combConsts) 128) 32 :=
  X86_64.Scrub.verifiedScrubbedAll (api := Spec.Ecdsa.P384.verifyHashApi)
    { code := Impl.Ecdsa.X86_64.VerifyHash.verifyHash Spec.Ecdsa.P384.inst.curve.len false jointVerifyP384Avx2NoAdx
      stack := 128
      verified := verifyHash_verified hL hT hI hO
      spSafe := verifyHash_codeSp } .avx (VG.Proof.EcKey.X86_64.Scrub.verifyHashOut_consts 128 Spec.Ecdsa.P384.inst Impl.P384.X86_64.p384v.combConsts)

/-- `verifyHashAvx2_scrubbed.body` in a frame record of Go's shape. -/
theorem verifyHashAvx2_scrubbed :
    VerifiedScrubbed X86_64.target (Impl.Ecdsa.X86_64.VerifyHash.Fn.verifyHashAvx Spec.Ecdsa.P384.inst.curve.len false Impl.Ecdsa.Verify.X86_64.jointVerifyP384Avx2NoAdx 128)
      (Spec.Ecdsa.P384.verifyHashApi.contract (X86_64.abi.withConsts Impl.P384.X86_64.p384v.combConsts) (128 + 16)) 32 :=
  VG.X86_64.goFramed_scrubKs (c := Impl.Ecdsa.X86_64.VerifyHash.verifyHash Spec.Ecdsa.P384.inst.curve.len false jointVerifyP384Avx2NoAdx) (n := 128) (verifyHashAvx2_scrubbed.body ‹_› ‹_› ‹_› ‹_›)
    ((VG.Proof.EcKey.X86_64.Scrub.verifyHashOut_consts 128 Spec.Ecdsa.P384.inst Impl.P384.X86_64.p384v.combConsts)) (verifyHash_codeSp) (by lit_decide) (Nat.le_refl _) (by lit_decide)
    (hsat := by exact VG.X86_64.sat_constsOf [] (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by first | trivial | (rw [Curry.apply_const]; trivial)))

omit hL hT hI hO in
theorem verifyHashAvx2_spSafe : (Impl.Ecdsa.X86_64.VerifyHash.Fn.verifyHashAvx Spec.Ecdsa.P384.inst.curve.len false Impl.Ecdsa.Verify.X86_64.jointVerifyP384Avx2NoAdx 128).all (fun i => !VG.X86_64.isa.writesSp i) = true := by
  unfold Impl.Ecdsa.X86_64.VerifyHash.Fn.verifyHashAvx
  refine VG.X86_64.goFramed_spSafe ?_
  unfold Impl.Ecdsa.X86_64.VerifyHash.Fn.verifyHashAvx.body
  exact X86_64.Scrub.scrubKs_spSafe verifyHash_codeSp

end

end NoAdx

end VG.Proof.Ecdsa.Verify.X86_64.P384
