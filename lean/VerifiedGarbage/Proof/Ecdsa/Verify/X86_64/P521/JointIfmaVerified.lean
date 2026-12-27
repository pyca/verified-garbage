module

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

The joint verifiers with `jwindow` for their points meet the contract of `vg_ecdsa_p521_verify`, as the other
joint verifiers do (`JointVerified.lean`).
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

/-- The points' code, with its calls inlined but those of the products. -/
def points521VecI (A : Impl.Fe48.X86_64.Vec) : Prog isa :=
  match A with
  | .ifma => Impl.Fe48.X86_64.P521.jwindow publicJointAdx p521vx.MP' Impl.Ecdh.X86_64.p521xi.pPow 2512 2584 3016 3088 winBase
  | .avx2 => Impl.Fe48.X86_64.P521.Avx2.jwindow publicJointAdx p521vx.MP' p521vx.pPow 2512 2584 3016 3088 winBase

attribute [local irreducible] VG.Spec.P521.p

/-- The modulus that may have its products written out (`Cfg.MH`), as the one whose products are calls. -/
theorem modOkW_MP {c : Cfg} {size m : Nat} {mem : Mem} {base : Addr} (h : ModOkW c.MH size m mem base) : ModOkW c.MP' size m mem base :=
  modOkW_of (M := c.MH) (M' := c.MP') rfl rfl rfl rfl (fun _ h => h) h

/-- `ModOkW` over fewer bytes that still hold the modulus and the temporaries. -/
theorem ModOkW.shrink {M : Mod} {size size' m : Nat} {mem : Mem} {base : Addr} (h : ModOkW M size m mem base)
    (hmo : M.mo + 8 * M.n ≤ size') (ht : M.tmp + 8 * M.n ≤ size') : ModOkW M size' m mem base :=
  ⟨h.n0, hmo, ht, h.sep, h.val, h.inv, h.red⟩

/-- The working space. -/
theorem jw_lay : JWLay publicJointAdx p521vx.MP' where
  n := rfl
  mp := Ecdh.X86_64.P521.mp
  mod h := ModOkW.shrink (modOkW_MP (c := p521vx) h) (by decide +kernel) (by decide +kernel)
  mo := rfl
  ro := by decide +kernel
  pt := ⟨rfl, rfl, rfl⟩
  res := ⟨rfl, rfl, rfl⟩
  jl := { n := rfl, g9 := rfl, ap := { live := by decide +kernel, mo := by decide +kernel, bits := by decide +kernel, sz := by decide +kernel }, sc := by decide +kernel }
  prep := by constructor <;> decide +kernel
  rng := by decide +kernel
  naf := joint_adx_naf_layout.lay

theorem jw_frame : FrameLayout p521vx (Fe48.X86_64.P521.jwW ++ jointRanges publicJointAdx) := by
  constructor
  · unfold VG.Proof.Ecdsa.X86_64.FixedOk
    decide +kernel
  · decide +kernel
  · decide +kernel

/-- The taint checks of the loop in vectors and what is around it. -/
theorem jw_checks : Fe48.X86_64.P521.JChecks (digitsAt publicJointAdx) p521vx.MP' Impl.Ecdh.X86_64.p521xi.pPow where
  copy := VG.Taint.constantTime (A := taint) (Taint.ofRegs [.rdi]) (fun _ _ _ _ h => h) (by taint_decide)
  tab := VG.Taint.constantTime (A := taint) (Taint.ofRegs [.rdi]) (fun _ _ _ _ h => h) (by taint_decide)
  init := VG.Taint.constantTime (A := taint) (Taint.ofRegs [.rdi]) (fun _ _ _ _ h => h) (by taint_decide)
  head := VG.Taint.constantTime (A := taint) (Taint.ofRegs [.rdi, .r10, .rbx]) (fun _ _ _ _ h => h) (by taint_decide)
  qRead := VG.Taint.constantTime (A := taint) (Taint.ofRegs [.rdi, .rbx]) (fun _ _ _ _ h => h) (by taint_decide)
  qBody := VG.Taint.constantTime (A := taint) (Taint.ofRegs [.rdi, .r10, .r8, .r15]) (fun _ _ _ _ h => h) (by taint_decide)
  gRead := VG.Taint.constantTime (A := taint) (Taint.ofRegs [.rdi, .rbx]) (fun _ _ _ _ h => h) (by taint_decide)
  gBody := VG.Taint.constantTime (A := taintSym ["VG_P521_GTAB"]) (Taint.ofRegs [.rdi, .r10, .r8, .r15]) (fun _ _ _ _ h => h) (by taint_decide)
  test := VG.Taint.constantTime (A := taint) (Taint.ofRegs [.rbx]) (fun _ _ _ _ h => h) (by taint_decide)
  out := VG.Taint.constantTime (A := taint) (Taint.ofRegs [.rdi, .r10]) (fun _ _ _ _ h => h) (by taint_decide)
  back := VG.Taint.constantTime (A := taint) (Taint.ofRegs [.rdi]) (fun _ _ _ _ h => h) (by taint_decide)

theorem jw_checks_avx2 : Fe48.X86_64.P521.Avx2.JChecks (digitsAt publicJointAdx) p521vx.MP' p521vx.pPow where
  copy := VG.Taint.constantTime (A := taint) (Taint.ofRegs [.rdi]) (fun _ _ _ _ h => h) (by taint_decide)
  tab := VG.Taint.constantTime (A := taint) (Taint.ofRegs [.rdi]) (fun _ _ _ _ h => h) (by taint_decide)
  init := VG.Taint.constantTime (A := taint) (Taint.ofRegs [.rdi]) (fun _ _ _ _ h => h) (by taint_decide)
  head := VG.Taint.constantTime (A := taint) (Taint.ofRegs [.rdi, .r10, .rbx]) (fun _ _ _ _ h => h) (by taint_decide)
  qRead := VG.Taint.constantTime (A := taint) (Taint.ofRegs [.rdi, .rbx]) (fun _ _ _ _ h => h) (by taint_decide)
  qBody := VG.Taint.constantTime (A := taint) (Taint.ofRegs [.rdi, .r10, .r8, .r15]) (fun _ _ _ _ h => h) (by taint_decide)
  gRead := VG.Taint.constantTime (A := taint) (Taint.ofRegs [.rdi, .rbx]) (fun _ _ _ _ h => h) (by taint_decide)
  gBody := VG.Taint.constantTime (A := taintSym ["VG_P521_GTAB"]) (Taint.ofRegs [.rdi, .r10, .r8, .r15]) (fun _ _ _ _ h => h) (by taint_decide)
  test := VG.Taint.constantTime (A := taint) (Taint.ofRegs [.rbx]) (fun _ _ _ _ h => h) (by taint_decide)
  out := VG.Taint.constantTime (A := taint) (Taint.ofRegs [.rdi, .r10]) (fun _ _ _ _ h => h) (by taint_decide)
  back := VG.Taint.constantTime (A := taint) (Taint.ofRegs [.rdi]) (fun _ _ _ _ h => h) (by taint_decide)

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

/-- `c` with or without BMI2 and ADX in its products (`Mod.adx`), which change none of its layout. -/
abbrev withAdx (c : Joint.Cfg) (b : Bool) : Joint.Cfg := { c with K := { c.K with M := { c.K.M with adx := b } } }

theorem publicJointAdx_false : withAdx publicJointAdx false = publicJoint := by kernel_rfl

/-- What the points' code starts from, whether its products use ADX or not. -/
theorem jsWithAdx {c : Joint.Cfg} (b : Bool) {base T : Addr} {a d u v : Nat} {G : Point Cv}
    {row : JointGeneratorRow c.K.M.n Cv G (jointGTop c)} {E : Nat → Fe Cv} {s : State}
    (h : JS c base T a d u v row E s) : JS (withAdx c b) base T a d u v row E s :=
  ⟨⟨⟨h.field.scr, h.field.mod.adx b, h.field.sl, h.field.lt, h.field.val⟩, h.gen, h.u, h.v, h.gtab⟩, h.scr8⟩

/-- `WinOk` of the code with the products of `withAdx c b`, for `c`. -/
theorem winOk_withAdx {c c' : Joint.Cfg} {b : Bool} (hc : withAdx c b = c') {base T : Addr} {u v : Nat} {Q : Point Cv}
    {win : Prog isa}
    {G : Point Cv} (H : ∀ (row : JointGeneratorRow c'.K.M.n Cv G (jointGTop c')) (E : Nat → Fe Cv),
      Fe48.X86_64.JPt c' E Q → u < 2 ^ Joint.sbits c' → v < 2 ^ Joint.sbits c' →
      WinOk c' base T u v Q row E (jointRanges c') win)
    {row : JointGeneratorRow c.K.M.n Cv G (jointGTop c)} {E : Nat → Fe Cv}
    (hQp : Fe48.X86_64.JPt c E Q) (hu : u < 2 ^ Joint.sbits c) (hv : v < 2 ^ Joint.sbits c) :
    WinOk c base T u v Q row E (jointRanges c) win := by
  subst hc
  intro s hs
  exact WP.mono (H row E ⟨hQp.rep, hQp.inv, hQp.one, hQp.zero⟩ hu hv s (jsWithAdx b hs))
    fun t ⟨f, un⟩ => ⟨⟨f.scr, f.x, f.z, f.point⟩, un⟩

/-- The timing of the code with the products of `withAdx c b`, for `c`. -/
theorem relCT_withAdx {c c' : Joint.Cfg} {b : Bool} (hc : withAdx c b = c') {base T : Addr} {u v : Nat} {Q : Point Cv}
    {win : Prog isa}
    {G : Point Cv} (H : ∀ (row : JointGeneratorRow c'.K.M.n Cv G (jointGTop c')) (E : Nat → Fe Cv),
      Fe48.X86_64.JPt c' E Q → u < 2 ^ Joint.sbits c' → v < 2 ^ Joint.sbits c' →
      RelCT isa (fun s t => JS c' base T 2512 2584 u v row E s ∧ JS c' base T 2512 2584 u v row E t) win
        fun s t => s.gpr .rdi = base ∧ t.gpr .rdi = base)
    {row : JointGeneratorRow c.K.M.n Cv G (jointGTop c)} {E : Nat → Fe Cv}
    (hQp : Fe48.X86_64.JPt c E Q) (hu : u < 2 ^ Joint.sbits c) (hv : v < 2 ^ Joint.sbits c) :
    RelCT isa (fun s t => JS c base T 2512 2584 u v row E s ∧ JS c base T 2512 2584 u v row E t) win
      fun s t => s.gpr .rdi = base ∧ t.gpr .rdi = base := by
  subst hc
  exact (H row E ⟨hQp.rep, hQp.inv, hQp.one, hQp.zero⟩ hu hv).mono (fun s t h => ⟨jsWithAdx b h.1, jsWithAdx b h.2⟩) fun _ _ h => h

/-- `p521vxi` is `p521vx` but for `invIfma`, whose facts are `p521xi`'s. -/
theorem p521vxi_ok (hI : InvSounds) (hII : InvSoundsI) : CfgOk p521vxi :=
  cfgOk_invIfma (p521vx_ok hI) ((Ecdh.X86_64.P521.p521xi_ok hI hII).invI rfl)

/-- `jointPrefix p521vxi` without its displacements, as a literal of shared blocks (`materialize_shared`): what its
constant-time check analyses (`Proof/Framework/X86_64/TaintErase.lean`). -/
def jointPrefixIfmaErased : Prog isa := Code.erase (jointPrefix p521vxi true)

materialize_shared jointPrefixIfmaErased

/-- The verifier's steps before its points, with `s⁻¹ mod n` by `vg_inv9_ifma`, are constant time. -/
theorem joint_ifma_before_ct : ConstantTime isa (fun _ => True)
    (X86_64.Taint.Agree (Taint.ofRegs [.rdi,.rsi,.rdx,.rcx])) (jointPrefix p521vxi true) :=
  VG.Taint.constantTime_mapBlocks (c' := jointPrefixIfmaErased) taint_eraseInv (Taint.ofRegs [.rdi,.rsi,.rdx,.rcx])
    rfl (fun _ _ _ _ h => h) rfl (by taint_decide)

theorem p521vxi_winCfg : publicJointAdx.K = p521vxi.winCfg PX PY BP :=
  (show publicJointAdx.K = p521vx.winCfg PX PY BP from rfl).trans (winCfg_invIfma p521vx true PX PY BP).symm

/-- `(Cfg.jointTail p521vxi).inline` without its displacements, as a literal of shared blocks (`materialize_shared`). -/
def jointTailIfmaErased : Prog isa := Code.erase (Impl.Ecdsa.Verify.X86_64.Cfg.jointTail p521vxi).inline

materialize_shared jointTailIfmaErased

theorem joint_ifma_after_ct : ScratchCT (Impl.Ecdsa.Verify.X86_64.Cfg.jointTail p521vxi).inline :=
  VG.Taint.constantTime_mapBlocks (c' := jointTailIfmaErased) taint_eraseInv (Taint.ofRegs [.rdi])
    rfl (fun _ _ _ _ h => h) rfl (by taint_decide)

theorem jw_frame_i : FrameLayout p521vxi (Fe48.X86_64.P521.jwW ++ jointRanges publicJointAdx) := by
  constructor
  · unfold VG.Proof.Ecdsa.X86_64.FixedOk
    decide +kernel
  · decide +kernel
  · decide +kernel

theorem p521vxi_combWords : p521vxi.combWords p521GTab = p521GW := by
  unfold p521GW Cfg.combWords Cfg.R
  rw [show p521vxi.C = p521v.C from rfl, show p521vxi.n = p521v.n from rfl, show p521vxi.colsH = p521v.colsH from rfl]

theorem p521vxi_combConsts : p521vxi.combConsts = [("VG_P521_GTAB", p521GW)] := by
  unfold Cfg.combConsts
  rw [show p521vxi.comb = none from rfl, show p521vxi.gtab = some p521GTab from rfl]
  exact congrArg (fun w => [("VG_P521_GTAB", w)]) p521vxi_combWords

theorem pre_of_xi {s : State} (h : verifyX86_64.pre s) : VPre p521vxi s := by
  obtain ⟨h1, h2, h3, h4, h5, -, h7, held, fit, hdw⟩ := h
  refine ⟨by rw [h1, p521vxi_combConsts, show p521vxi.C.len = 66 from rfl]; simp only [Abi.constRegions_cons,
    Abi.constRegions_nil, List.cons_append, List.nil_append], (by rw [h2]; simp),
    h3.sub_right (sub8 _), h4.sub_right (sub8 _), h5.sub_right (sub8 _), by unfold size; omega_using [h7], ?_⟩
  rw [TblsHeld, p521vxi_combConsts, Abi.constRegions_cons, Abi.constRegions_nil, Sig.forall_mem_const_single]
  refine ⟨fun c hc => ?_, fit, fun r hr => ?_⟩
  · simp only [List.mem_singleton] at hc; subst hc; exact held
  · rw [h2] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact (hdw _ (by simp)).sub_right (sub8 _)
    · exact hdw _ (by simp)

theorem sh_invIfma (c : Cfg) (b : Bool) : ({ c with invIfma := b } : Cfg).sh = c.sh := rfl

/-- `p521vxi`'s public inputs are `p521v`'s: the same curve and shift. -/
theorem jointPublic_xi {a b : State} (h : JointPublic p521v p521GTab a b) :
    JointPublic p521vxi p521GTab a b := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩ := h
  have hC : p521vxi.C = p521v.C := rfl
  have hsh : p521vxi.sh = p521v.sh :=
    show ({ p521vx with invIfma := true } : Cfg).sh = p521v.sh from (sh_invIfma p521vx true).trans p521vx_shv
  refine ⟨h1,h2,h3,?_,?_,?_,?_,?_⟩
  · simpa only [keyX,hC] using h4
  · simpa only [keyY,hC] using h5
  · simpa only [dig,hC,hsh] using h6
  · simpa only [sigR,hC] using h7
  · simpa only [sigS,hC] using h8

section
variable (hL : Law Spec.P521.curve)
    (hT : CombOkW Spec.P521.curve 9 1 Impl.P521.p521G9 Impl.P521.p521G9Start)
    (hI : InvSounds) (hO : PrimeOrder Spec.P521.curve)

/-- The generator's table, from what the calling convention gives of it. -/
theorem jw_gtab {s₀ s : State} {g : Reg → BitVec 64} (hp : VPre p521vxi s₀) (h : Mid p521vxi s₀ (s₀.gpr .rcx) g s)
    (hW : (⟨s₀.gpr .rcx, 16384⟩ : Region) ∈ s₀.wr) :
    GTab publicJointAdx (s₀.gpr .rcx) (s₀.syms p521GTab.tsym) 16384 s := by
  refine gtab_ofS (ws := p521GW) (by rw [p521vxi_combConsts]; exact List.mem_singleton.mpr rfl) ?_ hp h hW
  rw [p521GW_length]
  decide

include hL

/-- What the points' code starts from. -/
theorem jw_start {s₀ s : State} {g : Reg → BitVec 64} (hs : verifyX86_64.pre s₀) (h : Mid p521vxi s₀ (s₀.gpr .rcx) g s)
    (hG : JointGTable p521vxi publicJointAdx p521GTab 1) (hc : BaseCfgOk p521vxi) :
    JS publicJointAdx (s₀.gpr .rcx) (s₀.syms p521GTab.tsym) 2512 2584 (sv p521vxi (s₀.gpr .rcx) s U)
      (sv p521vxi (s₀.gpr .rcx) s V) (jointCombRow hc hL hG) (tmv Cv publicJointAdx.K.M.n (s₀.gpr .rcx) s) s :=
  ⟨⟨Inv.widenS (jointMid_field hc p521vxi_winCfg (by decide +kernel) h) (by rw [h.wr]; exact wr16 hs) (fit16 hs) (by decide),
    jointMid_generatorS hc hL hG p521vxi_winCfg (pre_of_xi hs) h (wr16 hs), rfl, rfl, jw_gtab (pre_of_xi hs) h (wr16 hs)⟩, h.scr⟩

include hI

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

/-- The other method, from where the code in vectors starts: the baseline's points. -/
theorem win_ok {base T : Addr} {u v : Nat} {Q : Point Cv} {row : JointGeneratorRow publicJointAdx.K.M.n Cv (G Cv) (jointGTop publicJointAdx)}
    {E : Nat → Fe Cv} (hQ : onCurve Cv Q = true) (hQp : Fe48.X86_64.JPt publicJointAdx E Q)
    (hu : u < 2 ^ Joint.sbits publicJointAdx) (hv : v < 2 ^ Joint.sbits publicJointAdx) :
    WinOk publicJointAdx base T u v Q row E (jointRanges publicJointAdx) winBase.inline :=
  winOk_withAdx publicJointAdx_false (fun row E hQp hu hv => win_base hL hI row E hQ hQp hu hv) hQp hu hv

/-- The other method's timing. -/
theorem win_relCT {base T : Addr} {u v : Nat} {Q : Point Cv} {row : JointGeneratorRow publicJointAdx.K.M.n Cv (G Cv) (jointGTop publicJointAdx)}
    {E : Nat → Fe Cv} (hQ : onCurve Cv Q = true) (hQp : Fe48.X86_64.JPt publicJointAdx E Q)
    (hu : u < 2 ^ Joint.sbits publicJointAdx) (hv : v < 2 ^ Joint.sbits publicJointAdx) :
    RelCT isa (fun s t => JS publicJointAdx base T 2512 2584 u v row E s ∧ JS publicJointAdx base T 2512 2584 u v row E t) winBase.inline
      fun s t => s.gpr .rdi = base ∧ t.gpr .rdi = base :=
  relCT_withAdx publicJointAdx_false (fun row E hQp hu hv => win_baseCT hL hI row E hQ hQp hu hv) hQp hu hv

include hT hO

variable (hII : InvSoundsI)
include hII

/-- `R = [u]G + [v]Q` from the verifier's scalars. -/
theorem points521_ok {s₀ s : State} {g : Reg → BitVec 64} (hs : verifyX86_64.pre s₀)
    (h : Mid p521vxi s₀ (s₀.gpr .rcx) g s) {Q : Point p521vxi.C} (hQ : onCurve p521vxi.C Q = true)
    (hq : Rep p521vxi.C (tmv p521vxi.C p521vxi.n (s₀.gpr .rcx) s (p521vxi.sl PX))
      (tmv p521vxi.C p521vxi.n (s₀.gpr .rcx) s (p521vxi.sl PY)) (tmv p521vxi.C p521vxi.n (s₀.gpr .rcx) s (p521vxi.sl ONEP)) Q) :
    WP isa (points521VecI A).inline s (JointPointsPost p521vxi s₀ s g Q) := by
  have hcc := p521vxi_ok hI hII
  have hc := hcc.toBaseCfgOk
  have hG : JointGTable p521vxi publicJointAdx p521GTab 1 := .ofGTab rfl hT (by decide) (by decide) rfl rfl rfl rfl
  have nlt : p521vxi.C.n < 2 ^ Joint.sbits publicJointAdx := by decide +kernel
  have mp := mid_pt (j := publicJointAdx) hc hL p521vxi_winCfg h hq
  have st := jw_start hL hs h hG hc
  have hw := win_ok hL hI (base := s₀.gpr .rcx) (T := s₀.syms p521GTab.tsym) (row := jointCombRow hc hL hG) hQ mp (Nat.lt_trans h.u_lt nlt) (Nat.lt_trans h.v_lt nlt)
  have ul := Nat.lt_trans h.u_lt n_lt521
  have vl := Nat.lt_trans h.v_lt n_lt521
  cases A
  · rw [points521VecI, Fe48.X86_64.P521.jwindow_inline]
    obtain ⟨tr, t, he, ft, ut⟩ := Fe48.X86_64.P521.jwI_ok jw_lay hL hcc.am3 hO (by decide +kernel) (by decide +kernel)
      hc.onG hQ ul vl mp (Ecdh.X86_64.P521.invOkI hI hII _) hw st
    exact ⟨tr, t, he, jfin_postS hc p521vxi_winCfg jw_frame_i h ft (Exec.rdwr he).2 ut⟩
  · rw [points521VecI, Fe48.X86_64.P521.Avx2.jwindow_inline]
    obtain ⟨tr, t, he, ft, ut⟩ := Fe48.X86_64.P521.Avx2.jwI_ok jw_lay hL hcc.am3 hO (by decide +kernel) (by decide +kernel)
      hc.onG hQ ul vl mp (Ecdh.X86_64.P521.invOk hI _) hw st
    exact ⟨tr, t, he, jfin_postS hc p521vxi_winCfg jw_frame_i h ft (Exec.rdwr he).2 ut⟩

/-- `jwindow` leaks only the public verification inputs. -/
theorem points521_relCT {s₀ t₀ : State} (ps : verifyX86_64.pre s₀) (pt : verifyX86_64.pre t₀)
    (pub : JointPublic p521vxi p521GTab s₀ t₀) :
    RelCT isa (fun s t => (∃ g, Mid p521vxi s₀ (s₀.gpr .rcx) g s) ∧ (∃ h, Mid p521vxi t₀ (t₀.gpr .rcx) h t))
      (points521VecI A).inline (fun s t => X86_64.Taint.Agree (Taint.ofRegs [.rdi]) s t) := by
  intro s t ls lt s' t' ⟨⟨g, hs⟩, ⟨h, ht⟩⟩ es et
  have hcc := p521vxi_ok hI hII
  have hc := hcc.toBaseCfgOk
  have hG : JointGTable p521vxi publicJointAdx p521GTab 1 := .ofGTab rfl hT (by decide) (by decide) rfl rfl rfl rfl
  have nlt : p521vxi.C.n < 2 ^ Joint.sbits publicJointAdx := by decide +kernel
  have base : s₀.gpr .rcx = t₀.gpr .rcx := pub.regs.rf.1 .rcx (by decide)
  have ht' : Mid p521vxi t₀ (s₀.gpr .rcx) h t := by rw [base]; exact ht
  have fields := jointMid_field_pair (j := publicJointAdx) hc p521vxi_winCfg (by decide +kernel) pub hs ht'
  have fieldT := Inv.widenS fields.2 (by rw [ht.wr, base]; exact wr16 pt) (fit16 ps) (by decide)
  have one := (consts_tmv hc hs.fixed).2.2
  let Q := peerPt p521vxi (s₀.mem (s₀.gpr .rdi) = 4) (keyX p521vxi s₀) (keyY p521vxi s₀)
  have hQ : onCurve p521vxi.C Q = true := peerPt_onCurve hc _ _ _
  have rep : Rep p521vxi.C (tmv p521vxi.C p521vxi.n (s₀.gpr .rcx) s (p521vxi.sl PX))
      (tmv p521vxi.C p521vxi.n (s₀.gpr .rcx) s (p521vxi.sl PY))
      (tmv p521vxi.C p521vxi.n (s₀.gpr .rcx) s (p521vxi.sl ONEP)) Q := by
    rw [one]
    exact peerPt_rep hL _ _ _ hs.px hs.py
  have js := jw_start hL ps hs hG hc
  have u : sv p521vxi (s₀.gpr .rcx) t U = sv p521vxi (s₀.gpr .rcx) s U :=
    (mid_publicU ht').trans (pub.u.symm.trans (mid_publicU hs).symm)
  have v : sv p521vxi (s₀.gpr .rcx) t V = sv p521vxi (s₀.gpr .rcx) s V :=
    (mid_publicV ht').trans (pub.v.symm.trans (mid_publicV hs).symm)
  have genT : JointGenerator publicJointAdx p521vxi.C (s₀.gpr .rcx) (s₀.syms p521GTab.tsym) 16384 (jointCombRow hc hL hG) t := by
    rw [base, pub.sym]
    exact jointMid_generatorS hc hL hG p521vxi_winCfg (pre_of_xi pt) ht (wr16 pt)
  have tabT : GTab publicJointAdx (s₀.gpr .rcx) (s₀.syms p521GTab.tsym) 16384 t := by
    rw [base, pub.sym]
    exact jw_gtab (pre_of_xi pt) ht (wr16 pt)
  have mp := mid_pt (j := publicJointAdx) hc hL p521vxi_winCfg hs rep
  have hw := win_relCT hL hI (base := s₀.gpr .rcx) (T := s₀.syms p521GTab.tsym) (row := jointCombRow hc hL hG) hQ mp (Nat.lt_trans hs.u_lt nlt) (Nat.lt_trans hs.v_lt nlt)
  have jt : JS publicJointAdx (s₀.gpr .rcx) (s₀.syms p521GTab.tsym) 2512 2584 (sv p521vxi (s₀.gpr .rcx) s U)
      (sv p521vxi (s₀.gpr .rcx) s V) (jointCombRow hc hL hG) (tmv Cv publicJointAdx.K.M.n (s₀.gpr .rcx) s) t :=
    ⟨⟨fieldT, genT, u, v, tabT⟩, ht'.scr⟩
  have key : ls = lt ∧ s'.gpr .rdi = s₀.gpr .rcx ∧ t'.gpr .rdi = s₀.gpr .rcx := by
    cases A
    · rw [points521VecI, Fe48.X86_64.P521.jwindow_inline] at es et
      exact Fe48.X86_64.P521.jwI_relCT jw_lay hL hcc.am3 hO (by decide +kernel) (by decide +kernel) hQ mp
        (Ecdh.X86_64.P521.invOkI hI hII _) jw_checks jw_prepG jw_prepQ hw
        (Nat.lt_trans hs.u_lt n_lt521) (Nat.lt_trans hs.v_lt n_lt521) _ _ _ _ _ _ ⟨js, jt⟩ es et
    · rw [points521VecI, Fe48.X86_64.P521.Avx2.jwindow_inline] at es et
      exact Fe48.X86_64.P521.Avx2.jwI_relCT jw_lay hL hcc.am3 hO (by decide +kernel) (by decide +kernel) hQ mp
        (Ecdh.X86_64.P521.invOk hI _) jw_checks_avx2 jw_prepG jw_prepQ hw
        (Nat.lt_trans hs.u_lt n_lt521) (Nat.lt_trans hs.v_lt n_lt521) _ _ _ _ _ _ ⟨js, jt⟩ es et
  obtain ⟨trace, post⟩ := key
  refine ⟨trace, Taint.agree_ofRegs fun r hr => ?_⟩
  rw [List.mem_singleton] at hr; subst hr
  exact post.1.trans post.2.symm

/-- The joint verifier with `jwindow` is constant time between runs from the same public inputs. -/
theorem jointVerify_p521_vec_public_ct :
    ConstantTime isa verifyX86_64.pre (JointPublic p521vxi p521GTab)
      (Impl.Ecdsa.Verify.X86_64.Cfg.jointVerifyU p521vxi (points521VecI A) true).inline := by
  refine jointVerifyWith_ct_of_pointsP pre_of_xi (p521vxi_ok hI hII).toBaseCfgOk joint_ifma_before_ct ?_ joint_ifma_after_ct
  intro s₀ t₀ ps pt pub
  exact points521_relCT hL hT hI hO hII ps pt pub

/-- The joint verifier with `jwindow` meets the verifier's functional specification. -/
theorem jointVerify_p521_vec_ok {s : State} (hs : verifyX86_64.pre s) :
    WP isa (Impl.Ecdsa.Verify.X86_64.Cfg.jointVerifyU p521vxi (points521VecI A) true).inline s fun t =>
      (∀ r ∈ Cfg.saved.map Prod.fst, t.gpr r = s.gpr r) ∧ VPost p521vxi s t := by
  refine jointVerifyWith_ok (p521vxi_ok hI hII).toBaseCfgOk hL rfl (by decide +kernel) (by decide +kernel)
    (pre_of_xi hs) ?_ true
  intro a g hM Q hQ hRep
  exact points521_ok hL hT hI hO hII hs hM hQ hRep

end

/-! ## `Verified` -/

open VG.Impl.Ecdsa.Verify.X86_64 (jointVerifyP521Ifma)

/-- `jointVerifyP521Ifma` without its displacements, as a literal of shared blocks. -/
def jointVerifyP521IfmaErased : Prog isa := Code.erase jointVerifyP521Ifma

materialize_shared jointVerifyP521IfmaErased

/-- The code the proofs run, with every call inlined. -/
abbrev jointVerifyP521VecF (A : Impl.Fe48.X86_64.Vec) : Prog isa := Impl.Ecdsa.Verify.X86_64.Cfg.jointVerifyU p521vxi (points521VecI A) true

/-- What the proof of `Verified` needs of a verifier's code. -/
structure VecCode (A : Impl.Fe48.X86_64.Vec) (core : Prog isa) : Prop where
  ok : core.InlineOkN 4 = true
  all : (core.joinCallsTo "vg_inv_ifma_pass").inlineAll = (jointVerifyP521VecF A).inline
  rsp : core.allInstrs (fun i => !Taint.clobbers i .rsp && !Taint.clobbers i .rbp && !loadsMxcsr i) = true

theorem vecCode_ifma : VecCode .ifma jointVerifyP521Ifma where
  ok := Code.inlineOkN_of_erase (show jointVerifyP521IfmaErased.InlineOkN 4 = true by lit_decide)
  all := by kernel_rfl
  rsp := Code.rspMxcsr_of_erase (show jointVerifyP521IfmaErased.allInstrs _ = true by lit_decide)

section
variable (hL : Law Spec.P521.curve)
    (hT : CombOkW Spec.P521.curve 9 1 Impl.P521.p521G9 Impl.P521.p521G9Start)
    (hI : InvSounds) (hO : PrimeOrder Spec.P521.curve) (hII : InvSoundsI)
include hL hT hI hO hII

theorem jointVerify_vec_ct :
    ConstantTime isa verifyX86_64.pre verifyX86_64.pub (jointVerifyP521VecF A).inline :=
  fun _ _ _ _ _ _ pre₁ pre₂ pub e₁ e₂ =>
    jointVerify_p521_vec_public_ct hL hT hI hO hII _ _ _ _ _ _ pre₁ pre₂ (jointPublic_xi (jointPublic_of_spec pub)) e₁ e₂

theorem jointVerify_verified_vec {core : Prog isa} (h : VecCode A core) : Verified X86_64.target core (spec 32) :=
  verified_narrow (fun _ h => Sig.pre_stack0_le h) ⟨satState, sat_spec32⟩ <|
    Verified.of_inlineAll (k₀ := verifyX86_64) h.ok (by decide)
      (fun s hs => by
        exact verify_abi_of_wp hs (WP.same (SameRuns.of_joinCallsTo h.all) (jointVerify_p521_vec_ok hL hT hI hO hII hs))
          (Code.allInstrs_inlineAll h.rsp) (Code.noCalls_inlineAll h.ok))
      (ConstantTime.of_same (SameRuns.of_joinCallsTo h.all)
        (fun s hs => let ⟨t, s', he, _⟩ := jointVerify_p521_vec_ok hL hT hI hO hII hs; ⟨t, s', he⟩)
        (jointVerify_vec_ct hL hT hI hO hII))
      (wide_implies (fun _ h => Sig.pre_stack0_le h) ⟨satState, sat_spec32⟩)
      (wide_clear (fun _ h => Sig.pre_stack0_le h) (fun _ h => Sig.clearN_of_pre_consts (d := 3) h) fun _ => rfl)
      (fun _ _ _ _ _ hp => hp) fun _ _ _ _ hp => rsp_of_pub hp

/-- `vg_ecdsa_p521_verify_ifma`, taking the hash function's output: `jointVerify_verified_vec`,
run on the `len` bytes of the hash (`verifyHash_verified_cons`). -/
theorem verifyHash_verified_ifma : Verified X86_64.target
    (Impl.Ecdsa.X86_64.VerifyHash.verifyHash Spec.Ecdsa.P521.inst.curve.len true jointVerifyP521Ifma)
    (Spec.Ecdsa.P521.inst.verifyHashContract (X86_64.abi.withConsts p521v.combConsts) 120
      Spec.Ecdsa.P521.scratchWords) :=
  Hash.verifyHash_verified_cons Proof.Ecdsa.Verify.p521_len (by decide) (jointVerify_verified_vec hL hT hI hO hII vecCode_ifma)
    (Code.all_of_spTest (by lit_decide)) (by lit_decide) (by taint_decide) ⟨_, sat_hash32⟩

omit hL hT hI hO hII in
theorem verifyHashIfma_codeSp : (Impl.Ecdsa.X86_64.VerifyHash.verifyHash Spec.Ecdsa.P521.inst.curve.len true jointVerifyP521Ifma).all (fun i => !VG.X86_64.isa.writesSp i) = true := by
  sp_safe

/-- `vg_ecdsa_p521_verify_ifma` as emitted (`Impl.Ecdsa.X86_64.VerifyHash.Fn.verifyHashEvex`), its cleanup included,
meets its contract in constant time and returns without secret residue. -/
theorem verifyHashIfma_scrubbed.body :
    VerifiedScrubbed X86_64.target (Impl.Ecdsa.X86_64.VerifyHash.Fn.verifyHashEvex.body Spec.Ecdsa.P521.inst.curve.len true Impl.Ecdsa.Verify.X86_64.jointVerifyP521Ifma 120) (Spec.Ecdsa.P521.verifyHashApi.contract (X86_64.abi.withConsts Impl.P521.X86_64.p521v.combConsts) 120) 32 :=
  X86_64.Scrub.verifiedScrubbedAll (api := Spec.Ecdsa.P521.verifyHashApi)
    { code := Impl.Ecdsa.X86_64.VerifyHash.verifyHash Spec.Ecdsa.P521.inst.curve.len true jointVerifyP521Ifma
      stack := 120
      verified := verifyHash_verified_ifma hL hT hI hO hII
      spSafe := verifyHashIfma_codeSp } .evex (VG.Proof.EcKey.X86_64.Scrub.verifyHashOut_consts 120 Spec.Ecdsa.P521.inst Impl.P521.X86_64.p521v.combConsts Spec.Ecdsa.P521.scratchWords)

/-- `verifyHashIfma_scrubbed.body` in a frame record of Go's shape. -/
theorem verifyHashIfma_scrubbed :
    VerifiedScrubbed X86_64.target (Impl.Ecdsa.X86_64.VerifyHash.Fn.verifyHashEvex Spec.Ecdsa.P521.inst.curve.len true Impl.Ecdsa.Verify.X86_64.jointVerifyP521Ifma 120)
      (Spec.Ecdsa.P521.verifyHashApi.contract (X86_64.abi.withConsts Impl.P521.X86_64.p521v.combConsts) (120 + 16)) 32 :=
  VG.X86_64.goFramed_scrubKs (c := Impl.Ecdsa.X86_64.VerifyHash.verifyHash Spec.Ecdsa.P521.inst.curve.len true jointVerifyP521Ifma) (n := 120) (verifyHashIfma_scrubbed.body ‹_› ‹_› ‹_› ‹_› ‹_›)
    ((VG.Proof.EcKey.X86_64.Scrub.verifyHashOut_consts 120 Spec.Ecdsa.P521.inst Impl.P521.X86_64.p521v.combConsts Spec.Ecdsa.P521.scratchWords)) (verifyHashIfma_codeSp) (by lit_decide) (Nat.le_refl _) (by lit_decide)
    (hsat := by exact VG.X86_64.sat_constsOf [] (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by first | trivial | (rw [Curry.apply_const]; trivial)))

omit hL hT hI hO hII in
theorem verifyHashIfma_spSafe : (Impl.Ecdsa.X86_64.VerifyHash.Fn.verifyHashEvex Spec.Ecdsa.P521.inst.curve.len true Impl.Ecdsa.Verify.X86_64.jointVerifyP521Ifma 120).all (fun i => !VG.X86_64.isa.writesSp i) = true := by
  unfold Impl.Ecdsa.X86_64.VerifyHash.Fn.verifyHashEvex
  refine VG.X86_64.goFramed_spSafe ?_
  unfold Impl.Ecdsa.X86_64.VerifyHash.Fn.verifyHashEvex.body
  exact X86_64.Scrub.scrubKs_spSafe verifyHashIfma_codeSp

end

/-! ## In vectors without ADX

The verifier in AVX2 for CPUs without ADX (`jointVerifyP521Avx2NoAdx`): the proofs above, for the baseline's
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
  refine WP.mono (pPow_ok (c := p521v) (p521v_ok hI).toBaseCfgOk hs hM hB) fun t ⟨k, U, l, v⟩ => ?_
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

theorem jw_checks : Fe48.X86_64.P521.Avx2.JChecks (digitsAt publicJoint) p521v.MP' p521v.pPow where
  copy := VG.Taint.constantTime (A := taint) (Taint.ofRegs [.rdi]) (fun _ _ _ _ h => h) (by taint_decide)
  tab := VG.Taint.constantTime (A := taint) (Taint.ofRegs [.rdi]) (fun _ _ _ _ h => h) (by taint_decide)
  init := VG.Taint.constantTime (A := taint) (Taint.ofRegs [.rdi]) (fun _ _ _ _ h => h) (by taint_decide)
  head := VG.Taint.constantTime (A := taint) (Taint.ofRegs [.rdi, .r10, .rbx]) (fun _ _ _ _ h => h) (by taint_decide)
  qRead := VG.Taint.constantTime (A := taint) (Taint.ofRegs [.rdi, .rbx]) (fun _ _ _ _ h => h) (by taint_decide)
  qBody := VG.Taint.constantTime (A := taint) (Taint.ofRegs [.rdi, .r10, .r8, .r15]) (fun _ _ _ _ h => h) (by taint_decide)
  gRead := VG.Taint.constantTime (A := taint) (Taint.ofRegs [.rdi, .rbx]) (fun _ _ _ _ h => h) (by taint_decide)
  gBody := VG.Taint.constantTime (A := taintSym ["VG_P521_GTAB"]) (Taint.ofRegs [.rdi, .r10, .r8, .r15]) (fun _ _ _ _ h => h) (by taint_decide)
  test := VG.Taint.constantTime (A := taint) (Taint.ofRegs [.rbx]) (fun _ _ _ _ h => h) (by taint_decide)
  out := VG.Taint.constantTime (A := taint) (Taint.ofRegs [.rdi, .r10]) (fun _ _ _ _ h => h) (by taint_decide)
  back := VG.Taint.constantTime (A := taint) (Taint.ofRegs [.rdi]) (fun _ _ _ _ h => h) (by taint_decide)

theorem jw_prepG : JointPrepGChecks (digitsAt publicJoint) 3016 := P521.jw_prepG

theorem jw_prepQ : JointPrepQChecks (digitsAt publicJoint) 3088 := P521.jw_prepQ

section
variable (hL : Law Spec.P521.curve)
    (hT : CombOkW Spec.P521.curve 9 1 Impl.P521.p521G9 Impl.P521.p521G9Start)
    (hI : InvSounds) (hO : PrimeOrder Spec.P521.curve)

theorem jw_gtab {s₀ s : State} {g : Reg → BitVec 64} (hp : VPre p521v s₀) (h : Mid p521v s₀ (s₀.gpr .rcx) g s)
    (hW : (⟨s₀.gpr .rcx, 16384⟩ : Region) ∈ s₀.wr) :
    GTab publicJoint (s₀.gpr .rcx) (s₀.syms p521GTab.tsym) 16384 s := by
  refine gtab_ofS (ws := p521GW) (by rw [p521v_combConsts]; exact List.mem_singleton.mpr rfl) ?_ hp h hW
  rw [p521GW_length]
  decide

include hL

theorem jw_start {s₀ s : State} {g : Reg → BitVec 64} (hs : verifyX86_64.pre s₀) (h : Mid p521v s₀ (s₀.gpr .rcx) g s)
    (hG : JointGTable p521v publicJoint p521GTab 1) (hc : BaseCfgOk p521v) :
    JS publicJoint (s₀.gpr .rcx) (s₀.syms p521GTab.tsym) 2512 2584 (sv p521v (s₀.gpr .rcx) s U)
      (sv p521v (s₀.gpr .rcx) s V) (jointCombRow hc hL hG) (tmv Cv publicJoint.K.M.n (s₀.gpr .rcx) s) s :=
  ⟨⟨Inv.widenS (jointMid_field hc rfl (by decide +kernel) h) (by rw [h.wr]; exact wr16 hs) (fit16 hs) (by decide),
    jointMid_generatorS hc hL hG rfl (pre_of hs) h (wr16 hs), rfl, rfl, jw_gtab (pre_of hs) h (wr16 hs)⟩, h.scr⟩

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
  have fieldT := Inv.widenS fields.2 (by rw [ht.wr, base]; exact wr16 pt) (fit16 ps) (by decide)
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
  have genT : JointGenerator publicJoint p521v.C (s₀.gpr .rcx) (s₀.syms p521GTab.tsym) 16384 (jointCombRow hc hL hG) t := by
    rw [base, pub.sym]
    exact jointMid_generatorS hc hL hG rfl (pre_of pt) ht (wr16 pt)
  have tabT : GTab publicJoint (s₀.gpr .rcx) (s₀.syms p521GTab.tsym) 16384 t := by
    rw [base, pub.sym]
    exact jw_gtab (pre_of pt) ht (wr16 pt)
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

open VG.Impl.Ecdsa.Verify.X86_64 (jointVerifyP521Avx2NoAdx)

/-- `jointVerifyP521Avx2NoAdx` without its displacements, as a literal of shared blocks. -/
def erased : Prog isa := Code.erase jointVerifyP521Avx2NoAdx

materialize_shared erased

theorem code_ok : jointVerifyP521Avx2NoAdx.InlineOkN 4 = true :=
  Code.inlineOkN_of_erase (show erased.InlineOkN 4 = true by lit_decide)

theorem code_all : (jointVerifyP521Avx2NoAdx.joinCallsTo "vg_divsteps14").inlineAll = (Impl.Ecdsa.Verify.X86_64.Cfg.jointVerifyU p521v pointsI true).inline := by
  kernel_rfl

theorem code_rsp : jointVerifyP521Avx2NoAdx.allInstrs (fun i => !Taint.clobbers i .rsp && !Taint.clobbers i .rbp && !loadsMxcsr i) = true :=
  Code.rspMxcsr_of_erase (show erased.allInstrs _ = true by lit_decide)

section
variable (hL : Law Spec.P521.curve)
    (hT : CombOkW Spec.P521.curve 9 1 Impl.P521.p521G9 Impl.P521.p521G9Start)
    (hI : InvSounds) (hO : PrimeOrder Spec.P521.curve)
include hL hT hI hO

theorem verify_ct :
    ConstantTime isa verifyX86_64.pre verifyX86_64.pub (Impl.Ecdsa.Verify.X86_64.Cfg.jointVerifyU p521v pointsI true).inline :=
  fun _ _ _ _ _ _ pre₁ pre₂ pub e₁ e₂ =>
    public_ct hL hT hI hO _ _ _ _ _ _ pre₁ pre₂ (jointPublic_of_spec pub) e₁ e₂

theorem verified : Verified X86_64.target jointVerifyP521Avx2NoAdx (spec 32) :=
  verified_narrow (fun _ h => Sig.pre_stack0_le h) ⟨satState, sat_spec32⟩ <|
    Verified.of_inlineAll (k₀ := verifyX86_64) code_ok (by decide)
      (fun s hs => by
        exact verify_abi_of_wp hs (WP.same (SameRuns.of_joinCallsTo code_all) (verify_ok hL hT hI hO hs))
          (Code.allInstrs_inlineAll code_rsp) (Code.noCalls_inlineAll code_ok))
      (ConstantTime.of_same (SameRuns.of_joinCallsTo code_all)
        (fun s hs => let ⟨t, s', he, _⟩ := verify_ok hL hT hI hO hs; ⟨t, s', he⟩)
        (verify_ct hL hT hI hO))
      (wide_implies (fun _ h => Sig.pre_stack0_le h) ⟨satState, sat_spec32⟩)
      (wide_clear (fun _ h => Sig.pre_stack0_le h) (fun _ h => Sig.clearN_of_pre_consts (d := 3) h) fun _ => rfl)
      (fun _ _ _ _ _ hp => hp) fun _ _ _ _ hp => rsp_of_pub hp

/-- `vg_ecdsa_p521_verify_avx2` without ADX, taking the hash function's output. -/
theorem verifyHash_verified : Verified X86_64.target
    (Impl.Ecdsa.X86_64.VerifyHash.verifyHash Spec.Ecdsa.P521.inst.curve.len true jointVerifyP521Avx2NoAdx)
    (Spec.Ecdsa.P521.inst.verifyHashContract (X86_64.abi.withConsts p521v.combConsts) 120
      Spec.Ecdsa.P521.scratchWords) :=
  Hash.verifyHash_verified_cons Proof.Ecdsa.Verify.p521_len (by decide) (verified hL hT hI hO)
    (Code.all_of_spTest (by lit_decide)) (by lit_decide) (by taint_decide) ⟨_, sat_hash32⟩

omit hL hT hI hO in
theorem verifyHash_codeSp : (Impl.Ecdsa.X86_64.VerifyHash.verifyHash Spec.Ecdsa.P521.inst.curve.len true jointVerifyP521Avx2NoAdx).all (fun i => !VG.X86_64.isa.writesSp i) = true := by
  sp_safe

/-- `vg_ecdsa_p521_verify_avx2` without ADX as emitted (`Impl.Ecdsa.X86_64.VerifyHash.Fn.verifyHashAvx`), its cleanup
included, meets its contract in constant time and returns without secret residue. -/
theorem verifyHashAvx2_scrubbed.body :
    VerifiedScrubbed X86_64.target (Impl.Ecdsa.X86_64.VerifyHash.Fn.verifyHashAvx.body Spec.Ecdsa.P521.inst.curve.len true Impl.Ecdsa.Verify.X86_64.jointVerifyP521Avx2NoAdx 120) (Spec.Ecdsa.P521.verifyHashApi.contract (X86_64.abi.withConsts Impl.P521.X86_64.p521v.combConsts) 120) 32 :=
  X86_64.Scrub.verifiedScrubbedAll (api := Spec.Ecdsa.P521.verifyHashApi)
    { code := Impl.Ecdsa.X86_64.VerifyHash.verifyHash Spec.Ecdsa.P521.inst.curve.len true jointVerifyP521Avx2NoAdx
      stack := 120
      verified := verifyHash_verified hL hT hI hO
      spSafe := verifyHash_codeSp } .avx (VG.Proof.EcKey.X86_64.Scrub.verifyHashOut_consts 120 Spec.Ecdsa.P521.inst Impl.P521.X86_64.p521v.combConsts Spec.Ecdsa.P521.scratchWords)

/-- `verifyHashAvx2_scrubbed.body` in a frame record of Go's shape. -/
theorem verifyHashAvx2_scrubbed :
    VerifiedScrubbed X86_64.target (Impl.Ecdsa.X86_64.VerifyHash.Fn.verifyHashAvx Spec.Ecdsa.P521.inst.curve.len true Impl.Ecdsa.Verify.X86_64.jointVerifyP521Avx2NoAdx 120)
      (Spec.Ecdsa.P521.verifyHashApi.contract (X86_64.abi.withConsts Impl.P521.X86_64.p521v.combConsts) (120 + 16)) 32 :=
  VG.X86_64.goFramed_scrubKs (c := Impl.Ecdsa.X86_64.VerifyHash.verifyHash Spec.Ecdsa.P521.inst.curve.len true jointVerifyP521Avx2NoAdx) (n := 120) (verifyHashAvx2_scrubbed.body ‹_› ‹_› ‹_› ‹_›)
    ((VG.Proof.EcKey.X86_64.Scrub.verifyHashOut_consts 120 Spec.Ecdsa.P521.inst Impl.P521.X86_64.p521v.combConsts Spec.Ecdsa.P521.scratchWords)) (verifyHash_codeSp) (by lit_decide) (Nat.le_refl _) (by lit_decide)
    (hsat := by exact VG.X86_64.sat_constsOf [] (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by first | trivial | (rw [Curry.apply_const]; trivial)))

omit hL hT hI hO in
theorem verifyHashAvx2_spSafe : (Impl.Ecdsa.X86_64.VerifyHash.Fn.verifyHashAvx Spec.Ecdsa.P521.inst.curve.len true Impl.Ecdsa.Verify.X86_64.jointVerifyP521Avx2NoAdx 120).all (fun i => !VG.X86_64.isa.writesSp i) = true := by
  unfold Impl.Ecdsa.X86_64.VerifyHash.Fn.verifyHashAvx
  refine VG.X86_64.goFramed_spSafe ?_
  unfold Impl.Ecdsa.X86_64.VerifyHash.Fn.verifyHashAvx.body
  exact X86_64.Scrub.scrubKs_spSafe verifyHash_codeSp

end

end NoAdx

end VG.Proof.Ecdsa.Verify.X86_64.P521
