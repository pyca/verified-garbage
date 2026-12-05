module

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
open VG.Impl.Ecdsa.Verify.X86_64 (U V)
open VG.Impl.P521.X86_64 VG.Proof.P521.X86_64
open VG.Impl.Fe48.X86_64.P521 (digitsAt)
open VG.Proof.Fe48.X86_64 (JSt JFin GTab)
open VG.Proof.Fe48.X86_64.P521 (JWLay Cv WinOk)

variable {A : Impl.Fe48.X86_64.Vec}

/-- The other method's code, where the vectors leave `Z` zero. -/
abbrev winAdx : Prog isa := Impl.Ecdsa.Verify.X86_64.Cfg.jointPoints p521x publicJointAdx Impl.Ecdsa.Verify.X86_64.jointDoubleP521Adx

/-- The points' code, with its calls inlined but those of the products. -/
def points521VecI (A : Impl.Fe48.X86_64.Vec) : Prog isa :=
  match A with
  | .ifma => Impl.Fe48.X86_64.P521.jwindow publicJointAdx p521x.MP' p521x.pPow 2512 2584 3016 3088 winAdx
  | .avx2 => Impl.Fe48.X86_64.P521.Avx2.jwindow publicJointAdx p521x.MP' p521x.pPow 2512 2584 3016 3088 winAdx

attribute [local irreducible] VG.Spec.P521.p

/-- The modulus that may have its products written out (`Cfg.MH`), as the one whose products are calls. -/
theorem modOkW_MP {c : Cfg} {size m : Nat} {mem : Mem} {base : Addr} (h : ModOkW c.MH size m mem base) : ModOkW c.MP' size m mem base :=
  modOkW_of (M := c.MH) (M' := c.MP') rfl rfl rfl rfl (fun _ h => h) h

/-- The working space. -/
theorem jw_lay : JWLay publicJointAdx p521x.MP' where
  n := rfl
  mp := Ecdh.X86_64.P521.mp
  mod := modOkW_MP (c := p521x)
  mo := rfl
  ro := by decide +kernel
  pt := ⟨rfl, rfl, rfl⟩
  res := ⟨rfl, rfl, rfl⟩
  jl := { n := rfl, g7 := rfl, ap := { live := by decide +kernel, mo := by decide +kernel, bits := by decide +kernel, sz := by decide +kernel }, sc := by decide +kernel }
  prep := by constructor <;> decide +kernel
  rng := by decide +kernel
  naf := joint_adx_naf_layout.lay

theorem jw_frame : FrameLayout p521x (Fe48.X86_64.P521.jwW ++ jointRanges publicJointAdx) := by
  constructor
  · unfold VG.Proof.Ecdsa.X86_64.FixedOk
    decide +kernel
  · decide +kernel
  · decide +kernel

/-- The taint checks of the loop in vectors and what is around it. -/
theorem jw_checks : Fe48.X86_64.P521.JChecks (digitsAt publicJointAdx) p521x.MP' p521x.pPow where
  copy := VG.Taint.constantTime (A := taint) (Taint.ofRegs [.rdi]) (fun _ _ _ _ h => h) (by taint_decide)
  tab := VG.Taint.constantTime (A := taint) (Taint.ofRegs [.rdi]) (fun _ _ _ _ h => h) (by taint_decide)
  init := VG.Taint.constantTime (A := taint) (Taint.ofRegs [.rdi]) (fun _ _ _ _ h => h) (by taint_decide)
  head := VG.Taint.constantTime (A := taint) (Taint.ofRegs [.rdi, .r10, .rbx]) (fun _ _ _ _ h => h) (by taint_decide)
  qRead := VG.Taint.constantTime (A := taint) (Taint.ofRegs [.rdi, .rbx]) (fun _ _ _ _ h => h) (by taint_decide)
  qBody := VG.Taint.constantTime (A := taint) (Taint.ofRegs [.rdi, .r10, .r8, .r15]) (fun _ _ _ _ h => h) (by taint_decide)
  gRead := VG.Taint.constantTime (A := taint) (Taint.ofRegs [.rdi, .rbx]) (fun _ _ _ _ h => h) (by taint_decide)
  gBody := VG.Taint.constantTime (A := taintSym ["VG_P521_COMB"]) (Taint.ofRegs [.rdi, .r10, .r8, .r15]) (fun _ _ _ _ h => h) (by taint_decide)
  test := VG.Taint.constantTime (A := taint) (Taint.ofRegs [.rbx]) (fun _ _ _ _ h => h) (by taint_decide)
  out := VG.Taint.constantTime (A := taint) (Taint.ofRegs [.rdi, .r10]) (fun _ _ _ _ h => h) (by taint_decide)
  back := VG.Taint.constantTime (A := taint) (Taint.ofRegs [.rdi]) (fun _ _ _ _ h => h) (by taint_decide)

theorem jw_checks_avx2 : Fe48.X86_64.P521.Avx2.JChecks (digitsAt publicJointAdx) p521x.MP' p521x.pPow where
  copy := VG.Taint.constantTime (A := taint) (Taint.ofRegs [.rdi]) (fun _ _ _ _ h => h) (by taint_decide)
  tab := VG.Taint.constantTime (A := taint) (Taint.ofRegs [.rdi]) (fun _ _ _ _ h => h) (by taint_decide)
  init := VG.Taint.constantTime (A := taint) (Taint.ofRegs [.rdi]) (fun _ _ _ _ h => h) (by taint_decide)
  head := VG.Taint.constantTime (A := taint) (Taint.ofRegs [.rdi, .r10, .rbx]) (fun _ _ _ _ h => h) (by taint_decide)
  qRead := VG.Taint.constantTime (A := taint) (Taint.ofRegs [.rdi, .rbx]) (fun _ _ _ _ h => h) (by taint_decide)
  qBody := VG.Taint.constantTime (A := taint) (Taint.ofRegs [.rdi, .r10, .r8, .r15]) (fun _ _ _ _ h => h) (by taint_decide)
  gRead := VG.Taint.constantTime (A := taint) (Taint.ofRegs [.rdi, .rbx]) (fun _ _ _ _ h => h) (by taint_decide)
  gBody := VG.Taint.constantTime (A := taintSym ["VG_P521_COMB"]) (Taint.ofRegs [.rdi, .r10, .r8, .r15]) (fun _ _ _ _ h => h) (by taint_decide)
  test := VG.Taint.constantTime (A := taint) (Taint.ofRegs [.rbx]) (fun _ _ _ _ h => h) (by taint_decide)
  out := VG.Taint.constantTime (A := taint) (Taint.ofRegs [.rdi, .r10]) (fun _ _ _ _ h => h) (by taint_decide)
  back := VG.Taint.constantTime (A := taint) (Taint.ofRegs [.rdi]) (fun _ _ _ _ h => h) (by taint_decide)

/-- The checks of the generator's recoding. -/
theorem jw_prepG : JointPrepGChecks (digitsAt publicJointAdx) 3016 := by
  show FastPrepChecks 9 3016 1072 7
  constructor
  · exact VG.Taint.constantTime (A := taint) (Taint.ofRegs [.rdi]) (fun _ _ _ _ h => h) (by taint_decide)
  · exact VG.Taint.constantTime (A := taint) (Taint.ofRegs (nafPrepPublicN 9)) (fun _ _ _ _ h => h) (by taint_decide)

/-- The checks of the recoding of `Q`'s scalar. -/
theorem jw_prepQ : JointPrepQChecks (digitsAt publicJointAdx) 3088 := by
  show FastPrepChecks 9 3088 1656 5
  constructor
  · exact VG.Taint.constantTime (A := taint) (Taint.ofRegs [.rdi]) (fun _ _ _ _ h => h) (by taint_decide)
  · exact VG.Taint.constantTime (A := taint) (Taint.ofRegs (nafPrepPublicN 9)) (fun _ _ _ _ h => h) (by taint_decide)

theorem n_lt521 : p521x.C.n < 2 ^ 521 := by decide +kernel

section
variable (hL : Law Spec.P521.curve)
    (hT : CombOkW Spec.P521.curve 7 75 Impl.P521.p521Comb75 Impl.P521.p521Comb75Start)
    (hI : InvSounds) (hO : PrimeOrder Spec.P521.curve)

/-- The generator's table, from what the calling convention gives of it. -/
theorem jw_gtab {s₀ s : State} {g : Reg → BitVec 64} (hp : VPre p521x s₀) (h : Mid p521x s₀ (s₀.gpr .rcx) g s) :
    GTab publicJointAdx (s₀.gpr .rcx) (s₀.syms p521Table.tsym) size s := by
  refine gtab_of (ws := p521W) (by rw [p521x_combConsts]; exact List.mem_singleton.mpr rfl) ?_ hp h
  rw [p521W_length]
  decide

include hL

/-- What the points' code starts from. -/
theorem jw_start {s₀ s : State} {g : Reg → BitVec 64} (hp : VPre p521x s₀) (h : Mid p521x s₀ (s₀.gpr .rcx) g s)
    (hG : JointGTable p521x publicJointAdx p521Table 75) (hc : BaseCfgOk p521x) :
    JSt publicJointAdx (s₀.gpr .rcx) (s₀.syms p521Table.tsym) size 2512 2584 (sv p521x (s₀.gpr .rcx) s U)
      (sv p521x (s₀.gpr .rcx) s V) (jointCombRow hc hL hG) (tmv Cv publicJointAdx.K.M.n (s₀.gpr .rcx) s) s :=
  ⟨jointMid_field hc rfl (by decide +kernel) h, jointMid_generator hc hL hG rfl hp h, rfl, rfl, jw_gtab hp h⟩

include hI

/-- The other method, from where the code in vectors starts. -/
theorem win_ok {base T : Addr} {u v : Nat} {Q : Point Cv} {row : JointGeneratorRow publicJointAdx.K.M.n Cv (G Cv) (jointGTop publicJointAdx)}
    {E : Nat → Fe Cv} (hQ : onCurve Cv Q = true) (hQp : Fe48.X86_64.JPt publicJointAdx E Q)
    (hu : u < 2 ^ Joint.sbits publicJointAdx) (hv : v < 2 ^ Joint.sbits publicJointAdx) :
    WinOk publicJointAdx base T u v Q row E (jointRanges publicJointAdx) winAdx.inline := by
  intro s h
  have hcc := p521x_ok hI
  have hc := hcc.toBaseCfgOk
  have hm : UnitMod p521x.C.p (2 ^ (64 * publicJointAdx.K.M.n)) := unitMod_pow_two hc.p_odd _
  have hone : publicJointAdx.K.one < p521x.C.p := Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne p521x.C.p))
  have honeval : toM p521x.C.p (2 ^ (64 * publicJointAdx.K.M.n)) publicJointAdx.K.one = 1 := toM_mont_one hc rfl
  refine WP.mono (jointMul_ok joint_adx_add_layout joint_adx_init_layout joint_adx_prep_layout hm hL (hcc.jdbl hL) (joint_adx_doubler hcc hL) hone honeval
    hc.onG hQ hQp.inv hQp.one hQp.zero (fun h => absurd h (by decide)) hu hv h.field h.gen h.u h.v) fun t ⟨ct, _, _, _, ut⟩ => ⟨⟨ct.field.scr, ?_, ?_, ct.point⟩, ut⟩
  · exact ct.field.lt _ (jointLive_R _ _ (by simp [jacCoords]))
  · exact ct.field.lt _ (jointLive_R _ _ (by simp [jacCoords]))

/-- The other method's timing. -/
theorem win_relCT {base T : Addr} {u v : Nat} {Q : Point Cv} {row : JointGeneratorRow publicJointAdx.K.M.n Cv (G Cv) (jointGTop publicJointAdx)}
    {E : Nat → Fe Cv} (hQ : onCurve Cv Q = true) (hQp : Fe48.X86_64.JPt publicJointAdx E Q)
    (hu : u < 2 ^ Joint.sbits publicJointAdx) (hv : v < 2 ^ Joint.sbits publicJointAdx) :
    RelCT isa (fun s t => JSt publicJointAdx base T 8192 2512 2584 u v row E s ∧ JSt publicJointAdx base T 8192 2512 2584 u v row E t) winAdx.inline
      fun s t => s.gpr .rdi = base ∧ t.gpr .rdi = base := by
  have hcc := p521x_ok hI
  have hc := hcc.toBaseCfgOk
  have hm : UnitMod p521x.C.p (2 ^ (64 * publicJointAdx.K.M.n)) := unitMod_pow_two hc.p_odd _
  have hone : publicJointAdx.K.one < p521x.C.p := Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne p521x.C.p))
  have honeval : toM p521x.C.p (2 ^ (64 * publicJointAdx.K.M.n)) publicJointAdx.K.one = 1 := toM_mont_one hc rfl
  have checks := joint_adx_mul_checks
  refine (jointMul_relCT (base := base) (T := T) (row := row) (E := E) joint_adx_add_layout joint_adx_init_layout joint_adx_prep_layout hm hL (hcc.jdbl hL)
    (joint_adx_doubler hcc hL) hone honeval hc.onG hQ hQp.inv hQp.one hQp.zero (fun h => absurd h (by decide)) hu hv checks.cached checks.fixed
    checks.table checks.cache checks.seed checks.counter checks.prepG checks.prepQ).mono (fun s t h => ?_) (fun s t h => ?_)
  · exact ⟨⟨h.1.field, h.2.field⟩, h.1.gen, h.2.gen, h.1.u, h.1.v, h.2.u, h.2.v⟩
  · exact ⟨h.2.1.field.scr.rdi, h.2.2.1.field.scr.rdi⟩

include hT hO

/-- `R = [u]G + [v]Q` from the verifier's scalars. -/
theorem points521_ok {s₀ s : State} {g : Reg → BitVec 64} (hp : VPre p521x s₀)
    (h : Mid p521x s₀ (s₀.gpr .rcx) g s) {Q : Point p521x.C} (hQ : onCurve p521x.C Q = true)
    (hq : Rep p521x.C (tmv p521x.C p521x.n (s₀.gpr .rcx) s (p521x.sl PX))
      (tmv p521x.C p521x.n (s₀.gpr .rcx) s (p521x.sl PY)) (tmv p521x.C p521x.n (s₀.gpr .rcx) s (p521x.sl ONEP)) Q) :
    WP isa (points521VecI A).inline s (JointPointsPost p521x s₀ s g Q) := by
  have hcc := p521x_ok hI
  have hc := hcc.toBaseCfgOk
  have hG : JointGTable p521x publicJointAdx p521Table 75 := .ofComb rfl hT (by decide) (by decide) rfl
  have nlt : p521x.C.n < 2 ^ Joint.sbits publicJointAdx := by decide +kernel
  have mp := mid_pt (j := publicJointAdx) hc hL rfl h hq
  have st := jw_start hL hp h hG hc
  have hw := win_ok hL hI (base := s₀.gpr .rcx) (T := s₀.syms p521Table.tsym) (row := jointCombRow hc hL hG) hQ mp (Nat.lt_trans h.u_lt nlt) (Nat.lt_trans h.v_lt nlt)
  have ul := Nat.lt_trans h.u_lt n_lt521
  have vl := Nat.lt_trans h.v_lt n_lt521
  cases A
  · rw [points521VecI, Fe48.X86_64.P521.jwindow_inline]
    refine WP.mono (Fe48.X86_64.P521.jwI_ok jw_lay hL hcc.am3 hO (by decide +kernel) (by decide +kernel) hc.onG hQ ul vl mp (Ecdh.X86_64.P521.invOk hI _) hw st)
      fun t ⟨ft, ut⟩ => ?_
    exact jfin_post hc rfl jw_frame h ft ut
  · rw [points521VecI, Fe48.X86_64.P521.Avx2.jwindow_inline]
    refine WP.mono (Fe48.X86_64.P521.Avx2.jwI_ok jw_lay hL hcc.am3 hO (by decide +kernel) (by decide +kernel) hc.onG hQ ul vl mp (Ecdh.X86_64.P521.invOk hI _) hw st)
      fun t ⟨ft, ut⟩ => ?_
    exact jfin_post hc rfl jw_frame h ft ut

/-- `jwindow` leaks only the public verification inputs. -/
theorem points521_relCT {s₀ t₀ : State} (ps : VPre p521x s₀) (pt : VPre p521x t₀)
    (pub : JointPublic p521x p521Table s₀ t₀) :
    RelCT isa (fun s t => (∃ g, Mid p521x s₀ (s₀.gpr .rcx) g s) ∧ (∃ h, Mid p521x t₀ (t₀.gpr .rcx) h t))
      (points521VecI A).inline (fun s t => X86_64.Taint.Agree (Taint.ofRegs [.rdi]) s t) := by
  intro s t ls lt s' t' ⟨⟨g, hs⟩, ⟨h, ht⟩⟩ es et
  have hcc := p521x_ok hI
  have hc := hcc.toBaseCfgOk
  have hG : JointGTable p521x publicJointAdx p521Table 75 := .ofComb rfl hT (by decide) (by decide) rfl
  have nlt : p521x.C.n < 2 ^ Joint.sbits publicJointAdx := by decide +kernel
  have base : s₀.gpr .rcx = t₀.gpr .rcx := pub.regs.rf.1 .rcx (by decide)
  have ht' : Mid p521x t₀ (s₀.gpr .rcx) h t := by rw [base]; exact ht
  have fields := jointMid_field_pair (j := publicJointAdx) hc rfl (by decide +kernel) pub hs ht'
  have one := (consts_tmv hc hs.fixed).2.2
  let Q := peerPt p521x (s₀.mem (s₀.gpr .rdi) = 4) (keyX p521x s₀) (keyY p521x s₀)
  have hQ : onCurve p521x.C Q = true := peerPt_onCurve hc _ _ _
  have rep : Rep p521x.C (tmv p521x.C p521x.n (s₀.gpr .rcx) s (p521x.sl PX))
      (tmv p521x.C p521x.n (s₀.gpr .rcx) s (p521x.sl PY))
      (tmv p521x.C p521x.n (s₀.gpr .rcx) s (p521x.sl ONEP)) Q := by
    rw [one]
    exact peerPt_rep hL _ _ _ hs.px hs.py
  have js := jw_start hL ps hs hG hc
  have u : sv p521x (s₀.gpr .rcx) t U = sv p521x (s₀.gpr .rcx) s U :=
    (mid_publicU ht').trans (pub.u.symm.trans (mid_publicU hs).symm)
  have v : sv p521x (s₀.gpr .rcx) t V = sv p521x (s₀.gpr .rcx) s V :=
    (mid_publicV ht').trans (pub.v.symm.trans (mid_publicV hs).symm)
  have genT : JointGenerator publicJointAdx p521x.C (s₀.gpr .rcx) (s₀.syms p521Table.tsym) size (jointCombRow hc hL hG) t := by
    rw [base, pub.sym]
    exact jointMid_generator hc hL hG rfl pt ht
  have tabT : GTab publicJointAdx (s₀.gpr .rcx) (s₀.syms p521Table.tsym) size t := by
    rw [base, pub.sym]
    exact jw_gtab pt ht
  have mp := mid_pt (j := publicJointAdx) hc hL rfl hs rep
  have hw := win_relCT hL hI (base := s₀.gpr .rcx) (T := s₀.syms p521Table.tsym) (row := jointCombRow hc hL hG) hQ mp (Nat.lt_trans hs.u_lt nlt) (Nat.lt_trans hs.v_lt nlt)
  have key : ls = lt ∧ s'.gpr .rdi = s₀.gpr .rcx ∧ t'.gpr .rdi = s₀.gpr .rcx := by
    cases A
    · rw [points521VecI, Fe48.X86_64.P521.jwindow_inline] at es et
      exact Fe48.X86_64.P521.jwI_relCT jw_lay hL hcc.am3 hO (by decide +kernel) (by decide +kernel) hQ mp
        (Ecdh.X86_64.P521.invOk hI _) jw_checks jw_prepG jw_prepQ hw _ _ _ _ _ _ ⟨js, ⟨fields.2, genT, u, v, tabT⟩⟩ es et
    · rw [points521VecI, Fe48.X86_64.P521.Avx2.jwindow_inline] at es et
      exact Fe48.X86_64.P521.Avx2.jwI_relCT jw_lay hL hcc.am3 hO (by decide +kernel) (by decide +kernel) hQ mp
        (Ecdh.X86_64.P521.invOk hI _) jw_checks_avx2 jw_prepG jw_prepQ hw _ _ _ _ _ _ ⟨js, ⟨fields.2, genT, u, v, tabT⟩⟩ es et
  obtain ⟨trace, post⟩ := key
  refine ⟨trace, Taint.agree_ofRegs fun r hr => ?_⟩
  rw [List.mem_singleton] at hr; subst hr
  exact post.1.trans post.2.symm

/-- The joint verifier with `jwindow` is constant time between runs from the same public inputs. -/
theorem jointVerify_p521_vec_public_ct :
    ConstantTime isa (VPre p521x) (JointPublic p521x p521Table) (Impl.Ecdsa.Verify.X86_64.Cfg.jointVerifyU p521x (points521VecI A)).inline := by
  refine jointVerifyWith_ct_of_points (p521x_ok hI) joint_adx_before_ct ?_ joint_adx_after_ct
  intro s₀ t₀ ps pt pub
  exact points521_relCT hL hT hI hO ps pt pub

/-- The joint verifier with `jwindow` meets the verifier's functional specification. -/
theorem jointVerify_p521_vec_ok {s : State} (hp : VPre p521x s) :
    WP isa (Impl.Ecdsa.Verify.X86_64.Cfg.jointVerifyU p521x (points521VecI A)).inline s fun t =>
      (∀ r ∈ Cfg.saved.map Prod.fst, t.gpr r = s.gpr r) ∧ VPost p521x s t := by
  refine jointVerifyWith_ok (p521x_ok hI).toBaseCfgOk hL rfl (by decide +kernel) (by decide +kernel) hp ?_
  intro a g hM Q hQ hRep
  exact points521_ok hL hT hI hO hp hM hQ hRep

end

/-! ## `Verified` -/

open VG.Impl.Ecdsa.Verify.X86_64 (jointVerifyP521Ifma jointVerifyP521Avx2)

/-- `jointVerifyP521Ifma` without its displacements, as a literal of shared blocks. -/
def jointVerifyP521IfmaErased : Prog isa := Code.erase jointVerifyP521Ifma

materialize_shared jointVerifyP521IfmaErased

/-- `jointVerifyP521Avx2` without its displacements, as a literal of shared blocks. -/
def jointVerifyP521Avx2Erased : Prog isa := Code.erase jointVerifyP521Avx2

materialize_shared jointVerifyP521Avx2Erased

/-- The code the proofs run, with every call inlined. -/
abbrev jointVerifyP521VecF (A : Impl.Fe48.X86_64.Vec) : Prog isa := Impl.Ecdsa.Verify.X86_64.Cfg.jointVerifyU p521x (points521VecI A)

/-- What the proof of `Verified` needs of a verifier's code. -/
structure VecCode (A : Impl.Fe48.X86_64.Vec) (core : Prog isa) : Prop where
  ok : core.InlineOkN 3 = true
  all : core.inlineAll = (jointVerifyP521VecF A).inline
  rsp : core.allInstrs (fun i => !Taint.clobbers i .rsp && !loadsMxcsr i) = true

theorem vecCode_ifma : VecCode .ifma jointVerifyP521Ifma where
  ok := Code.inlineOkN_of_erase (show jointVerifyP521IfmaErased.InlineOkN 3 = true by lit_decide)
  all := by kernel_rfl
  rsp := Code.rspMxcsr_of_erase (show jointVerifyP521IfmaErased.allInstrs _ = true by lit_decide)

theorem vecCode_avx2 : VecCode .avx2 jointVerifyP521Avx2 where
  ok := Code.inlineOkN_of_erase (show jointVerifyP521Avx2Erased.InlineOkN 3 = true by lit_decide)
  all := by kernel_rfl
  rsp := Code.rspMxcsr_of_erase (show jointVerifyP521Avx2Erased.allInstrs _ = true by lit_decide)

section
variable (hL : Law Spec.P521.curve)
    (hT : CombOkW Spec.P521.curve 7 75 Impl.P521.p521Comb75 Impl.P521.p521Comb75Start)
    (hI : InvSounds) (hO : PrimeOrder Spec.P521.curve)
include hL hT hI hO

theorem jointVerify_vec_ct :
    ConstantTime isa
      (Proof.Ecdsa.verifyContract Spec.Ecdsa.P521.inst (X86_64.abi.withConsts p521.combConsts)).pre
      (Proof.Ecdsa.verifyContract Spec.Ecdsa.P521.inst (X86_64.abi.withConsts p521.combConsts)).pub
      (jointVerifyP521VecF A).inline := by
  intro s₁ s₂ t₁ t₂ s₁' s₂' pre₁ pre₂ pub e₁ e₂
  exact jointVerify_p521_vec_public_ct hL hT hI hO _ _ _ _ _ _
    (pre_of_x (implies.pre _ pre₁)) (pre_of_x (implies.pre _ pre₂))
    (jointPublic_x (jointPublic_of_spec pub)) e₁ e₂

theorem jointVerify_verified_vec {core : Prog isa} (h : VecCode A core) : Verified X86_64.target core
    (Proof.Ecdsa.verifyContract Spec.Ecdsa.P521.inst (X86_64.abi.withConsts p521.combConsts) 24) :=
  Verified.of_inlineAll (k₀ := verifyK₀) h.ok (by decide)
    (fun s hs => by
      rw [h.all]
      exact verify_abi_of_wp (implies.pre _ hs) (jointVerify_p521_vec_ok hL hT hI hO (pre_of_x (implies.pre _ hs)))
        (by rw [← h.all]; exact Code.allInstrs_inlineAll h.rsp) (by rw [← h.all]; exact Code.noCalls_inlineAll h.ok))
    (by rw [h.all]; exact jointVerify_vec_ct hL hT hI hO) implies24
    (fun _ h => Sig.clearN_of_pre_consts (d := 2) h) (fun _ _ _ _ _ hp => hp)
    fun s₁ s₂ h₁ h₂ hp => (implies.pub s₁ s₂ (Sig.pre_stack0_le h₁) (Sig.pre_stack0_le h₂) hp).1

/-- `vg_ecdsa_p521_verify_ifma`, taking the hash function's output: `jointVerify_verified_vec`,
run on the `len` bytes of the hash (`verifyHash_verified_cons`). -/
theorem verifyHash_verified_ifma : Verified X86_64.target
    (Impl.Ecdsa.X86_64.VerifyHash.verifyHash Spec.Ecdsa.P521.inst.curve.len true jointVerifyP521Ifma)
    (Spec.Ecdsa.P521.inst.verifyHashContract (X86_64.abi.withConsts p521.combConsts) 112) :=
  Hash.verifyHash_verified_cons Proof.Ecdsa.Verify.p521_len (by decide) (jointVerify_verified_vec hL hT hI hO vecCode_ifma)
    (Code.all_of_spTest (by lit_decide)) (by lit_decide) (by taint_decide)
    (Hash.hashSat_cons (by decide) sat_spec24 (by decide) fun r hr => by
      simp only [satState, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl <;> exact Region.disjoint_of_sep (by decide))

omit hL hT hI hO in
theorem verifyHashIfma_codeSp : (Impl.Ecdsa.X86_64.VerifyHash.verifyHash Spec.Ecdsa.P521.inst.curve.len true jointVerifyP521Ifma).all (fun i => !VG.X86_64.isa.writesSp i) = true := by
  sp_safe

/-- `vg_ecdsa_p521_verify_ifma` as emitted (`Impl.Ecdsa.X86_64.VerifyHash.Fn.verifyHashEvex`), its cleanup included,
meets its contract in constant time and returns without secret residue. -/
theorem verifyHashIfma_scrubbed :
    VerifiedScrubbed X86_64.target (Impl.Ecdsa.X86_64.VerifyHash.Fn.verifyHashEvex Spec.Ecdsa.P521.inst.curve.len true Impl.Ecdsa.Verify.X86_64.jointVerifyP521Ifma 112)
      (Spec.Ecdsa.P521.verifyHashApi.contract (X86_64.abi.withConsts Impl.Ecdsa.X86_64.p521.combConsts) 112) 32 :=
  X86_64.Scrub.verifiedScrubbedAll (api := Spec.Ecdsa.P521.verifyHashApi)
    { code := Impl.Ecdsa.X86_64.VerifyHash.verifyHash Spec.Ecdsa.P521.inst.curve.len true jointVerifyP521Ifma
      stack := 112
      verified := verifyHash_verified_ifma hL hT hI hO
      spSafe := verifyHashIfma_codeSp } .evex (VG.Proof.EcKey.X86_64.Scrub.verifyHashOut_consts 112 Spec.Ecdsa.P521.inst Impl.Ecdsa.X86_64.p521.combConsts)

omit hL hT hI hO in
theorem verifyHashIfma_spSafe : (Impl.Ecdsa.X86_64.VerifyHash.Fn.verifyHashEvex Spec.Ecdsa.P521.inst.curve.len true Impl.Ecdsa.Verify.X86_64.jointVerifyP521Ifma 112).all (fun i => !VG.X86_64.isa.writesSp i) = true :=
  X86_64.Scrub.scrubKs_spSafe verifyHashIfma_codeSp

/-- `vg_ecdsa_p521_verify_avx2`, taking the hash function's output: `jointVerify_verified_vec`,
run on the `len` bytes of the hash (`verifyHash_verified_cons`). -/
theorem verifyHash_verified_avx2 : Verified X86_64.target
    (Impl.Ecdsa.X86_64.VerifyHash.verifyHash Spec.Ecdsa.P521.inst.curve.len true jointVerifyP521Avx2)
    (Spec.Ecdsa.P521.inst.verifyHashContract (X86_64.abi.withConsts p521.combConsts) 112) :=
  Hash.verifyHash_verified_cons Proof.Ecdsa.Verify.p521_len (by decide) (jointVerify_verified_vec hL hT hI hO vecCode_avx2)
    (Code.all_of_spTest (by lit_decide)) (by lit_decide) (by taint_decide)
    (Hash.hashSat_cons (by decide) sat_spec24 (by decide) fun r hr => by
      simp only [satState, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl <;> exact Region.disjoint_of_sep (by decide))

omit hL hT hI hO in
theorem verifyHashAvx2_codeSp : (Impl.Ecdsa.X86_64.VerifyHash.verifyHash Spec.Ecdsa.P521.inst.curve.len true jointVerifyP521Avx2).all (fun i => !VG.X86_64.isa.writesSp i) = true := by
  sp_safe

/-- `vg_ecdsa_p521_verify_avx2` as emitted (`Impl.Ecdsa.X86_64.VerifyHash.Fn.verifyHashAvx`), its cleanup included,
meets its contract in constant time and returns without secret residue. -/
theorem verifyHashAvx2_scrubbed :
    VerifiedScrubbed X86_64.target (Impl.Ecdsa.X86_64.VerifyHash.Fn.verifyHashAvx Spec.Ecdsa.P521.inst.curve.len true Impl.Ecdsa.Verify.X86_64.jointVerifyP521Avx2 112)
      (Spec.Ecdsa.P521.verifyHashApi.contract (X86_64.abi.withConsts Impl.Ecdsa.X86_64.p521.combConsts) 112) 32 :=
  X86_64.Scrub.verifiedScrubbedAll (api := Spec.Ecdsa.P521.verifyHashApi)
    { code := Impl.Ecdsa.X86_64.VerifyHash.verifyHash Spec.Ecdsa.P521.inst.curve.len true jointVerifyP521Avx2
      stack := 112
      verified := verifyHash_verified_avx2 hL hT hI hO
      spSafe := verifyHashAvx2_codeSp } .avx (VG.Proof.EcKey.X86_64.Scrub.verifyHashOut_consts 112 Spec.Ecdsa.P521.inst Impl.Ecdsa.X86_64.p521.combConsts)

omit hL hT hI hO in
theorem verifyHashAvx2_spSafe : (Impl.Ecdsa.X86_64.VerifyHash.Fn.verifyHashAvx Spec.Ecdsa.P521.inst.curve.len true Impl.Ecdsa.Verify.X86_64.jointVerifyP521Avx2 112).all (fun i => !VG.X86_64.isa.writesSp i) = true :=
  X86_64.Scrub.scrubKs_spSafe verifyHashAvx2_codeSp

end

end VG.Proof.Ecdsa.Verify.X86_64.P521
